//! Declared result metadata, independent of runtime cell kinds.
use super::*;
use crate::types::LogicalType;

#[no_mangle]
pub unsafe extern "C" fn rd_execute_typed(id:u64,sql:*const u8,len:usize,out:*mut u64)->i32{
    boundary(||{
        unsafe{put(out,0)?;}
        let sql=unsafe{input(sql,len,MAX_SQL)?};
        let c=connection(id)?;
        let reservation=Reservation::new()?;
        let (types,result)=c.lock().map_err(|_|poisoned())?.execute_typed(sql).map_err(db_fault)?;
        let id=reservation.publish_typed(types,result)?;
        unsafe{put(out,id)?;}Ok(OK)
    })
}
fn declared_type(id:u64,column:usize)->Outcome<LogicalType>{
    let r=registry().lock().map_err(|_|poisoned())?;
    match r.slots.get(&id){
        Some(Slot::TypedResult(_,types))=>types.get(column).copied()
            .ok_or_else(||fault(OUT_OF_RANGE,"column index out of range")),
        Some(Slot::Result(_))=>Err(argument("result has no declared metadata; use typed execution")),
        _=>Err(invalid()),
    }
}
// ABI v1 type descriptors start with the stable native logical tag.
// This is not a runtime cell tag or a DuckDB C enum. Parameters are
// explicit and little-endian; nested schema bytes have their own codec.
fn descriptor(ty:LogicalType)->Vec<u8>{
    use LogicalType::*;
    let mut out=vec![ty.tag()];
    match ty{
        Decimal(d)|DecimalList(d)=>out.extend_from_slice(&[d.width(),d.scale()]),
        DecimalArray(d,n)=>{
            out.extend_from_slice(&[d.width(),d.scale()]);
            out.extend_from_slice(&n.to_le_bytes());
        }
        BigIntArray(n)|UBigIntArray(n)|TextArray(n)|BoolArray(n)|FloatArray(n)|DoubleArray(n)=>
            out.extend_from_slice(&n.to_le_bytes()),
        Map(k,v)=>{out.extend_from_slice(&k.to_le_bytes());out.extend_from_slice(&v.to_le_bytes());}
        Nested(schema)=>out.extend_from_slice(schema),
        _=>{},
    }
    out
}
#[no_mangle]
pub unsafe extern "C" fn rd_column_type(id:u64,column:usize,dst:*mut u8,cap:usize,needed:*mut usize)->i32{
    boundary(||{
        let ty=declared_type(id,column)?;
        unsafe{copy_bytes(&descriptor(ty),dst,cap,needed)}
    })
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn typed_empty_cte_and_all_null_columns(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(x SMALLINT,s VARCHAR,d DECIMAL(20,4)); INSERT INTO t VALUES (NULL,NULL,NULL)").unwrap();
        let (types,result)=c.execute_typed("WITH q AS (SELECT x,s,d FROM t) SELECT * FROM q WHERE x IS NOT NULL").unwrap();
        assert_eq!(types,vec![LogicalType::SmallInt,LogicalType::Varchar,
            LogicalType::Decimal(crate::numeric::DecimalType::new(20,4).unwrap())]);
        let ResultSet::Rows{rows,..}=result else{panic!("rows");};assert!(rows.is_empty());
        let (types2,result)=c.execute_typed("SELECT x,s,d FROM t").unwrap();
        assert_eq!(types,types2);
        let ResultSet::Rows{rows,..}=result else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Null,Value::Null,Value::Null]]);
    }
    #[test]
    fn typed_returning_uses_target_schema_even_when_no_rows_match(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(x INTEGER,s VARCHAR); INSERT INTO t VALUES (1,'one')").unwrap();
        let (types,result)=c.execute_typed("DELETE FROM t WHERE x=99 RETURNING s,x AS id").unwrap();
        assert_eq!(types,vec![LogicalType::Varchar,LogicalType::Integer]);
        let ResultSet::Rows{columns,rows}=result else{panic!("rows");};
        assert_eq!(columns,vec!["s","id"]);assert!(rows.is_empty());
    }
    #[test]
    fn prepared_metadata_is_bound_in_the_transaction_snapshot(){
        use crate::database::{PreparedSql,ParameterValue};
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1)").unwrap();
        let p=PreparedSql::new("SELECT x FROM t WHERE x=?").unwrap();
        a.begin().unwrap();b.execute("ALTER TABLE t ALTER COLUMN x TYPE BIGINT").unwrap();
        let (before,_)=a.execute_prepared_typed(&p,&[ParameterValue::Signed(1)]).unwrap();
        assert_eq!(before,vec![LogicalType::Integer]);a.commit().unwrap();
        let (after,_)=a.execute_prepared_typed(&p,&[ParameterValue::Signed(1)]).unwrap();
        assert_eq!(after,vec![LogicalType::BigInt]);
    }
    #[test]
    fn ffi_typed_metadata_survives_connection_close(){unsafe{
        let(mut db,mut c,mut r)=(0,0,0);
        assert_eq!(rd_open(std::ptr::null(),0,&mut db),OK);assert_eq!(rd_connect(db,&mut c),OK);
        let q="CREATE TABLE t(x DECIMAL(20,4)); SELECT x FROM t";
        assert_eq!(rd_execute_typed(c,q.as_ptr(),q.len(),&mut r),OK);
        assert_eq!(rd_connection_close(c),OK);assert_eq!(rd_database_close(db),OK);
        let(mut needed,mut buf)=(0,[0u8;3]);
        assert_eq!(rd_column_type(r,0,std::ptr::null_mut(),0,&mut needed),OK);
        assert_eq!(needed,3);
        assert_eq!(rd_column_type(r,0,buf.as_mut_ptr(),buf.len(),&mut needed),OK);
        assert_eq!(buf,[14,20,4]);
        assert_eq!(rd_column_type(r,1,buf.as_mut_ptr(),buf.len(),&mut needed),OUT_OF_RANGE);
        assert_eq!(rd_result_close(r),OK);
    }}
    #[test]
    fn nested_and_parameterized_type_descriptors(){
        let d=crate::numeric::DecimalType::new(38,7).unwrap();
        assert_eq!(descriptor(LogicalType::DecimalArray(d,3)),vec![38,38,7,3,0,0,0]);
        assert_eq!(descriptor(LogicalType::UBigIntArray(4)),vec![42,4,0,0,0]);
        assert_eq!(descriptor(LogicalType::Double),vec![13]);
        assert_eq!(descriptor(LogicalType::Nested(b"schema")),b"\x2bschema");
    }
}


/// Copy a compound cell as a canonical schema/value parameter packet.
/// Two-pass capacity negotiation; zero-based indices. A typed SQL NULL
/// is represented in the packet, not by an empty byte buffer.
#[no_mangle]
pub unsafe extern "C" fn rd_structured_cell(id:u64,row:usize,column:usize,dst:*mut u8,cap:usize,needed:*mut usize)->i32{
    boundary(||{
        output(needed)?;
        let ty=declared_type(id,column)?;
        let result=result(id)?;
        let ResultSet::Rows{rows,..}=&*result else{return Err(fault(OUT_OF_RANGE,"result has no rows"));};
        let v=rows.get(row).and_then(|r|r.get(column)).ok_or_else(||fault(OUT_OF_RANGE,"cell index out of range"))?;
        let p=crate::database::StructuredParameter::from_value(ty,v).map_err(|e|argument(&e))?;
        unsafe{copy_bytes(p.packet(),dst,cap,needed)}
    })
}
#[cfg(test)]
mod structured_result_tests{
    use super::*;
    #[test]fn packet_output_is_rebindable(){unsafe{
        let(mut db,mut c,mut r,mut s)=(0,0,0,0);
        assert_eq!(rd_open(std::ptr::null(),0,&mut db),OK);assert_eq!(rd_connect(db,&mut c),OK);
        let q=b"SELECT rd_structured_json('UNION(a BIGINT,b VARCHAR)','{\"b\":null}') AS v";
        assert_eq!(rd_execute_typed(c,q.as_ptr(),q.len(),&mut r),OK);
        let mut n=0;assert_eq!(rd_structured_cell(r,0,0,std::ptr::null_mut(),0,&mut n),OK);
        let mut packet=vec![0;n];assert_eq!(rd_structured_cell(r,0,0,packet.as_mut_ptr(),n,&mut n),OK);
        let p=crate::database::StructuredParameter::from_packet(&packet).unwrap();assert!(!p.is_null());
        let q=b"SELECT ? AS v";
        assert_eq!(rd_prepare(c,q.as_ptr(),q.len(),&mut s),OK);
        assert_eq!(rd_bind(s,1,101,packet.as_ptr(),n),OK);rd_result_close(r);
        assert_eq!(rd_execute_prepared_typed(s,&mut r),OK);
        let mut output=vec![0;n];assert_eq!(rd_structured_cell(r,0,0,output.as_mut_ptr(),n,&mut n),OK);assert_eq!(output,packet);
        rd_result_close(r);rd_statement_close(s);rd_connection_close(c);rd_database_close(db);
    }}
}
