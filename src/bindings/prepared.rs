//! Native prepared statement handle lifecycle and scalar wire binding.
use super::*;
use crate::database::{PreparedSql,ParameterValue};

const MAX_PARAMETER_BYTES:usize=1_048_576;
pub(super) struct PreparedHandle{
    connection:u64,template:PreparedSql,values:Vec<Option<ParameterValue>>,bytes:usize,
    bound_types:Vec<Option<crate::types::LogicalType>>,
}
fn statement(id:u64)->Outcome<Arc<Mutex<PreparedHandle>>>{
    let r=registry().lock().map_err(|_|poisoned())?;
    match r.slots.get(&id){Some(Slot::Statement(s))=>Ok(s.clone()),_=>Err(invalid())}
}
/// Capture a pending query independently of subsequent rebinds or
/// destruction of the prepared statement. Execution still requires a
/// live originating connection.
pub(super) fn pending_snapshot(id:u64)->Outcome<(u64,PreparedSql,Vec<ParameterValue>)>{
    let s=statement(id)?;let s=s.lock().map_err(|_|poisoned())?;
    connection(s.connection)?;
    let values=s.values.iter().cloned().collect::<Option<Vec<_>>>()
        .ok_or_else(||argument("not all parameters are bound"))?;
    Ok((s.connection,s.template.clone(),values))
}
pub(super) fn parameter_index(id:u64,name:&str)->Outcome<usize>{
    let s=statement(id)?;let s=s.lock().map_err(|_|poisoned())?;
    (0..s.template.parameter_count()).find(|&i|s.template.parameter_name(i).is_some_and(|n|n.eq_ignore_ascii_case(name)))
        .map(|i|i+1).ok_or_else(||argument("unknown parameter name"))
}
pub(super) fn bound_parameter_type(id:u64,index:usize)->Outcome<Option<crate::types::LogicalType>>{
    use crate::types::LogicalType as T;
    let s=statement(id)?;
    let index=index.checked_sub(1).ok_or_else(||argument("parameter index is one-based"))?;
    let (connection_id,template,bound)={
        let s=s.lock().map_err(|_|poisoned())?;
        let value=s.values.get(index).ok_or_else(||argument("parameter index out of range"))?;
        let bound=s.bound_types[index].or_else(||match value{
            None|Some(ParameterValue::Null)=>None,
            Some(ParameterValue::Boolean(_))=>Some(T::Boolean),
            Some(ParameterValue::Signed(n))=>Some(if i32::try_from(*n).is_ok(){T::Integer}else if i64::try_from(*n).is_ok(){T::BigInt}else{T::HugeInt}),
            Some(ParameterValue::Unsigned(n))=>Some(if u64::try_from(*n).is_ok(){T::UBigInt}else{T::UHugeInt}),
            Some(ParameterValue::Double(_))=>Some(T::Double),
            Some(ParameterValue::Decimal(d))=>Some(T::Decimal(d.ty())),
            Some(ParameterValue::Text(_))=>Some(T::Varchar),
            Some(ParameterValue::TypedText(t,_))=>Some(*t),
            Some(ParameterValue::Structured(p))=>Some(p.logical_type()),
        });
        (s.connection,s.template.clone(),bound)
    };
    // Never hold the statement mutex while acquiring the connection.
    // Avoid reentrant blocking if queried by a foreign callback.
    let c=connection(connection_id)?;
    let result=match c.try_lock(){
        Ok(c)=>Ok(c.infer_prepared_parameters(&template).ok()
            .and_then(|types|types.get(index).copied().flatten()).or(bound)),
        Err(std::sync::TryLockError::WouldBlock)=>Ok(bound),
        Err(std::sync::TryLockError::Poisoned(_))=>Err(poisoned()),
    };result
}
/// Register an already extracted native template. The same registry
/// owns both directly prepared and extracted statements.
pub(super) fn register_template(connection_id:u64,template:PreparedSql)->Outcome<u64>{
    connection(connection_id)?;
    let values=vec![None;template.parameter_count()];
    let bound_types=vec![None;values.len()];
    let handle=PreparedHandle{connection:connection_id,template,values,bytes:0,bound_types};
    insert(Slot::Statement(Arc::new(Mutex::new(handle))))
}
pub(super) fn statement_kind(id:u64)->Outcome<crate::sql::StatementKind>{
    let s=statement(id)?;let s=s.lock().map_err(|_|poisoned())?;
    connection(s.connection)?;
    Ok(s.template.statement_kind())
}
#[no_mangle]
pub unsafe extern "C" fn rd_prepare(connection_id:u64,sql:*const u8,len:usize,out:*mut u64)->i32{
    boundary(||{
        unsafe{put(out,0)?;}connection(connection_id)?;
        let sql=unsafe{input(sql,len,MAX_PARAMETER_BYTES)?};
        let template=PreparedSql::new(sql).map_err(|e|fault(ERROR,e))?;
        let id=register_template(connection_id,template)?;
        unsafe{put(out,id)?;}Ok(OK)
    })
}
#[no_mangle]
pub extern "C" fn rd_statement_close(id:u64)->i32{
    boundary(||close(id,|v|matches!(v,Slot::Statement(_))))
}
#[no_mangle]
pub unsafe extern "C" fn rd_parameter_count(id:u64,out:*mut usize)->i32{
    boundary(||{
        let s=statement(id)?;let s=s.lock().map_err(|_|poisoned())?;
        unsafe{put(out,s.values.len())?;}Ok(OK)
    })
}
#[no_mangle]
pub unsafe extern "C" fn rd_parameter_name(id:u64,index:usize,dst:*mut u8,cap:usize,needed:*mut usize)->i32{
    boundary(||{
        let s=statement(id)?;let s=s.lock().map_err(|_|poisoned())?;
        let name=index.checked_sub(1).and_then(|i|s.template.parameter_name(i))
            .ok_or_else(||fault(OUT_OF_RANGE,"parameter index out of range (one-based)"))?;
        unsafe{copy_bytes(name.as_bytes(),dst,cap,needed)}
    })
}
#[no_mangle]
pub extern "C" fn rd_clear_bindings(id:u64)->i32{
    boundary(||{
        let s=statement(id)?;let mut s=s.lock().map_err(|_|poisoned())?;
        s.values.fill(None);s.bound_types.fill(None);s.bytes=0;Ok(OK)
    })
}
/// Bind copied values using the existing scalar wire tags.
#[no_mangle]
pub unsafe extern "C" fn rd_bind(id:u64,index:usize,kind:u32,data:*const u8,len:usize)->i32{
    unsafe{bind_with_type(id,index,kind,data,len,None)}
}
/// Internal C-compatibility bridge. The declared input domain and value
/// are updated under one lock, only after all admission checks succeed.
pub(super) unsafe fn bind_with_type(id:u64,index:usize,kind:u32,data:*const u8,len:usize,
    declared:Option<crate::types::LogicalType>)->i32{
    boundary(||{
        if len>MAX_PARAMETER_BYTES||len>isize::MAX as usize{return Err(argument("parameter byte limit"));}
        if len!=0&&data.is_null(){return Err(argument("null parameter buffer"));}
        let bytes=if len==0{&[][..]}else{unsafe{std::slice::from_raw_parts(data,len)}};
        let value=match kind{
            0 if bytes.is_empty()=>ParameterValue::Null,
            1 if len==16=>ParameterValue::Signed(i128::from_le_bytes(bytes.try_into().expect("fixed payload"))),
            2 if len==16=>ParameterValue::Unsigned(u128::from_le_bytes(bytes.try_into().expect("fixed payload"))),
            4 if matches!(bytes,[0]|[1])=>ParameterValue::Boolean(bytes[0]!=0),
            5 if len==8=>{
                let n=f64::from_le_bytes(bytes.try_into().expect("fixed payload"));
                if !n.is_finite(){return Err(argument("nonfinite prepared DOUBLE"));}
                ParameterValue::Double(n)
            }
            6 if len==18=>{
                let ty=crate::numeric::DecimalType::new(bytes[0],bytes[1])
                    .map_err(|_|argument("invalid DECIMAL type"))?;
                let n=i128::from_le_bytes(bytes[2..].try_into().expect("fixed payload"));
                ParameterValue::Decimal(crate::numeric::Decimal::from_scaled(ty,n)
                    .map_err(|_|argument("DECIMAL coefficient overflow"))?)
            }
            16=>ParameterValue::blob(bytes).map_err(|e|argument(&e))?,
            // Typed text packet: one stable logical type tag, then UTF-8.
            // Separate from the scalar result wire's runtime kind tags.
            100 if !bytes.is_empty()=>{
                let ty=crate::types::LogicalType::from_tag(bytes[0])
                    .ok_or_else(||argument("unknown typed parameter domain"))?;
                let text=std::str::from_utf8(&bytes[1..]).map_err(|_|argument("typed parameter must be UTF-8"))?;
                ParameterValue::typed_text(ty,text).map_err(|e|argument(&e))?
            }
            101=>ParameterValue::structured_packet(bytes).map_err(|e|argument(&e))?,
            102 if len>=4=>{
                let n=u32::from_le_bytes(bytes[..4].try_into().expect("length"))as usize;
                if n>16*1024||n>len-4{return Err(argument("structured SQL type length"));}
                let ty=std::str::from_utf8(&bytes[4..4+n]).map_err(|_|argument("structured type must be UTF-8"))?;
                let json=std::str::from_utf8(&bytes[4+n..]).map_err(|_|argument("structured JSON must be UTF-8"))?;
                ParameterValue::structured_json(ty,json).map_err(|e|argument(&e))?
            }
            26=>ParameterValue::Text(std::str::from_utf8(bytes)
                .map_err(|_|argument("parameter must be UTF-8"))?.to_owned()),
            _=>return Err(argument("unsupported parameter kind or payload length")),
        };
        let s=statement(id)?;let mut s=s.lock().map_err(|_|poisoned())?;
        if index==0||index>s.values.len(){return Err(fault(OUT_OF_RANGE,"parameter index out of range (one-based)"));}
        connection(s.connection)?;
        let previous=s.values[index-1].as_ref().map_or(0,ParameterValue::admission_bytes);
        let next=s.bytes.saturating_sub(previous).saturating_add(value.admission_bytes());
        if next>MAX_PARAMETER_BYTES{return Err(argument("bound parameter byte budget"));}
        s.values[index-1]=Some(value);s.bound_types[index-1]=declared;s.bytes=next;Ok(OK)
    })
}
#[no_mangle]
pub unsafe extern "C" fn rd_execute_prepared(id:u64,out:*mut u64)->i32{
    unsafe{execute_prepared_mode(id,out,false)}
}
#[no_mangle]
pub unsafe extern "C" fn rd_execute_prepared_typed(id:u64,out:*mut u64)->i32{
    unsafe{execute_prepared_mode(id,out,true)}
}
/// Open an independent Arrow C Stream using the prepared handle's
/// current bound values. The native SQL binder admits only SELECT.
#[cfg(feature="arrow-ffi")]
#[no_mangle]
pub unsafe extern "C" fn rd_execute_prepared_arrow_stream(id:u64,out:*mut ArrowStream)->i32{
    boundary(||{
        output(out)?;
        let s=statement(id)?;
        let (connection_id,template,values)={
            let s=s.lock().map_err(|_|poisoned())?;
            let values=s.values.iter().cloned().collect::<Option<Vec<_>>>()
                .ok_or_else(||argument("not all parameters are bound"))?;
            (s.connection,s.template.clone(),values)
        };
        let c=connection(connection_id)?;
        let reader=c.lock().map_err(|_|poisoned())?
            .query_prepared_arrow_stream(&template,&values).map_err(db_fault)?;
        let stream=ffi::export_stream(reader);
        unsafe{out.write(stream);}
        Ok(OK)
    })
}
/// Affected-row-only prepared execution. No result-handle allocation;
/// row-producing statements are rejected by the native AST guard.
#[no_mangle]
pub unsafe extern "C" fn rd_execute_prepared_affected(id:u64,out:*mut u64)->i32{
    boundary(||{
        unsafe{put(out,0)?;}
        let s=statement(id)?;
        let (connection_id,template,values)={
            let s=s.lock().map_err(|_|poisoned())?;
            let values=s.values.iter().cloned().collect::<Option<Vec<_>>>()
                .ok_or_else(||argument("not all parameters are bound"))?;
            (s.connection,s.template.clone(),values)
        };
        let c=connection(connection_id)?;
        let n=c.lock().map_err(|_|poisoned())?.execute_prepared_affected(&template,&values).map_err(db_fault)?;
        unsafe{put(out,n as u64)?;}Ok(OK)
    })
}
/// One array element. Row results receive an immutable typed handle;
/// affected results return a count and no handle. Budget checks precede
/// transaction publication; output pointers are validated first.
#[no_mangle]
pub unsafe extern "C" fn rd_execute_prepared_array(id:u64,budget:usize,out:*mut u64,affected:*mut u64,charge:*mut usize)->i32{
    boundary(||{
        unsafe{put(out,0)?;put(affected,0)?;put(charge,0)?;}
        let s=statement(id)?;
        let (connection_id,template,values)={
            let s=s.lock().map_err(|_|poisoned())?;
            let values=s.values.iter().cloned().collect::<Option<Vec<_>>>()
                .ok_or_else(||argument("not all parameters are bound"))?;
            (s.connection,s.template.clone(),values)
        };
        let c=connection(connection_id)?;
        let reservation=Reservation::new()?;
        let (types,result,bytes)=c.lock().map_err(|_|poisoned())?
            .execute_prepared_bounded(&template,&values,budget).map_err(db_fault)?;
        match result{
            ResultSet::Affected(n)=>{unsafe{put(affected,n as u64)?;}},
            rows=>{
                let handle=reservation.publish_typed(types,rows)?;
                unsafe{put(out,handle)?;put(charge,bytes)?;}
            }
        }
        Ok(OK)
    })
}
unsafe fn execute_prepared_mode(id:u64,out:*mut u64,typed:bool)->i32{
    boundary(||{
        unsafe{put(out,0)?;}
        let s=statement(id)?;
        let (connection_id,template,values)={
            let s=s.lock().map_err(|_|poisoned())?;
            let values=s.values.iter().cloned().collect::<Option<Vec<_>>>()
                .ok_or_else(||argument("not all parameters are bound"))?;
            (s.connection,s.template.clone(),values)
        };
        let c=connection(connection_id)?;
        let reservation=Reservation::new()?;
        let mut c=c.lock().map_err(|_|poisoned())?;
        let result_id=if typed{
            let (types,result)=c.execute_prepared_typed(&template,&values).map_err(db_fault)?;
            reservation.publish_typed(types,result)?
        }else{
            let result=c.execute_prepared(&template,&values).map_err(db_fault)?;
            reservation.publish(result)?
        };
        unsafe{put(out,result_id)?;}Ok(OK)
    })
}

#[cfg(test)]
mod tests{
    use super::*;
    #[cfg(feature="arrow-ffi")]
    #[test]
    fn prepared_arrow_stream_owns_bound_values_and_snapshot(){unsafe{
        use arrow_array::Int64Array;
        let (mut db,mut c,mut s,mut result)=(0,0,0,0);
        assert_eq!(rd_open(std::ptr::null(),0,&mut db),OK);
        assert_eq!(rd_connect(db,&mut c),OK);
        let sql="CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (1),(2),(3)";
        assert_eq!(rd_execute(c,sql.as_ptr(),sql.len(),&mut result),OK);rd_result_close(result);
        let sql="SELECT x FROM t WHERE x>=?";
        assert_eq!(rd_prepare(c,sql.as_ptr(),sql.len(),&mut s),OK);
        let mut stream=ArrowStream::empty();
        assert_eq!(rd_execute_prepared_arrow_stream(s,&mut stream),INVALID_ARGUMENT);
        let v=2i128.to_le_bytes();
        assert_eq!(rd_bind(s,1,1,v.as_ptr(),v.len()),OK);
        assert_eq!(rd_execute_prepared_arrow_stream(s,&mut stream),OK);
        rd_statement_close(s);rd_connection_close(c);rd_database_close(db);
        let batches=ffi::import_stream(stream).unwrap().collect::<Result<Vec<_>,_>>().unwrap();
        assert_eq!(batches[0].column(0).as_any().downcast_ref::<Int64Array>().unwrap().values().as_ref(),&[2,3]);
    }}
    #[test]
    fn prepared_handles_bind_reset_and_close(){unsafe{
        let(mut db,mut a,mut b,mut s,mut r)=(0,0,0,0,0);
        assert_eq!(rd_open(std::ptr::null(),0,&mut db),OK);
        assert_eq!(rd_connect(db,&mut a),OK);assert_eq!(rd_connect(db,&mut b),OK);
        let ddl="CREATE TABLE t(x BIGINT)";
        assert_eq!(rd_execute(a,ddl.as_ptr(),ddl.len(),&mut r),OK);rd_result_close(r);
        let sql="INSERT INTO t VALUES (?)";
        assert_eq!(rd_prepare(a,sql.as_ptr(),sql.len(),&mut s),OK);
        assert_eq!(rd_execute_prepared(s,&mut r),INVALID_ARGUMENT);assert_eq!(r,0);
        let v=17i128.to_le_bytes();
        assert_eq!(rd_bind(s,0,1,v.as_ptr(),v.len()),OUT_OF_RANGE);
        assert_eq!(rd_bind(s,1,1,v.as_ptr(),v.len()),OK);
        assert_eq!(rd_begin(a),OK);
        assert_eq!(rd_execute_prepared(s,&mut r),OK);rd_result_close(r);
        let q="SELECT COUNT(*) FROM t";
        assert_eq!(rd_execute(b,q.as_ptr(),q.len(),&mut r),OK);
        let(mut tag,mut n,mut bytes)=(0,0,[0u8;16]);
        assert_eq!(rd_cell(r,0,0,&mut tag,bytes.as_mut_ptr(),16,&mut n),OK);
        assert_eq!(u128::from_le_bytes(bytes),0);rd_result_close(r);
        assert_eq!(rd_commit(a),OK);
        assert_eq!(rd_clear_bindings(s),OK);
        assert_eq!(rd_execute_prepared(s,&mut r),INVALID_ARGUMENT);
        assert_eq!(rd_bind(s,1,1,v.as_ptr(),v.len()),OK);
        assert_eq!(rd_connection_close(a),OK);
        assert_eq!(rd_execute_prepared(s,&mut r),INVALID_HANDLE);
        assert_eq!(rd_statement_close(s),OK);rd_connection_close(b);rd_database_close(db);
    }}
}

#[cfg(test)]
mod structured_abi_tests{
    use super::*;
    #[test]fn structured_packet_and_json_bind(){unsafe{
        let(mut db,mut c,mut s,mut result)=(0,0,0,0);
        assert_eq!(rd_open(std::ptr::null(),0,&mut db),OK);assert_eq!(rd_connect(db,&mut c),OK);
        let q=b"SELECT ? AS v";
        assert_eq!(rd_prepare(c,q.as_ptr(),q.len(),&mut s),OK);
        let p=crate::database::StructuredParameter::from_json("BIGINT[]","[7,null]").unwrap();
        assert_eq!(rd_bind(s,1,101,p.packet().as_ptr(),p.packet().len()),OK);
        assert_eq!(rd_execute_prepared_typed(s,&mut result),OK);
        let(mut needed,mut kind)=(0,0);let mut data=[0u8;32];
        assert_eq!(rd_cell(result,0,0,&mut kind,data.as_mut_ptr(),data.len(),&mut needed),OK);
        assert_eq!(kind,20);assert_eq!(u64::from_le_bytes(data[..8].try_into().unwrap()),2);
        let expected=data[..needed].to_vec();rd_result_close(result);
        let ty=b"BIGINT[]";let mut packet=(ty.len() as u32).to_le_bytes().to_vec();
        packet.extend_from_slice(ty);packet.extend_from_slice(b"[7,null]");
        assert_eq!(rd_bind(s,1,102,packet.as_ptr(),packet.len()),OK);
        assert_eq!(rd_bind(s,1,101,packet.as_ptr(),packet.len()),INVALID_ARGUMENT);
        assert_eq!(rd_execute_prepared_typed(s,&mut result),OK);
        assert_eq!(rd_cell(result,0,0,&mut kind,data.as_mut_ptr(),data.len(),&mut needed),OK);
        assert_eq!(&data[..needed],expected.as_slice());
        rd_result_close(result);rd_statement_close(s);rd_connection_close(c);rd_database_close(db);
    }}
}
