//! Conservative retained-result accounting for multi-result clients.
//! Count backing allocations, even when shared between values. This
//! bounds queued logical result storage, not peak operator memory.
use super::*;
use crate::{database::Value,types::LogicalType};
use std::mem::{size_of,size_of_val};

pub(super) fn charge(types:&Vec<LogicalType>,result:&ResultSet,budget:usize)->Result<usize,DatabaseError>{
    let ResultSet::Rows{columns,rows}=result else{return Ok(0);};
    let mut remaining=budget;
    let mut add=|n:usize|->Result<(),DatabaseError>{
        remaining=remaining.checked_sub(n).ok_or_else(||error("prepared result retention byte limit"))?;Ok(())
    };
    add(256)?;
    add(types.capacity().saturating_mul(size_of::<LogicalType>()))?;
    add(columns.capacity().saturating_mul(size_of::<String>()))?;
    add(rows.capacity().saturating_mul(size_of::<Vec<Value>>()))?;
    for name in columns{add(name.capacity())?;}
    for row in rows{
        add(row.capacity().saturating_mul(size_of::<Value>()))?;
        for v in row{
            match v{
                Value::Text(s)=>{add(32)?;add(s.len())?;},
                Value::Blob(b)|Value::BitString(b)|Value::Map(_,_,b)|Value::Nested(_,b)=>{
                    add(32)?;add(b.len())?;
                }
                Value::BigIntList(a)|Value::FloatList(a)=>{add(32)?;add(size_of_val(a.as_ref()))?;},
                Value::UBigIntList(a)=>{add(32)?;add(size_of_val(a.as_ref()))?;},
                Value::BoolList(a)=>{add(32)?;add(size_of_val(a.as_ref()))?;},
                Value::DecimalList(a)=>{add(32)?;add(size_of_val(a.as_ref()))?;},
                Value::TextList(a)=>{
                    add(32)?;add(size_of_val(a.as_ref()))?;
                    for s in a.iter().flatten(){add(32)?;add(s.len())?;}
                }
                _=>{}
            }
        }
    }
    Ok(budget-remaining)
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::database::{PreparedSql,ParameterValue};
    #[test]fn returning_budget_failure_does_not_publish_autocommit_write(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(x BIGINT)").unwrap();
        let p=PreparedSql::new("INSERT INTO t VALUES (?) RETURNING x").unwrap();
        let v=[ParameterValue::Signed(1)];
        assert!(c.execute_prepared_bounded(&p,&v,0).is_err());
        let ResultSet::Rows{rows,..}=c.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(0)]]);
        let (_,_,charge)=c.execute_prepared_bounded(&p,&v,4096).unwrap();assert!(charge>=256);
        c.begin().unwrap();assert!(c.execute_prepared_bounded(&p,&v,0).is_err());assert!(c.is_aborted());
        c.rollback().unwrap();
        let ResultSet::Rows{rows,..}=c.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(1)]]);
    }
    #[test]fn affected_results_do_not_consume_row_queue_budget(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(x BIGINT)").unwrap();
        let p=PreparedSql::new("INSERT INTO t VALUES (?)").unwrap();
        let (_,result,charge)=c.execute_prepared_bounded(&p,&[ParameterValue::Signed(1)],0).unwrap();
        assert_eq!(result,ResultSet::Affected(1));assert_eq!(charge,0);
    }
    #[test]fn shared_string_payload_is_conservatively_charged(){
        let s:Arc<str>=Arc::from("x".repeat(4096));
        let result=ResultSet::Rows{columns:vec!["x".into()],rows:vec![vec![Value::Text(s.clone())],vec![Value::Text(s)]]};
        let types=vec![LogicalType::Varchar];
        assert!(charge(&types,&result,8192).is_err());
        assert!(charge(&types,&result,16384).unwrap()>8192);
    }
}
