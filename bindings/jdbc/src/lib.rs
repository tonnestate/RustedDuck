//! Thin JNI transport over the native typed ABI. No separate SQL engine.
use jni::{JNIEnv,objects::{JClass,JByteArray},sys::{jint,jlong,jbyteArray}};
use rd::bindings::*;
use std::panic::{catch_unwind,AssertUnwindSafe};

type R<T>=Result<T,String>;
fn status(s:i32)->R<()>{
    if s==OK{return Ok(());}
    let n=unsafe{rd_last_error(std::ptr::null_mut(),0)};
    let mut b=vec![0;n];
    unsafe{rd_last_error(b.as_mut_ptr(),n);}
    let message=String::from_utf8_lossy(&b);
    Err(format!("native status {s}: {message}"))
}
fn handle(f:impl FnOnce(*mut u64)->i32)->R<Vec<u8>>{
    let mut h=0;status(f(&mut h))?;Ok(h.to_le_bytes().to_vec())
}
fn variable(mut f:impl FnMut(*mut u8,usize,*mut usize)->i32)->R<Vec<u8>>{
    let mut n=0;status(f(std::ptr::null_mut(),0,&mut n))?;
    if n>64*1024*1024{return Err("JDBC cell byte limit".into());}
    let mut v=vec![0;n];status(f(v.as_mut_ptr(),v.len(),&mut n))?;
    if n!=v.len(){return Err("native immutable result changed length".into());}
    Ok(v)
}
fn index(n:i64)->R<usize>{usize::try_from(n).map_err(|_|"invalid index".into())}
fn dispatch(op:i32,h:u64,a:i64,b:i64,data:&[u8])->R<Vec<u8>>{
    let empty=|s|{status(s)?;Ok(Vec::new())};
    // All pointers refer to owned Rust buffers or aligned local scalars.
    unsafe{match op{
        0=>handle(|out|rd_open(data.as_ptr(),data.len(),out)),
        1=>empty(rd_database_close(h)),
        2=>handle(|out|rd_connect(h,out)),
        3=>empty(rd_connection_close(h)),
        4=>handle(|out|rd_execute_typed(h,data.as_ptr(),data.len(),out)),
        5=>handle(|out|rd_prepare(h,data.as_ptr(),data.len(),out)),
        6=>empty(rd_statement_close(h)),
        7=>{let mut n=0;status(rd_parameter_count(h,&mut n))?;Ok((n as u64).to_le_bytes().to_vec())},
        8=>empty(rd_bind(h,index(a)?,u32::try_from(b).map_err(|_|"invalid parameter kind")?,data.as_ptr(),data.len())),
        9=>empty(rd_clear_bindings(h)),
        10=>handle(|out|rd_execute_prepared_typed(h,out)),
        11=>empty(rd_result_close(h)),
        12=>{
            let(mut kind,mut rows,mut cols,mut affected)=(0,0,0,0);
            status(rd_result_info(h,&mut kind,&mut rows,&mut cols,&mut affected))?;
            let mut out=Vec::with_capacity(28);out.extend_from_slice(&kind.to_le_bytes());
            for n in [rows,cols,affected]{out.extend_from_slice(&n.to_le_bytes());}Ok(out)
        }
        13=>{let c=index(a)?;variable(|p,n,out|rd_column_name(h,c,p,n,out))},
        14=>{let c=index(a)?;variable(|p,n,out|rd_column_type(h,c,p,n,out))},
        15=>{
            let r=index(a)?;let c=index(b)?;let mut kind=0;
            let bytes=variable(|p,n,out|rd_cell(h,r,c,&mut kind,p,n,out))?;
            let mut v=Vec::with_capacity(4+bytes.len());v.extend_from_slice(&kind.to_le_bytes());
            v.extend_from_slice(&bytes);Ok(v)
        }
        16=>empty(rd_begin(h)),
        17=>empty(rd_commit(h)),
        18=>empty(rd_rollback(h)),
        19=>{let mut n=0;status(rd_transaction_state(h,&mut n))?;Ok(n.to_le_bytes().to_vec())},
        20=>handle(|out|rd_catalog(h,u32::try_from(a).unwrap_or(u32::MAX),data.as_ptr(),data.len(),out)),
        21=>{let r=index(a)?;let c=index(b)?;variable(|p,n,out|rd_structured_cell(h,r,c,p,n,out))},
        _=>Err("unknown JDBC bridge operation".into()),
    }}
}

#[no_mangle]
pub extern "system" fn Java_io_rustedduck_jdbc_Native_invoke(
    mut env:JNIEnv<'_>,_class:JClass<'_>,op:jint,h:jlong,a:jlong,b:jlong,input:JByteArray<'_>,
)->jbyteArray{
    let result=catch_unwind(AssertUnwindSafe(||->R<jbyteArray>{
        let n=env.get_array_length(&input).map_err(|e|e.to_string())?;
        if n>16*1024*1024{return Err("JDBC input byte limit".into());}
        let input=env.convert_byte_array(&input).map_err(|e|e.to_string())?;
        let data=dispatch(op,h as u64,a,b,&input)?;
        env.byte_array_from_slice(&data).map(|v|v.into_raw()).map_err(|e|e.to_string())
    }));
    match result{
        Ok(Ok(v))=>v,
        other=>{
            let message=match other{Ok(Err(e))=>e,_=>"native JNI operation panicked".into()};
            if !env.exception_check().unwrap_or(true){let _=env.throw_new("java/sql/SQLException",message);}
            std::ptr::null_mut()
        }
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn h(v:Vec<u8>)->u64{u64::from_le_bytes(v.try_into().unwrap())}
    #[test]
    fn native_dispatch_lifecycle_and_bound_metadata(){
        let db=h(dispatch(0,0,0,0,b":memory:").unwrap());
        let c=h(dispatch(2,db,0,0,b"").unwrap());
        let r=h(dispatch(4,c,0,0,b"CREATE TABLE t(x BIGINT)").unwrap());
        dispatch(11,r,0,0,b"").unwrap();
        let p=h(dispatch(5,c,0,0,b"INSERT INTO t VALUES (?)").unwrap());
        dispatch(8,p,1,1,&7i128.to_le_bytes()).unwrap();
        dispatch(16,c,0,0,b"").unwrap();
        let r=h(dispatch(10,p,0,0,b"").unwrap());dispatch(11,r,0,0,b"").unwrap();
        dispatch(17,c,0,0,b"").unwrap();
        let r=h(dispatch(4,c,0,0,b"SELECT x FROM t").unwrap());
        assert_eq!(dispatch(14,r,0,0,b"").unwrap(),vec![0]);
        assert_eq!(&dispatch(15,r,0,0,b"").unwrap()[4..],&7i128.to_le_bytes());
        for (op,id) in [(11,r),(6,p),(3,c),(1,db)]{dispatch(op,id,0,0,b"").unwrap();}
    }
}
