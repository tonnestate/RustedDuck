//! Manual unixODBC integration fixture, independent of the driver ABI.
#[cfg(unix)]
mod smoke{
    use std::{ffi::c_void,ptr::null_mut};
    type H=*mut c_void;
    #[link(name="odbc")]
    extern "C"{
        fn SQLAllocHandle(kind:i16,parent:H,out:*mut H)->i16;
        fn SQLSetEnvAttr(h:H,a:i32,v:H,n:i32)->i16;
        fn SQLDriverConnect(h:H,w:H,p:*const u8,n:i16,out:*mut u8,cap:i16,len:*mut i16,mode:u16)->i16;
        fn SQLExecDirect(h:H,p:*const u8,n:i32)->i16;
        fn SQLPrepare(h:H,p:*const u8,n:i32)->i16;
        fn SQLBindParameter(h:H,i:u16,direction:i16,ty:i16,sql:i16,precision:usize,scale:i16,data:H,cap:isize,indicator:*mut isize)->i16;
        fn SQLExecute(h:H)->i16;
        fn SQLFetch(h:H)->i16;
        fn SQLGetData(h:H,c:u16,ty:i16,p:H,n:isize,ind:*mut isize)->i16;
        fn SQLNumResultCols(h:H,n:*mut i16)->i16;
        fn SQLGetDiagRec(kind:i16,h:H,r:i16,s:*mut u8,e:*mut i32,m:*mut u8,cap:i16,len:*mut i16)->i16;
        fn SQLFreeHandle(kind:i16,h:H)->i16;
        fn SQLDisconnect(h:H)->i16;
    }
    unsafe fn check(code:i16,kind:i16,h:H,op:&str){
        if matches!(code,0|1){return;}
        let(mut state,mut msg,mut native,mut n)=([0u8;6],[0u8;2048],0,0);
        let d=unsafe{SQLGetDiagRec(kind,h,1,state.as_mut_ptr(),&mut native,msg.as_mut_ptr(),msg.len() as i16,&mut n)};
        panic!("{op}: status {code}, diagnostic {d}, SQLSTATE {}, {}",
            String::from_utf8_lossy(&state[..5]),String::from_utf8_lossy(&msg[..(n.max(0)as usize).min(msg.len())]));
    }
    pub fn run(){unsafe{
        let(mut env,mut conn,mut stmt)=(null_mut(),null_mut(),null_mut());
        check(SQLAllocHandle(1,null_mut(),&mut env),1,env,"alloc env");
        check(SQLSetEnvAttr(env,200,3usize as H,0),1,env,"ODBC version");
        check(SQLAllocHandle(2,env,&mut conn),1,env,"alloc dbc");
        let cs=std::env::args().nth(1).unwrap_or_else(||"DRIVER={RustedDuck};Database=:memory:;".into());
        let n=i16::try_from(cs.len()).expect("connection string length");
        check(SQLDriverConnect(conn,null_mut(),cs.as_ptr(),n,null_mut(),0,null_mut(),0),2,conn,"connect");
        check(SQLAllocHandle(3,conn,&mut stmt),2,conn,"alloc stmt");
        let q=b"CREATE TABLE smoke(id BIGINT, note VARCHAR)";
        check(SQLExecDirect(stmt,q.as_ptr(),q.len() as i32),3,stmt,"create");
        let q=b"INSERT INTO smoke VALUES (?,?)";
        check(SQLPrepare(stmt,q.as_ptr(),q.len() as i32),3,stmt,"prepare");
        let(mut id,mut note,mut note_len)=(123i64,*b"hello",5isize);
        check(SQLBindParameter(stmt,1,1,-25,-5,19,0,(&mut id as *mut i64).cast(),8,null_mut()),3,stmt,"bind int");
        check(SQLBindParameter(stmt,2,1,1,12,5,0,note.as_mut_ptr().cast(),5,&mut note_len),3,stmt,"bind text");
        check(SQLExecute(stmt),3,stmt,"execute");
        let q=b"SELECT id,note FROM smoke";
        check(SQLExecDirect(stmt,q.as_ptr(),q.len() as i32),3,stmt,"select");
        let mut cols=0;check(SQLNumResultCols(stmt,&mut cols),3,stmt,"column count");assert_eq!(cols,2);
        check(SQLFetch(stmt),3,stmt,"fetch");
        let(mut value,mut len)=(0i64,0isize);
        check(SQLGetData(stmt,1,-25,(&mut value as *mut i64).cast(),8,&mut len),3,stmt,"read int");assert_eq!(value,123);
        let mut text=[0u8;8];
        check(SQLGetData(stmt,2,1,text.as_mut_ptr().cast(),8,&mut len),3,stmt,"read text");assert_eq!(&text[..6],b"hello\0");
        assert_eq!(SQLFetch(stmt),100);
        check(SQLFreeHandle(3,stmt),3,stmt,"free stmt");
        check(SQLDisconnect(conn),2,conn,"disconnect");
        check(SQLFreeHandle(2,conn),2,conn,"free dbc");
        check(SQLFreeHandle(1,env),1,env,"free env");
        println!("unixODBC smoke passed");
    }}
}
#[cfg(unix)]fn main(){smoke::run();}
#[cfg(not(unix))]fn main(){panic!("fixture requires Unix and libodbc");}
