//! Exported ODBC 3 entry points. SQLLEN/SQLULEN follow pointer width.
//! SQLWCHAR is the 16-bit unixODBC/Windows representation.
use super::*;

#[no_mangle]
pub unsafe extern "system" fn SQLAllocHandle(kind:i16,parent:H,out:*mut H)->Ret{
    if out.is_null(){return ERROR;}unsafe{put(out,std::ptr::null_mut());}
    if kind==ENV{
        if !parent.is_null(){return INVALID;}
        return match catch_unwind(||insert(ENV,0,Data::Env{version:3})){
            Ok(Ok(id))=>{unsafe{put(out,id as H);}SUCCESS},_=>ERROR
        };
    }
    let pk=if kind==DBC{ENV}else if kind==STMT{DBC}else{return ERROR;};
    call(parent,pk,|s|{
        let data=if kind==DBC{Data::Dbc(Connection::new())}
            else{dbc(s)?.id()?;Data::Stmt(Statement::new(parent as usize))};
        let id=insert(kind,parent as usize,data)?;unsafe{put(out,id as H);}Ok(SUCCESS)
    })
}
#[no_mangle]
pub extern "system" fn SQLFreeHandle(kind:i16,h:H)->Ret{
    call(h,kind,|s|{
        if children(h as usize)?{return Err(fault("HY010","free child handles first"));}
        if let Data::Dbc(c)=&s.data{if c.native.is_some(){return Err(fault("HY010","disconnect before freeing connection"));}}
        s.closed=true;
        registry().lock().map_err(|_|lock_error())?.entries.remove(&(h as usize));
        Ok(SUCCESS)
    })
}
#[no_mangle]
pub extern "system" fn SQLSetEnvAttr(h:H,a:i32,v:H,_n:i32)->Ret{
    call(h,ENV,|s|match (&mut s.data,a){
        (Data::Env{version},200) if matches!(v as usize,3|380)=>{
            if children(h as usize)?{return Err(fault("HY010","set version before allocating connections"));}
            *version=v as usize;Ok(SUCCESS)
        }
        _=>Err(unsupported("environment attribute")),
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetEnvAttr(h:H,a:i32,v:H,_n:i32,len:*mut i32)->Ret{
    call(h,ENV,|s|match (&s.data,a){
        (Data::Env{version},200)=>{unsafe{put(v as *mut u32,*version as u32);put(len,4);}Ok(SUCCESS)},
        _=>Err(unsupported("environment attribute")),
    })
}

// Minimal DSN/profile parser, no credentials or remote access.
fn properties(s:&str)->R<BTreeMap<String,String>>{
    let b=s.as_bytes();let mut i=0;let mut result=BTreeMap::new();
    while i<b.len(){
        while i<b.len()&&(b[i]==b';'||b[i].is_ascii_whitespace()){i+=1;}
        if i==b.len(){break;}
        let start=i;while i<b.len()&&b[i]!=b'='&&b[i]!=b';'{i+=1;}
        if i==b.len()||b[i]!=b'='{return Err(fault("IM012","invalid connection string"));}
        let key=s[start..i].trim().to_ascii_lowercase();i+=1;
        if key.is_empty(){return Err(fault("IM012","empty connection keyword"));}
        while i<b.len()&&b[i].is_ascii_whitespace(){i+=1;}
        let value=if b.get(i)==Some(&b'{'){
            i+=1;let mut v=Vec::new();loop{
                if i==b.len(){return Err(fault("IM012","unterminated braced value"));}
                let c=b[i];i+=1;
                if c==b'}'{if b.get(i)==Some(&b'}'){v.push(c);i+=1;}else{break;}}
                else{v.push(c);}
            }
            while i<b.len()&&b[i].is_ascii_whitespace(){i+=1;}
            if i<b.len()&&b[i]!=b';'{return Err(fault("IM012","invalid braced value suffix"));}
            String::from_utf8(v).map_err(|_|fault("IM012","invalid UTF-8"))?
        }else{let start=i;while i<b.len()&&b[i]!=b';'{i+=1;}s[start..i].trim().to_owned()};
        if result.insert(key,value).is_some(){return Err(fault("IM012","duplicate connection keyword"));}
    }
    Ok(result)
}
fn dsn(name:&str)->R<String>{
    if name.eq_ignore_ascii_case(":memory:"){return Ok(":memory:".into());}
    let mut files=Vec::new();
    if let Some(path)=std::env::var_os("ODBCINI"){files.push(PathBuf::from(path));}
    else if let Some(home)=std::env::var_os("HOME"){files.push(PathBuf::from(home).join(".odbc.ini"));}
    files.push(std::env::var_os("ODBCSYSINI").map(PathBuf::from).unwrap_or_else(||PathBuf::from("/etc")).join("odbc.ini"));
    for file in files{
        if std::fs::metadata(&file).is_ok_and(|m|m.len()>1_048_576){continue;}
        let Ok(text)=std::fs::read_to_string(file)else{continue;};
        let mut active=false;
        for line in text.lines(){
            let line=line.trim();if line.starts_with(';')||line.starts_with('#'){continue;}
            if let Some(section)=line.strip_prefix('[').and_then(|s|s.strip_suffix(']')){active=section.trim().eq_ignore_ascii_case(name);continue;}
            if active{if let Some((key,val))=line.split_once('='){
                if key.trim().eq_ignore_ascii_case("Database"){return Ok(val.trim().to_owned());}
            }}
        }
    }
    Err(fault("IM002","DSN has no Database entry"))
}
fn connect_string(c:&mut Connection,s:&str)->R<String>{
    let mut props=properties(s)?;
    for key in ["uid","pwd","user","password"]{
        if props.remove(key).is_some_and(|s|!s.is_empty()){return Err(unsupported("authentication is not supported by the local engine"));}
    }
    props.remove("driver");
    let path=if let Some(path)=props.remove("database"){props.remove("dsn");path}
        else if let Some(name)=props.remove("dsn"){dsn(&name)?}else{":memory:".into()};
    if !props.is_empty(){return Err(unsupported("unknown connection keyword"));}
    c.connect(&path)?;
    Ok(format!("Database={{{}}};",path.replace('}',"}}")))
}
#[no_mangle]
pub unsafe extern "system" fn SQLDriverConnect(h:H,_window:H,src:*const u8,n:i16,out:*mut u8,cap:i16,len:*mut i16,mode:u16)->Ret{
    call(h,DBC,|s|{
        if mode!=0{return Err(unsupported("interactive connection prompting"));}
        if cap<0{return Err(fault("HY090","negative output length"));}
        let value=connect_string(dbc(s)?,&unsafe{ansi(src,n as isize)}?)?;
        unsafe{put(len,len16(value.len()));out_text(value.as_bytes(),out,cap as isize)}
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLDriverConnectW(h:H,_window:H,src:*const u16,n:i16,out:*mut u16,cap:i16,len:*mut i16,mode:u16)->Ret{
    call(h,DBC,|s|{
        if mode!=0{return Err(unsupported("interactive connection prompting"));}
        if cap<0{return Err(fault("HY090","negative output length"));}
        let value=connect_string(dbc(s)?,&unsafe{wide(src,n as isize)}?)?.encode_utf16().collect::<Vec<_>>();
        unsafe{put(len,len16(value.len()));out_text(&value,out,cap as isize)}
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLConnect(h:H,name:*const u8,n:i16,user:*const u8,u:i16,pwd:*const u8,p:i16)->Ret{
    call(h,DBC,|s|{
        if !unsafe{ansi(user,u as isize)}?.is_empty()||!unsafe{ansi(pwd,p as isize)}?.is_empty(){return Err(unsupported("authentication"));}
        dbc(s)?.connect(&dsn(&unsafe{ansi(name,n as isize)}?)?)?;Ok(SUCCESS)
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLConnectW(h:H,name:*const u16,n:i16,user:*const u16,u:i16,pwd:*const u16,p:i16)->Ret{
    call(h,DBC,|s|{
        if !unsafe{wide(user,u as isize)}?.is_empty()||!unsafe{wide(pwd,p as isize)}?.is_empty(){return Err(unsupported("authentication"));}
        dbc(s)?.connect(&dsn(&unsafe{wide(name,n as isize)}?)?)?;Ok(SUCCESS)
    })
}
#[no_mangle]
pub extern "system" fn SQLDisconnect(h:H)->Ret{
    call(h,DBC,|s|{
        if children(h as usize)?{return Err(fault("HY010","free statements before disconnect"));}
        dbc(s)?.disconnect()?;Ok(SUCCESS)
    })
}
#[no_mangle]
pub extern "system" fn SQLSetConnectAttr(h:H,a:i32,v:H,_n:i32)->Ret{
    call(h,DBC,|s|{
        let c=dbc(s)?;let value=v as usize;
        match a{
            102 if value<=1=>{let next=value==1;if next&&!c.autocommit&&c.native.is_some(){c.end(true)?;}c.autocommit=next;},
            108 if value==4=>{},
            101 if value==0=>{},
            103|113 if value==0=>{},
            _=>return Err(unsupported("connection attribute value")),
        }Ok(SUCCESS)
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetConnectAttr(h:H,a:i32,v:H,_n:i32,len:*mut i32)->Ret{
    call(h,DBC,|s|{
        let c=dbc(s)?;let value:u32=match a{102=>u32::from(c.autocommit),108=>4,101|103|113=>0,1209=>u32::from(c.native.is_none()),_=>return Err(unsupported("connection attribute"))};
        unsafe{put(v as *mut u32,value);put(len,4);}Ok(SUCCESS)
    })
}
#[no_mangle]
pub extern "system" fn SQLSetConnectAttrW(h:H,a:i32,v:H,n:i32)->Ret{SQLSetConnectAttr(h,a,v,n)}
#[no_mangle]
pub unsafe extern "system" fn SQLGetConnectAttrW(h:H,a:i32,v:H,n:i32,len:*mut i32)->Ret{unsafe{SQLGetConnectAttr(h,a,v,n,len)}}
#[no_mangle]
pub extern "system" fn SQLEndTran(kind:i16,h:H,completion:i16)->Ret{
    if kind!=DBC{return call(h,kind,|_|Err(unsupported("environment-level transaction completion")));}
    call(h,DBC,|s|{
        if !matches!(completion,0|1){return Err(fault("HY012","invalid completion type"));}
        dbc(s)?.end(completion==0)?;Ok(SUCCESS)
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLExecDirect(h:H,p:*const u8,n:i32)->Ret{
    call(h,STMT,|s|{stmt(s)?.direct(&unsafe{ansi(p,n as isize)}?)?;Ok(SUCCESS)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLExecDirectW(h:H,p:*const u16,n:i32)->Ret{
    call(h,STMT,|s|{stmt(s)?.direct(&unsafe{wide(p,n as isize)}?)?;Ok(SUCCESS)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLPrepare(h:H,p:*const u8,n:i32)->Ret{
    call(h,STMT,|s|{stmt(s)?.prepare(&unsafe{ansi(p,n as isize)}?)?;Ok(SUCCESS)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLPrepareW(h:H,p:*const u16,n:i32)->Ret{
    call(h,STMT,|s|{stmt(s)?.prepare(&unsafe{wide(p,n as isize)}?)?;Ok(SUCCESS)})
}
#[no_mangle]
pub extern "system" fn SQLExecute(h:H)->Ret{call(h,STMT,|s|{
    match stmt(s)?.execute()?{Some(d)=>{s.diag=Some(d);Ok(INFO)},None=>Ok(SUCCESS)}
})}
#[no_mangle]
pub unsafe extern "system" fn SQLNumParams(h:H,out:*mut i16)->Ret{
    call(h,STMT,|s|{let p=stmt(s)?.prepared.ok_or_else(||fault("HY010","statement not prepared"))?;
        let mut n=0;native(unsafe{rd_parameter_count(p,&mut n)})?;unsafe{put(out,len16(n));}Ok(SUCCESS)})
}
#[no_mangle]
pub extern "system" fn SQLBindParameter(h:H,i:u16,direction:i16,ty:i16,sql:i16,precision:usize,scale:i16,data:H,cap:isize,indicator:*mut isize)->Ret{
    call(h,STMT,|s|{
        if direction!=1{return Err(unsupported("output parameters"));}
        if i==0||i>1024{return Err(fault("07009","parameter index out of range"));}
        if cap<0{return Err(fault("HY090","negative parameter buffer length"));}
        stmt(s)?.params.insert(i,Binding{ty,sql,data:data as usize,cap,indicator:indicator as usize,precision,scale});Ok(SUCCESS)
    })
}
#[no_mangle]
pub extern "system" fn SQLBindCol(h:H,i:u16,ty:i16,data:H,cap:isize,indicator:*mut isize)->Ret{
    call(h,STMT,|s|{
        if i==0||i>256{return Err(fault("07009","column index out of range"));}
        if cap<0{return Err(fault("HY090","negative column buffer length"));}
        let st=stmt(s)?;
        if data.is_null(){st.cols.remove(&i);}else{st.cols.insert(i,Binding{ty,sql:0,data:data as usize,cap,indicator:indicator as usize,precision:0,scale:0});}
        Ok(SUCCESS)
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLFetch(h:H)->Ret{
    call(h,STMT,|s|{
        let (ret,diag)=unsafe{rowset::fetch(stmt(s)?)?};
        s.diag=diag;Ok(ret)
    })
}
// SQLSETPOSIROW is unsigned pointer-width on 64-bit ODBC, and
// SQLUSMALLINT on the ordinary 32-bit ODBC ABI.
#[cfg(target_pointer_width="64")]
type SetPosRow=usize;
#[cfg(target_pointer_width="32")]
type SetPosRow=u16;
#[no_mangle]
pub extern "system" fn SQLSetPos(h:H,row:SetPosRow,op:u16,lock:u16)->Ret{
    call(h,STMT,|s|rowset::position(stmt(s)?,row as usize,op,lock))
}
#[no_mangle]
pub unsafe extern "system" fn SQLFetchScroll(h:H,orientation:i16,_offset:isize)->Ret{
    if orientation==1{unsafe{SQLFetch(h)}}else{call(h,STMT,|_|Err(unsupported("scrollable cursor")))}
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetData(h:H,col:u16,ty:i16,data:H,cap:isize,indicator:*mut isize)->Ret{
    call(h,STMT,|s|{
        let r=stmt(s)?.result.as_mut().ok_or_else(||fault("24000","no result cursor"))?;
        unsafe{wire::output(r,col,ty,data as usize,cap,indicator as usize,true)}
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLNumResultCols(h:H,out:*mut i16)->Ret{
    call(h,STMT,|s|{
        let n=stmt(s)?.result.as_ref().map_or(0,|r|r.columns);unsafe{put(out,n as i16);}Ok(SUCCESS)
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLRowCount(h:H,out:*mut isize)->Ret{
    call(h,STMT,|s|{
        let st=stmt(s)?;
        let n=if let Some(n)=st.array_affected{isize::try_from(n).map_err(|_|fault("22003","row count overflow"))?}
            else{st.result.as_ref().map_or(-1,|r|if r.kind==0{r.affected.min(isize::MAX as u64) as isize}else{-1})};
        unsafe{put(out,n);}Ok(SUCCESS)
    })
}
fn describe(s:&mut State,col:u16)->R<(Vec<u8>,(i16,usize,i16))>{
    let r=stmt(s)?.rows()?;
    let d=wire::desc(r,col)?;
    let name=variable(|p,n,out|unsafe{rd_column_name(r.id,col as usize-1,p,n,out)})?;
    Ok((name,wire::metadata(&d)?))
}
#[no_mangle]
pub unsafe extern "system" fn SQLDescribeCol(h:H,col:u16,name:*mut u8,cap:i16,len:*mut i16,ty:*mut i16,size:*mut usize,scale:*mut i16,nullable:*mut i16)->Ret{
    call(h,STMT,|s|{
        let (name_bytes,(t,w,d))=describe(s,col)?;
        unsafe{put(len,len16(name_bytes.len()));put(ty,t);put(size,w);put(scale,d);put(nullable,2);out_text(&name_bytes,name,cap as isize)}
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLDescribeColW(h:H,col:u16,name:*mut u16,cap:i16,len:*mut i16,ty:*mut i16,size:*mut usize,scale:*mut i16,nullable:*mut i16)->Ret{
    call(h,STMT,|s|{
        let (name_bytes,(t,w,d))=describe(s,col)?;
        let text=String::from_utf8(name_bytes).map_err(|_|fault("HY000","invalid native column name"))?.encode_utf16().collect::<Vec<_>>();
        unsafe{put(len,len16(text.len()));put(ty,t);put(size,w);put(scale,d);put(nullable,2);out_text(&text,name,cap as isize)}
    })
}
#[no_mangle]
pub extern "system" fn SQLCloseCursor(h:H)->Ret{call(h,STMT,|s|{
    let st=stmt(s)?;if !st.result.as_ref().is_some_and(|r|r.kind==1){return Err(fault("24000","no open cursor"));}
    st.clear_result();Ok(SUCCESS)
})}
#[no_mangle]
pub extern "system" fn SQLMoreResults(h:H)->Ret{call(h,STMT,|s|Ok(stmt(s)?.more_results()))}
#[no_mangle]
pub extern "system" fn SQLFreeStmt(h:H,option:u16)->Ret{
    if option==1{return SQLFreeHandle(STMT,h);}
    call(h,STMT,|s|{let st=stmt(s)?;match option{
        0=>st.clear_result(),2=>st.cols.clear(),3=>{st.params.clear();if let Some(p)=st.prepared{native(rd_clear_bindings(p))?;}},
        _=>return Err(fault("HY092","invalid free statement option")),
    }Ok(SUCCESS)})
}
#[no_mangle]
pub extern "system" fn SQLSetStmtAttr(h:H,a:i32,v:H,_n:i32)->Ret{
    call(h,STMT,|s|{let st=stmt(s)?;let n=v as usize;match a{
        0|6 if n==0=>{},7 if n==1=>{},
        5 if n<=array::MAX_STRIDE=>st.rowset.stride=n,
        23=>st.rowset.offset_ptr=n,
        25=>st.rowset.status_ptr=n,26=>st.rowset.fetched_ptr=n,
        27 if (1..=array::MAX_SETS).contains(&n)=>st.rowset.size=n,
        5|27=>return Err(fault("HY024","rowset attribute out of range")),
        17=>st.param_array.offset_ptr=n,
        18 if n<=array::MAX_STRIDE=>st.param_array.stride=n,
        19=>st.param_array.operation_ptr=n,
        20=>st.param_array.status_ptr=n,
        21=>st.param_array.processed_ptr=n,
        22 if (1..=array::MAX_SETS).contains(&n)=>st.param_array.size=n,
        18|22=>return Err(fault("HY024","parameter array attribute out of range")),
        1=>st.max_rows=n,
        _=>return Err(unsupported("statement attribute value")),
    }Ok(SUCCESS)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetStmtAttr(h:H,a:i32,v:H,_n:i32,len:*mut i32)->Ret{
    call(h,STMT,|s|{let st=stmt(s)?;let n=match a{
        0|6=>0,7=>1,1=>st.max_rows,5=>st.rowset.stride,
        23=>st.rowset.offset_ptr,25=>st.rowset.status_ptr,26=>st.rowset.fetched_ptr,27=>st.rowset.size,
        17=>st.param_array.offset_ptr,18=>st.param_array.stride,19=>st.param_array.operation_ptr,
        20=>st.param_array.status_ptr,21=>st.param_array.processed_ptr,22=>st.param_array.size,
        _=>return Err(unsupported("statement attribute")),
    };unsafe{put(v as *mut usize,n);put(len,std::mem::size_of::<usize>() as i32);}Ok(SUCCESS)})
}
#[no_mangle]
pub extern "system" fn SQLSetStmtAttrW(h:H,a:i32,v:H,n:i32)->Ret{SQLSetStmtAttr(h,a,v,n)}
#[no_mangle]
pub unsafe extern "system" fn SQLGetStmtAttrW(h:H,a:i32,v:H,n:i32,l:*mut i32)->Ret{unsafe{SQLGetStmtAttr(h,a,v,n,l)}}

fn diagnostic(kind:i16,h:H)->Result<(Ret,Option<Fault>),Ret>{
    let s=lookup(h as usize,kind).ok_or(INVALID)?;
    let s=s.lock().map_err(|_|ERROR)?;if s.closed{return Err(INVALID);}Ok((s.last,s.diag.clone()))
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetDiagRec(kind:i16,h:H,record:i16,state:*mut u8,native_error:*mut i32,msg:*mut u8,cap:i16,len:*mut i16)->Ret{
    if record<1||cap<0{return ERROR;}
    let d=match diagnostic(kind,h){Ok((_,d))=>d,Err(r)=>return r};
    let Some(d)=d.filter(|_|record==1)else{return NO_DATA;};
    unsafe{let _=out_text(d.state.as_bytes(),state,6);put(native_error,0);put(len,len16(d.message.len()));out_text(d.message.as_bytes(),msg,cap as isize).unwrap_or(ERROR)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetDiagRecW(kind:i16,h:H,record:i16,state:*mut u16,native_error:*mut i32,msg:*mut u16,cap:i16,len:*mut i16)->Ret{
    if record<1||cap<0{return ERROR;}
    let d=match diagnostic(kind,h){Ok((_,d))=>d,Err(r)=>return r};
    let Some(d)=d.filter(|_|record==1)else{return NO_DATA;};
    let s=d.state.encode_utf16().collect::<Vec<_>>();let m=d.message.encode_utf16().collect::<Vec<_>>();
    unsafe{let _=out_text(&s,state,6);put(native_error,0);put(len,len16(m.len()));out_text(&m,msg,cap as isize).unwrap_or(ERROR)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetDiagField(kind:i16,h:H,record:i16,field:i16,out:H,cap:i16,len:*mut i16)->Ret{
    let (ret,d)=match diagnostic(kind,h){Ok(v)=>v,Err(r)=>return r};
    unsafe{match field{
        1=>{put(out as *mut i16,ret);SUCCESS},
        2=>{put(out as *mut i32,i32::from(d.is_some()));SUCCESS},
        -1248=>{
            let Some(d)=d.filter(|_|record==1)else{return NO_DATA;};
            put(out as *mut isize,d.row.map_or(-1,|n|n as isize));SUCCESS
        },
        4|5|6=>{
            let Some(d)=d.filter(|_|record==1)else{return NO_DATA;};
            if field==5{put(out as *mut i32,0);return SUCCESS;}
            let b=if field==4{d.state.as_bytes()}else{d.message.as_bytes()};put(len,len16(b.len()));
            out_text(b,out as *mut u8,cap as isize).unwrap_or(ERROR)
        },_=>ERROR,
    }}
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetDiagFieldW(kind:i16,h:H,record:i16,field:i16,out:H,cap:i16,len:*mut i16)->Ret{
    if !matches!(field,4|6){return unsafe{SQLGetDiagField(kind,h,record,field,out,cap,len)};}
    let d=match diagnostic(kind,h){Ok((_,v))=>v,Err(r)=>return r};
    let Some(d)=d.filter(|_|record==1)else{return NO_DATA;};
    if cap<0{return ERROR;}
    let b=(if field==4{d.state}else{d.message.as_str()}).encode_utf16().collect::<Vec<_>>();
    unsafe{put(len,len16(b.len()*2));out_text(&b,out as *mut u16,(cap as isize)/2).unwrap_or(ERROR)}
}
const FUNCTIONS:&[u16]=&[1,2,3,4,6,7,8,9,11,12,13,14,15,16,18,19,20,23,40,41,43,44,45,47,53,54,60,61,63,65,68,72,1001,1003,1005,1006,1007,1010,1011,1012,1014,1016,1019,1020,1021];
#[no_mangle]
pub unsafe extern "system" fn SQLGetFunctions(h:H,id:u16,out:*mut u16)->Ret{
    call(h,DBC,|_|{
        if out.is_null(){return Err(fault("HY009","null supported-functions output"));}
        unsafe{
            if id==999{for i in 0..250{put(out.add(i),0);}for &i in FUNCTIONS{let p=out.add(i as usize/16);put(p,p.read_unaligned()|(1u16<<(i%16)));}}
            else if id==0{for i in 0..100{put(out.add(i),u16::from(FUNCTIONS.contains(&(i as u16))));}}
            else{put(out,u16::from(FUNCTIONS.contains(&id)));}
        }Ok(SUCCESS)
    })
}
enum InfoValue{Text(&'static str),Short(u16),Long(u32)}
fn info(a:u16)->R<InfoValue>{
    use InfoValue::*;
    Ok(match a{
        6=>Text(if cfg!(windows){"rustedduck_odbc.dll"}else if cfg!(target_os="macos"){"librustedduck_odbc.dylib"}else{"librustedduck_odbc.so"}),
        7|18=>Text("00.01.0000"),10|77=>Text("03.00"),17=>Text("RustedDuck"),
        25|111|10002|10003=>Text("N"),29=>Text("\""),14=>Text("\\"),
        23|24=>Short(2),26|72=>Long(4),46=>Short(2),
        30|35=>Short(255),1=>Short(0),79=>Long(1),81=>Long(7),
        36=>Text("Y"),153=>Long(2),154=>Long(1),
        _=>return Err(unsupported(format!("SQLGetInfo type {a}"))),
    })
}
unsafe fn get_info(h:H,a:u16,out:H,cap:i16,len:*mut i16,w:bool)->Ret{
    call(h,DBC,|_|match info(a)?{
        InfoValue::Short(v)=>{unsafe{put(out as *mut u16,v);put(len,2);}Ok(SUCCESS)},
        InfoValue::Long(v)=>{unsafe{put(out as *mut u32,v);put(len,4);}Ok(SUCCESS)},
        InfoValue::Text(v)=>{
            if cap<0{return Err(fault("HY090","negative info buffer"));}
            if w{let b=v.encode_utf16().collect::<Vec<_>>();unsafe{put(len,len16(b.len()*2));out_text(&b,out as *mut u16,cap as isize/2)}}
            else{unsafe{put(len,len16(v.len()));out_text(v.as_bytes(),out as *mut u8,cap as isize)}}
        }
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetInfo(h:H,a:u16,out:H,cap:i16,len:*mut i16)->Ret{unsafe{get_info(h,a,out,cap,len,false)}}
#[no_mangle]
pub unsafe extern "system" fn SQLGetInfoW(h:H,a:u16,out:H,cap:i16,len:*mut i16)->Ret{unsafe{get_info(h,a,out,cap,len,true)}}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn braced_connection_string(){let p=properties("DRIVER={RustedDuck};Database={a;}}b};").unwrap();assert_eq!(p["database"],"a;}b");}
    #[test]fn native_driver_roundtrip(){unsafe{
        let(mut env,mut conn,mut st)=(std::ptr::null_mut(),std::ptr::null_mut(),std::ptr::null_mut());
        assert_eq!(SQLAllocHandle(ENV,std::ptr::null_mut(),&mut env),SUCCESS);
        assert_eq!(SQLSetEnvAttr(env,200,3usize as H,0),SUCCESS);
        assert_eq!(SQLAllocHandle(DBC,env,&mut conn),SUCCESS);
        let cs=b"Database=:memory:";assert_eq!(SQLDriverConnect(conn,std::ptr::null_mut(),cs.as_ptr(),cs.len() as i16,std::ptr::null_mut(),0,std::ptr::null_mut(),0),SUCCESS);
        assert_eq!(SQLAllocHandle(STMT,conn,&mut st),SUCCESS);
        let q=b"CREATE TABLE t(x BIGINT,s VARCHAR)";assert_eq!(SQLExecDirect(st,q.as_ptr(),q.len() as i32),SUCCESS);
        let q=b"INSERT INTO t VALUES (?,?)";assert_eq!(SQLPrepare(st,q.as_ptr(),q.len() as i32),SUCCESS);
        let(mut x,mut s,mut n)=(7i64,*b"hello",5isize);
        assert_eq!(SQLBindParameter(st,1,1,-25,-5,19,0,(&mut x as *mut i64).cast(),8,std::ptr::null_mut()),SUCCESS);
        assert_eq!(SQLBindParameter(st,2,1,1,12,5,0,s.as_mut_ptr().cast(),5,&mut n),SUCCESS);
        assert_eq!(SQLExecute(st),SUCCESS);
        let q="SELECT x,s FROM t".encode_utf16().collect::<Vec<_>>();assert_eq!(SQLExecDirectW(st,q.as_ptr(),q.len() as i32),SUCCESS);
        assert_eq!(SQLFetch(st),SUCCESS);
        let(mut got,mut len)=(0i64,0isize);
        assert_eq!(SQLGetData(st,1,-25,(&mut got as *mut i64).cast(),8,&mut len),SUCCESS);assert_eq!(got,7);
        let mut part=[0u8;4];assert_eq!(SQLGetData(st,2,1,part.as_mut_ptr().cast(),4,&mut len),INFO);assert_eq!(&part,b"hel\0");assert_eq!(len,5);
        assert_eq!(SQLGetData(st,2,1,part.as_mut_ptr().cast(),4,&mut len),SUCCESS);assert_eq!(&part[..3],b"lo\0");assert_eq!(len,2);
        assert_eq!(SQLFetch(st),NO_DATA);
        assert_eq!(SQLFreeHandle(STMT,st),SUCCESS);assert_eq!(SQLDisconnect(conn),SUCCESS);
        assert_eq!(SQLFreeHandle(DBC,conn),SUCCESS);assert_eq!(SQLFreeHandle(ENV,env),SUCCESS);
        assert_eq!(SQLFetch(st),INVALID);
    }}
}


// Native logical metadata, not inferred from the first non-NULL row.
fn native_type_name(d:&[u8])->R<String>{
    let tag=*d.first().ok_or_else(||fault("HY000","empty type descriptor"))?;
    let name=match tag{
        0=>"BIGINT",1=>"TINYINT",2=>"SMALLINT",3=>"INTEGER",4=>"UTINYINT",5=>"USMALLINT",6=>"UINTEGER",
        7=>"BOOLEAN",8=>"UBIGINT",9=>"HUGEINT",10=>"UHUGEINT",11=>"VARCHAR",12=>"FLOAT",13=>"DOUBLE",
        14=>"DECIMAL",15=>"DATE",16=>"TIME",17=>"TIMESTAMP",18=>"INTERVAL",19=>"TIMESTAMP_S",20=>"TIMESTAMP_MS",
        21=>"TIMESTAMP_NS",22=>"TIMESTAMPTZ",23=>"TIMETZ",24=>"UUID",26=>"BLOB",27|28=>"BIGINT",
        29|30=>"VARCHAR",31|32=>"BOOLEAN",33|34=>"FLOAT",35|36=>"DOUBLE",37|38=>"DECIMAL",39=>"BITSTRING",
        40=>"MAP",41|42=>"UBIGINT",43=>"NESTED",_=>return Err(fault("HY000","unknown native type")),
    };
    let mut name=name.to_owned();
    if matches!(tag,14|37|38){
        if d.len()<3{return Err(fault("HY000","invalid decimal type descriptor"));}
        name.push_str(&format!("({},{})",d[1],d[2]));
    }
    if matches!(tag,27|29|31|33|35|37|41){name.push_str("[]");}
    if matches!(tag,28|30|32|34|36|38|42){
        let at=if tag==38{3}else{1};
        let n=u32::from_le_bytes(d.get(at..at+4).ok_or_else(||fault("HY000","invalid array descriptor"))?.try_into().map_err(|_|fault("HY000","invalid array descriptor"))?);
        name.push_str(&format!("[{n}]"));
    }
    Ok(name)
}
enum Attribute{Text(String),Number(isize)}
fn column_attribute(s:&mut State,col:u16,field:u16)->R<Attribute>{
    use Attribute::*;
    let r=stmt(s)?.rows()?;
    if field==0||field==1001{return Ok(Number(r.columns as isize));}
    let d=wire::desc(r,col)?;
    let (ty,size,scale)=wire::metadata(&d)?;
    Ok(match field{
        1|18|1011=>Text(String::from_utf8(variable(|p,n,out|unsafe{rd_column_name(r.id,col as usize-1,p,n,out)})?)
            .map_err(|_|fault("HY000","invalid UTF-8 column name"))?),
        2|1002=>Number(ty as isize),
        3|4|6|1003|1005=>Number(size as isize),
        5|1006=>Number(scale as isize),
        7|1008=>Number(2),
        8=>Number(isize::from(matches!(d[0],4|5|6|8|10))),
        9|10|11|13=>Number(0),
        12=>Number(isize::from(d[0]==11)),
        14=>Text(native_type_name(&d)?),
        // Origin metadata is not available in the core binder.
        15|16|17|22|23=>Text(String::new()),
        1013=>Number(match d[0]{1|4|7=>1,2|5=>2,3|6|12|15=>4,0|8|13|16|17|19|20|21|22|23=>8,9|10|24=>16,_=>0}),
        _=>return Err(unsupported("column attribute")),
    })
}
unsafe fn col_attr(h:H,col:u16,field:u16,out:H,cap:i16,len:*mut i16,num:*mut isize,w:bool)->Ret{
    call(h,STMT,|s|match column_attribute(s,col,field)?{
        Attribute::Number(n)=>{unsafe{put(num,n);put(len,0);}Ok(SUCCESS)},
        Attribute::Text(t)=>{
            if cap<0{return Err(fault("HY090","negative attribute buffer"));}
            if w{let b=t.encode_utf16().collect::<Vec<_>>();unsafe{put(len,len16(b.len()*2));out_text(&b,out.cast::<u16>(),cap as isize/2)}}
            else{unsafe{put(len,len16(t.len()));out_text(t.as_bytes(),out.cast::<u8>(),cap as isize)}}
        }
    })
}
#[no_mangle]
pub unsafe extern "system" fn SQLColAttribute(h:H,col:u16,field:u16,out:H,cap:i16,len:*mut i16,num:*mut isize)->Ret{
    unsafe{col_attr(h,col,field,out,cap,len,num,false)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLColAttributeW(h:H,col:u16,field:u16,out:H,cap:i16,len:*mut i16,num:*mut isize)->Ret{
    unsafe{col_attr(h,col,field,out,cap,len,num,true)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLColAttributeA(h:H,col:i16,field:i16,out:H,cap:i16,len:*mut i16,num:*mut isize)->Ret{
    unsafe{col_attr(h,col as u16,field as u16,out,cap,len,num,false)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLColAttributes(h:H,col:u16,field:u16,out:H,cap:i16,len:*mut i16,num:*mut isize)->Ret{
    unsafe{SQLColAttribute(h,col,field,out,cap,len,num)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLColAttributesW(h:H,col:u16,field:u16,out:H,cap:i16,len:*mut i16,num:*mut isize)->Ret{
    unsafe{SQLColAttributeW(h,col,field,out,cap,len,num)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLColAttributesA(h:H,col:u16,field:u16,out:H,cap:i16,len:*mut i16,num:*mut isize)->Ret{
    unsafe{SQLColAttribute(h,col,field,out,cap,len,num)}
}

// Driver managers can look up the explicit ANSI names or unadorned
// symbols. Each alias forwards to the identical implementation.
#[no_mangle]
pub unsafe extern "system" fn SQLDriverConnectA(h:H,w:H,p:*const u8,n:i16,out:*mut u8,cap:i16,len:*mut i16,m:u16)->Ret{unsafe{SQLDriverConnect(h,w,p,n,out,cap,len,m)}}
#[no_mangle]
pub unsafe extern "system" fn SQLConnectA(h:H,p:*const u8,n:i16,u:*const u8,un:i16,pwd:*const u8,pn:i16)->Ret{unsafe{SQLConnect(h,p,n,u,un,pwd,pn)}}
#[no_mangle]
pub unsafe extern "system" fn SQLExecDirectA(h:H,p:*const u8,n:i32)->Ret{unsafe{SQLExecDirect(h,p,n)}}
#[no_mangle]
pub unsafe extern "system" fn SQLPrepareA(h:H,p:*const u8,n:i32)->Ret{unsafe{SQLPrepare(h,p,n)}}
#[no_mangle]
pub unsafe extern "system" fn SQLDescribeColA(h:H,col:u16,name:*mut u8,cap:i16,len:*mut i16,ty:*mut i16,size:*mut usize,scale:*mut i16,nullable:*mut i16)->Ret{
    unsafe{SQLDescribeCol(h,col,name,cap,len,ty,size,scale,nullable)}
}
#[no_mangle]
pub extern "system" fn SQLSetConnectAttrA(h:H,a:i32,v:H,n:i32)->Ret{SQLSetConnectAttr(h,a,v,n)}
#[no_mangle]
pub unsafe extern "system" fn SQLGetConnectAttrA(h:H,a:i32,v:H,n:i32,l:*mut i32)->Ret{unsafe{SQLGetConnectAttr(h,a,v,n,l)}}
#[no_mangle]
pub unsafe extern "system" fn SQLGetInfoA(h:H,a:u16,out:H,cap:i16,len:*mut i16)->Ret{unsafe{SQLGetInfo(h,a,out,cap,len)}}
#[no_mangle]
pub unsafe extern "system" fn SQLGetDiagRecA(kind:i16,h:H,r:i16,s:*mut u8,e:*mut i32,m:*mut u8,cap:i16,len:*mut i16)->Ret{
    unsafe{SQLGetDiagRec(kind,h,r,s,e,m,cap,len)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetDiagFieldA(kind:i16,h:H,r:i16,f:i16,out:H,cap:i16,len:*mut i16)->Ret{
    unsafe{SQLGetDiagField(kind,h,r,f,out,cap,len)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetStmtAttrA(h:H,a:i32,v:H,n:i32,l:*mut i32)->Ret{unsafe{SQLGetStmtAttr(h,a,v,n,l)}}
#[no_mangle]
pub extern "system" fn SQLSetStmtAttrA(h:H,a:i32,v:H,n:i32)->Ret{SQLSetStmtAttr(h,a,v,n)}

// Legacy handle aliases used by some ODBC driver managers. These do
// not claim full ODBC 2 semantics or descriptor compatibility.
#[no_mangle]
pub unsafe extern "system" fn SQLAllocEnv(out:*mut H)->Ret{unsafe{SQLAllocHandle(ENV,std::ptr::null_mut(),out)}}
#[no_mangle]
pub unsafe extern "system" fn SQLAllocConnect(h:H,out:*mut H)->Ret{unsafe{SQLAllocHandle(DBC,h,out)}}
#[no_mangle]
pub unsafe extern "system" fn SQLAllocStmt(h:H,out:*mut H)->Ret{unsafe{SQLAllocHandle(STMT,h,out)}}
#[no_mangle]
pub extern "system" fn SQLFreeEnv(h:H)->Ret{SQLFreeHandle(ENV,h)}
#[no_mangle]
pub extern "system" fn SQLFreeConnect(h:H)->Ret{SQLFreeHandle(DBC,h)}
#[no_mangle]
pub extern "system" fn SQLTransact(env:H,dbc:H,completion:u16)->Ret{
    if !dbc.is_null(){SQLEndTran(DBC,dbc,completion as i16)}else{SQLEndTran(ENV,env,completion as i16)}
}


// Optional ODBC pattern arguments distinguish a null pointer from "".
unsafe fn opt_a(p:*const u8,n:i16)->R<Option<String>>{
    if p.is_null(){Ok(None)}else{unsafe{ansi(p,n as isize)}.map(Some)}
}
unsafe fn opt_w(p:*const u16,n:i16)->R<Option<String>>{
    if p.is_null(){Ok(None)}else{unsafe{wide(p,n as isize)}.map(Some)}
}
fn exact_pattern(p:Option<String>)->Option<String>{
    p.map(|s|s.replace('\\',"\\\\").replace('%',"\\%").replace('_',"\\_"))
}
fn catalog(st:&mut Statement,kind:u32,filters:[Option<String>;4],include:bool)->R<Ret>{
    let mut packet=vec![u8::from(include)];
    for p in filters{
        if let Some(p)=p{
            if p.len()>4096{return Err(fault("HY090","catalog pattern byte limit"));}
            packet.extend_from_slice(&(p.len() as u32).to_le_bytes());packet.extend_from_slice(p.as_bytes());
        }else{packet.extend_from_slice(&u32::MAX.to_le_bytes());}
    }
    st.clear_result();
    let id=st.with_conn(|c|{
        let id=c.id()?;handle(|out|unsafe{rd_catalog(id,kind,packet.as_ptr(),packet.len(),out)})
    })?;
    st.result=Some(Rows::new(id)?);Ok(SUCCESS)
}
fn tables(st:&mut Statement,cat:Option<String>,schema:Option<String>,table:Option<String>,types:Option<String>)->R<Ret>{
    let (c,s,t,k)=(cat.as_deref(),schema.as_deref(),table.as_deref(),types.as_deref());
    if c==Some("%")&&s==Some("")&&t==Some(""){return catalog(st,10,[None,None,None,None],true);}
    if c==Some("")&&s==Some("%")&&t==Some(""){return catalog(st,5,[None,None,None,None],true);}
    if c==Some("")&&s==Some("")&&t==Some("")&&k==Some("%"){return catalog(st,9,[None,None,None,None],true);}
    let include=k.map_or(true,|k|k.is_empty()||k.split(',').any(|v|v.trim().trim_matches('\'').eq_ignore_ascii_case("TABLE")));
    catalog(st,3,[cat,schema,table,None],include)
}
#[no_mangle]
pub unsafe extern "system" fn SQLTables(h:H,c:*const u8,cn:i16,s:*const u8,sn:i16,t:*const u8,tn:i16,k:*const u8,kn:i16)->Ret{
    call(h,STMT,|st|unsafe{tables(stmt(st)?,opt_a(c,cn)?,opt_a(s,sn)?,opt_a(t,tn)?,opt_a(k,kn)?)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLTablesA(h:H,c:*const u8,cn:i16,s:*const u8,sn:i16,t:*const u8,tn:i16,k:*const u8,kn:i16)->Ret{
    unsafe{SQLTables(h,c,cn,s,sn,t,tn,k,kn)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLTablesW(h:H,c:*const u16,cn:i16,s:*const u16,sn:i16,t:*const u16,tn:i16,k:*const u16,kn:i16)->Ret{
    call(h,STMT,|st|unsafe{tables(stmt(st)?,opt_w(c,cn)?,opt_w(s,sn)?,opt_w(t,tn)?,opt_w(k,kn)?)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLColumns(h:H,c:*const u8,cn:i16,s:*const u8,sn:i16,t:*const u8,tn:i16,k:*const u8,kn:i16)->Ret{
    call(h,STMT,|st|unsafe{catalog(stmt(st)?,4,[opt_a(c,cn)?,opt_a(s,sn)?,opt_a(t,tn)?,opt_a(k,kn)?],true)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLColumnsA(h:H,c:*const u8,cn:i16,s:*const u8,sn:i16,t:*const u8,tn:i16,k:*const u8,kn:i16)->Ret{
    unsafe{SQLColumns(h,c,cn,s,sn,t,tn,k,kn)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLColumnsW(h:H,c:*const u16,cn:i16,s:*const u16,sn:i16,t:*const u16,tn:i16,k:*const u16,kn:i16)->Ret{
    call(h,STMT,|st|unsafe{catalog(stmt(st)?,4,[opt_w(c,cn)?,opt_w(s,sn)?,opt_w(t,tn)?,opt_w(k,kn)?],true)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLPrimaryKeys(h:H,c:*const u8,cn:i16,s:*const u8,sn:i16,t:*const u8,tn:i16)->Ret{
    call(h,STMT,|st|unsafe{catalog(stmt(st)?,11,[exact_pattern(opt_a(c,cn)?),exact_pattern(opt_a(s,sn)?),exact_pattern(opt_a(t,tn)?),None],true)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLPrimaryKeysA(h:H,c:*const u8,cn:i16,s:*const u8,sn:i16,t:*const u8,tn:i16)->Ret{
    unsafe{SQLPrimaryKeys(h,c,cn,s,sn,t,tn)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLPrimaryKeysW(h:H,c:*const u16,cn:i16,s:*const u16,sn:i16,t:*const u16,tn:i16)->Ret{
    call(h,STMT,|st|unsafe{catalog(stmt(st)?,11,[exact_pattern(opt_w(c,cn)?),exact_pattern(opt_w(s,sn)?),exact_pattern(opt_w(t,tn)?),None],true)})
}
#[cfg(test)]
mod catalog_tests{
    use super::*;
    #[test]fn metadata_shapes_and_fetch(){unsafe{
        let(mut e,mut c,mut s)=(std::ptr::null_mut(),std::ptr::null_mut(),std::ptr::null_mut());
        assert_eq!(SQLAllocHandle(ENV,std::ptr::null_mut(),&mut e),SUCCESS);
        assert_eq!(SQLAllocHandle(DBC,e,&mut c),SUCCESS);
        let cs=b"Database=:memory:";assert_eq!(SQLDriverConnect(c,std::ptr::null_mut(),cs.as_ptr(),cs.len() as i16,std::ptr::null_mut(),0,std::ptr::null_mut(),0),SUCCESS);
        assert_eq!(SQLAllocHandle(STMT,c,&mut s),SUCCESS);
        let q=b"CREATE TABLE t(id BIGINT PRIMARY KEY,d DECIMAL(20,4))";assert_eq!(SQLExecDirect(s,q.as_ptr(),q.len() as i32),SUCCESS);
        let n=std::ptr::null();let t=b"t";
        assert_eq!(SQLColumns(s,n,0,n,0,t.as_ptr(),1,n,0),SUCCESS);
        let mut cols=0;assert_eq!(SQLNumResultCols(s,&mut cols),SUCCESS);assert_eq!(cols,18);
        assert_eq!(SQLFetch(s),SUCCESS);
        assert_eq!(SQLPrimaryKeys(s,n,0,n,0,t.as_ptr(),1),SUCCESS);
        assert_eq!(SQLFetch(s),SUCCESS);
        assert_eq!(SQLFreeHandle(STMT,s),SUCCESS);assert_eq!(SQLDisconnect(c),SUCCESS);
        assert_eq!(SQLFreeHandle(DBC,c),SUCCESS);assert_eq!(SQLFreeHandle(ENV,e),SUCCESS);
    }}
}


fn local_catalog(s:&Option<String>)->bool{s.as_ref().map_or(true,String::is_empty)}
fn foreign_report(st:&mut Statement,p:[Option<String>;3],f:[Option<String>;3])->R<Ret>{
    let [pc,ps,pt]=p;let [fc,fs,ft]=f;
    if pt.is_none()&&ft.is_none(){return Err(fault("HY009","SQLForeignKeys requires a parent or child table"));}
    let kind=if pt.is_none(){12}else if ft.is_none(){13}else{14};
    catalog(st,kind,[exact_pattern(ps),exact_pattern(pt),exact_pattern(fs),exact_pattern(ft)],
        local_catalog(&pc)&&local_catalog(&fc))
}
#[no_mangle]
pub unsafe extern "system" fn SQLForeignKeys(h:H,pc:*const u8,pcn:i16,ps:*const u8,psn:i16,pt:*const u8,ptn:i16,
    fc:*const u8,fcn:i16,fs:*const u8,fsn:i16,ft:*const u8,ftn:i16)->Ret{
    call(h,STMT,|st|unsafe{foreign_report(stmt(st)?,[opt_a(pc,pcn)?,opt_a(ps,psn)?,opt_a(pt,ptn)?],
        [opt_a(fc,fcn)?,opt_a(fs,fsn)?,opt_a(ft,ftn)?])})
}
#[no_mangle]
pub unsafe extern "system" fn SQLForeignKeysA(h:H,pc:*const u8,pcn:i16,ps:*const u8,psn:i16,pt:*const u8,ptn:i16,
    fc:*const u8,fcn:i16,fs:*const u8,fsn:i16,ft:*const u8,ftn:i16)->Ret{
    unsafe{SQLForeignKeys(h,pc,pcn,ps,psn,pt,ptn,fc,fcn,fs,fsn,ft,ftn)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLForeignKeysW(h:H,pc:*const u16,pcn:i16,ps:*const u16,psn:i16,pt:*const u16,ptn:i16,
    fc:*const u16,fcn:i16,fs:*const u16,fsn:i16,ft:*const u16,ftn:i16)->Ret{
    call(h,STMT,|st|unsafe{foreign_report(stmt(st)?,[opt_w(pc,pcn)?,opt_w(ps,psn)?,opt_w(pt,ptn)?],
        [opt_w(fc,fcn)?,opt_w(fs,fsn)?,opt_w(ft,ftn)?])})
}
fn statistics(st:&mut Statement,c:Option<String>,s:Option<String>,t:Option<String>,unique:u16,accuracy:u16)->R<Ret>{
    if t.is_none(){return Err(fault("HY009","SQLStatistics requires a table name"));}
    if !matches!(unique,0|1)||!matches!(accuracy,0|1){return Err(fault("HY100","invalid statistics option"));}
    catalog(st,if unique==0{18}else{16},[exact_pattern(c),exact_pattern(s),exact_pattern(t),None],true)
}
#[no_mangle]
pub unsafe extern "system" fn SQLStatistics(h:H,c:*const u8,cn:i16,s:*const u8,sn:i16,t:*const u8,tn:i16,unique:u16,accuracy:u16)->Ret{
    call(h,STMT,|st|unsafe{statistics(stmt(st)?,opt_a(c,cn)?,opt_a(s,sn)?,opt_a(t,tn)?,unique,accuracy)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLStatisticsA(h:H,c:*const u8,cn:i16,s:*const u8,sn:i16,t:*const u8,tn:i16,unique:u16,accuracy:u16)->Ret{
    unsafe{SQLStatistics(h,c,cn,s,sn,t,tn,unique,accuracy)}
}
#[no_mangle]
pub unsafe extern "system" fn SQLStatisticsW(h:H,c:*const u16,cn:i16,s:*const u16,sn:i16,t:*const u16,tn:i16,unique:u16,accuracy:u16)->Ret{
    call(h,STMT,|st|unsafe{statistics(stmt(st)?,opt_w(c,cn)?,opt_w(s,sn)?,opt_w(t,tn)?,unique,accuracy)})
}

#[no_mangle]
pub extern "system" fn SQLGetTypeInfo(h:H,ty:i16)->Ret{
    call(h,STMT,|st|catalog(stmt(st)?,20,[None,None,None,Some(ty.to_string())],true))
}
#[no_mangle]
pub extern "system" fn SQLGetTypeInfoA(h:H,ty:i16)->Ret{SQLGetTypeInfo(h,ty)}
#[no_mangle]
pub extern "system" fn SQLGetTypeInfoW(h:H,ty:i16)->Ret{SQLGetTypeInfo(h,ty)}


#[cfg(test)]
mod parameter_array_tests{
    use super::*;
    unsafe fn open()->(H,H,H){
        let(mut e,mut c,mut s)=(std::ptr::null_mut(),std::ptr::null_mut(),std::ptr::null_mut());
        assert_eq!(unsafe{SQLAllocHandle(ENV,std::ptr::null_mut(),&mut e)},SUCCESS);
        assert_eq!(unsafe{SQLAllocHandle(DBC,e,&mut c)},SUCCESS);
        let cs=b"Database=:memory:";
        assert_eq!(unsafe{SQLDriverConnect(c,std::ptr::null_mut(),cs.as_ptr(),cs.len() as i16,std::ptr::null_mut(),0,std::ptr::null_mut(),0)},SUCCESS);
        assert_eq!(unsafe{SQLAllocHandle(STMT,c,&mut s)},SUCCESS);(e,c,s)
    }
    unsafe fn direct(s:H,q:&str)->Ret{unsafe{SQLExecDirect(s,q.as_ptr(),q.len() as i32)}}
    unsafe fn prepare(s:H,q:&str)->Ret{unsafe{SQLPrepare(s,q.as_ptr(),q.len() as i32)}}
    fn close(e:H,c:H,s:H){assert_eq!(SQLFreeHandle(STMT,s),SUCCESS);assert_eq!(SQLDisconnect(c),SUCCESS);assert_eq!(SQLFreeHandle(DBC,c),SUCCESS);assert_eq!(SQLFreeHandle(ENV,e),SUCCESS);}
    #[test]fn columnwise_skip_and_partial_failure(){unsafe{
        let(e,c,s)=open();
        assert_eq!(direct(s,"CREATE TABLE t(x BIGINT PRIMARY KEY)"),SUCCESS);
        assert_eq!(prepare(s,"INSERT INTO t VALUES (?)"),SUCCESS);
        let mut values=[7i64,8,7,9];let mut op=[0u16,1,0,0];let mut status=[99u16;4];let mut processed=0usize;
        assert_eq!(SQLSetStmtAttr(s,22,4usize as H,0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,19,op.as_mut_ptr().cast(),0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,20,status.as_mut_ptr().cast(),0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,21,(&mut processed as *mut usize).cast(),0),SUCCESS);
        assert_eq!(SQLBindParameter(s,1,1,-25,-5,19,0,values.as_mut_ptr().cast(),0,std::ptr::null_mut()),SUCCESS);
        assert_eq!(SQLExecute(s),INFO);
        assert_eq!(processed,3);assert_eq!(status,[0,7,5,7]);
        let mut row=0isize;assert_eq!(SQLGetDiagField(STMT,s,1,-1248,(&mut row as *mut isize).cast(),0,std::ptr::null_mut()),SUCCESS);assert_eq!(row,3);
        let mut affected=0;assert_eq!(SQLRowCount(s,&mut affected),SUCCESS);assert_eq!(affected,1);
        assert_eq!(direct(s,"SELECT COUNT(*) FROM t"),SUCCESS);assert_eq!(SQLFetch(s),SUCCESS);
        let mut n=0i64;assert_eq!(SQLGetData(s,1,-25,(&mut n as *mut i64).cast(),8,std::ptr::null_mut()),SUCCESS);assert_eq!(n,1);
        close(e,c,s);
    }}
    #[test]fn rowwise_offset_and_rollback(){unsafe{
        #[repr(C)]struct Row{x:i64,ind:isize}
        let(e,c,s)=open();
        assert_eq!(direct(s,"CREATE TABLE t(x BIGINT)"),SUCCESS);
        assert_eq!(prepare(s,"INSERT INTO t VALUES (?)"),SUCCESS);
        let mut values=[Row{x:99,ind:0},Row{x:3,ind:0},Row{x:4,ind:-1}];
        let mut offset=std::mem::size_of::<Row>();let mut status=[99u16;2];let mut processed=0usize;
        assert_eq!(SQLSetConnectAttr(c,102,0usize as H,0),SUCCESS);
        for (attr,value) in [(17,(&mut offset as *mut usize).cast()),(18,std::mem::size_of::<Row>() as H),(20,status.as_mut_ptr().cast()),(21,(&mut processed as *mut usize).cast()),(22,2usize as H)]{
            assert_eq!(SQLSetStmtAttr(s,attr,value,0),SUCCESS);
        }
        let base=values.as_mut_ptr();
        assert_eq!(SQLBindParameter(s,1,1,-25,-5,19,0,(&raw mut (*base).x).cast(),0,&raw mut (*base).ind),SUCCESS);
        assert_eq!(SQLExecute(s),SUCCESS);assert_eq!(status,[0,0]);assert_eq!(processed,2);
        let mut n=0;assert_eq!(SQLRowCount(s,&mut n),SUCCESS);assert_eq!(n,2);
        assert_eq!(SQLEndTran(DBC,c,1),SUCCESS);
        assert_eq!(SQLSetConnectAttr(c,102,1usize as H,0),SUCCESS);
        assert_eq!(direct(s,"SELECT COUNT(*) FROM t"),SUCCESS);assert_eq!(SQLFetch(s),SUCCESS);
        let mut count=99i64;assert_eq!(SQLGetData(s,1,-25,(&mut count as *mut i64).cast(),8,std::ptr::null_mut()),SUCCESS);assert_eq!(count,0);
        close(e,c,s);
    }}
    #[test]fn select_and_returning_arrays_expose_ordered_result_sets(){unsafe{
        let(e,c,s)=open();assert_eq!(direct(s,"CREATE TABLE t(x BIGINT)"),SUCCESS);
        let mut values=[1i64,2];let mut status=[99u16;2];
        assert_eq!(SQLSetStmtAttr(s,22,2usize as H,0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,20,status.as_mut_ptr().cast(),0),SUCCESS);
        for q in ["INSERT INTO t VALUES (?) RETURNING x","SELECT x FROM t WHERE x=?"]{
            assert_eq!(prepare(s,q),SUCCESS);
            assert_eq!(SQLBindParameter(s,1,1,-25,-5,19,0,values.as_mut_ptr().cast(),0,std::ptr::null_mut()),SUCCESS);
            assert_eq!(SQLExecute(s),SUCCESS);assert_eq!(status,[0,0]);
            for expected in [1i64,2]{
                assert_eq!(SQLFetch(s),SUCCESS);
                let mut n=0i64;assert_eq!(SQLGetData(s,1,-25,(&mut n as *mut i64).cast(),8,std::ptr::null_mut()),SUCCESS);assert_eq!(n,expected);
                assert_eq!(SQLFetch(s),NO_DATA);
                assert_eq!(SQLMoreResults(s),if expected==1{SUCCESS}else{NO_DATA});
            }
        }
        assert_eq!(direct(s,"SELECT COUNT(*) FROM t"),SUCCESS);assert_eq!(SQLFetch(s),SUCCESS);
        let mut count=99i64;assert_eq!(SQLGetData(s,1,-25,(&mut count as *mut i64).cast(),8,std::ptr::null_mut()),SUCCESS);assert_eq!(count,2);
        close(e,c,s);
    }}
    #[test]fn failed_returning_array_keeps_successful_prefix_and_discards_tail(){unsafe{
        let(e,c,s)=open();assert_eq!(direct(s,"CREATE TABLE t(x BIGINT PRIMARY KEY)"),SUCCESS);
        let mut values=[1i64,1,3];let mut status=[99u16;3];let mut processed=0usize;
        assert_eq!(prepare(s,"INSERT INTO t VALUES (?) RETURNING x"),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,22,3usize as H,0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,20,status.as_mut_ptr().cast(),0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,21,(&mut processed as *mut usize).cast(),0),SUCCESS);
        assert_eq!(SQLBindParameter(s,1,1,-25,-5,19,0,values.as_mut_ptr().cast(),0,std::ptr::null_mut()),SUCCESS);
        assert_eq!(SQLExecute(s),INFO);assert_eq!(status,[0,5,7]);assert_eq!(processed,2);
        assert_eq!(SQLFetch(s),SUCCESS);
        let mut n=0i64;assert_eq!(SQLGetData(s,1,-25,(&mut n as *mut i64).cast(),8,std::ptr::null_mut()),SUCCESS);assert_eq!(n,1);
        assert_eq!(SQLMoreResults(s),NO_DATA);
        assert_eq!(direct(s,"SELECT COUNT(*) FROM t"),SUCCESS);assert_eq!(SQLFetch(s),SUCCESS);
        assert_eq!(SQLGetData(s,1,-25,(&mut n as *mut i64).cast(),8,std::ptr::null_mut()),SUCCESS);assert_eq!(n,1);
        close(e,c,s);
    }}
    #[test]fn empty_array_results_are_distinct_and_close_discards_pending(){unsafe{
        let(e,c,s)=open();assert_eq!(direct(s,"CREATE TABLE t(x BIGINT)"),SUCCESS);
        assert_eq!(prepare(s,"SELECT x FROM t WHERE x=?"),SUCCESS);
        let mut values=[1i64,2,3];
        assert_eq!(SQLSetStmtAttr(s,22,3usize as H,0),SUCCESS);
        assert_eq!(SQLBindParameter(s,1,1,-25,-5,19,0,values.as_mut_ptr().cast(),0,std::ptr::null_mut()),SUCCESS);
        assert_eq!(SQLExecute(s),SUCCESS);
        let mut n=0;assert_eq!(SQLNumResultCols(s,&mut n),SUCCESS);assert_eq!(n,1);
        assert_eq!(SQLFetch(s),NO_DATA);assert_eq!(SQLMoreResults(s),SUCCESS);
        assert_eq!(SQLFetch(s),NO_DATA);assert_eq!(SQLCloseCursor(s),SUCCESS);
        assert_eq!(SQLMoreResults(s),NO_DATA);
        assert_eq!(SQLExecute(s),SUCCESS);
        assert_eq!(SQLFreeStmt(s,0),SUCCESS);assert_eq!(SQLMoreResults(s),NO_DATA);
        close(e,c,s);
    }}

}


#[cfg(test)]
mod rowset_tests{
    use super::*;
    unsafe fn open()->(H,H,H){
        let(mut e,mut c,mut s)=(std::ptr::null_mut(),std::ptr::null_mut(),std::ptr::null_mut());
        assert_eq!(unsafe{SQLAllocHandle(ENV,std::ptr::null_mut(),&mut e)},SUCCESS);
        assert_eq!(unsafe{SQLAllocHandle(DBC,e,&mut c)},SUCCESS);
        let cs=b"Database=:memory:";
        assert_eq!(unsafe{SQLDriverConnect(c,std::ptr::null_mut(),cs.as_ptr(),cs.len() as i16,std::ptr::null_mut(),0,std::ptr::null_mut(),0)},SUCCESS);
        assert_eq!(unsafe{SQLAllocHandle(STMT,c,&mut s)},SUCCESS);(e,c,s)
    }
    unsafe fn direct(s:H,q:&str){assert_eq!(unsafe{SQLExecDirect(s,q.as_ptr(),q.len() as i32)},SUCCESS);}
    fn close(e:H,c:H,s:H){
        assert_eq!(SQLFreeHandle(STMT,s),SUCCESS);assert_eq!(SQLDisconnect(c),SUCCESS);
        assert_eq!(SQLFreeHandle(DBC,c),SUCCESS);assert_eq!(SQLFreeHandle(ENV,e),SUCCESS);
    }
    #[test]fn columnwise_fetch_partial_tail_and_position(){unsafe{
        let(e,c,s)=open();
        direct(s,"CREATE TABLE t(x BIGINT,s VARCHAR)");
        direct(s,"INSERT INTO t VALUES (1,'one'),(2,'two'),(3,NULL)");
        direct(s,"SELECT x,s FROM t ORDER BY x");
        let mut xs=[-9i64;2];let mut inds=[-9isize;2];let mut status=[99u16;2];let mut fetched=99usize;
        assert_eq!(SQLSetStmtAttr(s,27,2usize as H,0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,25,status.as_mut_ptr().cast(),0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,26,(&mut fetched as *mut usize).cast(),0),SUCCESS);
        assert_eq!(SQLBindCol(s,1,99,xs.as_mut_ptr().cast(),0,inds.as_mut_ptr()),SUCCESS);
        assert_eq!(SQLFetch(s),SUCCESS);assert_eq!(xs,[1,2]);assert_eq!(inds,[8,8]);assert_eq!(fetched,2);assert_eq!(status,[0,0]);
        let mut b=[0u8;8];let mut len=0isize;
        assert_eq!(SQLGetData(s,2,1,b.as_mut_ptr().cast(),8,&mut len),ERROR);
        assert_eq!(SQLSetPos(s,2,0,0),SUCCESS);
        assert_eq!(SQLGetData(s,2,1,b.as_mut_ptr().cast(),8,&mut len),SUCCESS);assert_eq!(&b[..4],b"two\0");
        assert_eq!(SQLFetch(s),SUCCESS);assert_eq!(xs,[3,2]);assert_eq!(fetched,1);assert_eq!(status,[0,3]);
        assert_eq!(SQLSetPos(s,2,0,0),ERROR);assert_eq!(SQLSetPos(s,1,0,0),SUCCESS);
        assert_eq!(SQLGetData(s,2,1,b.as_mut_ptr().cast(),8,&mut len),SUCCESS);assert_eq!(len,-1);
        assert_eq!(SQLFetch(s),NO_DATA);assert_eq!(fetched,0);assert_eq!(status,[3,3]);
        close(e,c,s);
    }}
    #[test]fn rowwise_binding_offset_and_truncation(){unsafe{
        #[repr(C)]struct Row{x:i64,xlen:isize,text:[u8;4],textlen:isize}
        fn blank()->Row{Row{x:-99,xlen:-99,text:[0;4],textlen:-99}}
        let(e,c,s)=open();
        direct(s,"CREATE TABLE t(x BIGINT,s VARCHAR)");
        direct(s,"INSERT INTO t VALUES (1,'abc'),(2,'abcdef')");
        direct(s,"SELECT x,s FROM t ORDER BY x");
        let mut rows=[blank(),blank(),blank()];let mut offset=std::mem::size_of::<Row>();
        let mut status=[99u16;2];let mut fetched=0usize;
        for (attr,v) in [(5,std::mem::size_of::<Row>() as H),(23,(&mut offset as *mut usize).cast()),
            (25,status.as_mut_ptr().cast()),(26,(&mut fetched as *mut usize).cast()),(27,2usize as H)]{
            assert_eq!(SQLSetStmtAttr(s,attr,v,0),SUCCESS);
        }
        let base=rows.as_mut_ptr();
        assert_eq!(SQLBindCol(s,1,-25,(&raw mut (*base).x).cast(),0,&raw mut (*base).xlen),SUCCESS);
        assert_eq!(SQLBindCol(s,2,1,(&raw mut (*base).text).cast(),4,&raw mut (*base).textlen),SUCCESS);
        assert_eq!(SQLFetch(s),INFO);assert_eq!(status,[0,6]);assert_eq!(fetched,2);
        let mut diagrow=0isize;assert_eq!(SQLGetDiagField(STMT,s,1,-1248,(&mut diagrow as *mut isize).cast(),0,std::ptr::null_mut()),SUCCESS);assert_eq!(diagrow,2);
        assert_eq!(rows[0].x,-99);assert_eq!(rows[1].x,1);assert_eq!(rows[2].x,2);
        assert_eq!(&rows[2].text,b"abc\0");assert_eq!(rows[2].textlen,6);
        close(e,c,s);
    }}
    #[test]fn row_conversion_error_does_not_skip_other_rows(){unsafe{
        let(e,c,s)=open();direct(s,"CREATE TABLE t(x BIGINT)");direct(s,"INSERT INTO t VALUES (1),(300),(2)");
        direct(s,"SELECT x FROM t ORDER BY x DESC");
        let mut values=[0i8;3];let mut status=[99u16;3];let mut fetched=0usize;
        assert_eq!(SQLSetStmtAttr(s,27,3usize as H,0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,25,status.as_mut_ptr().cast(),0),SUCCESS);
        assert_eq!(SQLSetStmtAttr(s,26,(&mut fetched as *mut usize).cast(),0),SUCCESS);
        assert_eq!(SQLBindCol(s,1,-26,values.as_mut_ptr().cast(),0,std::ptr::null_mut()),SUCCESS);
        assert_eq!(SQLFetch(s),INFO);assert_eq!(fetched,3);assert_eq!(status,[5,0,0]);assert_eq!(values,[0,2,1]);
        assert_eq!(SQLFetch(s),NO_DATA);close(e,c,s);
    }}
}

#[cfg(test)]
mod structured_parameter_tests{
    use super::*;
    #[test]fn odbc_binds_validated_compound_value(){unsafe{
        let(mut e,mut c,mut s)=(std::ptr::null_mut(),std::ptr::null_mut(),std::ptr::null_mut());
        assert_eq!(SQLAllocHandle(ENV,std::ptr::null_mut(),&mut e),SUCCESS);
        assert_eq!(SQLAllocHandle(DBC,e,&mut c),SUCCESS);
        let cs=b"Database=:memory:";
        assert_eq!(SQLDriverConnect(c,std::ptr::null_mut(),cs.as_ptr(),cs.len() as i16,std::ptr::null_mut(),0,std::ptr::null_mut(),0),SUCCESS);
        assert_eq!(SQLAllocHandle(STMT,c,&mut s),SUCCESS);
        let q=b"SELECT rd_structured_json('BIGINT[2]',?) AS v";
        assert_eq!(SQLPrepare(s,q.as_ptr(),q.len() as i32),SUCCESS);
        let mut json=*b"[7,null]";let mut len=json.len() as isize;
        assert_eq!(SQLBindParameter(s,1,1,1,12,16,0,json.as_mut_ptr().cast(),json.len() as isize,&mut len),SUCCESS);
        assert_eq!(SQLExecute(s),SUCCESS);assert_eq!(SQLFetch(s),SUCCESS);
        let mut out=[0u8;32];let mut len=0isize;
        assert_eq!(SQLGetData(s,1,1,out.as_mut_ptr().cast(),out.len() as isize,&mut len),SUCCESS);
        assert_eq!(&out[..len as usize],b"[7,NULL]");
        assert_eq!(SQLFreeHandle(STMT,s),SUCCESS);assert_eq!(SQLDisconnect(c),SUCCESS);
        assert_eq!(SQLFreeHandle(DBC,c),SUCCESS);assert_eq!(SQLFreeHandle(ENV,e),SUCCESS);
    }}
}
