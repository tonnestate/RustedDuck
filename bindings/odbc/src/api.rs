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
pub extern "system" fn SQLExecute(h:H)->Ret{call(h,STMT,|s|{stmt(s)?.execute()?;Ok(SUCCESS)})}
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
        let st=stmt(s)?;
        let r=st.result.as_mut().ok_or_else(||fault("24000","no open result cursor"))?;
        if r.kind!=1{return Err(fault("24000","result has no rows"));}
        let limit=if st.max_rows==0{r.count}else{r.count.min(st.max_rows as u64)};
        unsafe{put(st.fetched as *mut usize,0);put(st.row_status as *mut u16,3);}
        if r.next>=limit{r.pos=None;return Ok(NO_DATA);}
        r.pos=Some(r.next);r.next+=1;r.offsets.clear();
        let mut ret=SUCCESS;
        for (&i,b) in &st.cols{
            match unsafe{wire::output(r,i,b.ty,b.data,b.cap,b.indicator,false)}{
                Ok(INFO)=>ret=INFO,Ok(_)=>{},Err(e)=>{
                    unsafe{put(st.row_status as *mut u16,5);put(st.fetched as *mut usize,1);}return Err(e)
                }
            }
        }
        unsafe{put(st.fetched as *mut usize,1);put(st.row_status as *mut u16,if ret==INFO{6}else{0});}
        Ok(ret)
    })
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
        let n=stmt(s)?.result.as_ref().map_or(-1,|r|if r.kind==0{r.affected.min(isize::MAX as u64) as isize}else{-1});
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
    st.result=None;Ok(SUCCESS)
})}
#[no_mangle]
pub extern "system" fn SQLMoreResults(h:H)->Ret{call(h,STMT,|s|{stmt(s)?.result=None;Ok(NO_DATA)})}
#[no_mangle]
pub extern "system" fn SQLFreeStmt(h:H,option:u16)->Ret{
    if option==1{return SQLFreeHandle(STMT,h);}
    call(h,STMT,|s|{let st=stmt(s)?;match option{
        0=>st.result=None,2=>st.cols.clear(),3=>{st.params.clear();if let Some(p)=st.prepared{native(rd_clear_bindings(p))?;}},
        _=>return Err(fault("HY092","invalid free statement option")),
    }Ok(SUCCESS)})
}
#[no_mangle]
pub extern "system" fn SQLSetStmtAttr(h:H,a:i32,v:H,_n:i32)->Ret{
    call(h,STMT,|s|{let st=stmt(s)?;let n=v as usize;match a{
        0|6 if n==0=>{},7 if n==1=>{},22|27 if n==1=>{},
        1=>st.max_rows=n,25=>st.row_status=n,26=>st.fetched=n,
        _=>return Err(unsupported("statement attribute value")),
    }Ok(SUCCESS)})
}
#[no_mangle]
pub unsafe extern "system" fn SQLGetStmtAttr(h:H,a:i32,v:H,_n:i32,len:*mut i32)->Ret{
    call(h,STMT,|s|{let st=stmt(s)?;let n=match a{
        0|6=>0,7|22|27=>1,1=>st.max_rows,25=>st.row_status,26=>st.fetched,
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
    let b=if field==4{d.state}else{&d.message}.encode_utf16().collect::<Vec<_>>();
    unsafe{put(len,len16(b.len()*2));out_text(&b,out as *mut u16,(cap as isize)/2).unwrap_or(ERROR)}
}
const FUNCTIONS:&[u16]=&[4,7,8,9,11,12,13,16,18,19,20,41,43,44,45,61,63,72,1001,1003,1005,1006,1007,1010,1011,1012,1014,1016,1019,1020,1021];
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
        30|35=>Short(255),1=>Short(0),81=>Long(3),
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
