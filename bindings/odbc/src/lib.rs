//! Native ODBC 3 driver. SQL is executed by RustedDuck's shared MVCC ABI.
//! The caller owns application buffers; only handle IDs cross the ABI.
#![allow(non_snake_case)]
use rd::bindings::*;
use std::{collections::BTreeMap,ffi::c_void,path::{Path,PathBuf},sync::{Arc,Mutex,OnceLock,Weak},panic::{catch_unwind,AssertUnwindSafe}};
mod wire;
mod array;
mod rowset;
mod api;
pub use api::*;

type H=*mut c_void;
type Ret=i16;
const SUCCESS:Ret=0;
const INFO:Ret=1;
const ERROR:Ret=-1;
const INVALID:Ret=-2;
const NO_DATA:Ret=100;
const ENV:i16=1;
const DBC:i16=2;
const STMT:i16=3;
const MAX_INPUT:usize=16*1024*1024;
type R<T>=Result<T,Fault>;
#[derive(Clone,Debug)]
struct Fault{state:&'static str,message:String,row:Option<usize>}
fn fault(state:&'static str,message:impl Into<String>)->Fault{Fault{state,message:message.into(),row:None}}
fn unsupported(message:impl Into<String>)->Fault{fault("HYC00",message)}
fn lock_error()->Fault{fault("HY000","driver lock poisoned")}
fn native(code:i32)->R<()>{
    if code==OK{return Ok(());}
    let n=unsafe{rd_last_error(std::ptr::null_mut(),0)};
    let mut b=vec![0;n.min(MAX_INPUT)];
    if b.len()==n{unsafe{rd_last_error(b.as_mut_ptr(),n);}}
    Err(fault("HY000",format!("RustedDuck status {code}: {}",String::from_utf8_lossy(&b))))
}
fn handle(f:impl FnOnce(*mut u64)->i32)->R<u64>{let mut h=0;native(f(&mut h))?;Ok(h)}
fn variable(mut f:impl FnMut(*mut u8,usize,*mut usize)->i32)->R<Vec<u8>>{
    let mut n=0;native(f(std::ptr::null_mut(),0,&mut n))?;
    if n>64*1024*1024{return Err(fault("HY001","native cell byte limit"));}
    let mut b=vec![0;n];native(f(b.as_mut_ptr(),b.len(),&mut n))?;
    if n!=b.len(){return Err(fault("HY000","immutable result changed length"));}
    Ok(b)
}
struct Owner(u64);
impl Drop for Owner{fn drop(&mut self){let _=rd_database_close(self.0);}}
static OWNERS:OnceLock<Mutex<BTreeMap<PathBuf,Weak<Owner>>>>=OnceLock::new();
fn open(path:&str)->R<Arc<Owner>>{
    if path.contains('\0'){return Err(fault("HY090","database path contains NUL"));}
    if path.is_empty()||path==":memory:"{
        return Ok(Arc::new(Owner(handle(|p|unsafe{rd_open(path.as_ptr(),path.len(),p)})?)));
    }
    let p=Path::new(path);
    let absolute=if p.is_absolute(){p.to_path_buf()}else{std::env::current_dir().map_err(|e|fault("08001",e.to_string()))?.join(p)};
    let key=if absolute.exists(){absolute.canonicalize().map_err(|e|fault("08001",e.to_string()))?}
        else{
            let parent=absolute.parent().ok_or_else(||fault("08001","database parent missing"))?;
            parent.canonicalize().map_err(|e|fault("08001",e.to_string()))?.join(absolute.file_name().ok_or_else(||fault("08001","database filename missing"))?)
        };
    let mut owners=OWNERS.get_or_init(||Mutex::new(BTreeMap::new())).lock().map_err(|_|lock_error())?;
    owners.retain(|_,v|v.strong_count()!=0);
    if let Some(o)=owners.get(&key).and_then(Weak::upgrade){return Ok(o);}
    let text=key.to_str().ok_or_else(||fault("08001","database path must be UTF-8"))?;
    let owner=Arc::new(Owner(handle(|p|unsafe{rd_open(text.as_ptr(),text.len(),p)})?));
    owners.insert(key,Arc::downgrade(&owner));Ok(owner)
}
struct Connection{owner:Option<Arc<Owner>>,native:Option<u64>,autocommit:bool}
impl Connection{
    fn new()->Self{Self{owner:None,native:None,autocommit:true}}
    fn id(&self)->R<u64>{self.native.ok_or_else(||fault("08003","connection not open"))}
    fn connect(&mut self,path:&str)->R<()>{
        if self.native.is_some(){return Err(fault("08002","connection already open"));}
        let owner=open(path)?;
        let id=handle(|p|unsafe{rd_connect(owner.0,p)})?;
        self.native=Some(id);self.owner=Some(owner);Ok(())
    }
    fn state(&self)->R<u32>{let mut n=0;native(unsafe{rd_transaction_state(self.id()?,&mut n)})?;Ok(n)}
    fn before(&self)->R<()>{if !self.autocommit&&self.state()?==0{native(rd_begin(self.id()?))?;}Ok(())}
    fn end(&self,commit:bool)->R<()>{
        if self.state()?!=0{native(if commit{rd_commit(self.id()?)}else{rd_rollback(self.id()?)})?;}Ok(())
    }
    fn disconnect(&mut self)->R<()>{
        let id=self.id()?;native(rd_connection_close(id))?;self.native=None;self.owner=None;Ok(())
    }
}
impl Drop for Connection{fn drop(&mut self){if let Some(id)=self.native.take(){let _=rd_connection_close(id);}}}
#[derive(Clone,Copy)]
struct Binding{ty:i16,sql:i16,data:usize,cap:isize,indicator:usize,precision:usize,scale:i16}
struct Rows{id:u64,kind:u32,count:u64,columns:u64,affected:u64,pos:Option<u64>,next:u64,block_start:u64,block_count:usize,offsets:BTreeMap<u16,(i16,usize,bool)>}
impl Rows{
    fn new(id:u64)->R<Self>{
        let(mut kind,mut count,mut columns,mut affected)=(0,0,0,0);
        if let Err(e)=native(unsafe{rd_result_info(id,&mut kind,&mut count,&mut columns,&mut affected)}){let _=rd_result_close(id);return Err(e);}
        Ok(Self{id,kind,count,columns,affected,pos:None,next:0,block_start:0,block_count:0,offsets:BTreeMap::new()})
    }
}
impl Drop for Rows{fn drop(&mut self){let _=rd_result_close(self.id);}}
// Bounded eager array results: all sets execute during SQLExecute.
const MAX_ARRAY_RESULTS:usize=1024;
const MAX_ARRAY_RESULT_BYTES:usize=64*1024*1024;
struct Statement{parent:usize,prepared:Option<u64>,result:Option<Rows>,pending:std::collections::VecDeque<Rows>,params:BTreeMap<u16,Binding>,cols:BTreeMap<u16,Binding>,rowset:rowset::Rowset,max_rows:usize,param_array:array::ParamArray,array_affected:Option<u64>}
impl Statement{
    fn new(parent:usize)->Self{Self{parent,prepared:None,result:None,pending:std::collections::VecDeque::new(),params:BTreeMap::new(),cols:BTreeMap::new(),rowset:rowset::Rowset::default(),max_rows:0,param_array:array::ParamArray::default(),array_affected:None}}
    fn clear_result(&mut self){self.result=None;self.pending.clear();self.array_affected=None;}
    fn more_results(&mut self)->Ret{
        self.result=self.pending.pop_front();self.array_affected=None;
        if self.result.is_some(){SUCCESS}else{NO_DATA}
    }
    fn clear_prepared(&mut self){if let Some(p)=self.prepared.take(){let _=rd_statement_close(p);}self.params.clear();}
    fn with_conn<T>(&self,f:impl FnOnce(&mut Connection)->R<T>)->R<T>{
        let parent=lookup(self.parent,DBC).ok_or_else(||fault("08003","parent connection closed"))?;
        let mut state=parent.lock().map_err(|_|lock_error())?;
        if state.closed{return Err(fault("08003","parent connection closed"));}
        match &mut state.data{Data::Dbc(c)=>f(c),_=>Err(fault("HY000","invalid parent"))}
    }
    fn prepare(&mut self,sql:&str)->R<()>{
        self.clear_result();self.clear_prepared();
        let p=self.with_conn(|c|{let h=c.id()?;handle(|out|unsafe{rd_prepare(h,sql.as_ptr(),sql.len(),out)})})?;
        self.prepared=Some(p);Ok(())
    }
    fn direct(&mut self,sql:&str)->R<()>{
        self.clear_result();self.clear_prepared();
        let id=self.with_conn(|c|{let h=c.id()?;c.before()?;handle(|out|unsafe{rd_execute_typed(h,sql.as_ptr(),sql.len(),out)})})?;
        self.result=Some(Rows::new(id)?);Ok(())
    }
    fn execute(&mut self)->R<Option<Fault>>{
        self.clear_result();
        let config=self.param_array;
        unsafe{config.initialize()?;}
        let p=self.prepared.ok_or_else(||fault("HY010","statement not prepared"))?;
        let mut count=0;native(unsafe{rd_parameter_count(p,&mut count)})?;
        if self.params.len()!=count{return Err(fault("07002","wrong number of bound parameters"));}
        for i in 1..=count{if !self.params.contains_key(&(i as u16)){return Err(fault("07002","unbound parameter"));}}
        let offset=unsafe{config.offset()?};
        let sets=if count==0{1}else{config.size};
        let batch=sets>1;
        let (mut results,total,success,diagnostic)=self.with_conn(|c|{
            c.id()?;
            let mut results=std::collections::VecDeque::new();
            let mut remaining=MAX_ARRAY_RESULT_BYTES;
            let mut total=0u64;let mut success=0usize;let mut diagnostic=None;
            for row in 0..sets{
                let operation=if count==0{Ok(true)}else{unsafe{config.proceed(row)}};
                let executed=matches!(&operation,Ok(true));
                let run=(||->R<Option<Rows>>{
                    if !operation?{return Ok(None);}
                    // Read and copy a single set only. No array-wide
                    // allocation or stale dereference between executes.
                    let mut payloads=Vec::with_capacity(count);
                    let mut budget=0usize;
                    for i in 1..=count{
                        let b=self.params[&(i as u16)];
                        let b=config.at(b,row,offset)?;
                        let payload=unsafe{wire::parameter(b)}?;
                        budget=budget.checked_add(payload.1.len().saturating_mul(2).saturating_add(2).max(128))
                            .ok_or_else(||fault("HY001","parameter budget overflow"))?;
                        if budget>1_048_576{return Err(fault("HY001","parameter byte limit"));}
                        payloads.push(payload);
                    }
                    native(rd_clear_bindings(p))?;
                    for (i,(kind,bytes)) in payloads.iter().enumerate(){
                        native(unsafe{rd_bind(p,i+1,*kind,bytes.as_ptr(),bytes.len())})?;
                    }
                    c.before()?;
                    if batch{
                        let budget=if results.len()>=MAX_ARRAY_RESULTS{0}else{remaining};
                        let(mut id,mut n,mut charge)=(0,0,0);
                        native(unsafe{rd_execute_prepared_array(p,budget,&mut id,&mut n,&mut charge)})?;
                        if id!=0{
                            // Wrap immediately so even a failed metadata
                            // check releases the native result handle.
                            let r=Rows::new(id)?;
                            remaining=remaining.checked_sub(charge).ok_or_else(||fault("HY001","array result byte limit"))?;
                            Ok(Some(r))
                        }else{
                            total=total.checked_add(n).ok_or_else(||fault("22003","affected row count overflow"))?;
                            Ok(None)
                        }
                    }else{
                        let id=handle(|out|unsafe{rd_execute_prepared_typed(p,out)})?;
                        Ok(Some(Rows::new(id)?))
                    }
                })();
                unsafe{config.processed(row+1);}
                match run{
                    Ok(r)=>{
                        // Ignored rows stay UNUSED, including when
                        // no payload for that row is a valid address.
                        if executed{
                            success+=1;
                            if let Some(r)=r{results.push_back(r);}
                            unsafe{config.status(row,0)?;}
                        }
                    }
                    Err(mut e)=>{
                        e.row=Some(row+1);unsafe{config.status(row,5)?;}
                        diagnostic=Some(e);break;
                    }
                }
            }
            Ok((results,total,success,diagnostic))
        })?;
        self.result=results.pop_front();self.pending=results;
        if self.result.is_none()&&(batch||success==0){self.array_affected=Some(total);}
        match diagnostic{
            Some(e) if success==0=>Err(e),
            Some(e)=>Ok(Some(e)),
            None=>Ok(None),
        }
    }
    fn rows(&self)->R<&Rows>{self.result.as_ref().ok_or_else(||fault("HY010","no result"))}
}
impl Drop for Statement{fn drop(&mut self){self.clear_prepared();}}
enum Data{Env{version:usize},Dbc(Connection),Stmt(Statement)}
struct State{kind:i16,parent:usize,closed:bool,diag:Option<Fault>,last:Ret,data:Data}
type Shared=Arc<Mutex<State>>;
struct Registry{next:usize,entries:BTreeMap<usize,(i16,usize,Shared)>}
static REGISTRY:OnceLock<Mutex<Registry>>=OnceLock::new();
fn registry()->&'static Mutex<Registry>{REGISTRY.get_or_init(||Mutex::new(Registry{next:1,entries:BTreeMap::new()}))}
fn lookup(id:usize,kind:i16)->Option<Shared>{
    let r=registry().lock().ok()?;let (k,_,s)=r.entries.get(&id)?;
    (*k==kind).then(||s.clone())
}
fn children(id:usize)->R<bool>{Ok(registry().lock().map_err(|_|lock_error())?.entries.values().any(|(_,p,_)|*p==id))}
fn insert(kind:i16,parent:usize,data:Data)->R<usize>{
    let mut r=registry().lock().map_err(|_|lock_error())?;
    if r.entries.len()>=4096{return Err(fault("HY001","ODBC handle limit"));}
    let id=r.next;r.next=id.checked_add(1).ok_or_else(||fault("HY001","handle identity overflow"))?;
    let state=State{kind,parent,closed:false,diag:None,last:SUCCESS,data};
    r.entries.insert(id,(kind,parent,Arc::new(Mutex::new(state))));Ok(id)
}
fn call(h:H,kind:i16,f:impl FnOnce(&mut State)->R<Ret>)->Ret{
    let Some(s)=lookup(h as usize,kind)else{return INVALID;};
    let Ok(mut s)=s.lock()else{return ERROR;};
    if s.closed{return INVALID;}
    s.diag=None;
    let ret=match catch_unwind(AssertUnwindSafe(||f(&mut s))){
        Ok(Ok(v))=>v,
        Ok(Err(e))=>{s.diag=Some(e);ERROR},
        Err(_)=>{s.diag=Some(fault("HY000","native operation panicked"));ERROR},
    };
    if ret==INFO&&s.diag.is_none(){s.diag=Some(fault("01004","output data truncated"));}
    s.last=ret;ret
}
fn stmt(s:&mut State)->R<&mut Statement>{match &mut s.data{Data::Stmt(x)=>Ok(x),_=>Err(fault("HY000","not a statement"))}}
fn dbc(s:&mut State)->R<&mut Connection>{match &mut s.data{Data::Dbc(x)=>Ok(x),_=>Err(fault("HY000","not a connection"))}}

// ODBC buffers are caller-owned. As with all C APIs, pointer validity
// and allocation extent are the caller's responsibility.
unsafe fn put<T:Copy>(p:*mut T,v:T){if !p.is_null(){unsafe{p.write_unaligned(v);}}}
unsafe fn read<T:Copy>(p:usize)->R<T>{if p==0{return Err(fault("HY009","null application pointer"));}Ok(unsafe{(p as *const T).read_unaligned()})}
unsafe fn input<T:Copy+PartialEq+Default>(p:*const T,n:isize,max:usize)->R<Vec<T>>{
    if n==0{return Ok(Vec::new());}
    if p.is_null(){return Err(fault("HY009","null input pointer"));}
    let count=if n== -3{
        let mut count=0;while count<max&&unsafe{p.add(count).read_unaligned()}!=T::default(){count+=1;}
        if count==max{return Err(fault("HY090","unterminated input"));}count
    }else{usize::try_from(n).map_err(|_|fault("HY090","invalid input length"))?};
    if count>max{return Err(fault("HY090","input byte limit"));}
    Ok((0..count).map(|i|unsafe{p.add(i).read_unaligned()}).collect())
}
unsafe fn ansi(p:*const u8,n:isize)->R<String>{String::from_utf8(unsafe{input(p,n,MAX_INPUT)}?).map_err(|_|fault("22018","input must be UTF-8"))}
unsafe fn wide(p:*const u16,n:isize)->R<String>{String::from_utf16(&unsafe{input(p,n,MAX_INPUT/2)}?).map_err(|_|fault("22018","invalid UTF-16"))}
unsafe fn out_text<T:Copy+Default>(data:&[T],p:*mut T,cap:isize)->R<Ret>{
    let cap=usize::try_from(cap).map_err(|_|fault("HY090","negative output length"))?;
    if p.is_null(){return Ok(SUCCESS);}
    if cap==0{return Ok(if data.is_empty(){SUCCESS}else{INFO});}
    let n=data.len().min(cap-1);
    for (i,&v) in data[..n].iter().enumerate(){unsafe{p.add(i).write_unaligned(v);}}
    unsafe{p.add(n).write_unaligned(T::default());}
    Ok(if n<data.len(){INFO}else{SUCCESS})
}
fn len16(n:usize)->i16{n.min(i16::MAX as usize) as i16}
