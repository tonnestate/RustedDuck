//! Versioned native client ABI. No upstream database runtime or
//! language-specific SQL implementation. Handles are typed, process-local
//! monotonically assigned integers, never foreign pointers to Rust objects.
//! Foreign callers must supply valid aligned output pointers and readable/
//! writable nonoverlapping buffers for the specified lengths. A concurrent
//! close prevents new operations; operations already holding an Arc finish.
use crate::database::{DatabaseError,Limits,MvccDatabase,ResultSet,SqlConnection,Value};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::panic::{catch_unwind,AssertUnwindSafe};
use std::sync::{Arc,Mutex,OnceLock};

pub const OK:i32=0;
pub const ERROR:i32=1;
pub const BUFFER_TOO_SMALL:i32=2;
pub const INVALID_HANDLE:i32=3;
pub const OUT_OF_RANGE:i32=4;
pub const INVALID_ARGUMENT:i32=5;
pub const ABI_VERSION:u32=1;
const MAX_HANDLES:usize=4096;
const MAX_SQL:usize=16*1024*1024;
const MAX_PATH:usize=1_048_576;
type Fault=(i32,String);
type Outcome<T>=Result<T,Fault>;

thread_local!{static LAST_ERROR:RefCell<String>=const{RefCell::new(String::new())};}
fn fault(code:i32,message:impl Into<String>)->Fault{(code,message.into())}
fn db_fault(e:DatabaseError)->Fault{fault(ERROR,format!("{e:?}"))}
fn invalid()->Fault{fault(INVALID_HANDLE,"invalid or closed native handle")}
fn poisoned()->Fault{fault(ERROR,"native binding mutex poisoned")}
fn argument(message:&str)->Fault{fault(INVALID_ARGUMENT,message)}
fn boundary(f:impl FnOnce()->Outcome<i32>)->i32{
    let result=catch_unwind(AssertUnwindSafe(f));
    let (status,message)=match result{
        Ok(Ok(status))=>(status,String::new()),
        Ok(Err((status,message)))=>(status,message),
        Err(_)=>(ERROR,"native RustedDuck operation panicked".into()),
    };
    LAST_ERROR.with(|v|*v.borrow_mut()=message);status
}

mod prepared;
mod metadata;
mod catalog;
mod extension;
pub(crate) mod foreign_scalar;
pub mod duckdb_v1;
pub mod duckdb_v1_layout;
pub use prepared::*;
pub use metadata::*;
pub use catalog::*;
pub use extension::*;
enum Slot{
    Database(MvccDatabase),
    Connection(Arc<Mutex<SqlConnection>>),
    Result(Arc<ResultSet>),
    TypedResult(Arc<ResultSet>,Arc<Vec<crate::types::LogicalType>>),
    Statement(Arc<Mutex<prepared::PreparedHandle>>),
    Pending,
}
struct Registry{next:u64,slots:BTreeMap<u64,Slot>}
static REGISTRY:OnceLock<Mutex<Registry>>=OnceLock::new();
fn registry()->&'static Mutex<Registry>{
    REGISTRY.get_or_init(||Mutex::new(Registry{next:1,slots:BTreeMap::new()}))
}
fn insert(slot:Slot)->Outcome<u64>{
    let mut r=registry().lock().map_err(|_|poisoned())?;
    if r.slots.len()>=MAX_HANDLES{return Err(fault(ERROR,"native handle limit"));}
    let id=r.next;r.next=id.checked_add(1).ok_or_else(||fault(ERROR,"native handle overflow"))?;
    r.slots.insert(id,slot);Ok(id)
}
fn database(id:u64)->Outcome<MvccDatabase>{
    let r=registry().lock().map_err(|_|poisoned())?;
    match r.slots.get(&id){Some(Slot::Database(db))=>Ok(db.clone()),_=>Err(invalid())}
}
fn connection(id:u64)->Outcome<Arc<Mutex<SqlConnection>>>{
    let r=registry().lock().map_err(|_|poisoned())?;
    match r.slots.get(&id){Some(Slot::Connection(c))=>Ok(c.clone()),_=>Err(invalid())}
}
fn result(id:u64)->Outcome<Arc<ResultSet>>{
    let r=registry().lock().map_err(|_|poisoned())?;
    match r.slots.get(&id){
        Some(Slot::Result(v))|Some(Slot::TypedResult(v,_))=>Ok(v.clone()),_=>Err(invalid())
    }
}
fn close(id:u64,accept:impl FnOnce(&Slot)->bool)->Outcome<i32>{
    let removed={
        let mut r=registry().lock().map_err(|_|poisoned())?;
        if !r.slots.get(&id).is_some_and(accept){return Err(invalid());}
        r.slots.remove(&id)
    };
    // Connection drop can release a transaction's snapshot reservation.
    // Never run that destructor while holding the global handle registry.
    drop(removed);Ok(OK)
}
struct Reservation{id:u64,armed:bool}
impl Reservation{
    fn new()->Outcome<Self>{Ok(Self{id:insert(Slot::Pending)?,armed:true})}
    fn publish(self,result:ResultSet)->Outcome<u64>{
        self.publish_slot(Slot::Result(Arc::new(result)))
    }
    fn publish_typed(self,types:Vec<crate::types::LogicalType>,result:ResultSet)->Outcome<u64>{
        self.publish_slot(Slot::TypedResult(Arc::new(result),Arc::new(types)))
    }
    fn publish_slot(mut self,value:Slot)->Outcome<u64>{
        let mut r=registry().lock().map_err(|_|poisoned())?;
        let slot=r.slots.get_mut(&self.id).ok_or_else(invalid)?;
        if !matches!(slot,Slot::Pending){return Err(invalid());}
        *slot=value;self.armed=false;Ok(self.id)
    }
}
impl Drop for Reservation{
    fn drop(&mut self){
        if self.armed{registry().lock().unwrap_or_else(|e|e.into_inner()).slots.remove(&self.id);}
    }
}

// These are the only foreign-memory operations in the common ABI.
// Length checks cannot verify whether an arbitrary foreign address
// is allocated; that remains the caller's C-ABI safety obligation.
unsafe fn input<'a>(p:*const u8,n:usize,max:usize)->Outcome<&'a str>{
    if n>max||n>isize::MAX as usize{return Err(argument("input byte limit"));}
    if n==0{return Ok("");}
    if p.is_null(){return Err(argument("null input buffer"));}
    let bytes=unsafe{std::slice::from_raw_parts(p,n)};
    std::str::from_utf8(bytes).map_err(|_|argument("input must be UTF-8"))
}
fn output<T>(p:*mut T)->Outcome<()>{
    if p.is_null()||!p.is_aligned(){Err(argument("null or misaligned output pointer"))}else{Ok(())}
}
unsafe fn put<T:Copy>(p:*mut T,v:T)->Outcome<()>{
    output(p)?;unsafe{p.write(v)};Ok(())
}
unsafe fn copy_bytes(bytes:&[u8],dst:*mut u8,cap:usize,needed:*mut usize)->Outcome<i32>{
    output(needed)?;
    if dst.is_null()&&cap!=0{return Err(argument("null output buffer"));}
    unsafe{put(needed,bytes.len())?;}
    if cap==0{return Ok(OK);}
    if cap<bytes.len(){return Ok(BUFFER_TOO_SMALL);}
    if !bytes.is_empty(){unsafe{std::ptr::copy_nonoverlapping(bytes.as_ptr(),dst,bytes.len());}}
    Ok(OK)
}

#[no_mangle]
pub extern "C" fn rd_abi_version()->u32{ABI_VERSION}

/// Copy the previous failing call's UTF-8 message (without NUL).
/// Returns required bytes; a too-small buffer is not modified.
/// Error storage is local to the calling OS thread.
#[no_mangle]
pub unsafe extern "C" fn rd_last_error(dst:*mut u8,cap:usize)->usize{
    LAST_ERROR.with(|v|{
        let v=v.borrow();let n=v.len();
        if !dst.is_null()&&cap>=n&&n!=0{unsafe{std::ptr::copy_nonoverlapping(v.as_ptr(),dst,n);}}
        n
    })
}
#[no_mangle]
pub unsafe extern "C" fn rd_open(path:*const u8,len:usize,out:*mut u64)->i32{
    boundary(||{
        unsafe{put(out,0)?;}
        let path=unsafe{input(path,len,MAX_PATH)?};
        if path.contains('\0'){return Err(argument("path contains NUL"));}
        let db=if path.is_empty()||path==":memory:"{MvccDatabase::default()}
            else{MvccDatabase::open(path,Limits::default()).map_err(db_fault)?};
        let id=insert(Slot::Database(db))?;
        unsafe{put(out,id)?;}Ok(OK)
    })
}
#[no_mangle]
pub extern "C" fn rd_database_close(id:u64)->i32{
    boundary(||close(id,|v|matches!(v,Slot::Database(_))))
}
#[no_mangle]
pub unsafe extern "C" fn rd_connect(id:u64,out:*mut u64)->i32{
    boundary(||{
        unsafe{put(out,0)?;}
        let c=database(id)?.connect();
        let id=insert(Slot::Connection(Arc::new(Mutex::new(c))))?;
        unsafe{put(out,id)?;}Ok(OK)
    })
}
#[no_mangle]
pub extern "C" fn rd_connection_close(id:u64)->i32{
    boundary(||close(id,|v|matches!(v,Slot::Connection(_))))
}
fn transaction(id:u64,f:impl FnOnce(&mut SqlConnection)->Result<(),DatabaseError>)->i32{
    boundary(||{
        let c=connection(id)?;let mut c=c.lock().map_err(|_|poisoned())?;
        f(&mut c).map_err(db_fault)?;Ok(OK)
    })
}
#[no_mangle]
pub extern "C" fn rd_begin(id:u64)->i32{transaction(id,SqlConnection::begin)}
#[no_mangle]
pub extern "C" fn rd_commit(id:u64)->i32{transaction(id,SqlConnection::commit)}
#[no_mangle]
pub extern "C" fn rd_rollback(id:u64)->i32{transaction(id,SqlConnection::rollback)}
#[no_mangle]
pub unsafe extern "C" fn rd_transaction_state(id:u64,out:*mut u32)->i32{
    boundary(||{
        output(out)?;
        let c=connection(id)?;let c=c.lock().map_err(|_|poisoned())?;
        let state=if c.is_aborted(){2}else if c.in_transaction(){1}else{0};
        unsafe{put(out,state)?;}Ok(OK)
    })
}
#[no_mangle]
pub unsafe extern "C" fn rd_execute(id:u64,sql:*const u8,len:usize,out:*mut u64)->i32{
    boundary(||{
        unsafe{put(out,0)?;}
        let sql=unsafe{input(sql,len,MAX_SQL)?};
        let c=connection(id)?;
        // Reserve capacity before SQL execution so exhausting the result
        // handle budget cannot turn a successful mutation into an error.
        let reservation=Reservation::new()?;
        let result=c.lock().map_err(|_|poisoned())?.execute(sql).map_err(db_fault)?;
        let result_id=reservation.publish(result)?;
        unsafe{put(out,result_id)?;}Ok(OK)
    })
}
// Standard Arrow C Stream transport over the native connection handle.
// This is an additive RustedDuck ABI, not a DuckDB binary ABI alias.
#[cfg(feature="arrow-ffi")]
use crate::database::arrow::{ffi,ImportMode};
#[cfg(feature="arrow-ffi")]
type ArrowStream=ffi::FFI_ArrowArrayStream;

/// out must point to writable, uninitialized or released ArrowArrayStream
/// storage. On success ownership passes to the caller.
#[cfg(feature="arrow-ffi")]
#[no_mangle]
pub unsafe extern "C" fn rd_arrow_query(id:u64,sql:*const u8,len:usize,out:*mut ArrowStream)->i32{
    boundary(||{
        output(out)?;
        let sql=unsafe{input(sql,len,MAX_SQL)?};
        let c=connection(id)?;
        let batch=c.lock().map_err(|_|poisoned())?.query_arrow(sql).map_err(db_fault)?;
        let schema=batch.schema();
        let reader=arrow_array::RecordBatchIterator::new(vec![Ok(batch)],schema);
        let stream=ffi::export_stream(reader);
        unsafe{out.write(stream);}
        Ok(OK)
    })
}

/// Open an independent streaming SQL result over a repeatable Arrow
/// source. Unlike rd_arrow_query, rows are computed by get_next calls.
#[cfg(feature="arrow-ffi")]
#[no_mangle]
pub unsafe extern "C" fn rd_arrow_query_stream(id:u64,sql:*const u8,len:usize,out:*mut ArrowStream)->i32{
    boundary(||{
        output(out)?;
        let sql=unsafe{input(sql,len,MAX_SQL)?};
        let c=connection(id)?;
        let reader=c.lock().map_err(|_|poisoned())?.query_arrow_stream(sql).map_err(db_fault)?;
        let stream=ffi::export_stream(reader);
        unsafe{out.write(stream);}
        Ok(OK)
    })
}
/// Register an owned immutable copy of an Arrow IPC file or stream.
/// Only schema is decoded at registration; subsequent eligible scans
/// use projected IPC decoding and conservative predicate pushdown.
#[cfg(feature="arrow-ffi")]
#[no_mangle]
pub unsafe extern "C" fn rd_arrow_register_ipc(id:u64,name:*const u8,len:usize,bytes:*const u8,byte_len:usize)->i32{
    boundary(||{
        if byte_len==0||byte_len>256*1024*1024||bytes.is_null(){return Err(argument("invalid Arrow IPC buffer"));}
        let name=unsafe{input(name,len,MAX_PATH)?};
        let bytes=unsafe{std::slice::from_raw_parts(bytes,byte_len)}.to_vec();
        let source=crate::database::arrow::IpcScanSource::try_new(bytes).map_err(|e|fault(ERROR,e.to_string()))?;
        let c=connection(id)?;
        c.lock().map_err(|_|poisoned())?.register_arrow_source(name,Arc::new(source)).map_err(db_fault)?;
        Ok(OK)
    })
}

/// Export the immutable native table snapshot; the stream may outlive
/// the database and connection handles. Same output contract as rd_arrow_query.
#[cfg(feature="arrow-ffi")]
#[no_mangle]
pub unsafe extern "C" fn rd_arrow_table(id:u64,schema:*const u8,schema_len:usize,table:*const u8,table_len:usize,out:*mut ArrowStream)->i32{
    boundary(||{
        output(out)?;
        let schema=unsafe{input(schema,schema_len,MAX_PATH)?};
        let table=unsafe{input(table,table_len,MAX_PATH)?};
        let c=connection(id)?;
        let reader=c.lock().map_err(|_|poisoned())?.arrow_table(schema,table).map_err(db_fault)?;
        let stream=ffi::export_stream(reader);
        unsafe{out.write(stream);}
        Ok(OK)
    })
}

/// Import a producer-owned Arrow C Stream into native SQL storage.
/// mode=0 creates a table, mode=1 appends. Once ownership is moved from
/// stream it is released even on an import error. Producer callbacks must
/// satisfy the Arrow C Stream contract and must not re-enter this connection.
#[cfg(feature="arrow-ffi")]
#[no_mangle]
pub unsafe extern "C" fn rd_arrow_import(id:u64,schema:*const u8,schema_len:usize,table:*const u8,table_len:usize,mode:u32,stream:*mut ArrowStream,rows:*mut u64)->i32{
    boundary(||{
        output(stream)?;output(rows)?;
        let mode=match mode{0=>ImportMode::Create,1=>ImportMode::Append,_=>return Err(argument("invalid Arrow import mode"))};
        let schema=unsafe{input(schema,schema_len,MAX_PATH)?};
        let table=unsafe{input(table,table_len,MAX_PATH)?};
        let c=connection(id)?;
        let mut c=c.lock().map_err(|_|poisoned())?;
        unsafe{put(rows,0)?;}
        let owned=unsafe{ArrowStream::from_raw(stream)};
        let reader=ffi::import_stream(owned).map_err(|e|fault(ERROR,e.to_string()))?;
        let n=c.import_arrow(schema,table,reader,mode).map_err(db_fault)?;
        unsafe{put(rows,n as u64)?;}
        Ok(OK)
    })
}

/// Consume an Arrow C Stream into a connection-local, read-only SQL name.
/// The name is not published to other connections and is not durable.
/// Ownership rules are identical to rd_arrow_import.
#[cfg(feature="arrow-ffi")]
#[no_mangle]
pub unsafe extern "C" fn rd_arrow_register(id:u64,name:*const u8,len:usize,stream:*mut ArrowStream,rows:*mut u64)->i32{
    boundary(||{
        output(stream)?;output(rows)?;
        let name=unsafe{input(name,len,MAX_PATH)?};
        let c=connection(id)?;
        let mut c=c.lock().map_err(|_|poisoned())?;
        unsafe{put(rows,0)?;}
        let owned=unsafe{ArrowStream::from_raw(stream)};
        let reader=ffi::import_stream(owned).map_err(|e|fault(ERROR,e.to_string()))?;
        let n=c.register_arrow(name,reader).map_err(db_fault)?;
        unsafe{put(rows,n as u64)?;}
        Ok(OK)
    })
}
/// Transfer an owned CPU stream into a deferred session registration.
/// Schema is read immediately; batches are consumed only on first access.
/// The producer must support callbacks from the connection's executing
/// thread and must not re-enter that connection.
#[cfg(feature="arrow-ffi")]
#[no_mangle]
pub unsafe extern "C" fn rd_arrow_register_lazy(id:u64,name:*const u8,len:usize,stream:*mut ArrowStream)->i32{
    boundary(||{
        output(stream)?;
        let name=unsafe{input(name,len,MAX_PATH)?};
        let c=connection(id)?;
        let mut c=c.lock().map_err(|_|poisoned())?;
        let owned=unsafe{ArrowStream::from_raw(stream)};
        let reader=ffi::import_stream(owned).map_err(|e|fault(ERROR,e.to_string()))?;
        c.register_arrow_lazy(name,reader).map_err(db_fault)?;
        Ok(OK)
    })
}
#[cfg(feature="arrow-ffi")]
#[no_mangle]
pub unsafe extern "C" fn rd_arrow_unregister(id:u64,name:*const u8,len:usize)->i32{
    boundary(||{
        let name=unsafe{input(name,len,MAX_PATH)?};
        let c=connection(id)?;
        c.lock().map_err(|_|poisoned())?.unregister_arrow(name).map_err(db_fault)?;
        Ok(OK)
    })
}

#[no_mangle]
pub extern "C" fn rd_result_close(id:u64)->i32{
    boundary(||close(id,|v|matches!(v,Slot::Result(_)|Slot::TypedResult(..))))
}
/// kind=0 affected-row result, kind=1 row result. The unused fields
/// are zero. Counts are never narrowed to a signed client integer.
#[no_mangle]
pub unsafe extern "C" fn rd_result_info(id:u64,kind:*mut u32,rows:*mut u64,columns:*mut u64,affected:*mut u64)->i32{
    boundary(||{
        output(kind)?;output(rows)?;output(columns)?;output(affected)?;
        let r=result(id)?;
        let (k,n,w,a)=match &*r{
            ResultSet::Affected(n)=>(0,0,0,*n as u64),
            ResultSet::Rows{columns,rows}=>(1,rows.len() as u64,columns.len() as u64,0),
        };
        unsafe{put(kind,k)?;put(rows,n)?;put(columns,w)?;put(affected,a)?;}Ok(OK)
    })
}
#[no_mangle]
pub unsafe extern "C" fn rd_column_name(id:u64,column:usize,dst:*mut u8,cap:usize,needed:*mut usize)->i32{
    boundary(||{
        let r=result(id)?;
        let ResultSet::Rows{columns,..}=&*r else{return Err(fault(OUT_OF_RANGE,"result has no columns"));};
        let name=columns.get(column).ok_or_else(||fault(OUT_OF_RANGE,"column index out of range"))?;
        unsafe{copy_bytes(name.as_bytes(),dst,cap,needed)}
    })
}

/// Runtime cell kind, NOT declared SQL column type. The engine's
/// current ResultSet does not retain declared result types. In
/// particular empty/all-NULL columns cannot be inferred correctly.
#[repr(u32)]
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum CellKind{
    Null=0,Signed=1,Unsigned=2,Count=3,Boolean=4,Double=5,Decimal=6,
    Date=7,Time=8,Timestamp=9,TimestampS=10,TimestampMs=11,TimestampNs=12,
    TimestampTz=13,TimeTz=14,Uuid=15,Blob=16,BitString=17,Map=18,Nested=19,
    BigIntList=20,UBigIntList=21,BoolList=22,DoubleList=23,DecimalList=24,
    Interval=25,Text=26,TextList=27,
}
fn list<T>(values:&[Option<T>],mut encode:impl FnMut(&T,&mut Vec<u8>))->Vec<u8>{
    let mut out=Vec::new();out.extend_from_slice(&(values.len() as u64).to_le_bytes());
    for v in values{
        out.push(u8::from(v.is_some()));
        if let Some(v)=v{encode(v,&mut out);}
    }
    out
}
fn decimal(d:&crate::numeric::Decimal,out:&mut Vec<u8>){
    out.push(d.ty().width());out.push(d.ty().scale());out.extend_from_slice(&d.coefficient().to_le_bytes());
}
fn cell(v:&Value)->Outcome<(CellKind,Vec<u8>)>{
    use CellKind as K;
    Ok(match v{
        Value::Null=>(K::Null,Vec::new()),
        Value::Integer(n)=>(K::Signed,n.to_le_bytes().to_vec()),
        Value::Unsigned(n)=>(K::Unsigned,n.to_le_bytes().to_vec()),
        Value::Count(n)=>(K::Count,n.to_le_bytes().to_vec()),
        Value::Boolean(b)=>(K::Boolean,vec![u8::from(*b)]),
        Value::Float(k)=>(K::Double,crate::numeric::double_from_key(*k).to_le_bytes().to_vec()),
        Value::Decimal(d)=>{let mut b=Vec::new();decimal(d,&mut b);(K::Decimal,b)},
        Value::Date(n)=>(K::Date,n.to_le_bytes().to_vec()),
        Value::Time(n)=>(K::Time,n.to_le_bytes().to_vec()),
        Value::Timestamp(n)=>(K::Timestamp,n.to_le_bytes().to_vec()),
        Value::TimestampS(n)=>(K::TimestampS,n.to_le_bytes().to_vec()),
        Value::TimestampMs(n)=>(K::TimestampMs,n.to_le_bytes().to_vec()),
        Value::TimestampNs(n)=>(K::TimestampNs,n.to_le_bytes().to_vec()),
        Value::TimestampTz(n)=>(K::TimestampTz,n.to_le_bytes().to_vec()),
        // TIMETZ uses a private native order coordinate. Export the
        // public logical spelling rather than exposing that coordinate.
        Value::TimeTz(n)=>(K::TimeTz,crate::temporal::format_time_tz(*n).into_bytes()),
        Value::Uuid(n)=>(K::Uuid,n.to_be_bytes().to_vec()),
        Value::Blob(b)=>(K::Blob,b.to_vec()),
        Value::BitString(b)=>(K::BitString,crate::bitstring::format_encoded(b).map_err(|_|fault(ERROR,"invalid BITSTRING result"))?.into_bytes()),
        Value::Map(k,v,b)=>(K::Map,crate::nested::format_catalog_map(*k,*v,b).map_err(|_|fault(ERROR,"invalid MAP result"))?.into_bytes()),
        Value::Nested(schema,b)=>(K::Nested,crate::nested::format_catalog_nested(schema,b).map_err(|_|fault(ERROR,"invalid nested result"))?.into_bytes()),
        Value::BigIntList(v)=>(K::BigIntList,list(v,|x,b|b.extend_from_slice(&x.to_le_bytes()))),
        Value::UBigIntList(v)=>(K::UBigIntList,list(v,|x,b|b.extend_from_slice(&x.to_le_bytes()))),
        Value::BoolList(v)=>(K::BoolList,list(v,|x,b|b.push(u8::from(*x)))),
        Value::FloatList(v)=>(K::DoubleList,list(v,|x,b|b.extend_from_slice(&crate::numeric::double_from_key(*x).to_le_bytes()))),
        Value::DecimalList(v)=>(K::DecimalList,list(v,decimal)),
        Value::Interval(v)=>{
            let mut b=Vec::with_capacity(16);b.extend_from_slice(&v.months.to_le_bytes());
            b.extend_from_slice(&v.days.to_le_bytes());b.extend_from_slice(&v.micros.to_le_bytes());(K::Interval,b)
        }
        Value::Text(v)=>(K::Text,v.as_bytes().to_vec()),
        Value::TextList(v)=>(K::TextList,list(v,|x,b|{
            b.extend_from_slice(&(x.len() as u64).to_le_bytes());b.extend_from_slice(x.as_bytes());
        })),
    })
}
/// Copy one zero-based cell. Two-pass buffer negotiation uses cap=0
/// then an exactly sized buffer; NULL and empty strings have distinct tags.
/// All output pointers must be valid and disjoint from the byte buffer.
#[no_mangle]
pub unsafe extern "C" fn rd_cell(id:u64,row:usize,column:usize,kind:*mut u32,dst:*mut u8,cap:usize,needed:*mut usize)->i32{
    boundary(||{
        output(kind)?;output(needed)?;
        let r=result(id)?;
        let ResultSet::Rows{rows,..}=&*r else{return Err(fault(OUT_OF_RANGE,"result has no rows"));};
        let v=rows.get(row).and_then(|r|r.get(column)).ok_or_else(||fault(OUT_OF_RANGE,"cell index out of range"))?;
        let (tag,bytes)=cell(v)?;
        unsafe{put(kind,tag as u32)?;copy_bytes(&bytes,dst,cap,needed)}
    })
}

#[cfg(test)]
mod tests{
    use super::*;
    use std::ptr::null_mut;
    unsafe fn open()->u64{
        let mut db=0;assert_eq!(unsafe{rd_open(std::ptr::null(),0,&mut db)},OK);db
    }
    unsafe fn connect(db:u64)->u64{
        let mut c=0;assert_eq!(unsafe{rd_connect(db,&mut c)},OK);c
    }
    unsafe fn execute(c:u64,sql:&str)->u64{
        let mut r=0;assert_eq!(unsafe{rd_execute(c,sql.as_ptr(),sql.len(),&mut r)},OK,"{sql}");r
    }
    unsafe fn read(r:u64,row:usize,col:usize)->(u32,Vec<u8>){
        let(mut tag,mut n)=(0,0);
        assert_eq!(unsafe{rd_cell(r,row,col,&mut tag,null_mut(),0,&mut n)},OK);
        let mut data=vec![0;n];
        assert_eq!(unsafe{rd_cell(r,row,col,&mut tag,data.as_mut_ptr(),n,&mut n)},OK);
        (tag,data)
    }
    #[cfg(feature="arrow-ffi")]
    #[test]
    fn native_arrow_stream_query_and_import_transfer_ownership(){unsafe{
        use arrow_array::{Array,Int64Array};
        let db=open();let c=connect(db);
        assert_eq!(rd_result_close(execute(c,"CREATE TABLE t(x BIGINT)")),OK);
        assert_eq!(rd_result_close(execute(c,"INSERT INTO t VALUES (7),(NULL)")),OK);
        let query="SELECT x FROM t";
        let mut stream=ArrowStream::empty();
        assert_eq!(rd_arrow_query(c,query.as_ptr(),query.len(),&mut stream),OK);
        let mut count=0;
        assert_eq!(rd_arrow_import(c,b"main".as_ptr(),4,b"copy".as_ptr(),4,0,&mut stream,&mut count),OK);
        assert_eq!(count,2);
        let mut registered=ArrowStream::empty();
        assert_eq!(rd_arrow_query(c,query.as_ptr(),query.len(),&mut registered),OK);
        assert_eq!(rd_arrow_register(c,b"local".as_ptr(),5,&mut registered,&mut count),OK);
        assert_eq!(count,2);
        assert_eq!(rd_result_close(execute(c,"SELECT x FROM local")),OK);
        assert_eq!(rd_arrow_unregister(c,b"local".as_ptr(),5),OK);
        let mut deferred=ArrowStream::empty();
        assert_eq!(rd_arrow_query(c,query.as_ptr(),query.len(),&mut deferred),OK);
        assert_eq!(rd_arrow_register_lazy(c,b"local".as_ptr(),5,&mut deferred),OK);
        assert_eq!(rd_result_close(execute(c,"SELECT x FROM local")),OK);
        assert_eq!(rd_arrow_unregister(c,b"local".as_ptr(),5),OK);
        let mut output=ArrowStream::empty();
        assert_eq!(rd_arrow_table(c,b"main".as_ptr(),4,b"copy".as_ptr(),4,&mut output),OK);
        assert_eq!(rd_connection_close(c),OK);assert_eq!(rd_database_close(db),OK);
        let batches=ffi::import_stream(output).unwrap().collect::<Result<Vec<_>,_>>().unwrap();
        let a=batches[0].column(0).as_any().downcast_ref::<Int64Array>().unwrap();
        assert_eq!(a.value(0),7);assert!(a.is_null(1));
    }}
    #[test]
    fn native_connections_share_mvcc_and_results_survive_connection_close(){unsafe{
        let db=open();let a=connect(db);let b=connect(db);
        assert_eq!(rd_result_close(execute(a,"CREATE TABLE t(x BIGINT)")),OK);
        assert_eq!(rd_begin(a),OK);
        assert_eq!(rd_result_close(execute(a,"INSERT INTO t VALUES (1)")),OK);
        let r=execute(b,"SELECT COUNT(*) FROM t");
        assert_eq!(read(r,0,0),(CellKind::Count as u32,0u128.to_le_bytes().to_vec()));
        assert_eq!(rd_result_close(r),OK);
        assert_eq!(rd_commit(a),OK);
        let r=execute(b,"SELECT x FROM t");
        assert_eq!(rd_connection_close(b),OK);assert_eq!(rd_database_close(db),OK);
        assert_eq!(read(r,0,0),(CellKind::Signed as u32,1i128.to_le_bytes().to_vec()));
        assert_eq!(rd_result_close(r),OK);assert_eq!(rd_connection_close(a),OK);
    }}
    #[test]
    fn null_empty_utf8_and_buffer_negotiation(){unsafe{
        let db=open();let c=connect(db);
        let r=execute(c,"CREATE TABLE t(s VARCHAR); INSERT INTO t VALUES (NULL),(''),('é'); SELECT s FROM t ORDER BY s NULLS FIRST");
        assert_eq!(read(r,0,0),(CellKind::Null as u32,vec![]));
        assert_eq!(read(r,1,0),(CellKind::Text as u32,vec![]));
        assert_eq!(read(r,2,0),(CellKind::Text as u32,"é".as_bytes().to_vec()));
        let mut byte=17;let(mut tag,mut n)=(0,0);
        assert_eq!(rd_cell(r,2,0,&mut tag,&mut byte,1,&mut n),BUFFER_TOO_SMALL);
        assert_eq!(n,2);assert_eq!(byte,17);
        assert_eq!(rd_result_close(r),OK);assert_eq!(rd_connection_close(c),OK);assert_eq!(rd_database_close(db),OK);
    }}
    #[test]
    fn type_confusion_stale_handles_and_transaction_error(){unsafe{
        let db=open();let c=connect(db);
        assert_eq!(rd_database_close(c),INVALID_HANDLE);
        assert_eq!(rd_begin(c),OK);
        let mut r=99;let sql="SELECT x FROM missing";
        assert_eq!(rd_execute(c,sql.as_ptr(),sql.len(),&mut r),ERROR);assert_eq!(r,0);
        assert!(rd_last_error(null_mut(),0)>0);
        let mut state=0;assert_eq!(rd_transaction_state(c,&mut state),OK);assert_eq!(state,2);
        assert_eq!(rd_rollback(c),OK);assert_eq!(rd_connection_close(c),OK);
        assert_eq!(rd_begin(c),INVALID_HANDLE);assert_eq!(rd_database_close(db),OK);
    }}
    #[test]
    fn exact_decimal_and_list_wire_values(){
        let ty=crate::numeric::DecimalType::new(38,4).unwrap();
        let d=crate::numeric::Decimal::from_scaled(ty,i128::MAX/10).unwrap();
        let (tag,b)=cell(&Value::Decimal(d)).unwrap();assert_eq!(tag,CellKind::Decimal);
        assert_eq!(&b[..2],&[38,4]);assert_eq!(&b[2..],&(i128::MAX/10).to_le_bytes());
        let (tag,b)=cell(&Value::BigIntList(Arc::from([Some(-7),None]))).unwrap();
        assert_eq!(tag,CellKind::BigIntList);assert_eq!(&b[..8],&2u64.to_le_bytes());
        assert_eq!(b[8],1);assert_eq!(&b[9..17],&(-7i64).to_le_bytes());assert_eq!(b[17],0);
    }
}
