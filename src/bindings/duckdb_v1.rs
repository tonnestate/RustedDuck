//! First upstream C API v1 compatibility slice, using the native engine.
//! Layout and signatures follow duckdb.h at v2.0.1. This is not a
//! complete duckdb_ext_api_v1 table and is never negotiated as one.
use super::*;
use crate::{nested::{self,NestedType as N},types::LogicalType as T};
use std::ffi::{c_char,c_void,CStr,CString};
use std::ptr;

#[cfg(feature="arrow-ffi")]
#[path="duckdb_arrow.rs"]
mod duckdb_arrow;
#[cfg(feature="arrow-ffi")]
pub use duckdb_arrow::*;

#[repr(C)]
pub struct DuckHandle{pub internal_ptr:*mut c_void}
enum Handle{
    Database(u64),Connection(u64),Prepared(u64,Option<CString>),Logical(T,Option<String>),BorrowedLogical(Option<T>),NullLogical,
}
fn make_handle(value:Handle)->*mut DuckHandle{
    Box::into_raw(Box::new(DuckHandle{internal_ptr:Box::into_raw(Box::new(value)).cast()}))
}
unsafe fn handle<'a>(p:*mut DuckHandle)->Option<&'a Handle>{
    if p.is_null()||!p.is_aligned(){return None;}
    let inner=unsafe{(*p).internal_ptr}.cast::<Handle>();
    if inner.is_null()||!inner.is_aligned(){return None;}
    unsafe{inner.as_ref()}
}
unsafe fn handle_id(p:*mut DuckHandle,kind:u8)->Option<u64>{
    match (unsafe{handle(p)}?,kind){
        (Handle::Database(id),0)|(Handle::Connection(id),1)|(Handle::Prepared(id,_),2) if *id!=0=>Some(*id),
        _=>None,
    }
}
unsafe fn release_handle(p:*mut *mut DuckHandle,kind:u8){
    if p.is_null()||!p.is_aligned(){return;}
    let raw=unsafe{*p};
    let Some(value)=(unsafe{handle(raw)})else{return;};
    let valid=matches!((value,kind),(Handle::Database(_),0)|(Handle::Connection(_),1)|(Handle::Prepared(..),2)|(Handle::Logical(..),3)|(Handle::NullLogical,3));
    if !valid{return;}
    let outer=unsafe{Box::from_raw(raw)};
    let inner=unsafe{Box::from_raw(outer.internal_ptr.cast::<Handle>())};
    unsafe{*p=ptr::null_mut();}
    match *inner{
        Handle::Database(id)=>{rd_database_close(id);}
        Handle::Connection(id)=>{rd_connection_close(id);}
        Handle::Prepared(id,_) if id!=0=>{rd_statement_close(id);}
        _=>{},
    }
}
fn cstring(s:&str)->CString{
    CString::new(s.replace('\0',"\\0")).expect("NULs removed")
}
fn last_error_text()->CString{
    LAST_ERROR.with(|s|cstring(&s.borrow()))
}
unsafe fn c_input<'a>(p:*const c_char,max:usize)->Outcome<&'a [u8]>{
    if p.is_null(){return Err(argument("null C string"));}
    let bytes=unsafe{CStr::from_ptr(p)}.to_bytes();
    if bytes.len()>max{return Err(argument("C string byte limit"));}
    Ok(bytes)
}
extern "C"{
    #[link_name="malloc"]fn c_malloc(size:usize)->*mut c_void;
    #[link_name="free"]fn c_free(p:*mut c_void);
}
#[no_mangle]
pub extern "C" fn duckdb_malloc(size:usize)->*mut c_void{unsafe{c_malloc(size)}}
#[no_mangle]
pub unsafe extern "C" fn duckdb_free(p:*mut c_void){unsafe{c_free(p)}}
fn allocated(bytes:&[u8],nul:bool)->*mut c_void{
    let Some(size)=bytes.len().checked_add(usize::from(nul))else{return ptr::null_mut();};
    let raw=duckdb_malloc(size.max(1));
    if raw.is_null(){return raw;}
    unsafe{
        ptr::copy_nonoverlapping(bytes.as_ptr(),raw.cast(),bytes.len());
        if nul{raw.cast::<u8>().add(bytes.len()).write(0);}
    }
    raw
}
#[no_mangle]
pub extern "C" fn duckdb_library_version()->*const c_char{
    concat!("v",env!("CARGO_PKG_VERSION"),"-rustedduck\0").as_ptr().cast()
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_open(path:*const c_char,out:*mut *mut DuckHandle)->u32{
    unsafe{duckdb_open_ext(path,out,ptr::null_mut(),ptr::null_mut())}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_open_ext(path:*const c_char,out:*mut *mut DuckHandle,
    config:*mut DuckHandle,out_error:*mut *mut c_char)->u32{
    if output(out).is_err(){return 1;}
    unsafe{*out=ptr::null_mut();}
    if !out_error.is_null(){
        if output(out_error).is_err(){return 1;}
        unsafe{*out_error=ptr::null_mut();}
    }
    let fail=|message:&str|->u32{
        if !out_error.is_null(){unsafe{*out_error=allocated(message.as_bytes(),true).cast();}}
        1
    };
    if !config.is_null(){return fail("DuckDB config ABI not implemented");}
    let bytes=if path.is_null(){&[][..]}else{match unsafe{c_input(path,MAX_PATH)}{
        Ok(b)=>b,Err((_,message))=>return fail(&message),
    }};
    let mut id=0;
    let status=unsafe{rd_open(bytes.as_ptr(),bytes.len(),&mut id)};
    if status!=OK{return fail(&last_error_text().to_string_lossy());}
    unsafe{*out=make_handle(Handle::Database(id));}0
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_close(database:*mut *mut DuckHandle){unsafe{release_handle(database,0)}}
#[no_mangle]
pub unsafe extern "C" fn duckdb_connect(database:*mut DuckHandle,out:*mut *mut DuckHandle)->u32{
    if output(out).is_err(){return 1;}
    unsafe{*out=ptr::null_mut();}
    let Some(id)=(unsafe{handle_id(database,0)})else{return 1;};
    let mut conn=0;
    if unsafe{rd_connect(id,&mut conn)}!=OK{return 1;}
    unsafe{*out=make_handle(Handle::Connection(conn));}0
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_disconnect(connection:*mut *mut DuckHandle){unsafe{release_handle(connection,1)}}

// DuckDB's public C result layout; deprecated fields are not an exported
// physical column buffer. Accessor functions use immutable owned state.
#[repr(C)]
#[derive(Clone,Copy)]
pub struct DuckResult{
    pub deprecated_column_count:u64,
    pub deprecated_row_count:u64,
    pub deprecated_rows_changed:u64,
    pub deprecated_columns:*mut c_void,
    pub deprecated_error_message:*mut c_char,
    pub internal_data:*mut c_void,
}
impl Default for DuckResult{
    fn default()->Self{Self{deprecated_column_count:0,deprecated_row_count:0,deprecated_rows_changed:0,
        deprecated_columns:ptr::null_mut(),deprecated_error_message:ptr::null_mut(),internal_data:ptr::null_mut()}}
}
#[cfg(feature="arrow")]
struct LogicalCursor{
    scan:crate::database::arrow::ArrowSqlScan,
    pending:std::vec::IntoIter<Vec<Value>>,finished:bool,
}
#[cfg(feature="arrow")]
impl LogicalCursor{
    fn new(scan:crate::database::arrow::ArrowSqlScan)->Self{
        Self{scan,pending:Vec::new().into_iter(),finished:false}
    }
    fn next_chunk(&mut self,types:&[T])->Result<Option<DuckDataChunk>,String>{
        if self.finished{return Ok(None);}
        let mut rows=Vec::with_capacity(C_VECTOR_SIZE);
        while rows.len()<C_VECTOR_SIZE{
            rows.extend(self.pending.by_ref().take(C_VECTOR_SIZE-rows.len()));
            if rows.len()==C_VECTOR_SIZE{break;}
            match self.scan.next_logical_batch().map_err(|e|format!("{e:?}"))?{
                Some(batch)=>self.pending=batch.into_iter(),
                None=>{self.finished=true;break;}
            }
        }
        if rows.is_empty(){return Ok(None);}
        DuckDataChunk::from_rows(types,&rows).map(Some).map_err(str::to_owned)
    }
}
struct OwnedResult{
    #[cfg(feature="arrow")]
    stream:Option<Mutex<Option<LogicalCursor>>>,
    rows:Option<Arc<ResultSet>>,types:Arc<Vec<T>>,names:Vec<CString>,error:Option<CString>,
    next_chunk:Mutex<usize>,chunk_error:OnceLock<CString>,
    borrowed_strings:Mutex<BorrowedStrings>,
    statement_kind:Option<crate::sql::StatementKind>,
}
/// The deprecated C accessors expose result-owned, NUL-terminated
/// strings. Box allocations remain stable across cache insertions.
#[derive(Clone,Copy,Default,PartialEq,Eq)]
enum ResultAccess{#[default] Unused,Legacy,Chunk}
#[derive(Default)]
struct BorrowedStrings{
    entries:BTreeMap<(u64,u64),Box<[u8]>>,bytes:usize,
    // These allocations are result-owned and never resized after publication.
    columns:BTreeMap<usize,LegacyColumn>,access:ResultAccess,
}
fn claim_result_access(r:&OwnedResult,access:ResultAccess)->bool{
    let Ok(mut cache)=r.borrowed_strings.lock()else{return false;};
    if cache.access!=ResultAccess::Unused&&cache.access!=access{return false;}
    cache.access=access;true
}
unsafe fn result_state<'a>(r:*const DuckResult)->Option<&'a OwnedResult>{
    if r.is_null()||!r.is_aligned(){return None;}
    let p=unsafe{(*r).internal_data}.cast::<OwnedResult>();
    if p.is_null()||!p.is_aligned(){return None;}
    unsafe{p.as_ref()}
}
fn consume_typed(id:u64)->Outcome<(Arc<ResultSet>,Arc<Vec<T>>)>{
    let mut r=registry().lock().map_err(|_|poisoned())?;
    match r.slots.remove(&id){
        Some(Slot::TypedResult(rows,types))=>Ok((rows,types)),
        Some(other)=>{r.slots.insert(id,other);Err(invalid())}
        None=>Err(invalid()),
    }
}
fn publish_result(out:*mut DuckResult,owned:OwnedResult)->u32{
    let status=u32::from(owned.error.is_some());
    if out.is_null(){return status;}
    let mut result=DuckResult::default();
    result.deprecated_column_count=owned.names.len() as u64;
    if let Some(rows)=&owned.rows{
        match rows.as_ref(){
            ResultSet::Affected(n)=>result.deprecated_rows_changed=*n as u64,
            ResultSet::Rows{columns,rows}=>{
                result.deprecated_column_count=columns.len() as u64;
                result.deprecated_row_count=rows.len() as u64;
            }
        }
    }
    if let Some(e)=&owned.error{result.deprecated_error_message=e.as_ptr() as *mut c_char;}
    result.internal_data=Box::into_raw(Box::new(owned)).cast();
    unsafe{out.write(result);}status
}
fn query_failure(out:*mut DuckResult,message:CString)->u32{
    publish_result(out,OwnedResult{#[cfg(feature="arrow")]stream:None,rows:None,types:Arc::new(Vec::new()),names:Vec::new(),error:Some(message),next_chunk:Mutex::new(0),chunk_error:OnceLock::new(),borrowed_strings:Mutex::new(BorrowedStrings::default()),statement_kind:None})
}
fn query_success(out:*mut DuckResult,id:u64,statement_kind:Option<crate::sql::StatementKind>)->u32{
    match consume_typed(id){
        Ok((rows,types))=>{
            let names=match rows.as_ref(){ResultSet::Rows{columns,..}=>columns.iter().map(|s|cstring(s)).collect(),_=>Vec::new()};
            publish_result(out,OwnedResult{#[cfg(feature="arrow")]stream:None,rows:Some(rows),types,names,error:None,next_chunk:Mutex::new(0),chunk_error:OnceLock::new(),borrowed_strings:Mutex::new(BorrowedStrings::default()),statement_kind})
        }
        Err((_,message))=>query_failure(out,cstring(&message)),
    }
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_query(connection:*mut DuckHandle,query:*const c_char,out:*mut DuckResult)->u32{
    if !out.is_null()&&output(out).is_err(){return 1;}
    if !out.is_null(){unsafe{out.write(DuckResult::default());}}
    let Some(id)=(unsafe{handle_id(connection,1)})else{return query_failure(out,cstring("invalid connection"));};
    let bytes=match unsafe{c_input(query,MAX_SQL)}{Ok(v)=>v,Err((_,s))=>return query_failure(out,cstring(&s))};
    let mut result=0;
    let status=unsafe{rd_execute_typed(id,bytes.as_ptr(),bytes.len(),&mut result)};
    if status!=OK{return query_failure(out,last_error_text());}
    let statement_kind=std::str::from_utf8(bytes).ok().and_then(|sql|crate::sql::last_statement_kind(sql).ok().flatten());
    query_success(out,result,statement_kind)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_result(result:*mut DuckResult){
    if result.is_null()||!result.is_aligned(){return;}
    let old=unsafe{ptr::replace(result,DuckResult::default())};
    if !old.internal_data.is_null(){drop(unsafe{Box::from_raw(old.internal_data.cast::<OwnedResult>())});}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_error(result:*mut DuckResult)->*const c_char{
    unsafe{result_state(result)}.and_then(|r|r.error.as_ref().or_else(||r.chunk_error.get())).map_or(ptr::null(),|s|s.as_ptr())
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_error_type(result:*mut DuckResult)->u32{
    if unsafe{result_state(result)}.is_some_and(|r|r.error.is_some()||r.chunk_error.get().is_some()){17}else{0}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_return_type(result:DuckResult)->u32{
    let Some(r)=(unsafe{result_state(&result)})else{return 0;};
    if r.error.is_some()||r.chunk_error.get().is_some(){return 0;}
    #[cfg(feature="arrow")]
    if r.stream.is_some(){return 3;}
    match r.rows.as_deref(){
        Some(ResultSet::Affected(n)) if *n!=0||r.statement_kind.is_some_and(|k|k.is_mutation())=>1,
        Some(ResultSet::Affected(_))=>2,
        Some(ResultSet::Rows{..})=>3,
        None=>0,
    }
}
fn c_statement_kind(kind:Option<crate::sql::StatementKind>)->u32{
    use crate::sql::StatementKind::*;
    match kind{Some(Select)=>1,Some(Insert)=>2,Some(Update)=>3,Some(Delete)=>5,
        Some(Create)=>7,Some(Alter)=>9,Some(Transaction)=>10,Some(Drop)=>15,Some(Merge)=>30,None=>0}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_statement_type(result:DuckResult)->u32{
    let Some(r)=(unsafe{result_state(&result)})else{return 0;};
    if r.error.is_some()||r.chunk_error.get().is_some(){return 0;}
    c_statement_kind(r.statement_kind)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_column_count(result:*mut DuckResult)->u64{
    unsafe{result_state(result)}.map_or(0,|r|r.names.len() as u64)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_row_count(result:*mut DuckResult)->u64{
    match unsafe{result_state(result)}.and_then(|r|r.rows.as_deref()){
        Some(ResultSet::Rows{rows,..})=>rows.len() as u64,_=>0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_rows_changed(result:*mut DuckResult)->u64{
    match unsafe{result_state(result)}.and_then(|r|r.rows.as_deref()){
        Some(ResultSet::Affected(n))=>*n as u64,_=>0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_column_name(result:*mut DuckResult,column:u64)->*const c_char{
    let Ok(column)=usize::try_from(column)else{return ptr::null();};
    unsafe{result_state(result)}.and_then(|r|r.names.get(column)).map_or(ptr::null(),|s|s.as_ptr())
}
fn type_id(t:T)->u32{
    use T::*;
    match t{
        Boolean=>1,TinyInt=>2,SmallInt=>3,Integer=>4,BigInt=>5,
        UTinyInt=>6,USmallInt=>7,UInteger=>8,UBigInt=>9,
        Float=>10,Double=>11,Timestamp=>12,Date=>13,Time=>14,Interval=>15,
        HugeInt=>16,Varchar=>17,Blob=>18,Decimal(_)=>19,TimestampS=>20,TimestampMs=>21,TimestampNs=>22,
        BigIntList|UBigIntList|TextList|BoolList|FloatList|DoubleList|DecimalList(_)=>24,
        BigIntArray(_)|UBigIntArray(_)|TextArray(_)|BoolArray(_)|FloatArray(_)|DoubleArray(_)|DecimalArray(..)=>33,
        Map(..)=>26,Uuid=>27,BitString=>29,TimeTz=>30,TimestampTz=>31,UHugeInt=>32,
        Nested(bytes)=>match N::decode_schema(bytes){
            Ok(N::Scalar(t))=>type_id(t),Ok(N::Json)=>17,Ok(N::Enum(_))=>23,Ok(N::List(_))=>24,
            Ok(N::Struct(_)|N::Tuple(_))=>25,Ok(N::Map(..))=>26,Ok(N::Union(_))=>28,Ok(N::Array(..))=>33,
            Err(_)=>0,
        },
    }
}
fn scalar_type(id:u32)->Option<T>{
    use T::*;
    Some(match id{
        1=>Boolean,2=>TinyInt,3=>SmallInt,4=>Integer,5=>BigInt,6=>UTinyInt,7=>USmallInt,
        8=>UInteger,9=>UBigInt,10=>Float,11=>Double,12=>Timestamp,13=>Date,14=>Time,15=>Interval,
        16=>HugeInt,17=>Varchar,18=>Blob,20=>TimestampS,21=>TimestampMs,22=>TimestampNs,
        27=>Uuid,29=>BitString,30=>TimeTz,31=>TimestampTz,32=>UHugeInt,_=>return None,
    })
}
unsafe fn logical(p:*mut DuckHandle)->Option<T>{
    match unsafe{handle(p)}?{Handle::Logical(t,_)|Handle::BorrowedLogical(Some(t))=>Some(*t),_=>None}
}
fn logical_handle(t:Option<T>)->*mut DuckHandle{t.map_or(ptr::null_mut(),|t|make_handle(Handle::Logical(t,None)))}
unsafe fn schema(p:*mut DuckHandle)->Option<N>{
    nested::catalog_schema(unsafe{logical(p)}?).ok()
}
fn schema_handle(t:N)->*mut DuckHandle{logical_handle(nested::catalog_type(&t).ok())}
// An owned logical type handle may carry a catalog alias. Native catalog
// registration preserves the structural type, not a new nominal domain.
#[no_mangle]pub unsafe extern "C" fn duckdb_logical_type_get_alias(p:*mut DuckHandle)->*mut c_char{
    match unsafe{handle(p)}{
        Some(Handle::Logical(_,Some(name)))=>allocated(name.as_bytes(),true).cast(),
        _=>ptr::null_mut(),
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_logical_type_set_alias(p:*mut DuckHandle,name:*const c_char){
    if p.is_null()||!p.is_aligned(){return;}
    let inner=unsafe{(*p).internal_ptr}.cast::<Handle>();
    if inner.is_null()||!inner.is_aligned(){return;}
    let Some(Handle::Logical(_,alias))=(unsafe{inner.as_mut()})else{return;};
    if name.is_null(){*alias=None;return;}
    match unsafe{c_input(name,1024)}{
        Ok(bytes)=>match std::str::from_utf8(bytes){
            Ok(name)=>*alias=(!name.is_empty()).then(||name.to_owned()),
            Err(_)=>vector_failure("invalid logical type alias UTF-8"),
        },
        Err((_,s))=>vector_failure(&s),
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_register_logical_type(conn:*mut DuckHandle,p:*mut DuckHandle,info:*mut c_void)->u32{
    u32::from(boundary(||{
        if !info.is_null(){return Err(fault(ERROR,"unsupported create-type metadata"));}
        let id=unsafe{handle_id(conn,1)}.ok_or_else(invalid)?;
        let Some(Handle::Logical(t,Some(name)))=(unsafe{handle(p)})else{return Err(fault(ERROR,"logical type alias required"));};
        let name=name.to_ascii_lowercase();
        let c=connection(id)?;let mut c=c.lock().map_err(|_|poisoned())?;
        c.register_native_type_alias(&name,*t).map_err(db_fault)?;Ok(OK)
    })!=OK)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_column_type(result:*mut DuckResult,col:u64)->u32{
    let Ok(col)=usize::try_from(col)else{return 0;};
    unsafe{result_state(result)}.and_then(|r|r.types.get(col).copied()).map_or(0,type_id)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_column_logical_type(result:*mut DuckResult,col:u64)->*mut DuckHandle{
    let Ok(col)=usize::try_from(col)else{return ptr::null_mut();};
    logical_handle(unsafe{result_state(result)}.and_then(|r|r.types.get(col).copied()))
}
#[no_mangle]
pub extern "C" fn duckdb_create_logical_type(id:u32)->*mut DuckHandle{if id==36{make_handle(Handle::NullLogical)}else{logical_handle(scalar_type(id))}}
#[no_mangle]
pub extern "C" fn duckdb_create_decimal_type(width:u8,scale:u8)->*mut DuckHandle{
    logical_handle(crate::numeric::DecimalType::new(width,scale).ok().map(T::Decimal))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_get_type_id(p:*mut DuckHandle)->u32{match unsafe{handle(p)}{Some(Handle::NullLogical|Handle::BorrowedLogical(None))=>36,_=>unsafe{logical(p)}.map_or(0,type_id)}}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_logical_type(p:*mut *mut DuckHandle){unsafe{release_handle(p,3)}}
#[no_mangle]
pub unsafe extern "C" fn duckdb_decimal_width(p:*mut DuckHandle)->u8{
    match unsafe{logical(p)}{Some(T::Decimal(d))=>d.width(),_=>0}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_decimal_scale(p:*mut DuckHandle)->u8{
    match unsafe{logical(p)}{Some(T::Decimal(d))=>d.scale(),_=>0}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_decimal_internal_type(p:*mut DuckHandle)->u32{
    match unsafe{duckdb_decimal_width(p)}{1..=4=>3,5..=9=>4,10..=18=>5,19..=38=>16,_=>0}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_create_list_type(p:*mut DuckHandle)->*mut DuckHandle{
    unsafe{schema(p)}.map_or(ptr::null_mut(),|t|schema_handle(N::List(Box::new(t))))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_create_array_type(p:*mut DuckHandle,size:u64)->*mut DuckHandle{
    let Ok(size)=u32::try_from(size)else{return ptr::null_mut();};
    unsafe{schema(p)}.map_or(ptr::null_mut(),|t|schema_handle(N::Array(Box::new(t),size)))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_create_map_type(k:*mut DuckHandle,v:*mut DuckHandle)->*mut DuckHandle{
    match (unsafe{schema(k)},unsafe{schema(v)}){
        (Some(k),Some(v))=>schema_handle(N::Map(Box::new(k),Box::new(v))),_=>ptr::null_mut(),
    }
}
unsafe fn named_fields(types:*const *mut DuckHandle,names:*const *const c_char,n:u64)->Option<Vec<nested::Field>>{
    let n=usize::try_from(n).ok()?;
    if n==0||n>nested::MAX_FIELDS||types.is_null()||names.is_null()||!types.is_aligned()||!names.is_aligned(){return None;}
    let mut fields=Vec::with_capacity(n);
    for i in 0..n{
        let ty=unsafe{schema(*types.add(i))}?;
        let name=unsafe{c_input(*names.add(i),nested::MAX_NAME_BYTES)}.ok()?;
        fields.push(nested::Field{name:std::str::from_utf8(name).ok()?.into(),ty});
    }
    Some(fields)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_create_struct_type(types:*const *mut DuckHandle,names:*const *const c_char,n:u64)->*mut DuckHandle{
    unsafe{named_fields(types,names,n)}.map_or(ptr::null_mut(),|v|schema_handle(N::Struct(v)))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_create_union_type(types:*const *mut DuckHandle,names:*const *const c_char,n:u64)->*mut DuckHandle{
    unsafe{named_fields(types,names,n)}.map_or(ptr::null_mut(),|v|schema_handle(N::Union(v)))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_create_enum_type(names:*const *const c_char,n:u64)->*mut DuckHandle{
    let Ok(n)=usize::try_from(n)else{return ptr::null_mut();};
    if n==0||n>nested::MAX_ELEMENTS||names.is_null()||!names.is_aligned(){return ptr::null_mut();}
    let mut labels=Vec::with_capacity(n);
    for i in 0..n{
        let Ok(name)=(unsafe{c_input(*names.add(i),nested::MAX_ENCODED_BYTES)})else{return ptr::null_mut();};
        let Ok(name)=std::str::from_utf8(name)else{return ptr::null_mut();};
        labels.push(name.into());
    }
    schema_handle(N::Enum(labels))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_enum_dictionary_size(p:*mut DuckHandle)->u32{
    match unsafe{schema(p)}{Some(N::Enum(v))=>v.len() as u32,_=>0}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_enum_internal_type(p:*mut DuckHandle)->u32{
    match unsafe{duckdb_enum_dictionary_size(p)}{0=>0,1..=256=>6,257..=65536=>7,_=>8}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_enum_dictionary_value(p:*mut DuckHandle,i:u64)->*mut c_char{
    let Ok(i)=usize::try_from(i)else{return ptr::null_mut();};
    match unsafe{schema(p)}{Some(N::Enum(v))=>v.get(i).map_or(ptr::null_mut(),|s|allocated(s.as_bytes(),true).cast()),_=>ptr::null_mut()}
}
macro_rules! child_type{
    ($name:ident,$pattern:pat=>$value:expr)=>{
        #[no_mangle]pub unsafe extern "C" fn $name(p:*mut DuckHandle)->*mut DuckHandle{
            match unsafe{schema(p)}{Some($pattern)=>schema_handle($value),_=>ptr::null_mut()}
        }
    };
}
child_type!(duckdb_list_type_child_type,N::List(t)=>*t);
child_type!(duckdb_array_type_child_type,N::Array(t,_)=>*t);
child_type!(duckdb_map_type_key_type,N::Map(k,_)=>*k);
child_type!(duckdb_map_type_value_type,N::Map(_,v)=>*v);
#[no_mangle]
pub unsafe extern "C" fn duckdb_array_type_array_size(p:*mut DuckHandle)->u64{
    match unsafe{schema(p)}{Some(N::Array(_,n))=>n as u64,_=>0}
}
macro_rules! named_accessors{
    ($count:ident,$name:ident,$child:ident,$variant:path)=>{
        #[no_mangle]pub unsafe extern "C" fn $count(p:*mut DuckHandle)->u64{
            match unsafe{schema(p)}{Some($variant(v))=>v.len() as u64,_=>0}
        }
        #[no_mangle]pub unsafe extern "C" fn $name(p:*mut DuckHandle,i:u64)->*mut c_char{
            let Ok(i)=usize::try_from(i)else{return ptr::null_mut();};
            match unsafe{schema(p)}{Some($variant(v))=>v.get(i).map_or(ptr::null_mut(),|f|allocated(f.name.as_bytes(),true).cast()),_=>ptr::null_mut()}
        }
        #[no_mangle]pub unsafe extern "C" fn $child(p:*mut DuckHandle,i:u64)->*mut DuckHandle{
            let Ok(i)=usize::try_from(i)else{return ptr::null_mut();};
            match unsafe{schema(p)}{Some($variant(v))=>v.into_iter().nth(i).map_or(ptr::null_mut(),|f|schema_handle(f.ty)),_=>ptr::null_mut()}
        }
    };
}
named_accessors!(duckdb_struct_type_child_count,duckdb_struct_type_child_name,duckdb_struct_type_child_type,N::Struct);
named_accessors!(duckdb_union_type_member_count,duckdb_union_type_member_name,duckdb_union_type_member_type,N::Union);

// Prepared statements use native typed bindings; no SQL interpolation.
#[no_mangle]
pub unsafe extern "C" fn duckdb_prepare(connection:*mut DuckHandle,sql:*const c_char,out:*mut *mut DuckHandle)->u32{
    if output(out).is_err(){return 1;}
    unsafe{*out=ptr::null_mut();}
    let Some(id)=(unsafe{handle_id(connection,1)})else{return 1;};
    let bytes=match unsafe{c_input(sql,MAX_SQL)}{Ok(v)=>v,Err((_,message))=>{
        unsafe{*out=make_handle(Handle::Prepared(0,Some(cstring(&message))));}return 1;
    }};
    let mut stmt=0;
    let status=unsafe{rd_prepare(id,bytes.as_ptr(),bytes.len(),&mut stmt)};
    let error=if status==OK{None}else{Some(last_error_text())};
    unsafe{*out=make_handle(Handle::Prepared(stmt,error));}
    u32::from(status!=OK)
}
/// Extraction owns immutable native templates; destroying the source
/// batch cannot invalidate a separately prepared registry handle.
/// Catalog and parameter-dependent binding remains deferred to execution.
pub struct DuckExtracted{statements:Vec<crate::database::PreparedSql>,error:Option<CString>}
#[no_mangle]
pub unsafe extern "C" fn duckdb_extract_statements(conn:*mut DuckHandle,query:*const c_char,out:*mut *mut DuckExtracted)->u64{
    if output(out).is_err(){return 0;}
    unsafe{*out=ptr::null_mut();}
    if conn.is_null()||query.is_null(){return 0;}
    let result=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||->Outcome<Vec<crate::database::PreparedSql>>{
        let id=unsafe{handle_id(conn,1)}.ok_or_else(invalid)?;connection(id)?;
        let bytes=unsafe{c_input(query,MAX_SQL)}?;
        let text=std::str::from_utf8(bytes).map_err(|_|argument("SQL must be UTF-8"))?;
        let mut batch=crate::sql::SqlBatch::new(text);let mut statements=Vec::new();
        while let Some(sql)=batch.next().map_err(|e|fault(ERROR,e))?{
            if statements.len()>=4096{return Err(argument("extracted statement count limit"));}
            let template=crate::database::PreparedSql::new(sql).map_err(|e|fault(ERROR,e))?;
            statements.push(template);
        }
        Ok(statements)
    }));
    let extracted=match result{
        Ok(Ok(statements))=>DuckExtracted{statements,error:None},
        Ok(Err((_,message)))=>DuckExtracted{statements:Vec::new(),error:Some(cstring(&message))},
        Err(_)=>DuckExtracted{statements:Vec::new(),error:Some(cstring("native extraction panicked"))},
    };
    let n=extracted.statements.len() as u64;
    unsafe{*out=Box::into_raw(Box::new(extracted));}n
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_extract_statements_error(p:*mut DuckExtracted)->*const c_char{
    unsafe{p.as_ref()}.and_then(|p|p.error.as_ref()).map_or(ptr::null(),|e|e.as_ptr())
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_extracted(p:*mut *mut DuckExtracted){
    if output(p).is_err(){return;}
    let raw=unsafe{ptr::replace(p,ptr::null_mut())};
    if !raw.is_null(){drop(unsafe{Box::from_raw(raw)});}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_prepare_extracted_statement(conn:*mut DuckHandle,source:*mut DuckExtracted,index:u64,out:*mut *mut DuckHandle)->u32{
    if output(out).is_err(){return 1;}unsafe{*out=ptr::null_mut();}
    let result=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||->Outcome<u64>{
        let id=unsafe{handle_id(conn,1)}.ok_or_else(invalid)?;
        let source=unsafe{source.as_ref()}.ok_or_else(invalid)?;
        let i=usize::try_from(index).map_err(|_|argument("invalid extracted index"))?;
        let template=source.statements.get(i).ok_or_else(||argument("extracted statement index out of range"))?;
        prepared::register_template(id,template.clone())
    }));
    let (id,error)=match result{Ok(Ok(id))=>(id,None),Ok(Err((_,e)))=>(0,Some(cstring(&e))),Err(_)=>(0,Some(cstring("native prepare panicked")))};
    let status=u32::from(error.is_some());unsafe{*out=make_handle(Handle::Prepared(id,error));}status
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_prepared_statement_type(p:*mut DuckHandle)->u32{
    c_statement_kind(unsafe{handle_id(p,2)}.and_then(|id|prepared::statement_kind(id).ok()))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_prepare(p:*mut *mut DuckHandle){unsafe{release_handle(p,2)}}
#[no_mangle]
pub unsafe extern "C" fn duckdb_prepare_error(p:*mut DuckHandle)->*const c_char{
    match unsafe{handle(p)}{Some(Handle::Prepared(_,Some(s)))=>s.as_ptr(),_=>ptr::null()}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_nparams(p:*mut DuckHandle)->u64{
    let Some(id)=(unsafe{handle_id(p,2)})else{return 0;};
    let mut n=0;if unsafe{rd_parameter_count(id,&mut n)}==OK{n as u64}else{0}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_parameter_name(p:*mut DuckHandle,i:u64)->*const c_char{
    let (Some(id),Ok(i))=(unsafe{handle_id(p,2)},usize::try_from(i))else{return ptr::null();};
    let mut n=0;
    if unsafe{rd_parameter_name(id,i,ptr::null_mut(),0,&mut n)}!=OK{return ptr::null();}
    let mut bytes=vec![0;n];
    if unsafe{rd_parameter_name(id,i,bytes.as_mut_ptr(),bytes.len(),&mut n)}!=OK{return ptr::null();}
    allocated(&bytes,true).cast()
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_clear_bindings(p:*mut DuckHandle)->u32{
    unsafe{handle_id(p,2)}.map_or(1,|id|u32::from(rd_clear_bindings(id)!=OK))
}
// This native metadata path reports the bound domain, not a speculative
// catalog-derived type for an unresolved parameter.
#[no_mangle]
pub unsafe extern "C" fn duckdb_param_type(p:*mut DuckHandle,index:u64)->u32{
    let (Some(id),Ok(i))=(unsafe{handle_id(p,2)},usize::try_from(index))else{return 0;};
    prepared::bound_parameter_type(id,i).ok().flatten().map_or(0,type_id)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_param_logical_type(p:*mut DuckHandle,index:u64)->*mut DuckHandle{
    let (Some(id),Ok(i))=(unsafe{handle_id(p,2)},usize::try_from(index))else{return ptr::null_mut();};
    logical_handle(prepared::bound_parameter_type(id,i).ok().flatten())
}
unsafe fn bind_bytes_typed(p:*mut DuckHandle,index:u64,kind:u32,bytes:&[u8],ty:Option<T>)->u32{
    let (Some(id),Ok(i))=(unsafe{handle_id(p,2)},usize::try_from(index))else{return 1;};
    u32::from(unsafe{prepared::bind_with_type(id,i,kind,bytes.as_ptr(),bytes.len(),ty)}!=OK)
}
unsafe fn bind_bytes(p:*mut DuckHandle,index:u64,kind:u32,bytes:&[u8])->u32{
    unsafe{bind_bytes_typed(p,index,kind,bytes,None)}
}
macro_rules! integer_bind{
    ($name:ident,$type:ty,$wide:ty,$kind:expr,$domain:ident)=>{
        #[no_mangle]pub unsafe extern "C" fn $name(p:*mut DuckHandle,i:u64,value:$type)->u32{
            unsafe{bind_bytes_typed(p,i,$kind,&(value as $wide).to_le_bytes(),Some(T::$domain))}
        }
    };
}
integer_bind!(duckdb_bind_int8,i8,i128,1,TinyInt);
integer_bind!(duckdb_bind_int16,i16,i128,1,SmallInt);
integer_bind!(duckdb_bind_int32,i32,i128,1,Integer);
integer_bind!(duckdb_bind_int64,i64,i128,1,BigInt);
integer_bind!(duckdb_bind_uint8,u8,u128,2,UTinyInt);
integer_bind!(duckdb_bind_uint16,u16,u128,2,USmallInt);
integer_bind!(duckdb_bind_uint32,u32,u128,2,UInteger);
integer_bind!(duckdb_bind_uint64,u64,u128,2,UBigInt);
#[repr(C)]
#[derive(Clone,Copy,Default)]
pub struct DuckHugeInt{pub lower:u64,pub upper:i64}
#[repr(C)]
#[derive(Clone,Copy,Default)]
pub struct DuckUHugeInt{pub lower:u64,pub upper:u64}
#[repr(C)]
#[derive(Clone,Copy,Default)]
pub struct DuckDecimal{pub width:u8,pub scale:u8,pub value:DuckHugeInt}
fn signed(v:DuckHugeInt)->i128{((v.upper as i128)<<64)|(v.lower as i128)}
fn unsigned(v:DuckUHugeInt)->u128{((v.upper as u128)<<64)|(v.lower as u128)}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_hugeint(p:*mut DuckHandle,i:u64,v:DuckHugeInt)->u32{
    unsafe{bind_bytes_typed(p,i,1,&signed(v).to_le_bytes(),Some(T::HugeInt))}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_uhugeint(p:*mut DuckHandle,i:u64,v:DuckUHugeInt)->u32{
    unsafe{bind_bytes_typed(p,i,2,&unsigned(v).to_le_bytes(),Some(T::UHugeInt))}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_decimal(p:*mut DuckHandle,i:u64,v:DuckDecimal)->u32{
    let mut bytes=[0;18];bytes[0]=v.width;bytes[1]=v.scale;bytes[2..].copy_from_slice(&signed(v.value).to_le_bytes());
    unsafe{bind_bytes(p,i,6,&bytes)}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_boolean(p:*mut DuckHandle,i:u64,v:bool)->u32{
    unsafe{bind_bytes(p,i,4,&[u8::from(v)])}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_double(p:*mut DuckHandle,i:u64,v:f64)->u32{
    unsafe{bind_bytes(p,i,5,&v.to_le_bytes())}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_float(p:*mut DuckHandle,i:u64,v:f32)->u32{
    unsafe{bind_bytes_typed(p,i,5,&(v as f64).to_le_bytes(),Some(T::Float))}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_null(p:*mut DuckHandle,i:u64)->u32{unsafe{bind_bytes(p,i,0,&[])}}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_varchar(p:*mut DuckHandle,i:u64,v:*const c_char)->u32{
    let Ok(bytes)=(unsafe{c_input(v,1024*1024)})else{return 1;};
    unsafe{bind_bytes(p,i,26,bytes)}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_varchar_length(p:*mut DuckHandle,i:u64,v:*const c_char,len:u64)->u32{
    let Ok(len)=usize::try_from(len)else{return 1;};
    if len>1024*1024||v.is_null(){return 1;}
    unsafe{bind_bytes(p,i,26,std::slice::from_raw_parts(v.cast(),len))}
}
// Public v2.0.1 C structures, not the native storage representation.
#[repr(C)]
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DuckDate{pub days:i32}
#[repr(C)]
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DuckTime{pub micros:i64}
#[repr(C)]
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DuckTimestamp{pub micros:i64}
#[repr(C)]
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DuckInterval{pub months:i32,pub days:i32,pub micros:i64}

// Upstream reserves -MAX for negative infinity; the native engine
// uses MIN. Translate explicitly and reject the unrepresentable
// finite native coordinate rather than reinterpreting it as infinity.
fn import_date(n:i32)->Option<i32>{match n{i32::MIN=>None,n if n== -i32::MAX=>Some(i32::MIN),_=>Some(n)}}
fn export_date(n:i32)->Option<i32>{match n{i32::MIN=>Some(-i32::MAX),n if n== -i32::MAX=>None,_=>Some(n)}}
fn import_timestamp(n:i64)->Option<i64>{match n{i64::MIN=>None,n if n== -i64::MAX=>Some(i64::MIN),_=>Some(n)}}
fn export_timestamp(n:i64)->Option<i64>{match n{i64::MIN=>Some(-i64::MAX),n if n== -i64::MAX=>None,_=>Some(n)}}
unsafe fn bind_typed_text(p:*mut DuckHandle,i:u64,t:T,text:String)->u32{
    let mut packet=Vec::with_capacity(text.len()+1);packet.push(t.tag());packet.extend_from_slice(text.as_bytes());
    unsafe{bind_bytes(p,i,100,&packet)}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_date(p:*mut DuckHandle,i:u64,v:DuckDate)->u32{
    let Some(days)=import_date(v.days)else{return 1;};
    unsafe{bind_typed_text(p,i,T::Date,crate::temporal::format_date(days))}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_time(p:*mut DuckHandle,i:u64,v:DuckTime)->u32{
    if !(0..=crate::temporal::MICROS_PER_DAY).contains(&v.micros){return 1;}
    unsafe{bind_typed_text(p,i,T::Time,crate::temporal::format_time(v.micros))}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_timestamp(p:*mut DuckHandle,i:u64,v:DuckTimestamp)->u32{
    let Some(n)=import_timestamp(v.micros)else{return 1;};
    unsafe{bind_typed_text(p,i,T::Timestamp,crate::temporal::format_timestamp(n))}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_timestamp_tz(p:*mut DuckHandle,i:u64,v:DuckTimestamp)->u32{
    let Some(n)=import_timestamp(v.micros)else{return 1;};
    unsafe{bind_typed_text(p,i,T::TimestampTz,crate::temporal::format_timestamp_tz(n))}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_interval(p:*mut DuckHandle,i:u64,v:DuckInterval)->u32{
    let n=crate::temporal::Interval{months:v.months,days:v.days,micros:v.micros};
    unsafe{bind_typed_text(p,i,T::Interval,n.format())}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_blob(p:*mut DuckHandle,i:u64,data:*const c_void,len:u64)->u32{
    let Ok(len)=usize::try_from(len)else{return 1;};
    if len>512*1024||(len!=0&&data.is_null()){return 1;}
    let bytes=if len==0{&[][..]}else{unsafe{std::slice::from_raw_parts(data.cast::<u8>(),len)}};
    unsafe{bind_bytes(p,i,16,bytes)}
}
#[no_mangle]
pub extern "C" fn duckdb_is_finite_date(v:DuckDate)->bool{v.days!=i32::MAX&&v.days!= -i32::MAX}
#[no_mangle]
pub extern "C" fn duckdb_is_finite_timestamp(v:DuckTimestamp)->bool{v.micros!=i64::MAX&&v.micros!= -i64::MAX}
#[repr(C)]
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DuckDateParts{pub year:i32,pub month:i8,pub day:i8}
#[repr(C)]
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DuckTimeParts{pub hour:i8,pub min:i8,pub sec:i8,pub micros:i32}
#[repr(C)]
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DuckTimestampParts{pub date:DuckDateParts,pub time:DuckTimeParts}

fn date_parts(days:i32)->Option<DuckDateParts>{
    if matches!(days,i32::MIN|i32::MAX){return None;}
    let text=crate::temporal::format_date(days);
    let (text,bc)=text.strip_suffix(" (BC)").map_or((text.as_str(),false),|t|(t,true));
    let mut fields=text.split('-');
    let year=fields.next()?.parse::<i32>().ok()?;
    Some(DuckDateParts{year:if bc{1-year}else{year},month:fields.next()?.parse().ok()?,day:fields.next()?.parse().ok()?})
}
fn date_from_parts(d:DuckDateParts)->Option<i32>{
    if !(1..=12).contains(&d.month)||!(1..=31).contains(&d.day){return None;}
    let text=if d.year<=0{format!("{:04}-{:02}-{:02} (BC)",1i64-i64::from(d.year),d.month,d.day)}
        else{format!("{:04}-{:02}-{:02}",d.year,d.month,d.day)};
    crate::temporal::parse_date(&text).ok()
}
fn time_parts(n:i64)->Option<DuckTimeParts>{
    checked_time(n)?;
    let seconds=n/1_000_000;
    Some(DuckTimeParts{hour:(seconds/3600) as i8,min:(seconds/60%60) as i8,sec:(seconds%60) as i8,micros:(n%1_000_000) as i32})
}
fn time_from_parts(t:DuckTimeParts)->Option<i64>{
    if !(0..=24).contains(&t.hour)||!(0..60).contains(&t.min)||!(0..60).contains(&t.sec)||!(0..1_000_000).contains(&t.micros){return None;}
    checked_time(((i64::from(t.hour)*60+i64::from(t.min))*60+i64::from(t.sec))*1_000_000+i64::from(t.micros))
}
#[no_mangle]pub extern "C" fn duckdb_from_date(v:DuckDate)->DuckDateParts{
    import_date(v.days).and_then(date_parts).unwrap_or_default()
}
#[no_mangle]pub extern "C" fn duckdb_to_date(v:DuckDateParts)->DuckDate{
    DuckDate{days:date_from_parts(v).and_then(export_date).unwrap_or_default()}
}
#[no_mangle]pub extern "C" fn duckdb_from_time(v:DuckTime)->DuckTimeParts{
    time_parts(v.micros).unwrap_or_default()
}
#[no_mangle]pub extern "C" fn duckdb_to_time(v:DuckTimeParts)->DuckTime{
    DuckTime{micros:time_from_parts(v).unwrap_or_default()}
}
#[no_mangle]pub extern "C" fn duckdb_from_timestamp(v:DuckTimestamp)->DuckTimestampParts{
    let Some(n)=import_timestamp(v.micros).filter(|n|!matches!(*n,i64::MIN|i64::MAX))else{return DuckTimestampParts::default();};
    let Some(date)=i32::try_from(n.div_euclid(crate::temporal::MICROS_PER_DAY)).ok().and_then(date_parts)else{return DuckTimestampParts::default();};
    let Some(time)=time_parts(n.rem_euclid(crate::temporal::MICROS_PER_DAY))else{return DuckTimestampParts::default();};
    DuckTimestampParts{date,time}
}
#[no_mangle]pub extern "C" fn duckdb_to_timestamp(v:DuckTimestampParts)->DuckTimestamp{
    let n=date_from_parts(v.date).zip(time_from_parts(v.time))
        .and_then(|(d,t)|i64::try_from(i128::from(d)*i128::from(crate::temporal::MICROS_PER_DAY)+i128::from(t)).ok())
        .filter(|n|!matches!(*n,i64::MIN|i64::MAX)).and_then(export_timestamp);
    DuckTimestamp{micros:n.unwrap_or_default()}
}
// The upstream TIME_TZ physical word is local micros in the high
// 40 bits and reverse-biased offset seconds in the low 24 bits.
// The native ordered coordinate is mixed-radix and is never exposed.
#[repr(C)]
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DuckTimeTz{pub bits:u64}
#[repr(C)]
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DuckTimeTzParts{pub time:DuckTimeParts,pub offset:i32}
const C_TZ_MAX_OFFSET:i64=16*60*60-1;
fn pack_time_tz(local:i64,offset:i64)->Option<DuckTimeTz>{
    checked_time(local)?;
    if !(-C_TZ_MAX_OFFSET..=C_TZ_MAX_OFFSET).contains(&offset){return None;}
    Some(DuckTimeTz{bits:((local as u64)<<24)|((C_TZ_MAX_OFFSET-offset) as u64)})
}
fn unpack_time_tz(v:DuckTimeTz)->Option<(i64,i64)>{
    let local=(v.bits>>24) as i64;
    let offset=C_TZ_MAX_OFFSET-(v.bits&0xff_ffff) as i64;
    checked_time(local)?;
    if !(-C_TZ_MAX_OFFSET..=C_TZ_MAX_OFFSET).contains(&offset){return None;}
    Some((local,offset))
}
fn import_time_tz(v:DuckTimeTz)->Option<i64>{
    let (local,offset)=unpack_time_tz(v)?;
    crate::temporal::encode_time_tz(local,offset).ok()
}
fn export_time_tz(n:i64)->Option<DuckTimeTz>{
    let (local,offset)=crate::temporal::decode_time_tz(n)?;
    pack_time_tz(local,offset)
}
#[no_mangle]pub extern "C" fn duckdb_create_time_tz(micros:i64,offset:i32)->DuckTimeTz{
    pack_time_tz(micros,i64::from(offset)).unwrap_or_default()
}
#[no_mangle]pub extern "C" fn duckdb_from_time_tz(v:DuckTimeTz)->DuckTimeTzParts{
    unpack_time_tz(v).and_then(|(local,offset)|Some(DuckTimeTzParts{time:time_parts(local)?,offset:offset as i32})).unwrap_or_default()
}
#[no_mangle]pub extern "C" fn duckdb_create_time_tz_value(v:DuckTimeTz)->*mut DuckValue{
    let Some(n)=import_time_tz(v)else{return ptr::null_mut();};
    make_value(Some(T::TimeTz),Value::TimeTz(n))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_time_tz(v:*mut DuckValue)->DuckTimeTz{
    match unsafe{owned_value(v)}.map(|v|&v.value){
        Some(Value::TimeTz(n))=>export_time_tz(*n).unwrap_or_default(),_=>DuckTimeTz::default(),
    }
}
#[no_mangle]pub extern "C" fn duckdb_is_finite_timestamp_s(v:DuckTimestampS)->bool{duckdb_is_finite_timestamp(DuckTimestamp{micros:v.seconds})}
#[no_mangle]pub extern "C" fn duckdb_is_finite_timestamp_ms(v:DuckTimestampMs)->bool{duckdb_is_finite_timestamp(DuckTimestamp{micros:v.millis})}
#[no_mangle]pub extern "C" fn duckdb_is_finite_timestamp_ns(v:DuckTimestampNs)->bool{duckdb_is_finite_timestamp(DuckTimestamp{micros:v.nanos})}

#[no_mangle]
pub unsafe extern "C" fn duckdb_execute_prepared(p:*mut DuckHandle,out:*mut DuckResult)->u32{
    if !out.is_null()&&output(out).is_err(){return 1;}
    if !out.is_null(){unsafe{out.write(DuckResult::default());}}
    let Some(id)=(unsafe{handle_id(p,2)})else{return query_failure(out,cstring("invalid prepared statement"));};
    let mut result=0;
    let statement_kind=prepared::statement_kind(id).ok();
    if unsafe{rd_execute_prepared_typed(id,&mut result)}!=OK{return query_failure(out,last_error_text());}
    query_success(out,result,statement_kind)
}
#[cfg(feature="arrow")]
fn publish_stream(out:*mut DuckResult,scan:crate::database::arrow::ArrowSqlScan,kind:Option<crate::sql::StatementKind>)->u32{
    let (columns,types)=scan.logical_schema();
    let names=columns.iter().map(|s|cstring(s)).collect();let types=Arc::new(types.to_vec());
    publish_result(out,OwnedResult{stream:Some(Mutex::new(Some(LogicalCursor::new(scan)))),rows:None,
        types,names,error:None,next_chunk:Mutex::new(0),chunk_error:OnceLock::new(),
        borrowed_strings:Mutex::new(BorrowedStrings::default()),statement_kind:kind})
}
/// Direct prepared streaming. Non-SELECT statements retain the normal
/// materialized execution contract. Unsupported SELECT plans report an
/// explicit error instead of executing a query twice.
#[no_mangle]
pub unsafe extern "C" fn duckdb_execute_prepared_streaming(p:*mut DuckHandle,out:*mut DuckResult)->u32{
    #[cfg(not(feature="arrow"))]{unsafe{duckdb_execute_prepared(p,out)}}
    #[cfg(feature="arrow")]{
        if !out.is_null()&&output(out).is_err(){return 1;}
        if !out.is_null(){unsafe{out.write(DuckResult::default());}}
        let Some(id)=(unsafe{handle_id(p,2)})else{return query_failure(out,cstring("invalid prepared statement"));};
        let kind=match prepared::statement_kind(id){Ok(k)=>k,Err((_,e))=>return query_failure(out,cstring(&e))};
        if kind!=crate::sql::StatementKind::Select{return unsafe{duckdb_execute_prepared(p,out)};}
        let result=catch_unwind(AssertUnwindSafe(||->Outcome<crate::database::arrow::ArrowSqlScan>{
            let (id,template,values)=prepared::pending_snapshot(id)?;
            let conn=connection(id)?;let mut c=conn.lock().map_err(|_|poisoned())?;
            c.query_prepared_arrow_stream(&template,&values).map_err(db_fault)
        }));
        match result{
            Ok(Ok(scan))=>publish_stream(out,scan,Some(kind)),
            Ok(Err((_,e)))=>query_failure(out,cstring(&e)),
            Err(_)=>query_failure(out,cstring("native streaming operation panicked")),
        }
    }
}
unsafe fn cell_value<'a>(result:*mut DuckResult,col:u64,row:u64)->Option<&'a Value>{
    let (Ok(col),Ok(row))=(usize::try_from(col),usize::try_from(row))else{return None;};
    let state=unsafe{result_state(result)}?;
    let ResultSet::Rows{rows,..}=state.rows.as_deref()?else{return None;};
    let value=rows.get(row)?.get(col)?;
    if !claim_result_access(state,ResultAccess::Legacy){return None;}
    Some(value)
}
fn integer(v:&Value)->Option<i128>{
    match v{
        Value::Integer(v)=>Some(*v),Value::Unsigned(v)|Value::Count(v)=>i128::try_from(*v).ok(),
        Value::Boolean(v)=>Some(i128::from(*v as u8)),Value::Text(s)=>s.parse().ok(),
        _=>None,
    }
}
fn positive(v:&Value)->Option<u128>{
    match v{Value::Unsigned(v)|Value::Count(v)=>Some(*v),_=>u128::try_from(integer(v)?).ok()}
}
fn double(v:&Value)->Option<f64>{
    match v{
        Value::Float(_)=>v.as_float(),Value::Decimal(d)=>d.to_string().parse().ok(),
        Value::Integer(v)=>Some(*v as f64),Value::Unsigned(v)|Value::Count(v)=>Some(*v as f64),
        Value::Boolean(v)=>Some(u8::from(*v) as f64),Value::Text(s)=>s.parse().ok(),_=>None,
    }
}
macro_rules! integer_value{
    ($name:ident,$ty:ty,$convert:ident)=>{
        #[no_mangle]pub unsafe extern "C" fn $name(result:*mut DuckResult,col:u64,row:u64)->$ty{
            unsafe{cell_value(result,col,row)}.and_then($convert).and_then(|v|<$ty>::try_from(v).ok()).unwrap_or(0)
        }
    };
}
integer_value!(duckdb_value_int8,i8,integer);
integer_value!(duckdb_value_int16,i16,integer);
integer_value!(duckdb_value_int32,i32,integer);
integer_value!(duckdb_value_int64,i64,integer);
integer_value!(duckdb_value_uint8,u8,positive);
integer_value!(duckdb_value_uint16,u16,positive);
integer_value!(duckdb_value_uint32,u32,positive);
integer_value!(duckdb_value_uint64,u64,positive);
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_date(result:*mut DuckResult,col:u64,row:u64)->DuckDate{
    let n=match unsafe{cell_value(result,col,row)}{
        Some(Value::Date(n))=>Some(*n),
        Some(Value::Text(s))=>crate::temporal::parse_date(s).ok(),
        Some(Value::Timestamp(n)|Value::TimestampTz(n))=>Some(crate::temporal::timestamp_to_date(*n)),
        _=>None,
    };
    DuckDate{days:n.and_then(export_date).unwrap_or(0)}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_time(result:*mut DuckResult,col:u64,row:u64)->DuckTime{
    let n=match unsafe{cell_value(result,col,row)}{
        Some(Value::Time(n))=>Some(*n),
        Some(Value::Text(s))=>crate::temporal::parse_time(s).ok(),
        Some(Value::Timestamp(n)|Value::TimestampTz(n)) if !matches!(*n,i64::MIN|i64::MAX)=>Some(n.rem_euclid(crate::temporal::MICROS_PER_DAY)),
        _=>None,
    };
    DuckTime{micros:n.unwrap_or(0)}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_timestamp(result:*mut DuckResult,col:u64,row:u64)->DuckTimestamp{
    let n=match unsafe{cell_value(result,col,row)}{
        Some(Value::Timestamp(n)|Value::TimestampTz(n))=>Some(*n),
        Some(Value::Date(n))=>crate::temporal::date_to_timestamp(*n).ok(),
        Some(Value::TimestampS(n))=>crate::temporal::cast_coordinate(T::TimestampS,T::Timestamp,*n).ok(),
        Some(Value::TimestampMs(n))=>crate::temporal::cast_coordinate(T::TimestampMs,T::Timestamp,*n).ok(),
        Some(Value::TimestampNs(n))=>crate::temporal::cast_coordinate(T::TimestampNs,T::Timestamp,*n).ok(),
        Some(Value::Text(s))=>crate::temporal::parse_timestamp(s).ok(),
        _=>None,
    };
    DuckTimestamp{micros:n.and_then(export_timestamp).unwrap_or(0)}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_interval(result:*mut DuckResult,col:u64,row:u64)->DuckInterval{
    let v=match unsafe{cell_value(result,col,row)}{
        Some(Value::Interval(v))=>Some(*v),
        Some(Value::Text(s))=>crate::temporal::Interval::parse(s).ok(),
        _=>None,
    };
    v.map_or_else(DuckInterval::default,|v|DuckInterval{months:v.months,days:v.days,micros:v.micros})
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_decimal(result:*mut DuckResult,col:u64,row:u64)->DuckDecimal{
    let Some(Value::Decimal(d))=(unsafe{cell_value(result,col,row)})else{return DuckDecimal::default();};
    let n=d.coefficient();DuckDecimal{width:d.ty().width(),scale:d.ty().scale(),value:DuckHugeInt{lower:n as u64,upper:(n>>64) as i64}}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_is_streaming(result:DuckResult)->bool{
    #[cfg(feature="arrow")]{return unsafe{result_state(&result)}.is_some_and(|r|r.stream.is_some());}
    #[cfg(not(feature="arrow"))]{let _=result;false}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_is_null(result:*mut DuckResult,col:u64,row:u64)->bool{
    unsafe{cell_value(result,col,row)}.map_or(true,|v|matches!(v,Value::Null))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_boolean(result:*mut DuckResult,col:u64,row:u64)->bool{
    unsafe{cell_value(result,col,row)}.and_then(double).is_some_and(|n|n!=0.0&&!n.is_nan())
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_double(result:*mut DuckResult,col:u64,row:u64)->f64{
    unsafe{cell_value(result,col,row)}.and_then(double).unwrap_or(0.0)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_float(result:*mut DuckResult,col:u64,row:u64)->f32{
    (unsafe{duckdb_value_double(result,col,row)}) as f32
}
fn value_text(v:&Value)->Option<String>{
    Some(match v{
        Value::Null=>return None,Value::Text(s)=>s.to_string(),Value::Integer(n)=>n.to_string(),
        Value::Unsigned(n)|Value::Count(n)=>n.to_string(),Value::Boolean(v)=>v.to_string(),
        Value::Float(_)=>v.as_float()?.to_string(),Value::Decimal(d)=>d.to_string(),
        Value::Date(d)=>crate::temporal::format_date(*d),Value::Time(t)=>crate::temporal::format_time(*t),
        Value::Timestamp(t)=>crate::temporal::format_timestamp(*t),
        Value::TimestampS(t)=>crate::temporal::format_precise_timestamp(T::TimestampS,*t),
        Value::TimestampMs(t)=>crate::temporal::format_precise_timestamp(T::TimestampMs,*t),
        Value::TimestampNs(t)=>crate::temporal::format_precise_timestamp(T::TimestampNs,*t),
        Value::TimestampTz(t)=>crate::temporal::format_timestamp_tz(*t),
        Value::TimeTz(t)=>crate::temporal::format_time_tz(*t),
        Value::Interval(v)=>v.format(),
        Value::Uuid(v)=>crate::uuid::format(*v),
        Value::Blob(b)=>crate::blob::format(b),
        Value::BitString(b)=>crate::bitstring::format_encoded(b).ok()?,
        Value::Nested(schema,b)=>crate::nested::format_catalog_nested(schema,b).ok()?,
        Value::Map(k,v,b)=>crate::nested::format_catalog_map(*k,*v,b).ok()?,
        Value::BigIntList(v)=>crate::list::format(v),
        Value::UBigIntList(v)=>crate::list::unsigned_format(v),
        Value::BoolList(v)=>crate::list::bool_format(v),
        Value::FloatList(v)=>crate::list::float_format(v),
        Value::DecimalList(v)=>crate::list::decimal_format(v),
        Value::TextList(v)=>crate::list::text_format(v),
    })
}
#[repr(C)]
pub struct DuckString{pub data:*mut c_char,pub size:u64}
#[repr(C)]
pub struct DuckBlob{pub data:*mut c_void,pub size:u64}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_string(result:*mut DuckResult,col:u64,row:u64)->DuckString{
    let Some(text)=unsafe{cell_value(result,col,row)}.and_then(value_text)else{return DuckString{data:ptr::null_mut(),size:0};};
    let data=allocated(text.as_bytes(),true).cast::<c_char>();
    DuckString{data,size:if data.is_null(){0}else{text.len() as u64}}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_varchar(result:*mut DuckResult,col:u64,row:u64)->*mut c_char{
    unsafe{duckdb_value_string(result,col,row)}.data
}
/// Borrowed result-owned buffer. As in the original deprecated API,
/// only VARCHAR-like columns qualify and size stops at the first NUL.
/// The caller must not free the pointer; destroy_result owns the cache.
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_string_internal(result:*mut DuckResult,col:u64,row:u64)->DuckString{
    let empty=DuckString{data:ptr::null_mut(),size:0};
    let Some(state)=(unsafe{result_state(result)})else{return empty;};
    let Ok(column)=usize::try_from(col)else{return empty;};
    if state.types.get(column).copied().map(type_id)!=Some(17){return empty;}
    let Some(value)=(unsafe{cell_value(result,col,row)})else{return empty;};
    if matches!(value,Value::Null){return empty;}
    let Ok(mut cache)=state.borrowed_strings.lock()else{return empty;};
    let key=(col,row);
    if !cache.entries.contains_key(&key){
        // Use the materialized-vector allocation ceiling for auxiliary
        // result storage, including a conservative per-entry charge.
        let text=match value{
            Value::Text(s)=>std::borrow::Cow::Borrowed(s.as_ref()),
            _=>match value_text(value){Some(s)=>std::borrow::Cow::Owned(s),None=>return empty},
        };
        let Some(next)=cache.bytes.checked_add(text.len()).and_then(|n|n.checked_add(65))else{return empty;};
        if next>C_VECTOR_MAX_BYTES{return empty;}
        let mut bytes=Vec::with_capacity(text.len()+1);
        bytes.extend_from_slice(text.as_bytes());bytes.push(0);
        cache.entries.insert(key,bytes.into_boxed_slice());cache.bytes=next;
    }
    let Some(bytes)=cache.entries.get_mut(&key)else{return empty;};
    let size=bytes.iter().position(|&b|b==0).unwrap_or(bytes.len().saturating_sub(1));
    DuckString{data:bytes.as_mut_ptr().cast(),size:size as u64}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_varchar_internal(result:*mut DuckResult,col:u64,row:u64)->*mut c_char{
    unsafe{duckdb_value_string_internal(result,col,row)}.data
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_blob(result:*mut DuckResult,col:u64,row:u64)->DuckBlob{
    let Some(Value::Blob(b))=(unsafe{cell_value(result,col,row)})else{return DuckBlob{data:ptr::null_mut(),size:0};};
    let data=allocated(b,false);DuckBlob{data,size:if data.is_null(){0}else{b.len() as u64}}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_hugeint(result:*mut DuckResult,col:u64,row:u64)->DuckHugeInt{
    let n=unsafe{cell_value(result,col,row)}.and_then(integer).unwrap_or(0);
    DuckHugeInt{lower:n as u64,upper:(n>>64) as i64}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_value_uhugeint(result:*mut DuckResult,col:u64,row:u64)->DuckUHugeInt{
    let n=unsafe{cell_value(result,col,row)}.and_then(positive).unwrap_or(0);
    DuckUHugeInt{lower:n as u64,upper:(n>>64) as u64}
}
#[no_mangle]
pub extern "C" fn duckdb_hugeint_to_double(v:DuckHugeInt)->f64{signed(v) as f64}
#[no_mangle]
pub extern "C" fn duckdb_uhugeint_to_double(v:DuckUHugeInt)->f64{unsigned(v) as f64}

// Owned C values and their borrowed logical type handles. A value's type
// pointer remains stable until duckdb_destroy_value, as required by v1.
pub struct DuckValue{
    value:Value,ty:Option<T>,type_handle:Box<DuckHandle>,_type_inner:Box<Handle>,
}
fn make_value(ty:Option<T>,value:Value)->*mut DuckValue{
    let mut type_inner=Box::new(Handle::BorrowedLogical(ty));
    let type_handle=Box::new(DuckHandle{internal_ptr:(&mut *type_inner as *mut Handle).cast()});
    Box::into_raw(Box::new(DuckValue{value,ty,type_handle,_type_inner:type_inner}))
}
unsafe fn owned_value<'a>(p:*mut DuckValue)->Option<&'a DuckValue>{
    if p.is_null()||!p.is_aligned(){None}else{unsafe{p.as_ref()}}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_value(p:*mut *mut DuckValue){
    if output(p).is_err(){return;}
    let v=unsafe{ptr::replace(p,ptr::null_mut())};
    if !v.is_null(){drop(unsafe{Box::from_raw(v)});}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_get_value_type(p:*mut DuckValue)->*mut DuckHandle{
    unsafe{owned_value(p)}.map_or(ptr::null_mut(),|v|(&*v.type_handle as *const DuckHandle).cast_mut())
}
#[no_mangle]
pub extern "C" fn duckdb_create_null_value()->*mut DuckValue{make_value(None,Value::Null)}
#[no_mangle]
pub unsafe extern "C" fn duckdb_is_null_value(p:*mut DuckValue)->bool{
    unsafe{owned_value(p)}.map_or(true,|v|matches!(v.value,Value::Null))
}
macro_rules! value_integer{
    ($make:ident,$get:ident,$ty:ty,$logical:ident,$variant:ident,$wide:ty,$convert:ident)=>{
        #[no_mangle]pub extern "C" fn $make(v:$ty)->*mut DuckValue{
            make_value(Some(T::$logical),Value::$variant(v as $wide))
        }
        #[no_mangle]pub unsafe extern "C" fn $get(v:*mut DuckValue)->$ty{
            unsafe{owned_value(v)}.and_then(|v|$convert(&v.value)).and_then(|n|<$ty>::try_from(n).ok()).unwrap_or_default()
        }
    };
}
value_integer!(duckdb_create_int8,duckdb_get_int8,i8,TinyInt,Integer,i128,integer);
value_integer!(duckdb_create_int16,duckdb_get_int16,i16,SmallInt,Integer,i128,integer);
value_integer!(duckdb_create_int32,duckdb_get_int32,i32,Integer,Integer,i128,integer);
value_integer!(duckdb_create_int64,duckdb_get_int64,i64,BigInt,Integer,i128,integer);
value_integer!(duckdb_create_uint8,duckdb_get_uint8,u8,UTinyInt,Unsigned,u128,positive);
value_integer!(duckdb_create_uint16,duckdb_get_uint16,u16,USmallInt,Unsigned,u128,positive);
value_integer!(duckdb_create_uint32,duckdb_get_uint32,u32,UInteger,Unsigned,u128,positive);
value_integer!(duckdb_create_uint64,duckdb_get_uint64,u64,UBigInt,Unsigned,u128,positive);
#[no_mangle]pub extern "C" fn duckdb_create_bool(v:bool)->*mut DuckValue{make_value(Some(T::Boolean),Value::Boolean(v))}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_bool(v:*mut DuckValue)->bool{
    unsafe{owned_value(v)}.and_then(|v|double(&v.value)).is_some_and(|n|n!=0.0&&!n.is_nan())
}
#[no_mangle]pub extern "C" fn duckdb_create_float(v:f32)->*mut DuckValue{make_value(Some(T::Float),Value::float(v as f64))}
#[no_mangle]pub extern "C" fn duckdb_create_double(v:f64)->*mut DuckValue{make_value(Some(T::Double),Value::float(v))}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_double(v:*mut DuckValue)->f64{
    unsafe{owned_value(v)}.and_then(|v|double(&v.value)).unwrap_or_default()
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_float(v:*mut DuckValue)->f32{(unsafe{duckdb_get_double(v)}) as f32}
fn huge(n:i128)->DuckHugeInt{DuckHugeInt{lower:n as u64,upper:(n>>64) as i64}}
fn uhuge(n:u128)->DuckUHugeInt{DuckUHugeInt{lower:n as u64,upper:(n>>64) as u64}}
#[no_mangle]pub extern "C" fn duckdb_create_hugeint(v:DuckHugeInt)->*mut DuckValue{make_value(Some(T::HugeInt),Value::Integer(signed(v)))}
#[no_mangle]pub extern "C" fn duckdb_create_uhugeint(v:DuckUHugeInt)->*mut DuckValue{make_value(Some(T::UHugeInt),Value::Unsigned(unsigned(v)))}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_hugeint(v:*mut DuckValue)->DuckHugeInt{
    huge(unsafe{owned_value(v)}.and_then(|v|integer(&v.value)).unwrap_or_default())
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_uhugeint(v:*mut DuckValue)->DuckUHugeInt{
    uhuge(unsafe{owned_value(v)}.and_then(|v|positive(&v.value)).unwrap_or_default())
}
#[no_mangle]pub extern "C" fn duckdb_create_uuid(v:DuckUHugeInt)->*mut DuckValue{make_value(Some(T::Uuid),Value::Uuid(unsigned(v)))}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_uuid(v:*mut DuckValue)->DuckUHugeInt{
    match unsafe{owned_value(v)}.map(|v|&v.value){Some(Value::Uuid(n))=>uhuge(*n),_=>DuckUHugeInt::default()}
}
fn c_decimal(d:crate::numeric::Decimal)->DuckDecimal{
    DuckDecimal{width:d.ty().width(),scale:d.ty().scale(),value:huge(d.coefficient())}
}
#[no_mangle]pub extern "C" fn duckdb_create_decimal(v:DuckDecimal)->*mut DuckValue{
    let Ok(t)=crate::numeric::DecimalType::new(v.width,v.scale)else{return ptr::null_mut();};
    let Ok(d)=crate::numeric::Decimal::from_scaled(t,signed(v.value))else{return ptr::null_mut();};
    make_value(Some(T::Decimal(t)),Value::Decimal(d))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_decimal(v:*mut DuckValue)->DuckDecimal{
    match unsafe{owned_value(v)}.map(|v|&v.value){Some(Value::Decimal(d))=>c_decimal(*d),_=>DuckDecimal::default()}
}

#[no_mangle]pub extern "C" fn duckdb_decimal_to_double(v:DuckDecimal)->f64{
    signed(v.value) as f64/10f64.powi(i32::from(v.scale))
}
// The C conversion APIs differ from SQL integer CAST: floating values
// truncate for HUGEINT/UHUGEINT, but round half away from zero for
// DECIMAL. Check bounds BEFORE Rust's saturating float-to-int cast.
const C_I128_LIMIT:f64=170141183460469231731687303715884105728.0;
const C_U128_LIMIT:f64=340282366920938463463374607431768211456.0;
#[no_mangle]pub extern "C" fn duckdb_double_to_hugeint(v:f64)->DuckHugeInt{
    if !v.is_finite()||v< -C_I128_LIMIT||v>=C_I128_LIMIT{return DuckHugeInt::default();}
    huge(v.trunc() as i128)
}
#[no_mangle]pub extern "C" fn duckdb_double_to_uhugeint(v:f64)->DuckUHugeInt{
    if !v.is_finite()||v<0.0||v>=C_U128_LIMIT{return DuckUHugeInt::default();}
    uhuge(v.trunc() as u128)
}
#[no_mangle]pub extern "C" fn duckdb_double_to_decimal(v:f64,width:u8,scale:u8)->DuckDecimal{
    let Ok(ty)=crate::numeric::DecimalType::new(width,scale)else{return DuckDecimal::default();};
    // Integer powers converted to f64 avoid platform-dependent powi
    // approximation and match upstream's rounded powers-of-ten table.
    let factor=10i128.pow(u32::from(scale)) as f64;
    let limit=10i128.pow(u32::from(width)) as f64;
    let scaled=(v*factor).round();
    if !scaled.is_finite()||scaled<= -limit||scaled>=limit{return DuckDecimal::default();}
    crate::numeric::Decimal::from_scaled(ty,scaled as i128).map(c_decimal).unwrap_or_default()
}

#[no_mangle]pub unsafe extern "C" fn duckdb_create_varchar_length(v:*const c_char,n:u64)->*mut DuckValue{
    let Ok(n)=usize::try_from(n)else{return ptr::null_mut();};
    if n>crate::text::MAX_BYTES||v.is_null()&&n!=0{return ptr::null_mut();}
    let bytes=if n==0{&[][..]}else{unsafe{std::slice::from_raw_parts(v.cast::<u8>(),n)}};
    let Ok(text)=std::str::from_utf8(bytes)else{return ptr::null_mut();};
    make_value(Some(T::Varchar),Value::Text(text.into()))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_varchar(v:*const c_char)->*mut DuckValue{
    let Ok(bytes)=(unsafe{c_input(v,crate::text::MAX_BYTES)})else{return ptr::null_mut();};
    unsafe{duckdb_create_varchar_length(v,bytes.len() as u64)}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_blob(v:*const u8,n:u64)->*mut DuckValue{
    let Ok(n)=usize::try_from(n)else{return ptr::null_mut();};
    if n>crate::text::MAX_BYTES||v.is_null()&&n!=0{return ptr::null_mut();}
    let bytes=if n==0{&[][..]}else{unsafe{std::slice::from_raw_parts(v,n)}};
    make_value(Some(T::Blob),Value::Blob(bytes.into()))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_blob(v:*mut DuckValue)->DuckBlob{
    let Some(Value::Blob(b))=unsafe{owned_value(v)}.map(|v|&v.value)else{return DuckBlob{data:ptr::null_mut(),size:0};};
    let data=allocated(b,false);DuckBlob{data,size:if data.is_null(){0}else{b.len() as u64}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_varchar(v:*mut DuckValue)->*mut c_char{
    unsafe{owned_value(v)}.and_then(|v|value_text(&v.value)).map_or(ptr::null_mut(),|s|allocated(s.as_bytes(),true).cast())
}
#[repr(C)]#[derive(Clone,Copy,Default)]
pub struct DuckTimestampS{pub seconds:i64}
#[repr(C)]#[derive(Clone,Copy,Default)]
pub struct DuckTimestampMs{pub millis:i64}
#[repr(C)]#[derive(Clone,Copy,Default)]
pub struct DuckTimestampNs{pub nanos:i64}
// All C-facing temporal values use upstream coordinates. Native Value
// always uses the native sentinel, including values later bound or appended.
fn checked_time(n:i64)->Option<i64>{(0..=crate::temporal::MICROS_PER_DAY).contains(&n).then_some(n)}
macro_rules! temporal_value{
    ($make:ident,$get:ident,$ty:ident,$field:ident,$logical:ident,$variant:ident,$import:ident,$export:ident)=>{
        #[no_mangle]pub extern "C" fn $make(v:$ty)->*mut DuckValue{
            let Some(n)=$import(v.$field)else{return ptr::null_mut();};
            make_value(Some(T::$logical),Value::$variant(n))
        }
        #[no_mangle]pub unsafe extern "C" fn $get(v:*mut DuckValue)->$ty{
            match unsafe{owned_value(v)}.map(|v|&v.value){
                Some(Value::$variant(n))=>$ty{$field:$export(*n).unwrap_or_default()},_=>$ty::default()
            }
        }
    };
}
temporal_value!(duckdb_create_date,duckdb_get_date,DuckDate,days,Date,Date,import_date,export_date);
temporal_value!(duckdb_create_time,duckdb_get_time,DuckTime,micros,Time,Time,checked_time,checked_time);
temporal_value!(duckdb_create_timestamp,duckdb_get_timestamp,DuckTimestamp,micros,Timestamp,Timestamp,import_timestamp,export_timestamp);
temporal_value!(duckdb_create_timestamp_tz,duckdb_get_timestamp_tz,DuckTimestamp,micros,TimestampTz,TimestampTz,import_timestamp,export_timestamp);
temporal_value!(duckdb_create_timestamp_s,duckdb_get_timestamp_s,DuckTimestampS,seconds,TimestampS,TimestampS,import_timestamp,export_timestamp);
temporal_value!(duckdb_create_timestamp_ms,duckdb_get_timestamp_ms,DuckTimestampMs,millis,TimestampMs,TimestampMs,import_timestamp,export_timestamp);
temporal_value!(duckdb_create_timestamp_ns,duckdb_get_timestamp_ns,DuckTimestampNs,nanos,TimestampNs,TimestampNs,import_timestamp,export_timestamp);
#[no_mangle]pub extern "C" fn duckdb_create_interval(v:DuckInterval)->*mut DuckValue{
    make_value(Some(T::Interval),Value::Interval(crate::temporal::Interval{months:v.months,days:v.days,micros:v.micros}))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_interval(v:*mut DuckValue)->DuckInterval{
    match unsafe{owned_value(v)}.map(|v|&v.value){
        Some(Value::Interval(i))=>DuckInterval{months:i.months,days:i.days,micros:i.micros},_=>DuckInterval::default(),
    }
}








#[no_mangle]pub unsafe extern "C" fn duckdb_bind_value(p:*mut DuckHandle,i:u64,v:*mut DuckValue)->u32{
    let Some(v)=(unsafe{owned_value(v)})else{return 1;};
    match &v.value{
        Value::Null=>unsafe{duckdb_bind_null(p,i)},
        Value::Integer(n)=>unsafe{bind_bytes_typed(p,i,1,&n.to_le_bytes(),v.ty)},
        Value::Unsigned(n)|Value::Count(n)=>unsafe{bind_bytes_typed(p,i,2,&n.to_le_bytes(),v.ty)},
        Value::Boolean(b)=>unsafe{duckdb_bind_boolean(p,i,*b)},
        Value::Float(_)=>unsafe{bind_bytes_typed(p,i,5,&v.value.as_float().unwrap_or_default().to_le_bytes(),v.ty)},
        Value::Decimal(d)=>unsafe{duckdb_bind_decimal(p,i,c_decimal(*d))},
        Value::Text(s)=>unsafe{bind_bytes(p,i,26,s.as_bytes())},
        Value::Blob(b)=>unsafe{bind_bytes(p,i,16,b)},
        Value::Nested(schema,bytes)=>{
            // Structured parameter packet is the existing validated native
            // protocol, so nested values remain typed through the binder.
            let Ok(schema_len)=u32::try_from(schema.len())else{return 1;};
            let mut packet=Vec::with_capacity(4+schema.len()+bytes.len());
            packet.extend_from_slice(&schema_len.to_le_bytes());packet.extend_from_slice(schema);packet.extend_from_slice(bytes);
            unsafe{bind_bytes(p,i,101,&packet)}
        }
        _=>{
            let Some(t)=v.ty else{return 1;};
            if matches!(t,T::Nested(_)|T::Map(..))||crate::list::sequence_element(t).is_some(){return 1;}
            let Some(text)=value_text(&v.value)else{return 1;};
            unsafe{bind_typed_text(p,i,t,text)}
        }
    }
}

// Composite values reuse the validated recursive catalog codec. Null
// members are accepted; incompatible member types are rejected.
fn nested_atom(v:&Value,t:&N)->Option<nested::NestedValue>{
    use nested::NestedValue as V;
    if matches!(v,Value::Null){return Some(V::Null);}
    if let Value::Nested(schema,bytes)=v{
        let schema=N::decode_schema(schema).ok()?;
        if &schema!=t{return None;}
        return schema.decode_value(bytes).ok();
    }
    Some(match (t,v){
        (N::Scalar(T::Boolean),Value::Boolean(v))=>V::Boolean(*v),
        (N::Scalar(T::Varchar),Value::Text(v))=>V::Text(v.to_string()),
        (N::Scalar(T::Blob),Value::Blob(v))=>V::Blob(v.to_vec()),
        (N::Scalar(T::Float),Value::Float(_))=>V::FloatKey(crate::numeric::float_key(v.as_float()? as f32)),
        (N::Scalar(T::Double),Value::Float(k))=>V::FloatKey(*k),
        (N::Scalar(T::Decimal(d)),Value::Decimal(v)) if *d==v.ty()=>V::Decimal(v.coefficient()),
        (N::Scalar(_),Value::Integer(v))=>V::Integer(*v),
        (N::Scalar(_),Value::Unsigned(v)|Value::Count(v))=>V::Integer(i128::try_from(*v).ok()?),
        _=>return None,
    })
}
fn make_nested(t:N,v:nested::NestedValue)->*mut DuckValue{
    let Ok(ty)=nested::catalog_type(&t)else{return ptr::null_mut();};
    if matches!(v,nested::NestedValue::Null){return make_value(Some(ty),Value::Null);}
    let Ok(bytes)=t.encode_value(&v)else{return ptr::null_mut();};
    let Ok(T::Nested(schema))=nested::intern_catalog_schema(&t)else{return ptr::null_mut();};
    make_value(Some(ty),Value::Nested(schema,bytes.into()))
}
fn nested_member(t:&N,v:nested::NestedValue)->*mut DuckValue{
    use nested::NestedValue as V;
    if let N::Scalar(ty)=t{
        let value=match v{
            V::Null=>Value::Null,V::Boolean(v)=>Value::Boolean(v),V::Text(v)=>Value::Text(v.into()),
            V::Blob(v)=>Value::Blob(v.into()),V::FloatKey(k)=>if *ty==T::Float{Value::float(crate::numeric::float_from_key(k) as f64)}else{Value::Float(k)},
            V::Integer(n) if ty.unsigned()=>match u128::try_from(n){Ok(n)=>Value::Unsigned(n),Err(_)=>return ptr::null_mut()},
            V::Integer(n)=>Value::Integer(n),
            V::Decimal(n)=>match ty{T::Decimal(d)=>match crate::numeric::Decimal::from_scaled(*d,n){Ok(d)=>Value::Decimal(d),Err(_)=>return ptr::null_mut()},_=>return ptr::null_mut()},
            _=>return ptr::null_mut(),
        };
        return make_value(Some(*ty),value);
    }
    make_nested(t.clone(),v)
}
fn decode_owned(v:&DuckValue)->Option<(N,nested::NestedValue)>{
    let Value::Nested(schema,bytes)=&v.value else{return None;};
    let t=N::decode_schema(schema).ok()?;let value=t.decode_value(bytes).ok()?;Some((t,value))
}
unsafe fn value_array(values:*const *mut DuckValue,n:usize,types:impl Iterator<Item=N>)->Option<Vec<nested::NestedValue>>{
    if n>nested::MAX_ELEMENTS||n!=0&&(values.is_null()||!values.is_aligned()){return None;}
    let mut result=Vec::with_capacity(n);
    for (i,t) in types.enumerate(){
        if i>=n{return None;}
        let v=unsafe{owned_value(*values.add(i))}?;
        result.push(nested_atom(&v.value,&t)?);
    }
    if result.len()!=n{return None;}Some(result)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_struct_value(t:*mut DuckHandle,values:*const *mut DuckValue)->*mut DuckValue{
    let Some(t@N::Struct(_))=(unsafe{schema(t)})else{return ptr::null_mut();};
    let N::Struct(fields)=&t else{unreachable!()};
    let Some(v)=(unsafe{value_array(values,fields.len(),fields.iter().map(|f|f.ty.clone()))})else{return ptr::null_mut();};
    make_nested(t,nested::NestedValue::Struct(v))
}
unsafe fn sequence_value(t:*mut DuckHandle,values:*const *mut DuckValue,n:u64,array:bool)->*mut DuckValue{
    let (Some(t),Ok(n))=(unsafe{schema(t)},usize::try_from(n))else{return ptr::null_mut();};
    let Some(values)=(unsafe{value_array(values,n,std::iter::repeat(t.clone()).take(n))})else{return ptr::null_mut();};
    let ty=if array{if n==0{return ptr::null_mut();}N::Array(Box::new(t),n as u32)}else{N::List(Box::new(t))};
    make_nested(ty,nested::NestedValue::Sequence(values))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_list_value(t:*mut DuckHandle,values:*const *mut DuckValue,n:u64)->*mut DuckValue{
    unsafe{sequence_value(t,values,n,false)}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_array_value(t:*mut DuckHandle,values:*const *mut DuckValue,n:u64)->*mut DuckValue{
    unsafe{sequence_value(t,values,n,true)}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_map_value(t:*mut DuckHandle,keys:*const *mut DuckValue,values:*const *mut DuckValue,n:u64)->*mut DuckValue{
    let (Some(t@N::Map(..)),Ok(n))=(unsafe{schema(t)},usize::try_from(n))else{return ptr::null_mut();};
    let N::Map(k,v)=&t else{unreachable!()};
    let Some(keys)=(unsafe{value_array(keys,n,std::iter::repeat((**k).clone()).take(n))})else{return ptr::null_mut();};
    let Some(values)=(unsafe{value_array(values,n,std::iter::repeat((**v).clone()).take(n))})else{return ptr::null_mut();};
    make_nested(t,nested::NestedValue::Map(keys.into_iter().zip(values).collect()))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_union_value(t:*mut DuckHandle,i:u64,v:*mut DuckValue)->*mut DuckValue{
    let (Some(t@N::Union(_)),Some(v),Ok(i))=(unsafe{schema(t)},unsafe{owned_value(v)},usize::try_from(i))else{return ptr::null_mut();};
    let N::Union(fields)=&t else{unreachable!()};
    let Some(field)=fields.get(i)else{return ptr::null_mut();};
    let Some(value)=nested_atom(&v.value,&field.ty)else{return ptr::null_mut();};
    let Ok(tag)=u8::try_from(i)else{return ptr::null_mut();};
    make_nested(t,nested::NestedValue::Union(tag,Box::new(value)))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_enum_value(t:*mut DuckHandle,i:u64)->*mut DuckValue{
    let (Some(t@N::Enum(_)),Ok(i))=(unsafe{schema(t)},u16::try_from(i))else{return ptr::null_mut();};
    make_nested(t,nested::NestedValue::Enum(i))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_enum_value(v:*mut DuckValue)->u64{
    match unsafe{owned_value(v)}.and_then(decode_owned){Some((N::Enum(_),nested::NestedValue::Enum(i)))=>i as u64,_=>0}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_list_size(v:*mut DuckValue)->u64{
    match unsafe{owned_value(v)}.and_then(decode_owned){
        Some((N::List(_),nested::NestedValue::Sequence(v)))=>v.len() as u64,_=>0,
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_list_child(v:*mut DuckValue,i:u64)->*mut DuckValue{
    let Ok(i)=usize::try_from(i)else{return ptr::null_mut();};
    match unsafe{owned_value(v)}.and_then(decode_owned){
        Some((N::List(t),nested::NestedValue::Sequence(v)))=>v.into_iter().nth(i).map_or(ptr::null_mut(),|v|nested_member(&t,v)),
        _=>ptr::null_mut(),
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_struct_child(v:*mut DuckValue,i:u64)->*mut DuckValue{
    let Ok(i)=usize::try_from(i)else{return ptr::null_mut();};
    match unsafe{owned_value(v)}.and_then(decode_owned){
        Some((N::Struct(fields),nested::NestedValue::Struct(values)))=>{
            match (fields.get(i),values.into_iter().nth(i)){(Some(f),Some(v))=>nested_member(&f.ty,v),_=>ptr::null_mut()}
        }
        _=>ptr::null_mut(),
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_map_size(v:*mut DuckValue)->u64{
    match unsafe{owned_value(v)}.and_then(decode_owned){Some((N::Map(..),nested::NestedValue::Map(v)))=>v.len() as u64,_=>0}
}
unsafe fn map_member(v:*mut DuckValue,i:u64,key:bool)->*mut DuckValue{
    let Ok(i)=usize::try_from(i)else{return ptr::null_mut();};
    match unsafe{owned_value(v)}.and_then(decode_owned){
        Some((N::Map(k,v),nested::NestedValue::Map(values)))=>{
            match values.into_iter().nth(i){Some((a,b))=>if key{nested_member(&k,a)}else{nested_member(&v,b)},None=>ptr::null_mut()}
        }
        _=>ptr::null_mut(),
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_map_key(v:*mut DuckValue,i:u64)->*mut DuckValue{unsafe{map_member(v,i,true)}}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_map_value(v:*mut DuckValue,i:u64)->*mut DuckValue{unsafe{map_member(v,i,false)}}

#[cfg(test)]
mod c_value_tests{
    use super::*;
    #[test]fn scalar_and_composite_lifecycle(){
        unsafe{
            let mut null=duckdb_create_null_value();
            assert!(duckdb_is_null_value(null));assert_eq!(duckdb_get_type_id(duckdb_get_value_type(null)),36);
            let mut v=duckdb_create_int32(-7);
            assert_eq!(duckdb_get_int32(v),-7);
            let mut borrowed=duckdb_get_value_type(v);assert_eq!(duckdb_get_type_id(borrowed),4);
            duckdb_destroy_logical_type(&mut borrowed);assert_eq!(duckdb_get_type_id(duckdb_get_value_type(v)),4);
            let mut t=duckdb_create_logical_type(4);
            let entries=[v,null];
            let mut list=duckdb_create_list_value(t,entries.as_ptr(),2);
            assert!(!list.is_null());assert_eq!(duckdb_get_list_size(list),2);
            duckdb_destroy_value(&mut v);duckdb_destroy_value(&mut null);duckdb_destroy_logical_type(&mut t);
            let mut child=duckdb_get_list_child(list,0);assert_eq!(duckdb_get_int32(child),-7);duckdb_destroy_value(&mut child);
            let mut child=duckdb_get_list_child(list,1);assert!(duckdb_is_null_value(child));duckdb_destroy_value(&mut child);
            duckdb_destroy_value(&mut list);assert!(list.is_null());
        }
    }
}

// Materialized C vector representation. The Rust execution engine retains
// its own column storage; conversion is explicit and uses the upstream
// physical C layouts, not native compressed storage coordinates.
const C_VECTOR_SIZE:usize=2048;
const C_VECTOR_MAX_CAPACITY:usize=1_048_576;
const C_VECTOR_MAX_BYTES:usize=64*1024*1024;
type VectorResult<T>=Result<T,&'static str>;

#[repr(C)]
#[derive(Clone,Copy)]
pub struct DuckStringInline{pub length:u32,pub inlined:[u8;12]}
#[repr(C)]
#[derive(Clone,Copy)]
pub struct DuckStringPointer{pub length:u32,pub prefix:[u8;4],pub ptr:*mut c_char}
#[repr(C)]
#[derive(Clone,Copy)]
pub union DuckStringUnion{pub inlined:DuckStringInline,pub pointer:DuckStringPointer}
#[repr(C)]
#[derive(Clone,Copy)]
pub struct DuckStringT{pub value:DuckStringUnion}
#[no_mangle]pub extern "C" fn duckdb_string_is_inlined(s:DuckStringT)->bool{unsafe{s.value.inlined.length<=12}}
#[no_mangle]pub extern "C" fn duckdb_string_t_length(s:DuckStringT)->u32{unsafe{s.value.inlined.length}}
#[no_mangle]pub unsafe extern "C" fn duckdb_string_t_data(s:*mut DuckStringT)->*const c_char{
    if s.is_null()||!s.is_aligned(){return ptr::null();}
    if unsafe{(*s).value.inlined.length}<=12{
        unsafe{ptr::addr_of!((*s).value.inlined.inlined).cast()}
    }else{unsafe{(*s).value.pointer.ptr}}
}
#[repr(C)]
#[derive(Clone,Copy)]
pub struct DuckListEntry{pub offset:u64,pub length:u64}
#[derive(Clone,Copy,PartialEq,Eq)]
enum CVectorKind{Scalar,List,Array(usize),Struct,Map,Union,Enum,Json}
#[derive(Clone)]
struct VectorShape{ty:T,kind:CVectorKind,stride:usize,children:Vec<VectorShape>}
impl VectorShape{
    fn new(t:T)->VectorResult<Self>{
        use T::*;
        let stride=match t{
            Boolean|TinyInt|UTinyInt=>1,SmallInt|USmallInt=>2,Integer|UInteger|Float|Date=>4,
            BigInt|UBigInt|Double|Time|TimeTz|Timestamp|TimestampS|TimestampMs|TimestampNs|TimestampTz=>8,
            HugeInt|UHugeInt|Uuid=>std::mem::size_of::<DuckHugeInt>(),
            Interval=>std::mem::size_of::<DuckInterval>(),
            Varchar|Blob=>std::mem::size_of::<DuckStringT>(),
            Decimal(d)=>match d.width(){1..=4=>2,5..=9=>4,10..=18=>8,_=>16},
            BitString=>std::mem::size_of::<DuckStringT>(),
            _=>{
                let schema=nested::catalog_schema(t).map_err(|_|"invalid vector schema")?;
                return Self::from_schema(t,&schema);
            }
        };
        Ok(Self{ty:t,kind:CVectorKind::Scalar,stride,children:Vec::new()})
    }
    fn from_nested(t:&N)->VectorResult<Self>{
        let ty=nested::catalog_type(t).map_err(|_|"unsupported nested vector type")?;
        Self::from_schema(ty,t)
    }
    fn from_schema(ty:T,schema:&N)->VectorResult<Self>{
        let (kind,stride,children)=match schema{
            N::Scalar(t)=>return Self::new(*t),
            N::List(t)=>(CVectorKind::List,std::mem::size_of::<DuckListEntry>(),vec![Self::from_nested(t)?]),
            N::Array(t,n)=>(CVectorKind::Array(*n as usize),0,vec![Self::from_nested(t)?]),
            N::Struct(fields)=>(CVectorKind::Struct,0,fields.iter().map(|f|Self::from_nested(&f.ty)).collect::<VectorResult<Vec<_>>>()?),
            N::Tuple(fields)=>(CVectorKind::Struct,0,fields.iter().map(Self::from_nested).collect::<VectorResult<Vec<_>>>()?),
            N::Map(k,v)=>{
                let entry=N::Struct(vec![nested::Field{name:"key".into(),ty:(**k).clone()},
                    nested::Field{name:"value".into(),ty:(**v).clone()}]);
                (CVectorKind::Map,std::mem::size_of::<DuckListEntry>(),vec![Self::from_nested(&entry)?])
            }
            N::Union(fields)=>{
                let mut children=vec![Self::new(T::UTinyInt)?];
                for f in fields{children.push(Self::from_nested(&f.ty)?);}
                (CVectorKind::Union,0,children)
            }
            N::Enum(labels)=>(CVectorKind::Enum,if labels.len()<=256{1}else if labels.len()<=65536{2}else{4},Vec::new()),
            N::Json=>(CVectorKind::Json,std::mem::size_of::<DuckStringT>(),Vec::new()),
        };
        Ok(Self{ty,kind,stride,children})
    }
    fn child_capacity(&self,capacity:usize)->VectorResult<usize>{
        match self.kind{
            CVectorKind::List|CVectorKind::Map=>Ok(0),
            CVectorKind::Array(n)=>capacity.checked_mul(n).ok_or("array vector capacity overflow"),
            _=>Ok(capacity),
        }
    }
    fn cost(&self,capacity:usize)->VectorResult<usize>{
        if capacity>C_VECTOR_MAX_CAPACITY{return Err("vector capacity limit");}
        let mut bytes=capacity.checked_mul(self.stride).and_then(|n|n.checked_add(7))
            .map(|n|n/8*8).ok_or("vector allocation overflow")?;
        bytes=bytes.checked_add(capacity.div_ceil(64)*8+256).ok_or("vector allocation overflow")?;
        let child_capacity=self.child_capacity(capacity)?;
        for child in &self.children{bytes=bytes.checked_add(child.cost(child_capacity)?).ok_or("vector allocation overflow")?;}
        if bytes>C_VECTOR_MAX_BYTES{return Err("vector allocation budget");}
        Ok(bytes)
    }
}
pub struct DuckVector{
    shape:VectorShape,capacity:usize,owned:bool,
    data:Vec<u64>,validity:Option<Vec<u64>>,strings:BTreeMap<usize,Box<[u8]>>,
    string_bytes:usize,children:Vec<Box<DuckVector>>,list_size:usize,
}
impl DuckVector{
    fn new(shape:VectorShape,capacity:usize,owned:bool)->VectorResult<Self>{
        shape.cost(capacity)?;
        let child_capacity=shape.child_capacity(capacity)?;
        let children=shape.children.iter().cloned().map(|s|Self::new(s,child_capacity,false).map(Box::new))
            .collect::<VectorResult<Vec<_>>>()?;
        let data=vec![0;capacity.checked_mul(shape.stride).ok_or("vector overflow")?.div_ceil(8)];
        Ok(Self{shape,capacity,owned,data,validity:None,strings:BTreeMap::new(),string_bytes:0,children,list_size:0})
    }
    fn ensure_validity(&mut self){
        if self.validity.is_none(){self.validity=Some(vec![u64::MAX;self.capacity.div_ceil(64).max(1)]);}
    }
    fn mark(&mut self,row:usize,valid:bool)->VectorResult<()>{
        if row>=self.capacity{return Err("vector row out of range");}
        if valid&&self.validity.is_none(){return Ok(());}
        self.ensure_validity();
        let mask=self.validity.as_mut().expect("allocated mask");
        if valid{mask[row/64]|=1u64<<(row%64);}else{mask[row/64]&=!(1u64<<(row%64));}
        Ok(())
    }
    fn write<Q:Copy>(&mut self,row:usize,value:Q)->VectorResult<()>{
        if row>=self.capacity||std::mem::size_of::<Q>()!=self.shape.stride{return Err("vector physical layout mismatch");}
        unsafe{self.data.as_mut_ptr().cast::<u8>().add(row*self.shape.stride).cast::<Q>().write_unaligned(value);}
        self.mark(row,true)
    }
    fn assign_string(&mut self,row:usize,bytes:&[u8])->VectorResult<()>{
        if row>=self.capacity||self.shape.stride!=std::mem::size_of::<DuckStringT>()||
            !(matches!(self.shape.ty,T::Varchar|T::Blob|T::BitString)||self.shape.kind==CVectorKind::Json){
            return Err("not a string vector");
        }
        let length=u32::try_from(bytes.len()).map_err(|_|"string length overflow")?;
        let old=self.strings.get(&row).map_or(0,|v|v.len());
        let next=self.string_bytes.saturating_sub(old).checked_add(if bytes.len()>12{bytes.len()}else{0}).ok_or("string heap overflow")?;
        if next>C_VECTOR_MAX_BYTES{return Err("vector string heap limit");}
        let raw=if bytes.len()<=12{
            let mut inlined=[0;12];inlined[..bytes.len()].copy_from_slice(bytes);
            self.strings.remove(&row);
            DuckStringT{value:DuckStringUnion{inlined:DuckStringInline{length,inlined}}}
        }else{
            let mut data=bytes.to_vec().into_boxed_slice();
            let prefix=bytes[..4].try_into().expect("long string");
            let ptr=data.as_mut_ptr().cast();
            self.strings.insert(row,data);
            DuckStringT{value:DuckStringUnion{pointer:DuckStringPointer{length,prefix,ptr}}}
        };
        self.string_bytes=next;self.write(row,raw)
    }
    fn grow(&mut self,capacity:usize)->VectorResult<()>{
        if capacity<=self.capacity{return Ok(());}
        self.shape.cost(capacity)?;
        let target=self.shape.child_capacity(capacity)?;
        if !matches!(self.shape.kind,CVectorKind::List|CVectorKind::Map){
            for child in &mut self.children{child.grow(target)?;}
        }
        self.data.resize(capacity.checked_mul(self.shape.stride).ok_or("vector capacity overflow")?.div_ceil(8),0);
        if let Some(validity)=self.validity.as_mut(){validity.resize(capacity.div_ceil(64).max(1),u64::MAX);}
        self.capacity=capacity;Ok(())
    }
    fn reset(&mut self){
        self.data.fill(0);self.validity=None;self.strings.clear();self.string_bytes=0;self.list_size=0;
        for child in &mut self.children{child.reset();}
    }
    fn set_null(&mut self,row:usize)->VectorResult<()>{
        self.mark(row,false)?;
        if matches!(self.shape.kind,CVectorKind::Struct|CVectorKind::Union){
            for child in &mut self.children{child.set_null(row)?;}
        }else if let CVectorKind::Array(n)=self.shape.kind{
            for i in 0..n{self.children[0].set_null(row*n+i)?;}
        }
        Ok(())
    }
    fn write_scalar(&mut self,row:usize,v:&Value)->VectorResult<()>{
        use T::*;
        if matches!(v,Value::Null){return self.set_null(row);}
        let signed=||integer(v).ok_or("invalid signed vector cell");
        let unsigned=||positive(v).ok_or("invalid unsigned vector cell");
        macro_rules! cv{($f:expr,$ty:ty)=>{<$ty>::try_from($f?).map_err(|_|"vector cell out of range")?}}
        match self.shape.ty{
            Boolean=>if let Value::Boolean(b)=v{self.write(row,u8::from(*b))}else{Err("invalid boolean vector cell")},
            TinyInt=>self.write(row,cv!(signed(),i8)),SmallInt=>self.write(row,cv!(signed(),i16)),
            Integer=>self.write(row,cv!(signed(),i32)),BigInt=>self.write(row,cv!(signed(),i64)),
            UTinyInt=>self.write(row,cv!(unsigned(),u8)),USmallInt=>self.write(row,cv!(unsigned(),u16)),
            UInteger=>self.write(row,cv!(unsigned(),u32)),UBigInt=>self.write(row,cv!(unsigned(),u64)),
            HugeInt=>self.write(row,huge(signed()?)),UHugeInt=>self.write(row,uhuge(unsigned()?)),
            Float=>self.write(row,double(v).ok_or("invalid FLOAT vector cell")? as f32),
            Double=>self.write(row,double(v).ok_or("invalid DOUBLE vector cell")?),
            Decimal(d)=>{
                let Value::Decimal(value)=v else{return Err("invalid decimal vector cell");};
                if value.ty()!=d{return Err("decimal vector scale mismatch");}
                let n=value.coefficient();
                match self.shape.stride{
                    2=>self.write(row,i16::try_from(n).map_err(|_|"decimal overflow")?),
                    4=>self.write(row,i32::try_from(n).map_err(|_|"decimal overflow")?),
                    8=>self.write(row,i64::try_from(n).map_err(|_|"decimal overflow")?),
                    16=>self.write(row,huge(n)),_=>Err("invalid decimal vector layout"),
                }
            }
            Date=>if let Value::Date(n)=v{self.write(row,export_date(*n).ok_or("temporal value outside C ABI domain")?)}else{Err("invalid DATE vector cell")},
            Time=>if let Value::Time(n)=v{self.write(row,checked_time(*n).ok_or("temporal value outside C ABI domain")?)}else{Err("invalid TIME vector cell")},
            TimeTz=>if let Value::TimeTz(n)=v{self.write(row,export_time_tz(*n).ok_or("invalid native TIMETZ coordinate")?.bits)}else{Err("invalid TIMETZ vector cell")},
            Timestamp=>if let Value::Timestamp(n)=v{self.write(row,export_timestamp(*n).ok_or("temporal value outside C ABI domain")?)}else{Err("invalid timestamp vector cell")},
            TimestampS=>if let Value::TimestampS(n)=v{self.write(row,export_timestamp(*n).ok_or("temporal value outside C ABI domain")?)}else{Err("invalid timestamp_s vector cell")},
            TimestampMs=>if let Value::TimestampMs(n)=v{self.write(row,export_timestamp(*n).ok_or("temporal value outside C ABI domain")?)}else{Err("invalid timestamp_ms vector cell")},
            TimestampNs=>if let Value::TimestampNs(n)=v{self.write(row,export_timestamp(*n).ok_or("temporal value outside C ABI domain")?)}else{Err("invalid timestamp_ns vector cell")},
            TimestampTz=>if let Value::TimestampTz(n)=v{self.write(row,export_timestamp(*n).ok_or("temporal value outside C ABI domain")?)}else{Err("invalid timestamptz vector cell")},
            Interval=>if let Value::Interval(i)=v{self.write(row,DuckInterval{months:i.months,days:i.days,micros:i.micros})}else{Err("invalid interval vector cell")},
            // DuckDB's internal UUID hugeint uses sign-bit inversion.
            Uuid=>if let Value::Uuid(n)=v{self.write(row,huge((*n^(1u128<<127)) as i128))}else{Err("invalid UUID vector cell")},
            Varchar=>if let Value::Text(s)=v{self.assign_string(row,s.as_bytes())}else{Err("invalid VARCHAR vector cell")},
            Blob=>if let Value::Blob(b)=v{self.assign_string(row,b)}else{Err("invalid BLOB vector cell")},
            BitString=>if let Value::BitString(b)=v{self.assign_string(row,&export_bit(b).ok_or("invalid native BIT value")?)}else{Err("invalid BIT vector cell")},
            _=>Err("unsupported physical scalar vector type"),
        }
    }
    fn write_sequence(&mut self,row:usize,values:impl IntoIterator<Item=Value>,len:usize)->VectorResult<()>{
        if row>=self.capacity{return Err("vector row out of range");}
        let start=match self.shape.kind{
            CVectorKind::Array(n) if n==len=>row*n,
            CVectorKind::Array(_)=>return Err("array cardinality mismatch"),
            CVectorKind::List=>self.list_size,
            _=>return Err("not a sequence vector"),
        };
        let end=start.checked_add(len).ok_or("sequence capacity overflow")?;
        let child=&mut self.children[0];
        child.grow(end)?;
        let mut actual=0;
        for (i,value) in values.into_iter().enumerate(){
            if i>=len{return Err("sequence length mismatch");}
            child.write_value(start+i,&value)?;actual+=1;
        }
        if actual!=len{return Err("sequence length mismatch");}
        if self.shape.kind==CVectorKind::List{
            self.write(row,DuckListEntry{offset:start as u64,length:len as u64})?;
            self.list_size=end;
        }
        self.mark(row,true)
    }
    fn write_nested(&mut self,row:usize,value:&nested::NestedValue)->VectorResult<()>{
        use nested::NestedValue as V;
        if matches!(value,V::Null){return self.set_null(row);}
        if row>=self.capacity{return Err("vector row out of range");}
        match (self.shape.kind,value){
            (CVectorKind::Scalar,v)=>{
                let value=match v{
                    V::Boolean(v)=>Value::Boolean(*v),V::Text(v)=>Value::Text(v.as_str().into()),
                    V::Blob(v)=>Value::Blob(v.as_slice().into()),V::FloatKey(k)=>if self.shape.ty==T::Float{
                        Value::float(crate::numeric::float_from_key(*k) as f64)
                    }else{Value::Float(*k)},
                    V::Integer(n) if self.shape.ty.unsigned()=>Value::Unsigned(u128::try_from(*n).map_err(|_|"invalid unsigned value")?),
                    V::Integer(n)=>Value::Integer(*n),
                    V::Decimal(n)=>if let T::Decimal(d)=self.shape.ty{
                        Value::Decimal(crate::numeric::Decimal::from_scaled(d,*n).map_err(|_|"invalid decimal value")?)
                    }else{return Err("invalid decimal type");},
                    _=>return Err("invalid nested scalar"),
                };
                self.write_scalar(row,&value)
            }
            (CVectorKind::Json,V::Json(text))=>self.assign_string(row,text.as_bytes()),
            (CVectorKind::Enum,V::Enum(index))=>match self.shape.stride{
                1=>self.write(row,u8::try_from(*index).map_err(|_|"enum index overflow")?),
                2=>self.write(row,*index),4=>self.write(row,u32::from(*index)),_=>Err("invalid enum layout"),
            },
            (CVectorKind::Struct,V::Struct(values))|(CVectorKind::Struct,V::Sequence(values))=>{
                if values.len()!=self.children.len(){return Err("struct cardinality mismatch");}
                for (child,value) in self.children.iter_mut().zip(values){child.write_nested(row,value)?;}
                self.mark(row,true)
            }
            (CVectorKind::Union,V::Union(tag,value))=>{
                let selected=usize::from(*tag)+1;
                if selected>=self.children.len(){return Err("union tag out of range");}
                self.children[0].write(row,*tag)?;
                for (index,child) in self.children.iter_mut().enumerate().skip(1){
                    if index==selected{child.write_nested(row,value)?;}else{child.set_null(row)?;}
                }
                self.mark(row,true)
            }
            (CVectorKind::List,V::Sequence(values))|(CVectorKind::Array(_),V::Sequence(values))=>{
                let start=match self.shape.kind{
                    CVectorKind::Array(n) if n==values.len()=>row*n,
                    CVectorKind::Array(_)=>return Err("array cardinality mismatch"),
                    _=>self.list_size,
                };
                let end=start.checked_add(values.len()).ok_or("list capacity overflow")?;
                self.children[0].grow(end)?;
                for (i,value) in values.iter().enumerate(){self.children[0].write_nested(start+i,value)?;}
                if self.shape.kind==CVectorKind::List{
                    self.write(row,DuckListEntry{offset:start as u64,length:values.len() as u64})?;
                    self.list_size=end;
                }
                self.mark(row,true)
            }
            (CVectorKind::Map,V::Map(values))=>{
                let start=self.list_size;let end=start.checked_add(values.len()).ok_or("map capacity overflow")?;
                self.children[0].grow(end)?;
                for (i,(k,v)) in values.iter().enumerate(){
                    let child=&mut self.children[0];child.mark(start+i,true)?;
                    child.children[0].write_nested(start+i,k)?;child.children[1].write_nested(start+i,v)?;
                }
                self.write(row,DuckListEntry{offset:start as u64,length:values.len() as u64})?;
                self.list_size=end;Ok(())
            }
            _=>Err("nested vector layout mismatch"),
        }
    }
    fn write_value(&mut self,row:usize,v:&Value)->VectorResult<()>{
        if matches!(v,Value::Null){return self.set_null(row);}
        match v{
            Value::Nested(schema,bytes)=>{
                let schema=N::decode_schema(schema).map_err(|_|"invalid nested schema")?;
                let value=schema.decode_value(bytes).map_err(|_|"invalid nested vector value")?;
                self.write_nested(row,&value)
            }
            Value::Map(k,v,bytes)=>{
                let schema=nested::catalog_map_schema(T::Map(*k,*v)).ok_or("invalid map schema")?;
                let value=schema.decode_value(bytes).map_err(|_|"invalid map vector value")?;
                self.write_nested(row,&value)
            }
            Value::BigIntList(v)=>self.write_sequence(row,v.iter().map(|v|v.map_or(Value::Null,|n|Value::Integer(n as i128))),v.len()),
            Value::UBigIntList(v)=>self.write_sequence(row,v.iter().map(|v|v.map_or(Value::Null,|n|Value::Unsigned(n as u128))),v.len()),
            Value::BoolList(v)=>self.write_sequence(row,v.iter().map(|v|v.map_or(Value::Null,Value::Boolean)),v.len()),
            Value::TextList(v)=>self.write_sequence(row,v.iter().map(|v|v.as_ref().map_or(Value::Null,|s|Value::Text(s.clone()))),v.len()),
            Value::FloatList(v)=>self.write_sequence(row,v.iter().map(|v|v.map_or(Value::Null,Value::Float)),v.len()),
            Value::DecimalList(v)=>self.write_sequence(row,v.iter().map(|v|v.map_or(Value::Null,Value::Decimal)),v.len()),
            _=>self.write_scalar(row,v),
        }
    }
}
pub struct DuckDataChunk{size:usize,vectors:Vec<Box<DuckVector>>}
impl DuckDataChunk{
    fn new(types:&[T])->VectorResult<Self>{
        if types.len()>256{return Err("chunk column limit");}
        let mut shapes=Vec::with_capacity(types.len());let mut bytes=0usize;
        for &t in types{
            let shape=VectorShape::new(t)?;
            bytes=bytes.checked_add(shape.cost(C_VECTOR_SIZE)?).ok_or("chunk allocation overflow")?;
            if bytes>C_VECTOR_MAX_BYTES{return Err("chunk allocation budget");}
            shapes.push(shape);
        }
        let vectors=shapes.into_iter().map(|s|DuckVector::new(s,C_VECTOR_SIZE,false).map(Box::new))
            .collect::<VectorResult<Vec<_>>>()?;
        Ok(Self{size:0,vectors})
    }
    fn from_rows(types:&[T],rows:&[Vec<Value>])->VectorResult<Self>{
        if rows.len()>C_VECTOR_SIZE{return Err("chunk row limit");}
        let mut chunk=Self::new(types)?;
        for (r,row) in rows.iter().enumerate(){
            if row.len()!=types.len(){return Err("chunk schema mismatch");}
            for (vector,value) in chunk.vectors.iter_mut().zip(row){vector.write_value(r,value)?;}
        }
        chunk.size=rows.len();Ok(chunk)
    }
}
fn vector_failure(message:&str){LAST_ERROR.with(|v|*v.borrow_mut()=message.into());}
unsafe fn vector_mut<'a>(p:*mut DuckVector)->Option<&'a mut DuckVector>{
    if p.is_null()||!p.is_aligned(){None}else{unsafe{p.as_mut()}}
}
unsafe fn chunk_mut<'a>(p:*mut DuckDataChunk)->Option<&'a mut DuckDataChunk>{
    if p.is_null()||!p.is_aligned(){None}else{unsafe{p.as_mut()}}
}
#[no_mangle]pub extern "C" fn duckdb_vector_size()->u64{C_VECTOR_SIZE as u64}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_data_chunk(types:*const *mut DuckHandle,n:u64)->*mut DuckDataChunk{
    let Ok(n)=usize::try_from(n)else{return ptr::null_mut();};
    if n>256||n!=0&&(types.is_null()||!types.is_aligned()){return ptr::null_mut();}
    let mut native=Vec::with_capacity(n);
    for i in 0..n{
        let Some(t)=(unsafe{logical(*types.add(i))})else{return ptr::null_mut();};native.push(t);
    }
    match DuckDataChunk::new(&native){Ok(c)=>Box::into_raw(Box::new(c)),Err(e)=>{vector_failure(e);ptr::null_mut()}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_data_chunk(p:*mut *mut DuckDataChunk){
    if output(p).is_err(){return;}
    let v=unsafe{ptr::replace(p,ptr::null_mut())};if !v.is_null(){drop(unsafe{Box::from_raw(v)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_data_chunk_reset(p:*mut DuckDataChunk){
    if let Some(c)=unsafe{chunk_mut(p)}{c.size=0;for v in &mut c.vectors{v.reset();}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_data_chunk_get_column_count(p:*mut DuckDataChunk)->u64{
    unsafe{chunk_mut(p)}.map_or(0,|c|c.vectors.len() as u64)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_data_chunk_get_size(p:*mut DuckDataChunk)->u64{
    unsafe{chunk_mut(p)}.map_or(0,|c|c.size as u64)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_data_chunk_set_size(p:*mut DuckDataChunk,n:u64){
    if let Some(c)=unsafe{chunk_mut(p)}{
        if n<=C_VECTOR_SIZE as u64{c.size=n as usize;}else{vector_failure("chunk size exceeds vector capacity");}
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_data_chunk_get_vector(p:*mut DuckDataChunk,i:u64)->*mut DuckVector{
    let Ok(i)=usize::try_from(i)else{return ptr::null_mut();};
    unsafe{chunk_mut(p)}.and_then(|c|c.vectors.get_mut(i)).map_or(ptr::null_mut(),|v|&mut **v)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_vector(t:*mut DuckHandle,capacity:u64)->*mut DuckVector{
    let (Some(t),Ok(n))=(unsafe{logical(t)},usize::try_from(capacity))else{return ptr::null_mut();};
    match VectorShape::new(t).and_then(|s|DuckVector::new(s,n,true)){
        Ok(v)=>Box::into_raw(Box::new(v)),Err(e)=>{vector_failure(e);ptr::null_mut()}
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_vector(p:*mut *mut DuckVector){
    if output(p).is_err(){return;}
    let raw=unsafe{*p};
    if unsafe{vector_mut(raw)}.is_some_and(|v|v.owned){
        unsafe{*p=ptr::null_mut();drop(Box::from_raw(raw));}
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_vector_get_column_type(p:*mut DuckVector)->*mut DuckHandle{
    logical_handle(unsafe{vector_mut(p)}.map(|v|v.shape.ty))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_vector_get_data(p:*mut DuckVector)->*mut c_void{
    unsafe{vector_mut(p)}.filter(|v|!v.data.is_empty()).map_or(ptr::null_mut(),|v|v.data.as_mut_ptr().cast())
}
#[no_mangle]pub unsafe extern "C" fn duckdb_vector_get_validity(p:*mut DuckVector)->*mut u64{
    unsafe{vector_mut(p)}.and_then(|v|v.validity.as_mut()).map_or(ptr::null_mut(),|v|v.as_mut_ptr())
}
#[no_mangle]pub unsafe extern "C" fn duckdb_vector_ensure_validity_writable(p:*mut DuckVector){
    if let Some(v)=unsafe{vector_mut(p)}{v.ensure_validity();}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_validity_row_is_valid(p:*mut u64,row:u64)->bool{
    if p.is_null(){return true;}
    let Ok(row)=usize::try_from(row)else{return false;};
    if !p.is_aligned(){return false;}
    unsafe{*p.add(row/64)&(1u64<<(row%64))!=0}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_validity_set_row_validity(p:*mut u64,row:u64,valid:bool){
    let Ok(row)=usize::try_from(row)else{return;};
    if p.is_null()||!p.is_aligned(){return;}
    let entry=unsafe{&mut *p.add(row/64)};let mask=1u64<<(row%64);
    if valid{*entry|=mask;}else{*entry&=!mask;}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_validity_set_row_invalid(p:*mut u64,row:u64){unsafe{duckdb_validity_set_row_validity(p,row,false)}}
#[no_mangle]pub unsafe extern "C" fn duckdb_validity_set_row_valid(p:*mut u64,row:u64){unsafe{duckdb_validity_set_row_validity(p,row,true)}}
#[no_mangle]pub unsafe extern "C" fn duckdb_vector_assign_string_element_len(p:*mut DuckVector,i:u64,s:*const c_char,len:u64){
    let (Ok(i),Ok(len),Some(v))=(usize::try_from(i),usize::try_from(len),unsafe{vector_mut(p)})else{return;};
    if len>crate::text::MAX_BYTES||s.is_null()&&len!=0{vector_failure("invalid vector string length");return;}
    let bytes=if len==0{&[][..]}else{unsafe{std::slice::from_raw_parts(s.cast::<u8>(),len)}};
    // Copy first, since the source can refer into the same vector.
    let bytes=bytes.to_vec();
    if let Err(e)=v.assign_string(i,&bytes){vector_failure(e);}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_vector_assign_string_element(p:*mut DuckVector,i:u64,s:*const c_char){
    let Ok(bytes)=(unsafe{c_input(s,crate::text::MAX_BYTES)})else{return;};
    unsafe{duckdb_vector_assign_string_element_len(p,i,s,bytes.len() as u64)}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_list_vector_get_child(p:*mut DuckVector)->*mut DuckVector{
    unsafe{vector_mut(p)}.filter(|v|matches!(v.shape.kind,CVectorKind::List|CVectorKind::Map))
        .and_then(|v|v.children.get_mut(0)).map_or(ptr::null_mut(),|v|&mut **v)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_list_vector_get_size(p:*mut DuckVector)->u64{
    unsafe{vector_mut(p)}.filter(|v|matches!(v.shape.kind,CVectorKind::List|CVectorKind::Map)).map_or(0,|v|v.list_size as u64)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_list_vector_reserve(p:*mut DuckVector,n:u64)->u32{
    let (Some(v),Ok(n))=(unsafe{vector_mut(p)},usize::try_from(n))else{return 1;};
    if !matches!(v.shape.kind,CVectorKind::List|CVectorKind::Map){return 1;}
    match v.children[0].grow(n){Ok(())=>0,Err(e)=>{vector_failure(e);1}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_list_vector_set_size(p:*mut DuckVector,n:u64)->u32{
    let (Some(v),Ok(n))=(unsafe{vector_mut(p)},usize::try_from(n))else{return 1;};
    if !matches!(v.shape.kind,CVectorKind::List|CVectorKind::Map)||n>v.children[0].capacity{return 1;}
    v.list_size=n;0
}
#[no_mangle]pub unsafe extern "C" fn duckdb_struct_vector_get_child(p:*mut DuckVector,i:u64)->*mut DuckVector{
    let Ok(i)=usize::try_from(i)else{return ptr::null_mut();};
    unsafe{vector_mut(p)}.filter(|v|matches!(v.shape.kind,CVectorKind::Struct|CVectorKind::Union))
        .and_then(|v|v.children.get_mut(i)).map_or(ptr::null_mut(),|v|&mut **v)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_array_vector_get_child(p:*mut DuckVector)->*mut DuckVector{
    unsafe{vector_mut(p)}.filter(|v|matches!(v.shape.kind,CVectorKind::Array(_)))
        .and_then(|v|v.children.get_mut(0)).map_or(ptr::null_mut(),|v|&mut **v)
}
// Legacy column arrays differ from vector buffers: VARCHAR is char**,
// BLOB is duckdb_blob[], DECIMAL is always hugeint, and precision-specific
// timestamps are converted to microseconds. Never expose a vector buffer
// with an incompatible layout as a deprecated result column.
struct LegacyColumn{
    data:Option<Vec<u64>>,nulls:Vec<bool>,_payloads:Vec<Box<[u8]>>,bytes:usize,
}
fn legacy_precise_timestamp(n:i64,ty:T)->Option<i64>{
    if n==i64::MIN||n==i64::MAX{return export_timestamp(n);}
    let micros=match ty{
        T::TimestampS=>n.checked_mul(1_000_000)?,
        T::TimestampMs=>n.checked_mul(1_000)?,
        T::TimestampNs=>n/1_000,
        _=>return None,
    };
    if micros==i64::MIN||micros==i64::MAX{return None;}
    export_timestamp(micros)
}
impl LegacyColumn{
    fn build(ty:T,rows:&[Vec<Value>],col:usize,budget:usize)->VectorResult<Self>{
        use T::*;
        if rows.len()>C_VECTOR_MAX_CAPACITY{return Err("legacy result row limit");}
        let ordinary=matches!(ty,Boolean|TinyInt|SmallInt|Integer|BigInt|UTinyInt|USmallInt|UInteger|UBigInt|
            HugeInt|UHugeInt|Float|Double|Date|Time|Timestamp|TimestampTz|Interval);
        let shape=if ordinary{Some(VectorShape::new(ty)?)}else{None};
        let stride=match ty{
            Varchar=>std::mem::size_of::<*mut c_char>(),
            Blob=>std::mem::size_of::<DuckBlob>(),
            Decimal(_)=>std::mem::size_of::<DuckHugeInt>(),
            TimestampS|TimestampMs|TimestampNs=>std::mem::size_of::<i64>(),
            _=>shape.as_ref().map_or(0,|s|s.stride),
        };
        let raw=rows.len().checked_mul(stride).ok_or("legacy column overflow")?;
        let words=raw.checked_add(7).ok_or("legacy column overflow")?/8;
        let mut bytes=words.checked_mul(8).and_then(|b|b.checked_add(rows.len()))
            .and_then(|b|b.checked_add(256)).ok_or("legacy column overflow")?;
        // Reserve the temporary native vector's worst-case validity cost.
        if let Some(shape)=&shape{
            let temporary=shape.cost(rows.len())?;
            if temporary.checked_add(rows.len()).and_then(|b|b.checked_add(256)).map_or(true,|b|b>budget){
                return Err("legacy result allocation budget");
            }
        }
        if bytes>budget{return Err("legacy result allocation budget");}
        let mut out=Self{data:None,nulls:vec![false;rows.len()],_payloads:Vec::new(),bytes:0};
        if stride==0{
            // Upstream legacy API skips unsupported complex columns.
            out.bytes=bytes;return Ok(out);
        }
        let mut vector=shape.map(|s|DuckVector::new(s,rows.len(),false)).transpose()?;
        if vector.is_none(){out.data=Some(vec![0u64;words]);}
        for (i,row) in rows.iter().enumerate(){
            let v=row.get(col).ok_or("legacy result schema mismatch")?;
            if matches!(v,Value::Null){out.nulls[i]=true;continue;}
            if let Some(vector)=vector.as_mut(){vector.write_scalar(i,v)?;continue;}
            // The destination is preallocated; write exactly the legacy stride.
            let dst=unsafe{out.data.as_mut().expect("legacy storage").as_mut_ptr().cast::<u8>().add(i*stride)};
            match (ty,v){
                (Varchar,Value::Text(text))=>{
                    bytes=bytes.checked_add(text.len()).and_then(|b|b.checked_add(65)).ok_or("legacy string overflow")?;
                    if bytes>budget{return Err("legacy result allocation budget");}
                    let mut payload=Vec::with_capacity(text.len()+1);
                    payload.extend_from_slice(text.as_bytes());payload.push(0);
                    let mut payload=payload.into_boxed_slice();
                    unsafe{dst.cast::<*mut c_char>().write_unaligned(payload.as_mut_ptr().cast());}
                    out._payloads.push(payload);
                }
                (Blob,Value::Blob(blob))=>{
                    bytes=bytes.checked_add(blob.len().max(1)).and_then(|b|b.checked_add(64)).ok_or("legacy blob overflow")?;
                    if bytes>budget{return Err("legacy result allocation budget");}
                    let mut payload=if blob.is_empty(){vec![0]}else{blob.to_vec()}.into_boxed_slice();
                    unsafe{dst.cast::<DuckBlob>().write_unaligned(DuckBlob{data:payload.as_mut_ptr().cast(),size:blob.len() as u64});}
                    out._payloads.push(payload);
                }
                (Decimal(d),Value::Decimal(v)) if v.ty()==d=>{
                    unsafe{dst.cast::<DuckHugeInt>().write_unaligned(huge(v.coefficient()));}
                }
                (TimestampS,Value::TimestampS(n))|(TimestampMs,Value::TimestampMs(n))|(TimestampNs,Value::TimestampNs(n))=>{
                    let micros=legacy_precise_timestamp(*n,ty).ok_or("legacy timestamp out of range")?;
                    unsafe{dst.cast::<i64>().write_unaligned(micros);}
                }
                _=>return Err("legacy result value/type mismatch"),
            }
        }
        if let Some(vector)=vector{out.data=Some(vector.data);}
        out.bytes=bytes;Ok(out)
    }
}
unsafe fn legacy_column(result:*mut DuckResult,col:u64)->(*mut c_void,*mut bool){
    let empty=(ptr::null_mut(),ptr::null_mut());
    let (Some(r),Ok(col))=(unsafe{result_state(result)},usize::try_from(col))else{return empty;};
    if r.error.is_some()||r.chunk_error.get().is_some(){return empty;}
    let Some(&ty)=r.types.get(col)else{return empty;};
    let Some(ResultSet::Rows{rows,..})=r.rows.as_deref()else{return empty;};
    let Ok(mut cache)=r.borrowed_strings.lock()else{return empty;};
    if cache.access==ResultAccess::Chunk{return empty;}
    if !cache.columns.contains_key(&col){
        let built=catch_unwind(AssertUnwindSafe(||LegacyColumn::build(ty,rows,col,C_VECTOR_MAX_BYTES.saturating_sub(cache.bytes))));
        let column=match built{
            Ok(Ok(column))=>column,
            Ok(Err(e))=>{vector_failure(e);return empty;}
            Err(_)=>{vector_failure("legacy result materialization panicked");return empty;}
        };
        cache.bytes+=column.bytes;cache.columns.insert(col,column);
    }
    cache.access=ResultAccess::Legacy;
    let column=cache.columns.get_mut(&col).expect("published column");
    let data=column.data.as_mut().filter(|v|!v.is_empty()).map_or(ptr::null_mut(),|v|v.as_mut_ptr().cast());
    let mask=if column.nulls.is_empty(){ptr::null_mut()}else{column.nulls.as_mut_ptr()};
    (data,mask)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_column_data(result:*mut DuckResult,col:u64)->*mut c_void{
    unsafe{legacy_column(result,col)}.0
}
#[no_mangle]pub unsafe extern "C" fn duckdb_nullmask_data(result:*mut DuckResult,col:u64)->*mut bool{
    unsafe{legacy_column(result,col)}.1
}

fn result_chunk_count(r:&OwnedResult)->usize{
    if r.borrowed_strings.lock().map_or(true,|c|c.access==ResultAccess::Legacy){return 0;}
    match r.rows.as_deref(){Some(ResultSet::Rows{rows,..})=>rows.len().div_ceil(C_VECTOR_SIZE),_=>0}
}
fn result_chunk(r:&OwnedResult,i:usize)->*mut DuckDataChunk{
    if r.error.is_some()||r.chunk_error.get().is_some(){return ptr::null_mut();}
    let Some(ResultSet::Rows{rows,..})=r.rows.as_deref()else{return ptr::null_mut();};
    let Some(start)=i.checked_mul(C_VECTOR_SIZE)else{return ptr::null_mut();};
    if start>=rows.len(){return ptr::null_mut();}
    if !claim_result_access(r,ResultAccess::Chunk){return ptr::null_mut();}
    let end=start.saturating_add(C_VECTOR_SIZE).min(rows.len());
    match DuckDataChunk::from_rows(&r.types,&rows[start..end]){
        Ok(c)=>Box::into_raw(Box::new(c)),
        Err(e)=>{let _=r.chunk_error.set(cstring(e));ptr::null_mut()}
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_result_chunk_count(r:DuckResult)->u64{
    unsafe{result_state(&r)}.map_or(0,|r|result_chunk_count(r) as u64)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_result_get_chunk(r:DuckResult,i:u64)->*mut DuckDataChunk{
    let (Some(r),Ok(i))=(unsafe{result_state(&r)},usize::try_from(i))else{return ptr::null_mut();};
    result_chunk(r,i)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_fetch_chunk(r:DuckResult)->*mut DuckDataChunk{
    let Some(r)=(unsafe{result_state(&r)})else{return ptr::null_mut();};
    if !claim_result_access(r,ResultAccess::Chunk){return ptr::null_mut();}
    #[cfg(feature="arrow")]
    if let Some(stream)=&r.stream{
        if r.chunk_error.get().is_some(){return ptr::null_mut();}
        let result=catch_unwind(AssertUnwindSafe(||->Result<Option<DuckDataChunk>,String>{
            let mut cursor=stream.lock().map_err(|_|"native streaming cursor poisoned".to_owned())?;
            let Some(active)=cursor.as_mut()else{return Ok(None);};
            let result=active.next_chunk(&r.types);
            if !matches!(&result,Ok(Some(_))){*cursor=None;}
            result
        }));
        return match result{
            Ok(Ok(Some(chunk)))=>Box::into_raw(Box::new(chunk)),
            Ok(Ok(None))=>ptr::null_mut(),
            Ok(Err(e))=>{let _=r.chunk_error.set(cstring(&e));ptr::null_mut()},
            Err(_)=>{let _=r.chunk_error.set(cstring("native streaming fetch panicked"));ptr::null_mut()},
        };
    }
    let Ok(mut next)=r.next_chunk.lock()else{return ptr::null_mut();};
    let c=result_chunk(r,*next);
    if !c.is_null(){*next+=1;}c
}

#[no_mangle]pub unsafe extern "C" fn duckdb_stream_fetch_chunk(r:DuckResult)->*mut DuckDataChunk{
    if !unsafe{duckdb_result_is_streaming(r)}{return ptr::null_mut();}
    unsafe{duckdb_fetch_chunk(r)}
}

#[cfg(test)]
mod c_chunk_tests{
    use super::*;
    #[test]fn result_chunk_has_native_physical_layout_and_owns_its_strings(){
        unsafe{
            let mut r=DuckResult::default();
            let types=Arc::new(vec![T::Integer,T::Varchar,T::BigIntList]);
            let rows=vec![
                vec![Value::Integer(-7),Value::Text("a short".into()),Value::BigIntList(vec![Some(2),None].into())],
                vec![Value::Null,Value::Text("long value longer than twelve".into()),Value::BigIntList(vec![Some(9)].into())],
            ];
            let result=ResultSet::Rows{columns:vec!["id".into(),"name".into(),"items".into()],rows};
            publish_result(&mut r,OwnedResult{#[cfg(feature="arrow")]stream:None,rows:Some(Arc::new(result)),types,names:vec![cstring("id"),cstring("name"),cstring("items")],
                error:None,next_chunk:Mutex::new(0),chunk_error:OnceLock::new(),borrowed_strings:Mutex::new(BorrowedStrings::default()),statement_kind:None});
            assert_eq!(duckdb_result_chunk_count(r),1);
            let mut chunk=duckdb_fetch_chunk(r);assert!(!chunk.is_null());
            assert!(duckdb_fetch_chunk(r).is_null());duckdb_destroy_result(&mut r);
            assert_eq!(duckdb_data_chunk_get_size(chunk),2);
            let id=duckdb_data_chunk_get_vector(chunk,0);
            assert_eq!(*duckdb_vector_get_data(id).cast::<i32>(),-7);
            assert!(!duckdb_validity_row_is_valid(duckdb_vector_get_validity(id),1));
            let names=duckdb_vector_get_data(duckdb_data_chunk_get_vector(chunk,1)).cast::<DuckStringT>();
            let long=*names.add(1);assert!(!duckdb_string_is_inlined(long));
            let bytes=std::slice::from_raw_parts(duckdb_string_t_data(names.add(1)).cast::<u8>(),duckdb_string_t_length(long) as usize);
            assert_eq!(bytes,b"long value longer than twelve");
            let list=duckdb_data_chunk_get_vector(chunk,2);
            assert_eq!(duckdb_list_vector_get_size(list),3);
            let child=duckdb_list_vector_get_child(list);
            assert_eq!(*duckdb_vector_get_data(child).cast::<i64>().add(2),9);
            assert!(!duckdb_validity_row_is_valid(duckdb_vector_get_validity(child),1));
            duckdb_data_chunk_reset(chunk);assert_eq!(duckdb_data_chunk_get_size(chunk),0);
            assert_eq!(duckdb_list_vector_get_size(list),0);
            duckdb_destroy_data_chunk(&mut chunk);assert!(chunk.is_null());
        }
    }
}

// Read back the upstream physical vector layouts for the appender.
// Validation happens before any data is published to the database.
impl DuckVector{
    fn is_valid(&self,row:usize)->VectorResult<bool>{
        if row>=self.capacity{return Err("vector row out of range");}
        Ok(self.validity.as_ref().map_or(true,|v|v[row/64]&(1u64<<(row%64))!=0))
    }
    fn read<Q:Copy>(&self,row:usize)->VectorResult<Q>{
        if row>=self.capacity||std::mem::size_of::<Q>()!=self.shape.stride{return Err("vector physical read mismatch");}
        Ok(unsafe{self.data.as_ptr().cast::<u8>().add(row*self.shape.stride).cast::<Q>().read_unaligned()})
    }
    fn read_bytes(&self,row:usize)->VectorResult<Vec<u8>>{
        let mut raw=self.read::<DuckStringT>(row)?;
        let len=duckdb_string_t_length(raw) as usize;
        if len>crate::text::MAX_BYTES{return Err("vector string exceeds native value limit");}
        let p=unsafe{duckdb_string_t_data(&mut raw)};
        if len==0{return Ok(Vec::new());}
        if p.is_null(){return Err("invalid vector string pointer");}
        // As with upstream DuckDB, callers who populate raw vector memory
        // must supply valid storage for any out-of-line string pointer.
        Ok(unsafe{std::slice::from_raw_parts(p.cast::<u8>(),len)}.to_vec())
    }
    fn read_scalar(&self,row:usize)->VectorResult<Value>{
        use T::*;
        if !self.is_valid(row)?{return Ok(Value::Null);}
        macro_rules! read_as{($ty:ty,$variant:ident,$wide:ty)=>{Value::$variant(self.read::<$ty>(row)? as $wide)}}
        Ok(match self.shape.ty{
            Boolean=>match self.read::<u8>(row)?{0=>Value::Boolean(false),1=>Value::Boolean(true),_=>return Err("invalid boolean byte")},
            TinyInt=>read_as!(i8,Integer,i128),SmallInt=>read_as!(i16,Integer,i128),
            Integer=>read_as!(i32,Integer,i128),BigInt=>read_as!(i64,Integer,i128),
            UTinyInt=>read_as!(u8,Unsigned,u128),USmallInt=>read_as!(u16,Unsigned,u128),
            UInteger=>read_as!(u32,Unsigned,u128),UBigInt=>read_as!(u64,Unsigned,u128),
            HugeInt=>Value::Integer(signed(self.read::<DuckHugeInt>(row)?)),
            UHugeInt=>Value::Unsigned(unsigned(self.read::<DuckUHugeInt>(row)?)),
            Float=>Value::float(self.read::<f32>(row)? as f64),Double=>Value::float(self.read::<f64>(row)?),
            Decimal(d)=>{
                let coefficient=match self.shape.stride{
                    2=>self.read::<i16>(row)? as i128,4=>self.read::<i32>(row)? as i128,
                    8=>self.read::<i64>(row)? as i128,16=>signed(self.read::<DuckHugeInt>(row)?),
                    _=>return Err("invalid decimal vector layout"),
                };
                Value::Decimal(crate::numeric::Decimal::from_scaled(d,coefficient).map_err(|_|"invalid decimal coefficient")?)
            }
            Date=>Value::Date(import_date(self.read::<i32>(row)?).ok_or("invalid C ABI temporal coordinate")?),Time=>Value::Time(checked_time(self.read::<i64>(row)?).ok_or("invalid C ABI temporal coordinate")?),
            TimeTz=>Value::TimeTz(import_time_tz(DuckTimeTz{bits:self.read::<u64>(row)?}).ok_or("invalid C ABI TIMETZ coordinate")?),
            Timestamp=>Value::Timestamp(import_timestamp(self.read::<i64>(row)?).ok_or("invalid C ABI temporal coordinate")?),TimestampS=>Value::TimestampS(import_timestamp(self.read::<i64>(row)?).ok_or("invalid C ABI temporal coordinate")?),
            TimestampMs=>Value::TimestampMs(import_timestamp(self.read::<i64>(row)?).ok_or("invalid C ABI temporal coordinate")?),TimestampNs=>Value::TimestampNs(import_timestamp(self.read::<i64>(row)?).ok_or("invalid C ABI temporal coordinate")?),
            TimestampTz=>Value::TimestampTz(import_timestamp(self.read::<i64>(row)?).ok_or("invalid C ABI temporal coordinate")?),
            Interval=>{let i=self.read::<DuckInterval>(row)?;Value::Interval(crate::temporal::Interval{months:i.months,days:i.days,micros:i.micros})}
            Uuid=>Value::Uuid((signed(self.read::<DuckHugeInt>(row)?) as u128)^(1u128<<127)),
            Varchar=>Value::Text(String::from_utf8(self.read_bytes(row)?).map_err(|_|"invalid VARCHAR UTF-8")?.into()),
            Blob=>Value::Blob(self.read_bytes(row)?.into()),
            BitString=>Value::BitString(import_bit(&self.read_bytes(row)?).ok_or("invalid C BIT value")?.into_bytes().into()),
            _=>return Err("unsupported physical scalar vector type"),
        })
    }
    fn range(&self,row:usize)->VectorResult<std::ops::Range<usize>>{
        let entry=self.read::<DuckListEntry>(row)?;
        let start=usize::try_from(entry.offset).map_err(|_|"list offset overflow")?;
        let len=usize::try_from(entry.length).map_err(|_|"list length overflow")?;
        let end=start.checked_add(len).ok_or("list range overflow")?;
        if end>self.list_size||end>self.children[0].capacity||len>nested::MAX_ELEMENTS{return Err("invalid list entry");}
        Ok(start..end)
    }
    fn read_nested(&self,row:usize)->VectorResult<nested::NestedValue>{
        use nested::NestedValue as V;
        if !self.is_valid(row)?{return Ok(V::Null);}
        match self.shape.kind{
            CVectorKind::Scalar=>{
                let value=self.read_scalar(row)?;
                nested_atom(&value,&N::Scalar(self.shape.ty)).ok_or("invalid nested scalar")
            }
            CVectorKind::Json=>Ok(V::Json(String::from_utf8(self.read_bytes(row)?).map_err(|_|"invalid JSON UTF-8")?)),
            CVectorKind::Enum=>{
                let index=match self.shape.stride{
                    1=>self.read::<u8>(row)? as u16,2=>self.read::<u16>(row)?,
                    4=>u16::try_from(self.read::<u32>(row)?).map_err(|_|"enum index overflow")?,
                    _=>return Err("invalid enum layout"),
                };Ok(V::Enum(index))
            }
            CVectorKind::List=>Ok(V::Sequence(self.range(row)?.map(|i|self.children[0].read_nested(i)).collect::<VectorResult<Vec<_>>>()?)),
            CVectorKind::Array(n)=>{
                let start=row.checked_mul(n).ok_or("array offset overflow")?;
                Ok(V::Sequence((start..start+n).map(|i|self.children[0].read_nested(i)).collect::<VectorResult<Vec<_>>>()?))
            }
            CVectorKind::Struct=>Ok(V::Struct(self.children.iter().map(|c|c.read_nested(row)).collect::<VectorResult<Vec<_>>>()?)),
            CVectorKind::Union=>{
                let tag=self.children[0].read::<u8>(row)?;
                let child=self.children.get(usize::from(tag)+1).ok_or("invalid union tag")?;
                Ok(V::Union(tag,Box::new(child.read_nested(row)?)))
            }
            CVectorKind::Map=>{
                let child=&self.children[0];
                let entries=self.range(row)?.map(|i|Ok((child.children[0].read_nested(i)?,child.children[1].read_nested(i)?)))
                    .collect::<VectorResult<Vec<_>>>()?;
                Ok(V::Map(entries))
            }
        }
    }
    fn read_value(&self,row:usize)->VectorResult<Value>{
        if !self.is_valid(row)?{return Ok(Value::Null);}
        if self.shape.kind==CVectorKind::Scalar{return self.read_scalar(row);}
        let schema=nested::catalog_schema(self.shape.ty).map_err(|_|"invalid vector schema")?;
        let value=self.read_nested(row)?;
        let bytes=schema.encode_value(&value).map_err(|_|"invalid nested vector data")?;
        let T::Nested(schema)=nested::intern_catalog_schema(&schema).map_err(|_|"nested schema budget")?else{return Err("invalid nested domain");};
        Ok(Value::Nested(schema,bytes.into()))
    }
}

// An affine selection run is s(j)=a+j. On pointer-free, fixed-width
// numeric domains, the observation at every output position is precisely
// the source physical cell and its validity bit. No Value conversion,
// intermediate row objects, or arithmetic on payloads is needed.
fn raw_numeric(v:&DuckVector)->bool{
    use T::*;
    v.shape.kind==CVectorKind::Scalar&&matches!(v.shape.ty,TinyInt|SmallInt|Integer|BigInt|HugeInt|
        UTinyInt|USmallInt|UInteger|UBigInt|UHugeInt|Float|Double)
}
fn copy_fixed_span(src:&DuckVector,dst:&mut DuckVector,start:usize,out:usize,len:usize){
    let stride=src.shape.stride;
    // Both vectors are independently owned, with admitted bounds and equal
    // strides. All bit patterns in this restricted numeric family are valid
    // physical representations, including exact floating-point payloads.
    unsafe{ptr::copy_nonoverlapping(src.data.as_ptr().cast::<u8>().add(start*stride),
        dst.data.as_mut_ptr().cast::<u8>().add(out*stride),len*stride);}
    if src.validity.is_none()&&dst.validity.is_none(){return;}
    dst.ensure_validity();
    let target=dst.validity.as_mut().expect("validity allocated");
    let mut left=len;let mut s=start;let mut d=out;
    while left>0{
        let n=left.min(64-d%64);
        let word=match &src.validity{
            None=>u64::MAX,
            Some(mask)=>{
                let shift=s%64;
                let mut value=mask[s/64]>>shift;
                if shift!=0{value|=mask.get(s/64+1).copied().unwrap_or(0)<<(64-shift);}
                value
            }
        };
        let low=if n==64{u64::MAX}else{(1u64<<n)-1};
        let mask=low<<(d%64);
        target[d/64]=(target[d/64]&!mask)|((word&low)<<(d%64));
        s+=n;d+=n;left-=n;
    }
}
fn fixed_gather(src:&DuckVector,dst:&mut DuckVector,indices:&[u32],offset:usize)->VectorResult<usize>{
    if !raw_numeric(src)||src.shape.ty!=dst.shape.ty||
        offset.checked_add(indices.len()).map_or(true,|end|end>dst.capacity)||
        indices.iter().any(|&i|i as usize>=src.capacity){
        return Err("selection destination or source mismatch");
    }
    // Validate all indices before any write. Decompose into maximal +1
    // affine runs; repeated/reordered indices retain their multiplicity.
    let mut at=0;let mut runs=0;
    while at<indices.len(){
        let start=indices[at] as usize;
        let mut end=at+1;
        while end<indices.len()&&indices[end] as usize==start+end-at{end+=1;}
        copy_fixed_span(src,dst,start,offset+at,end-at);
        at=end;runs+=1;
    }
    Ok(runs)
}
fn fixed_gather_in_place(v:&mut DuckVector,indices:&[u32],offset:usize)->VectorResult<()>{
    if offset.checked_add(indices.len()).map_or(true,|end|end>v.capacity){return Err("selection destination mismatch");}
    if indices.is_empty(){return Ok(());}
    // Preserve snapshot semantics when source and destination alias.
    let mut temporary=DuckVector::new(v.shape.clone(),indices.len(),false)?;
    fixed_gather(v,&mut temporary,indices,0)?;
    copy_fixed_span(&temporary,v,0,offset,indices.len());Ok(())
}
pub struct DuckSelection{indices:Vec<u32>}
#[no_mangle]pub extern "C" fn duckdb_create_selection_vector(n:u64)->*mut DuckSelection{
    let Ok(n)=usize::try_from(n)else{return ptr::null_mut();};
    if n>C_VECTOR_MAX_CAPACITY{return ptr::null_mut();}
    Box::into_raw(Box::new(DuckSelection{indices:vec![0;n]}))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_selection_vector(p:*mut DuckSelection){
    if !p.is_null()&&p.is_aligned(){drop(unsafe{Box::from_raw(p)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_selection_vector_get_data_ptr(p:*mut DuckSelection)->*mut u32{
    unsafe{p.as_mut()}.map_or(ptr::null_mut(),|s|s.indices.as_mut_ptr())
}
#[no_mangle]pub unsafe extern "C" fn duckdb_vector_copy_sel(src:*mut DuckVector,dst:*mut DuckVector,sel:*mut DuckSelection,
    src_count:u64,src_offset:u64,dst_offset:u64){
    let (Ok(count),Ok(offset),Ok(dst_offset))=(usize::try_from(src_count),usize::try_from(src_offset),usize::try_from(dst_offset))else{return;};
    let Some(sel)=(unsafe{sel.as_ref()})else{return;};
    if offset>count||count>sel.indices.len(){vector_failure("invalid selection range");return;}
    let indices=&sel.indices[offset..count];
    if src==dst{
        if let Some(v)=unsafe{vector_mut(src)}{
            if raw_numeric(v){
                if let Err(e)=fixed_gather_in_place(v,indices,dst_offset){vector_failure(e);}
                return;
            }
        }
    }else if !src.is_null()&&src.is_aligned(){
        let source=unsafe{&*src};
        if raw_numeric(source){
            let Some(target)=(unsafe{vector_mut(dst)})else{return;};
            if let Err(e)=fixed_gather(source,target,indices,dst_offset){vector_failure(e);}
            return;
        }
    }
    // Snapshot the selected values first, permitting src == dst.
    let values={
        let Some(src)=(unsafe{vector_mut(src)})else{return;};
        let values=sel.indices[offset..count].iter().map(|&i|src.read_value(i as usize)).collect::<VectorResult<Vec<_>>>();
        match values{Ok(v)=>(src.shape.ty,v),Err(e)=>{vector_failure(e);return;}}
    };
    let Some(dst)=(unsafe{vector_mut(dst)})else{return;};
    if dst.shape.ty!=values.0||dst_offset.checked_add(values.1.len()).map_or(true,|n|n>dst.capacity){vector_failure("selection destination mismatch");return;}
    for (i,value) in values.1.iter().enumerate(){if let Err(e)=dst.write_value(dst_offset+i,value){vector_failure(e);return;}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_slice_vector(vector:*mut DuckVector,sel:*mut DuckSelection,len:u64){
    let (Ok(len),Some(sel),Some(v))=(usize::try_from(len),unsafe{sel.as_ref()},unsafe{vector_mut(vector)})else{return;};
    if len>sel.indices.len()||len>v.capacity{vector_failure("invalid vector slice");return;}
    // The logical slice is materialized into an independent flat vector.
    // No dangling references to the selection object or overwritten data.
    let result=(||->VectorResult<DuckVector>{
        let mut out=DuckVector::new(v.shape.clone(),v.capacity,v.owned)?;
        if raw_numeric(v){fixed_gather(v,&mut out,&sel.indices[..len],0)?;}
        else{for (i,&index) in sel.indices[..len].iter().enumerate(){out.write_value(i,&v.read_value(index as usize)?)?;}}
        Ok(out)
    })();
    match result{Ok(out)=>*v=out,Err(e)=>vector_failure(e)}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_vector_reference_value(vector:*mut DuckVector,value:*mut DuckValue){
    let (Some(v),Some(value))=(unsafe{vector_mut(vector)},unsafe{owned_value(value)})else{return;};
    if value.ty.is_some_and(|t|t!=v.shape.ty){vector_failure("constant vector type mismatch");return;}
    let result=(||->VectorResult<DuckVector>{
        let mut out=DuckVector::new(v.shape.clone(),v.capacity,v.owned)?;
        for i in 0..v.capacity{out.write_value(i,&value.value)?;}
        Ok(out)
    })();
    match result{Ok(out)=>*v=out,Err(e)=>vector_failure(e)}
}

pub struct DuckErrorData{kind:u32,message:Option<CString>}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_error_data(kind:u32,message:*const c_char)->*mut DuckErrorData{
    let message=if message.is_null(){None}else{
        let Ok(bytes)=(unsafe{c_input(message,MAX_SQL)})else{return ptr::null_mut();};
        Some(cstring(&String::from_utf8_lossy(bytes)))
    };
    Box::into_raw(Box::new(DuckErrorData{kind,message}))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_error_data(p:*mut *mut DuckErrorData){
    if output(p).is_err(){return;}
    let p=unsafe{ptr::replace(p,ptr::null_mut())};if !p.is_null(){drop(unsafe{Box::from_raw(p)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_error_data_error_type(p:*mut DuckErrorData)->u32{
    unsafe{p.as_ref()}.map_or(0,|e|e.kind)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_error_data_message(p:*mut DuckErrorData)->*const c_char{
    unsafe{p.as_ref()}.and_then(|e|e.message.as_ref()).map_or(ptr::null(),|s|s.as_ptr())
}
#[no_mangle]pub unsafe extern "C" fn duckdb_error_data_has_error(p:*mut DuckErrorData)->bool{
    unsafe{p.as_ref()}.is_some_and(|e|e.message.is_some())
}

// Appenders batch native values and use one MVCC INSERT per flush.
// They never construct SQL from foreign value strings.
const APPENDER_ROWS:usize=2048;
const APPENDER_BYTES:usize=64*1024*1024;
pub struct DuckAppender{
    connection:u64,schema:String,table:String,columns:Vec<(String,T)>,selected:Option<Vec<usize>>,
    pending:Vec<Option<Value>>,rows:Vec<Vec<Option<Value>>>,bytes:usize,error:Option<CString>,closed:bool,
}
impl DuckAppender{
    fn new(connection:u64,schema:String,table:String)->Self{
        Self{connection,schema,table,columns:Vec::new(),selected:None,pending:Vec::new(),
            rows:Vec::new(),bytes:0,error:None,closed:false}
    }
    fn active(&self)->Vec<(String,T)>{
        match &self.selected{Some(indices)=>indices.iter().map(|&i|self.columns[i].clone()).collect(),None=>self.columns.clone()}
    }
    fn width(&self)->usize{self.selected.as_ref().map_or(self.columns.len(),Vec::len)}
    fn fail(&mut self,message:impl AsRef<str>)->u32{
        if self.error.is_none(){self.error=Some(cstring(message.as_ref()));}1
    }
    fn load_columns(&mut self)->Result<(),String>{
        let c=connection(self.connection).map_err(|(_,s)|s)?;
        let columns=c.lock().map_err(|_|"appender connection poisoned")?
            .native_table_description(&self.schema,&self.table).map_err(|e|format!("{e:?}"))?;
        if columns.is_empty(){return Err("appender target metadata mismatch".into());}
        self.columns=columns.into_iter().map(|(name,ty,_)|(name,ty)).collect();Ok(())
    }
    fn value_bytes(value:&Option<Value>)->usize{
        match value{
            Some(Value::Text(s))=>s.len().saturating_add(64),
            Some(Value::Blob(b)|Value::BitString(b)|Value::Nested(_,b)|Value::Map(_,_,b))=>b.len().saturating_add(64),
            Some(Value::TextList(v))=>v.iter().map(|s|s.as_ref().map_or(16,|s|s.len().saturating_add(16))).fold(64,usize::saturating_add),
            Some(Value::BigIntList(v))=>v.len().saturating_mul(16).saturating_add(64),
            Some(Value::UBigIntList(v))=>v.len().saturating_mul(16).saturating_add(64),
            Some(Value::BoolList(v))=>v.len().saturating_mul(2).saturating_add(64),
            Some(Value::FloatList(v))=>v.len().saturating_mul(16).saturating_add(64),
            Some(Value::DecimalList(v))=>v.len().saturating_mul(32).saturating_add(64),
            _=>64,
        }
    }
    fn append(&mut self,value:Option<Value>)->u32{
        if self.closed||self.error.is_some(){return 1;}
        if self.pending.len()>=self.width(){return self.fail("too many values in appender row");}
        let charge=Self::value_bytes(&value);
        if charge>APPENDER_BYTES.saturating_sub(self.bytes){return self.fail("appender byte budget exceeded");}
        self.bytes+=charge;self.pending.push(value);0
    }
    fn finish_row(&mut self)->u32{
        if self.closed||self.error.is_some(){return 1;}
        if self.pending.len()!=self.width(){return self.fail("incomplete appender row");}
        self.rows.push(std::mem::take(&mut self.pending));
        if self.rows.len()>=APPENDER_ROWS{self.flush()}else{0}
    }
    fn flush(&mut self)->u32{
        if self.error.is_some(){return 1;}
        if self.closed{return 0;}
        if !self.pending.is_empty(){return self.fail("cannot flush incomplete appender row");}
        if self.rows.is_empty(){return 0;}
        let columns=self.active();
        let result=connection(self.connection).map_err(|(_,s)|s).and_then(|conn|{
            let mut connection=conn.lock().map_err(|_|"appender connection poisoned".to_owned())?;
            connection.append_native_rows(&self.schema,&self.table,&columns,&self.rows).map_err(|e|format!("{e:?}"))
        });
        self.rows.clear();self.bytes=0;
        match result{Ok(_)=>0,Err(e)=>self.fail(e)}
    }
    fn append_chunk(&mut self,chunk:&DuckDataChunk)->u32{
        if self.closed||self.error.is_some(){return 1;}
        if !self.pending.is_empty()||chunk.vectors.len()!=self.width(){return self.fail("chunk/appender width mismatch");}
        let mut rows=Vec::with_capacity(chunk.size);let mut bytes=0usize;
        for i in 0..chunk.size{
            let mut row=Vec::with_capacity(chunk.vectors.len());
            for v in &chunk.vectors{
                let value=match v.read_value(i){Ok(v)=>Some(v),Err(e)=>return self.fail(e)};
                bytes=bytes.saturating_add(Self::value_bytes(&value));
                if bytes>APPENDER_BYTES{return self.fail("appender chunk byte budget exceeded");}
                row.push(value);
            }
            rows.push(row);
        }
        if self.rows.len()+rows.len()>APPENDER_ROWS||bytes>APPENDER_BYTES.saturating_sub(self.bytes){
            if self.flush()!=0{return 1;}
        }
        self.bytes+=bytes;self.rows.extend(rows);
        if self.rows.len()>=APPENDER_ROWS{self.flush()}else{0}
    }
}
unsafe fn appender_mut<'a>(p:*mut DuckAppender)->Option<&'a mut DuckAppender>{
    if p.is_null()||!p.is_aligned(){None}else{unsafe{p.as_mut()}}
}
unsafe fn catalog_name(p:*const c_char,default:Option<&str>)->Result<String,String>{
    if p.is_null(){return default.map(str::to_owned).ok_or("missing catalog identifier".into());}
    let bytes=unsafe{c_input(p,4096)}.map_err(|(_,s)|s)?;
    let name=std::str::from_utf8(bytes).map_err(|_|"invalid identifier UTF-8")?.to_ascii_lowercase();
    if !crate::sql::catalog_identifier(&name){return Err("invalid catalog identifier".into());}
    Ok(name)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_create(connection:*mut DuckHandle,schema:*const c_char,table:*const c_char,out:*mut *mut DuckAppender)->u32{
    unsafe{duckdb_appender_create_ext(connection,ptr::null(),schema,table,out)}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_create_ext(connection:*mut DuckHandle,catalog:*const c_char,schema:*const c_char,
    table:*const c_char,out:*mut *mut DuckAppender)->u32{
    if output(out).is_err(){return 1;}unsafe{*out=ptr::null_mut();}
    let Some(id)=(unsafe{handle_id(connection,1)})else{return 1;};
    let mut a=DuckAppender::new(id,"main".into(),String::new());
    let result=(||->Result<(),String>{
        let catalog=unsafe{catalog_name(catalog,Some("main"))}?;
        if catalog!="main"&&catalog!="memory"{return Err("attached catalogs not supported".into());}
        a.schema=unsafe{catalog_name(schema,Some("main"))}?;
        a.table=unsafe{catalog_name(table,None)}?;
        a.load_columns()
    })();
    let status=match result{Ok(())=>0,Err(e)=>a.fail(e)};
    unsafe{*out=Box::into_raw(Box::new(a));}status
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_column_count(p:*mut DuckAppender)->u64{
    unsafe{appender_mut(p)}.map_or(0,|a|a.width() as u64)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_column_type(p:*mut DuckAppender,i:u64)->*mut DuckHandle{
    let Ok(i)=usize::try_from(i)else{return ptr::null_mut();};
    logical_handle(unsafe{appender_mut(p)}.and_then(|a|{
        let i=if let Some(active)=&a.selected{*active.get(i)?}else{i};
        a.columns.get(i).map(|(_,t)|*t)
    }))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_error(p:*mut DuckAppender)->*const c_char{
    unsafe{appender_mut(p)}.and_then(|a|a.error.as_ref()).map_or(ptr::null(),|e|e.as_ptr())
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_error_data(p:*mut DuckAppender)->*mut DuckErrorData{
    let Some(a)=(unsafe{appender_mut(p)})else{return ptr::null_mut();};
    Box::into_raw(Box::new(DuckErrorData{kind:if a.error.is_some(){17}else{0},message:a.error.clone()}))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_flush(p:*mut DuckAppender)->u32{
    unsafe{appender_mut(p)}.map_or(1,DuckAppender::flush)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_clear(p:*mut DuckAppender)->u32{
    let Some(a)=(unsafe{appender_mut(p)})else{return 1;};
    if a.error.is_some()||a.closed{return 1;}
    a.rows.clear();a.pending.clear();a.bytes=0;0
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_close(p:*mut DuckAppender)->u32{
    let Some(a)=(unsafe{appender_mut(p)})else{return 1;};
    let status=a.flush();a.closed=true;status
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_destroy(p:*mut *mut DuckAppender)->u32{
    if output(p).is_err(){return 1;}
    let raw=unsafe{ptr::replace(p,ptr::null_mut())};
    if raw.is_null(){return 1;}
    let status=unsafe{duckdb_appender_close(raw)};
    drop(unsafe{Box::from_raw(raw)});status
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_add_column(p:*mut DuckAppender,name:*const c_char)->u32{
    let Some(a)=(unsafe{appender_mut(p)})else{return 1;};
    if a.closed||a.flush()!=0{return 1;}
    let name=match unsafe{catalog_name(name,None)}{Ok(n)=>n,Err(e)=>return a.fail(e)};
    let Some(index)=a.columns.iter().position(|(n,_)|n==&name)else{return a.fail("unknown appender column");};
    if a.selected.as_ref().is_some_and(|s|s.contains(&index)){return a.fail("duplicate appender column");}
    a.selected.get_or_insert_with(Vec::new).push(index);0
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_clear_columns(p:*mut DuckAppender)->u32{
    let Some(a)=(unsafe{appender_mut(p)})else{return 1;};
    if a.closed||a.flush()!=0{return 1;}a.selected=None;0
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_begin_row(p:*mut DuckAppender)->u32{
    unsafe{appender_mut(p)}.map_or(1,|a|u32::from(a.closed||a.error.is_some()))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_appender_end_row(p:*mut DuckAppender)->u32{
    unsafe{appender_mut(p)}.map_or(1,DuckAppender::finish_row)
}
unsafe fn append_native(p:*mut DuckAppender,value:Option<Value>)->u32{
    unsafe{appender_mut(p)}.map_or(1,|a|a.append(value))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_default(p:*mut DuckAppender)->u32{unsafe{append_native(p,None)}}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_null(p:*mut DuckAppender)->u32{unsafe{append_native(p,Some(Value::Null))}}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_bool(p:*mut DuckAppender,v:bool)->u32{unsafe{append_native(p,Some(Value::Boolean(v)))}}
macro_rules! append_integer{
    ($name:ident,$ty:ty,$variant:ident,$wide:ty)=>{
        #[no_mangle]pub unsafe extern "C" fn $name(p:*mut DuckAppender,v:$ty)->u32{
            unsafe{append_native(p,Some(Value::$variant(v as $wide)))}
        }
    };
}
append_integer!(duckdb_append_int8,i8,Integer,i128);
append_integer!(duckdb_append_int16,i16,Integer,i128);
append_integer!(duckdb_append_int32,i32,Integer,i128);
append_integer!(duckdb_append_int64,i64,Integer,i128);
append_integer!(duckdb_append_uint8,u8,Unsigned,u128);
append_integer!(duckdb_append_uint16,u16,Unsigned,u128);
append_integer!(duckdb_append_uint32,u32,Unsigned,u128);
append_integer!(duckdb_append_uint64,u64,Unsigned,u128);
#[no_mangle]pub unsafe extern "C" fn duckdb_append_hugeint(p:*mut DuckAppender,v:DuckHugeInt)->u32{unsafe{append_native(p,Some(Value::Integer(signed(v))))}}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_uhugeint(p:*mut DuckAppender,v:DuckUHugeInt)->u32{unsafe{append_native(p,Some(Value::Unsigned(unsigned(v))))}}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_double(p:*mut DuckAppender,v:f64)->u32{unsafe{append_native(p,Some(Value::float(v)))}}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_float(p:*mut DuckAppender,v:f32)->u32{unsafe{duckdb_append_double(p,v as f64)}}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_date(p:*mut DuckAppender,v:DuckDate)->u32{
    let Some(n)=import_date(v.days)else{return 1;};
    unsafe{append_native(p,Some(Value::Date(n)))}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_time(p:*mut DuckAppender,v:DuckTime)->u32{
    let Some(n)=checked_time(v.micros)else{return 1;};
    unsafe{append_native(p,Some(Value::Time(n)))}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_timestamp(p:*mut DuckAppender,v:DuckTimestamp)->u32{
    let Some(n)=import_timestamp(v.micros)else{return 1;};
    unsafe{append_native(p,Some(Value::Timestamp(n)))}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_interval(p:*mut DuckAppender,v:DuckInterval)->u32{
    unsafe{append_native(p,Some(Value::Interval(crate::temporal::Interval{months:v.months,days:v.days,micros:v.micros})))}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_value(p:*mut DuckAppender,v:*mut DuckValue)->u32{
    let Some(v)=(unsafe{owned_value(v)})else{return 1;};
    unsafe{append_native(p,Some(v.value.clone()))}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_varchar_length(p:*mut DuckAppender,v:*const c_char,n:u64)->u32{
    let mut value=unsafe{duckdb_create_varchar_length(v,n)};
    if value.is_null(){return 1;}
    let status=unsafe{duckdb_append_value(p,value)};unsafe{duckdb_destroy_value(&mut value);}status
}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_varchar(p:*mut DuckAppender,v:*const c_char)->u32{
    let Ok(bytes)=(unsafe{c_input(v,crate::text::MAX_BYTES)})else{return 1;};
    unsafe{duckdb_append_varchar_length(p,v,bytes.len() as u64)}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_blob(p:*mut DuckAppender,v:*const c_void,n:u64)->u32{
    let mut value=unsafe{duckdb_create_blob(v.cast(),n)};
    if value.is_null(){return 1;}
    let status=unsafe{duckdb_append_value(p,value)};unsafe{duckdb_destroy_value(&mut value);}status
}
#[no_mangle]pub unsafe extern "C" fn duckdb_append_data_chunk(p:*mut DuckAppender,chunk:*mut DuckDataChunk)->u32{
    let (Some(a),Some(chunk))=(unsafe{appender_mut(p)},unsafe{chunk_mut(chunk)})else{return 1;};
    a.append_chunk(chunk)
}

#[cfg(test)]
mod c_appender_tests{
    use super::*;
    #[test]fn appender_default_chunk_and_constraint_rollback(){
        unsafe{
            let(mut db,mut conn)=(ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);assert_eq!(duckdb_connect(db,&mut conn),0);
            let mut r=DuckResult::default();
            assert_eq!(duckdb_query(conn,b"CREATE TABLE t(id INTEGER PRIMARY KEY, label VARCHAR DEFAULT 'default')\0".as_ptr().cast(),&mut r),0);
            duckdb_destroy_result(&mut r);
            let mut app=ptr::null_mut();
            assert_eq!(duckdb_appender_create(conn,ptr::null(),b"t\0".as_ptr().cast(),&mut app),0);
            assert_eq!(duckdb_append_int32(app,1),0);assert_eq!(duckdb_append_default(app),0);
            assert_eq!(duckdb_appender_end_row(app),0);assert_eq!(duckdb_appender_flush(app),0);
            assert_eq!(duckdb_query(conn,b"SELECT id,label FROM t\0".as_ptr().cast(),&mut r),0);
            let mut chunk=duckdb_fetch_chunk(r);assert!(!chunk.is_null());
            duckdb_destroy_result(&mut r);
            let id=duckdb_vector_get_data(duckdb_data_chunk_get_vector(chunk,0)).cast::<i32>();*id=2;
            assert_eq!(duckdb_append_data_chunk(app,chunk),0);duckdb_destroy_data_chunk(&mut chunk);
            assert_eq!(duckdb_appender_flush(app),0);
            assert_eq!(duckdb_append_int32(app,3),0);assert_eq!(duckdb_append_null(app),0);assert_eq!(duckdb_appender_end_row(app),0);
            assert_eq!(duckdb_append_int32(app,1),0);assert_eq!(duckdb_append_null(app),0);assert_eq!(duckdb_appender_end_row(app),0);
            assert_ne!(duckdb_appender_flush(app),0);assert!(!duckdb_appender_error(app).is_null());
            assert_ne!(duckdb_appender_destroy(&mut app),0);assert!(app.is_null());
            assert_eq!(duckdb_query(conn,b"SELECT COUNT(*) AS n FROM t\0".as_ptr().cast(),&mut r),0);
            assert_eq!(duckdb_value_int64(&mut r,0,0),2);
            duckdb_destroy_result(&mut r);duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
}

// Pending execution owns a copy of the prepared template and bindings.
// Execution is cooperative at the native statement boundary; a single
// work unit currently materializes the result.
enum PendingExecution{
    Waiting(u64,crate::database::PreparedSql,Vec<crate::database::ParameterValue>),
    Ready(Option<(Arc<ResultSet>,Arc<Vec<T>>)>),
    #[cfg(feature="arrow")]
    ReadyStream(Option<crate::database::arrow::ArrowSqlScan>),
    Failed(CString),
    Taken,
}
pub struct DuckPending{state:PendingExecution,statement_kind:Option<crate::sql::StatementKind>,allow_streaming:bool}
impl DuckPending{
    fn status(&self)->u32{
        match &self.state{PendingExecution::Waiting(..)=>1,PendingExecution::Ready(Some(_))=>0,
            #[cfg(feature="arrow")]
            PendingExecution::ReadyStream(Some(_))=>0,_=>2}
    }
    fn execute_task(&mut self)->u32{
        if !matches!(&self.state,PendingExecution::Waiting(..)){return self.status();}
        let PendingExecution::Waiting(id,template,values)=std::mem::replace(&mut self.state,PendingExecution::Taken)else{unreachable!()};
        #[cfg(feature="arrow")]
        if self.allow_streaming&&template.statement_kind()==crate::sql::StatementKind::Select{
            let result=catch_unwind(AssertUnwindSafe(||->Outcome<crate::database::arrow::ArrowSqlScan>{
                let conn=connection(id)?;let mut c=conn.lock().map_err(|_|poisoned())?;
                c.query_prepared_arrow_stream(&template,&values).map_err(db_fault)
            }));
            self.state=match result{
                Ok(Ok(scan))=>PendingExecution::ReadyStream(Some(scan)),
                Ok(Err((_,e)))=>PendingExecution::Failed(cstring(&e)),
                Err(_)=>PendingExecution::Failed(cstring("native pending stream panicked")),
            };
            return self.status();
        }
        let result=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||->Outcome<(Arc<ResultSet>,Arc<Vec<T>>)>{
            let conn=connection(id)?;let mut c=conn.lock().map_err(|_|poisoned())?;
            let (types,result)=c.execute_prepared_typed(&template,&values).map_err(db_fault)?;
            Ok((Arc::new(result),Arc::new(types)))
        }));
        self.state=match result{
            Ok(Ok(v))=>PendingExecution::Ready(Some(v)),
            Ok(Err((_,e)))=>PendingExecution::Failed(cstring(&e)),
            Err(_)=>PendingExecution::Failed(cstring("native pending operation panicked")),
        };
        self.status()
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_pending_prepared(p:*mut DuckHandle,out:*mut *mut DuckPending)->u32{
    unsafe{pending_prepared_impl(p,out,false)}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_pending_prepared_streaming(p:*mut DuckHandle,out:*mut *mut DuckPending)->u32{
    unsafe{pending_prepared_impl(p,out,true)}
}
unsafe fn pending_prepared_impl(p:*mut DuckHandle,out:*mut *mut DuckPending,allow_streaming:bool)->u32{
    if output(out).is_err(){return 1;}unsafe{*out=ptr::null_mut();}
    let result=unsafe{handle_id(p,2)}.ok_or_else(invalid).and_then(prepared::pending_snapshot);
    let state=match result{Ok((id,template,values))=>PendingExecution::Waiting(id,template,values),Err((_,e))=>PendingExecution::Failed(cstring(&e))};
    let status=u32::from(matches!(&state,PendingExecution::Failed(_)));
    let statement_kind=match &state{PendingExecution::Waiting(_,template,_)=>Some(template.statement_kind()),_=>None};
    unsafe{*out=Box::into_raw(Box::new(DuckPending{state,statement_kind,allow_streaming}));}status
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_pending(p:*mut *mut DuckPending){
    if output(p).is_err(){return;}let raw=unsafe{ptr::replace(p,ptr::null_mut())};if !raw.is_null(){drop(unsafe{Box::from_raw(raw)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_pending_error(p:*mut DuckPending)->*const c_char{
    match unsafe{p.as_ref()}.map(|p|&p.state){Some(PendingExecution::Failed(e))=>e.as_ptr(),_=>ptr::null()}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_pending_execute_check_state(p:*mut DuckPending)->u32{
    unsafe{p.as_ref()}.map_or(2,DuckPending::status)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_pending_execute_task(p:*mut DuckPending)->u32{
    unsafe{p.as_mut()}.map_or(2,DuckPending::execute_task)
}
#[no_mangle]pub extern "C" fn duckdb_pending_execution_is_finished(state:u32)->bool{matches!(state,0|2)}
#[no_mangle]pub unsafe extern "C" fn duckdb_execute_pending(p:*mut DuckPending,out:*mut DuckResult)->u32{
    if !out.is_null()&&output(out).is_err(){return 1;}
    if !out.is_null(){unsafe{out.write(DuckResult::default());}}
    let Some(p)=(unsafe{p.as_mut()})else{return query_failure(out,cstring("invalid pending query"));};
    p.execute_task();
    match &mut p.state{
        PendingExecution::Ready(result)=>{
            let Some((rows,types))=result.take()else{return query_failure(out,cstring("pending result already consumed"));};
            let names=match rows.as_ref(){ResultSet::Rows{columns,..}=>columns.iter().map(|s|cstring(s)).collect(),_=>Vec::new()};
            publish_result(out,OwnedResult{#[cfg(feature="arrow")]stream:None,rows:Some(rows),types,names,error:None,next_chunk:Mutex::new(0),chunk_error:OnceLock::new(),borrowed_strings:Mutex::new(BorrowedStrings::default()),statement_kind:p.statement_kind})
        }
        #[cfg(feature="arrow")]
        PendingExecution::ReadyStream(scan)=>match scan.take(){Some(scan)=>publish_stream(out,scan,p.statement_kind),None=>query_failure(out,cstring("pending result already consumed"))},
        PendingExecution::Failed(e)=>query_failure(out,e.clone()),
        _=>query_failure(out,cstring("pending query is not ready")),
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_bind_parameter_index(p:*mut DuckHandle,out:*mut u64,name:*const c_char)->u32{
    if output(out).is_err(){return 1;}unsafe{*out=0;}
    let Some(id)=(unsafe{handle_id(p,2)})else{return 1;};
    let Ok(bytes)=(unsafe{c_input(name,MAX_SQL)})else{return 1;};
    let Ok(name)=std::str::from_utf8(bytes)else{return 1;};
    match prepared::parameter_index(id,name){Ok(index)=>{unsafe{*out=index as u64;}0},Err(_)=>1}
}

// Snapshot table descriptors have an independent lifetime.
pub struct DuckTableDescription{columns:Vec<(String,T,bool)>,error:Option<CString>}
#[no_mangle]pub unsafe extern "C" fn duckdb_table_description_create(conn:*mut DuckHandle,schema:*const c_char,table:*const c_char,out:*mut *mut DuckTableDescription)->u32{
    unsafe{duckdb_table_description_create_ext(conn,ptr::null(),schema,table,out)}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_table_description_create_ext(conn:*mut DuckHandle,catalog:*const c_char,schema:*const c_char,table:*const c_char,out:*mut *mut DuckTableDescription)->u32{
    if output(out).is_err(){return 1;}unsafe{*out=ptr::null_mut();}
    let mut description=DuckTableDescription{columns:Vec::new(),error:None};
    let result=(||->Result<Vec<(String,T,bool)>,String>{
        let id=unsafe{handle_id(conn,1)}.ok_or("invalid connection")?;
        let catalog=unsafe{catalog_name(catalog,Some("main"))}?;
        if catalog!="main"&&catalog!="memory"{return Err("attached catalogs not supported".into());}
        let schema=unsafe{catalog_name(schema,Some("main"))}?;
        let table=unsafe{catalog_name(table,None)}?;
        let c=connection(id).map_err(|(_,s)|s)?;
        let c=c.lock().map_err(|_|"connection poisoned")?;
        c.native_table_description(&schema,&table).map_err(|e|format!("{e:?}"))
    })();
    match result{Ok(columns)=>description.columns=columns,Err(e)=>description.error=Some(cstring(&e))}
    let status=u32::from(description.error.is_some());
    unsafe{*out=Box::into_raw(Box::new(description));}status
}
#[no_mangle]pub unsafe extern "C" fn duckdb_table_description_destroy(p:*mut *mut DuckTableDescription){
    if output(p).is_err(){return;}let v=unsafe{ptr::replace(p,ptr::null_mut())};if !v.is_null(){drop(unsafe{Box::from_raw(v)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_table_description_error(p:*mut DuckTableDescription)->*const c_char{
    unsafe{p.as_ref()}.and_then(|d|d.error.as_ref()).map_or(ptr::null(),|e|e.as_ptr())
}
#[no_mangle]pub unsafe extern "C" fn duckdb_table_description_get_column_count(p:*mut DuckTableDescription)->u64{
    unsafe{p.as_ref()}.map_or(0,|d|d.columns.len() as u64)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_table_description_get_column_type(p:*mut DuckTableDescription,index:u64)->*mut DuckHandle{
    logical_handle(unsafe{p.as_ref()}.and_then(|d|d.columns.get(usize::try_from(index).ok()?)).map(|(_,ty,_)|*ty))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_table_description_get_column_name(p:*mut DuckTableDescription,index:u64)->*mut c_char{
    unsafe{p.as_ref()}.and_then(|d|d.columns.get(usize::try_from(index).ok()?))
        .map_or(ptr::null_mut(),|(name,_,_)|allocated(name.as_bytes(),true).cast())
}
#[no_mangle]pub unsafe extern "C" fn duckdb_column_has_default(p:*mut DuckTableDescription,index:u64,out:*mut bool)->u32{
    if output(out).is_err(){return 1;}unsafe{*out=false;}
    let Some((_,_,has))=unsafe{p.as_ref()}.and_then(|d|d.columns.get(usize::try_from(index).ok()?))else{return 1;};
    unsafe{*out=*has;}0
}
#[no_mangle]pub unsafe extern "C" fn duckdb_valid_utf8_check(s:*const c_char,len:u64)->*mut DuckErrorData{
    let error=match usize::try_from(len){
        Ok(0)=>None,
        Ok(n) if !s.is_null()&&n<=isize::MAX as usize=>std::str::from_utf8(unsafe{std::slice::from_raw_parts(s.cast::<u8>(),n)}).err().map(|e|cstring(&e.to_string())),
        _=>Some(cstring("invalid UTF-8 input buffer")),
    };
    Box::into_raw(Box::new(DuckErrorData{kind:if error.is_some(){17}else{0},message:error}))
}

#[cfg(test)]
mod c_pending_catalog_tests{
    use super::*;
    #[cfg(feature="arrow")]
    #[test]fn prepared_and_pending_streaming_results_own_bound_values_and_snapshots(){
        unsafe{
            let(mut db,mut conn,mut stmt)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);assert_eq!(duckdb_connect(db,&mut conn),0);
            assert_eq!(duckdb_query(conn,c"CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (1),(2),(3),(4)".as_ptr(),ptr::null_mut()),0);
            assert_eq!(duckdb_prepare(conn,c"SELECT x FROM t WHERE x>=? ORDER BY x".as_ptr(),&mut stmt),0);
            assert_eq!(duckdb_bind_int64(stmt,1,2),0);
            let mut r=DuckResult::default();
            assert_eq!(duckdb_execute_prepared_streaming(stmt,&mut r),0);
            assert!(duckdb_result_is_streaming(r));assert_eq!(duckdb_column_count(&mut r),1);
            assert_eq!(duckdb_row_count(&mut r),0);assert_eq!(duckdb_result_chunk_count(r),0);
            assert!(duckdb_result_get_chunk(r,0).is_null());
            assert_eq!(duckdb_bind_int64(stmt,1,3),0);
            let mut pending=ptr::null_mut();
            assert_eq!(duckdb_pending_prepared_streaming(stmt,&mut pending),0);
            assert_eq!(duckdb_bind_int64(stmt,1,4),0);
            assert_eq!(duckdb_pending_execute_task(pending),0);
            let mut r2=DuckResult::default();assert_eq!(duckdb_execute_pending(pending,&mut r2),0);
            assert!(duckdb_result_is_streaming(r2));
            duckdb_destroy_pending(&mut pending);duckdb_destroy_prepare(&mut stmt);
            assert_eq!(duckdb_query(conn,c"UPDATE t SET x=100 WHERE x=3".as_ptr(),ptr::null_mut()),0);
            duckdb_disconnect(&mut conn);duckdb_close(&mut db);
            for (r,expected) in [(&mut r,vec![2i64,3,4]),(&mut r2,vec![3i64,4])]{
                let mut chunk=duckdb_stream_fetch_chunk(*r);
                assert!(!chunk.is_null());assert_eq!(duckdb_data_chunk_get_size(chunk),expected.len() as u64);
                let vector=duckdb_data_chunk_get_vector(chunk,0);
                assert_eq!(std::slice::from_raw_parts(duckdb_vector_get_data(vector).cast::<i64>(),expected.len()),expected);
                assert!(duckdb_fetch_chunk(*r).is_null());assert!(duckdb_result_error(r).is_null());
                duckdb_destroy_result(r);duckdb_destroy_data_chunk(&mut chunk);
            }
        }
    }

    #[test]fn pending_owns_parameter_snapshot(){
        unsafe{
            let(mut db,mut conn,mut stmt)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);assert_eq!(duckdb_connect(db,&mut conn),0);
            assert_eq!(duckdb_prepare(conn,b"SELECT $x AS v\0".as_ptr().cast(),&mut stmt),0);
            let mut index=0;assert_eq!(duckdb_bind_parameter_index(stmt,&mut index,b"x\0".as_ptr().cast()),0);
            assert_eq!(index,1);assert_eq!(duckdb_bind_int64(stmt,index,17),0);
            let mut pending=ptr::null_mut();assert_eq!(duckdb_pending_prepared(stmt,&mut pending),0);
            assert_eq!(duckdb_bind_int64(stmt,index,99),0);duckdb_destroy_prepare(&mut stmt);
            assert_eq!(duckdb_pending_execute_check_state(pending),1);
            assert_eq!(duckdb_pending_execute_task(pending),0);
            let mut result=DuckResult::default();assert_eq!(duckdb_execute_pending(pending,&mut result),0);
            assert_eq!(duckdb_value_int64(&mut result,0,0),17);
            duckdb_destroy_result(&mut result);duckdb_destroy_pending(&mut pending);
            duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
    #[test]fn descriptor_lifetime_and_defaults(){
        unsafe{
            let(mut db,mut conn)=(ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);assert_eq!(duckdb_connect(db,&mut conn),0);
            let mut result=DuckResult::default();
            assert_eq!(duckdb_query(conn,b"CREATE TABLE t(id INTEGER DEFAULT 42, v VARCHAR)\0".as_ptr().cast(),&mut result),0);
            duckdb_destroy_result(&mut result);
            let mut d=ptr::null_mut();
            assert_eq!(duckdb_table_description_create(conn,ptr::null(),b"t\0".as_ptr().cast(),&mut d),0);
            duckdb_disconnect(&mut conn);duckdb_close(&mut db);
            assert_eq!(duckdb_table_description_get_column_count(d),2);
            let mut has=false;assert_eq!(duckdb_column_has_default(d,0,&mut has),0);assert!(has);
            assert_eq!(duckdb_column_has_default(d,1,&mut has),0);assert!(!has);
            let name=duckdb_table_description_get_column_name(d,0);assert_eq!(CStr::from_ptr(name).to_bytes(),b"id");duckdb_free(name.cast());
            duckdb_table_description_destroy(&mut d);assert!(d.is_null());
        }
    }
}

// DuckDB BIT uses a one-byte leading padding count followed by MSB-first
// payload bytes with one-filled leading padding. The native codec uses
// a four-byte length and zero-filled trailing padding instead.
#[repr(C)]pub struct DuckBit{pub data:*mut u8,pub size:u64}
fn import_bit(bytes:&[u8])->Option<crate::bitstring::BitString>{
    let (&padding,payload)=bytes.split_first()?;
    if padding>7||payload.is_empty(){return None;}
    let n=payload.len().checked_mul(8)?.checked_sub(padding as usize)?;
    if n==0||n>crate::bitstring::MAX_BITS{return None;}
    let mask=if padding==0{0}else{0xffu8<<(8-padding)};
    if payload[0]&mask!=mask{return None;}
    let mut value=crate::bitstring::BitString::zeroed(n).ok()?;
    for i in 0..n{
        let at=i+padding as usize;
        if payload[at/8]&(0x80>>(at%8))!=0{value.set(i,true).ok()?;}
    }
    Some(value)
}
fn export_bit(bytes:&[u8])->Option<Vec<u8>>{
    let value=crate::bitstring::BitString::from_bytes(bytes).ok()?;
    let n=value.len();let padding=(8-n%8)%8;
    let mut out=vec![0;1+n.div_ceil(8)];out[0]=padding as u8;
    if padding!=0{out[1]=0xffu8<<(8-padding);}
    for i in 0..n{
        if value.get(i)==Some(true){let at=i+padding;out[1+at/8]|=0x80>>(at%8);}
    }
    Some(out)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_bit(input:DuckBit)->*mut DuckValue{
    let Ok(n)=usize::try_from(input.size)else{return ptr::null_mut();};
    if input.data.is_null()||n==0||n>crate::text::MAX_BYTES{return ptr::null_mut();}
    let bytes=unsafe{std::slice::from_raw_parts(input.data,n)};
    import_bit(bytes).map_or(ptr::null_mut(),|v|make_value(Some(T::BitString),Value::BitString(v.into_bytes().into())))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_get_bit(value:*mut DuckValue)->DuckBit{
    let bytes=match unsafe{owned_value(value)}.map(|v|&v.value){
        Some(Value::BitString(bytes))=>export_bit(bytes),
        Some(Value::Text(s))=>crate::bitstring::BitString::parse(s).ok().and_then(|v|export_bit(v.as_bytes())),
        _=>None,
    };
    let Some(bytes)=bytes else{return DuckBit{data:ptr::null_mut(),size:0};};
    let data=allocated(&bytes,false).cast::<u8>();
    DuckBit{data,size:if data.is_null(){0}else{bytes.len() as u64}}
}
#[cfg(test)]
mod c_bit_tests{
    use super::*;
    #[test]fn bit_c_value_owns_input_and_exports_independent_storage(){
        let mut bytes=[5u8,0xfd]; // logical 101; five leading one bits
        unsafe{
            let mut value=duckdb_create_bit(DuckBit{data:bytes.as_mut_ptr(),size:2});
            assert!(!value.is_null());
            bytes.fill(0);
            let exported=duckdb_get_bit(value);
            assert!(!exported.data.is_null());assert_eq!(exported.size,2);
            duckdb_destroy_value(&mut value);
            assert_eq!(std::slice::from_raw_parts(exported.data,2),&[5,0xfd]);
            duckdb_free(exported.data.cast());
        }
    }
    #[test]fn bit_wire_and_vector_roundtrip(){
        for n in 1..=33{
            let text=(0..n).map(|i|if i%3==0{'1'}else{'0'}).collect::<String>();
            let native=crate::bitstring::BitString::parse(&text).unwrap();
            let wire=export_bit(native.as_bytes()).unwrap();
            assert_eq!(import_bit(&wire).unwrap(),native);
            let mut vector=DuckVector::new(VectorShape::new(T::BitString).unwrap(),1,true).unwrap();
            let value=Value::BitString(native.into_bytes().into());
            vector.write_value(0,&value).unwrap();assert_eq!(vector.read_value(0).unwrap(),value);
        }
        assert!(import_bit(&[3,0x01]).is_none());
    }
}

// Trusted C scalar functions. Builder handles and registered overloads
// share callback metadata by Arc; destroying the builder never invalidates
// the registered function. The final owner releases extra_info exactly once.
type ScalarCallback=unsafe extern "C" fn(*mut DuckScalarInfo,*mut DuckDataChunk,*mut DuckVector);
type DeleteCallback=unsafe extern "C" fn(*mut c_void);
type ScalarBindCallback=unsafe extern "C" fn(*mut DuckScalarBindInfo);
type ScalarInitCallback=unsafe extern "C" fn(*mut DuckScalarInitInfo);
type CopyCallback=unsafe extern "C" fn(*mut c_void)->*mut c_void;
struct ScalarExtra{data:usize,destroy:Option<DeleteCallback>}
impl Drop for ScalarExtra{
    fn drop(&mut self){if let Some(f)=self.destroy{unsafe{f(self.data as *mut c_void);}}}
}
#[derive(Clone,Default)]
pub struct DuckScalarFunction{
    name:String,parameters:Vec<T>,varargs:Option<T>,result:Option<T>,
    callback:Option<ScalarCallback>,bind:Option<ScalarBindCallback>,init:Option<ScalarInitCallback>,extra:Option<Arc<ScalarExtra>>,special:bool,
    volatile:bool,invalid:bool,
}
pub struct DuckScalarSet{name:String,functions:Vec<DuckScalarFunction>}
// Fields are dropped in declaration order: worker state may refer to
// the bind data, which may in turn refer to registration extra_info.
struct ScalarExecutionOwner{worker:Mutex<Option<Option<Arc<ScalarExtra>>>>,bind_data:Option<Arc<ScalarExtra>>,extra:Option<Arc<ScalarExtra>>}
pub struct DuckScalarInfo{extra:usize,bind_data:usize,state:usize,error:Option<String>}
pub struct DuckScalarBindInfo{context:u64,extra:usize,arguments:Vec<crate::bindings::foreign_scalar::ScalarArgument>,data:Option<Arc<ScalarExtra>>,copy:Option<CopyCallback>,error:Option<String>}
pub struct DuckScalarInitInfo{context:u64,extra:usize,bind_data:usize,state:Option<Arc<ScalarExtra>>,error:Option<String>}
impl DuckScalarFunction{
    fn spec(&self,name:&str)->Result<crate::bindings::foreign_scalar::ScalarSpec,String>{
        if self.invalid||name.is_empty(){return Err("invalid C scalar function descriptor".into());}
        let result=self.result.ok_or("missing C scalar return type")?;
        let callback=self.callback.ok_or("missing C scalar callback")?;
        // Validate physical layouts before publishing a registration.
        for t in self.parameters.iter().copied().chain(self.varargs).chain(std::iter::once(result)){
            VectorShape::new(t)?.cost(C_VECTOR_SIZE)?;
        }
        let extra=self.extra.clone();let special=self.special;let bind=self.bind;let init=self.init;
        let prepare=Arc::new(move |context:u64,arguments:&[crate::bindings::foreign_scalar::ScalarArgument]|
            ->Result<Arc<crate::bindings::foreign_scalar::ScalarCallback>,String>{
            let extra=extra.clone();
            let extra_ptr=extra.as_ref().map_or(0,|v|v.data);
            let mut bind_info=DuckScalarBindInfo{context,extra:extra_ptr,arguments:arguments.to_vec(),data:None,copy:None,error:None};
            if let Some(bind)=bind{
                LAST_ERROR.with(|e|e.borrow_mut().clear());
                unsafe{bind(&mut bind_info);}
                if let Some(e)=bind_info.error.take(){return Err(e);}
                let diagnostic=LAST_ERROR.with(|e|e.borrow().clone());if !diagnostic.is_empty(){return Err(diagnostic);}
            }
            // Native plans do not clone opaque foreign bind data: the
            // bound expression owns it and shares it with its one worker.
            let bind_data=bind_info.data.take();
            let bind_ptr=bind_data.as_ref().map_or(0,|v|v.data);
            let owner=Box::new(ScalarExecutionOwner{worker:Mutex::new(None),bind_data,extra});
            let callback=Arc::new(move |types:&[T],rows:&[Vec<Value>]|->Result<Vec<Value>,String>{
                // Capture the complete owner, not disjoint fields.
                let owner=&*owner;
                let _keep_alive=(&owner.bind_data,&owner.extra);
                let mut worker=owner.worker.lock().map_err(|_|"foreign scalar worker state poisoned")?;
                if worker.is_none(){
                    let mut info=DuckScalarInitInfo{context,extra:extra_ptr,bind_data:bind_ptr,state:None,error:None};
                    if let Some(init)=init{
                        LAST_ERROR.with(|e|e.borrow_mut().clear());
                        unsafe{init(&mut info);}
                        if let Some(e)=info.error.take(){return Err(e);}
                        let diagnostic=LAST_ERROR.with(|e|e.borrow().clone());if !diagnostic.is_empty(){return Err(diagnostic);}
                    }
                    *worker=Some(info.state);
                }
                let state=worker.as_ref().and_then(|v|v.as_ref()).map_or(0,|v|v.data);
                let mut values=vec![Value::Null;rows.len()];
                let selected=(0..rows.len()).filter(|&i|special||rows[i].iter().all(|v|!matches!(v,Value::Null))).collect::<Vec<_>>();
                for indices in selected.chunks(C_VECTOR_SIZE){
                    let input_rows=indices.iter().map(|&i|rows[i].clone()).collect::<Vec<_>>();
                    let mut input=DuckDataChunk::from_rows(types,&input_rows)?;
                    let mut output=DuckVector::new(VectorShape::new(result)?,C_VECTOR_SIZE,false)?;
                    let mut info=DuckScalarInfo{extra:extra_ptr,bind_data:bind_ptr,state,error:None};
                    LAST_ERROR.with(|e|e.borrow_mut().clear());
                    unsafe{callback(&mut info,&mut input,&mut output);}
                    if let Some(error)=info.error{return Err(error);}
                    let diagnostic=LAST_ERROR.with(|e|e.borrow().clone());
                    if !diagnostic.is_empty(){return Err(diagnostic);}
                    for (i,&row) in indices.iter().enumerate(){values[row]=output.read_value(i)?;}
                }
                Ok(values)
            });
            Ok(callback)
        });
        Ok(crate::bindings::foreign_scalar::ScalarSpec{name:name.into(),parameters:self.parameters.clone(),varargs:self.varargs,result,prepare})
    }
}
unsafe fn scalar_mut<'a>(p:*mut DuckScalarFunction)->Option<&'a mut DuckScalarFunction>{
    if p.is_null()||!p.is_aligned(){None}else{unsafe{p.as_mut()}}
}
#[no_mangle]pub extern "C" fn duckdb_create_scalar_function()->*mut DuckScalarFunction{
    Box::into_raw(Box::new(DuckScalarFunction::default()))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_scalar_function(p:*mut *mut DuckScalarFunction){
    if output(p).is_err(){return;}let v=unsafe{ptr::replace(p,ptr::null_mut())};if !v.is_null(){drop(unsafe{Box::from_raw(v)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_name(p:*mut DuckScalarFunction,name:*const c_char){
    if let Some(f)=unsafe{scalar_mut(p)}{
        match unsafe{catalog_name(name,None)}{Ok(n)=>f.name=n,Err(_)=>f.invalid=true}
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_add_parameter(p:*mut DuckScalarFunction,t:*mut DuckHandle){
    if let Some(f)=unsafe{scalar_mut(p)}{
        match unsafe{logical(t)}{Some(t) if f.parameters.len()<32=>f.parameters.push(t),_=>f.invalid=true}
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_varargs(p:*mut DuckScalarFunction,t:*mut DuckHandle){
    if let Some(f)=unsafe{scalar_mut(p)}{match unsafe{logical(t)}{Some(t)=>f.varargs=Some(t),None=>f.invalid=true}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_return_type(p:*mut DuckScalarFunction,t:*mut DuckHandle){
    if let Some(f)=unsafe{scalar_mut(p)}{match unsafe{logical(t)}{Some(t)=>f.result=Some(t),None=>f.invalid=true}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_special_handling(p:*mut DuckScalarFunction){
    if let Some(f)=unsafe{scalar_mut(p)}{f.special=true;}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_volatile(p:*mut DuckScalarFunction){
    if let Some(f)=unsafe{scalar_mut(p)}{f.volatile=true;}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_extra_info(p:*mut DuckScalarFunction,data:*mut c_void,destroy:Option<DeleteCallback>){
    if let Some(f)=unsafe{scalar_mut(p)}{f.extra=Some(Arc::new(ScalarExtra{data:data as usize,destroy}));}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_function(p:*mut DuckScalarFunction,callback:Option<ScalarCallback>){
    if let Some(f)=unsafe{scalar_mut(p)}{f.callback=callback;}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_get_extra_info(info:*mut DuckScalarInfo)->*mut c_void{
    unsafe{info.as_ref()}.map_or(ptr::null_mut(),|i|i.extra as *mut c_void)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_error(info:*mut DuckScalarInfo,error:*const c_char){
    if let Some(i)=unsafe{info.as_mut()}{
        let error=match unsafe{c_input(error,MAX_SQL)}{Ok(b)=>String::from_utf8_lossy(b).into_owned(),Err((_,s))=>s};
        i.error=Some(error);
    }
}
// Client context handles are owned identities. Literal folding is
// independent of execution and requires the originating context.
pub struct DuckClientContext{id:u64}
fn context_handle(id:u64)->*mut DuckClientContext{Box::into_raw(Box::new(DuckClientContext{id}))}
#[no_mangle]pub unsafe extern "C" fn duckdb_connection_get_client_context(p:*mut DuckHandle,out:*mut *mut DuckClientContext){
    if output(out).is_err(){return;}unsafe{*out=ptr::null_mut();}
    if let Some(id)=unsafe{handle_id(p,1)}{
        if let Ok(c)=connection(id){
            if let Ok(c)=c.lock(){unsafe{*out=context_handle(c.client_context_id());}}
        }
    }
}
#[no_mangle]pub unsafe extern "C" fn duckdb_client_context_get_connection_id(p:*mut DuckClientContext)->u64{
    unsafe{p.as_ref()}.map_or(0,|c|c.id)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_client_context(p:*mut *mut DuckClientContext){
    if output(p).is_err(){return;}let v=unsafe{ptr::replace(p,ptr::null_mut())};if !v.is_null(){drop(unsafe{Box::from_raw(v)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_bind(p:*mut DuckScalarFunction,bind:Option<ScalarBindCallback>){
    if let Some(f)=unsafe{scalar_mut(p)}{f.bind=bind;}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_init(p:*mut DuckScalarFunction,init:Option<ScalarInitCallback>){
    if let Some(f)=unsafe{scalar_mut(p)}{f.init=init;}
}
fn callback_error(message:*const c_char)->String{
    match unsafe{c_input(message,MAX_SQL)}{Ok(b)=>String::from_utf8_lossy(b).into_owned(),Err((_,s))=>s}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_bind_set_error(p:*mut DuckScalarBindInfo,message:*const c_char){
    if let Some(info)=unsafe{p.as_mut()}{info.error=Some(callback_error(message));}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_init_set_error(p:*mut DuckScalarInitInfo,message:*const c_char){
    if let Some(info)=unsafe{p.as_mut()}{info.error=Some(callback_error(message));}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_bind_data(p:*mut DuckScalarBindInfo,data:*mut c_void,destroy:Option<DeleteCallback>){
    if let Some(info)=unsafe{p.as_mut()}{info.data=Some(Arc::new(ScalarExtra{data:data as usize,destroy}));}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_set_bind_data_copy(p:*mut DuckScalarBindInfo,copy:Option<CopyCallback>){
    if let Some(info)=unsafe{p.as_mut()}{info.copy=copy;}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_init_set_state(p:*mut DuckScalarInitInfo,data:*mut c_void,destroy:Option<DeleteCallback>){
    if let Some(info)=unsafe{p.as_mut()}{info.state=Some(Arc::new(ScalarExtra{data:data as usize,destroy}));}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_bind_get_extra_info(p:*mut DuckScalarBindInfo)->*mut c_void{
    unsafe{p.as_ref()}.map_or(ptr::null_mut(),|p|p.extra as *mut c_void)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_init_get_extra_info(p:*mut DuckScalarInitInfo)->*mut c_void{
    unsafe{p.as_ref()}.map_or(ptr::null_mut(),|p|p.extra as *mut c_void)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_init_get_bind_data(p:*mut DuckScalarInitInfo)->*mut c_void{
    unsafe{p.as_ref()}.map_or(ptr::null_mut(),|p|p.bind_data as *mut c_void)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_get_bind_data(p:*mut DuckScalarInfo)->*mut c_void{
    unsafe{p.as_ref()}.map_or(ptr::null_mut(),|p|p.bind_data as *mut c_void)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_get_state(p:*mut DuckScalarInfo)->*mut c_void{
    unsafe{p.as_ref()}.map_or(ptr::null_mut(),|p|p.state as *mut c_void)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_get_client_context(p:*mut DuckScalarBindInfo,out:*mut *mut DuckClientContext){
    if output(out).is_err(){return;}unsafe{*out=p.as_ref().map_or(ptr::null_mut(),|p|context_handle(p.context));}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_init_get_client_context(p:*mut DuckScalarInitInfo,out:*mut *mut DuckClientContext){
    if output(out).is_err(){return;}unsafe{*out=p.as_ref().map_or(ptr::null_mut(),|p|context_handle(p.context));}
}
pub struct DuckExpression{context:u64,argument:crate::bindings::foreign_scalar::ScalarArgument}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_bind_get_argument_count(p:*mut DuckScalarBindInfo)->u64{
    unsafe{p.as_ref()}.map_or(0,|p|p.arguments.len() as u64)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_scalar_function_bind_get_argument(p:*mut DuckScalarBindInfo,index:u64)->*mut DuckExpression{
    let Some(p)=(unsafe{p.as_ref()})else{return ptr::null_mut();};
    let Ok(i)=usize::try_from(index)else{return ptr::null_mut();};
    p.arguments.get(i).map_or(ptr::null_mut(),|a|Box::into_raw(Box::new(DuckExpression{context:p.context,argument:a.clone()})))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_expression(p:*mut *mut DuckExpression){
    if output(p).is_err(){return;}let v=unsafe{ptr::replace(p,ptr::null_mut())};if !v.is_null(){drop(unsafe{Box::from_raw(v)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_expression_return_type(p:*mut DuckExpression)->*mut DuckHandle{
    logical_handle(unsafe{p.as_ref()}.map(|p|p.argument.ty))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_expression_is_foldable(p:*mut DuckExpression)->bool{
    unsafe{p.as_ref()}.is_some_and(|p|p.argument.folded.is_some())
}
#[no_mangle]pub unsafe extern "C" fn duckdb_expression_fold(context:*mut DuckClientContext,p:*mut DuckExpression,out:*mut *mut DuckValue)->*mut DuckErrorData{
    let result=(||->Result<(),String>{
        output(out).map_err(|(_,s)|s)?;unsafe{*out=ptr::null_mut();}
        let context=unsafe{context.as_ref()}.ok_or("invalid client context")?;
        let expr=unsafe{p.as_ref()}.ok_or("invalid expression")?;
        if context.id!=expr.context{return Err("expression belongs to another client context".into());}
        let value=expr.argument.folded.as_ref().ok_or("expression is not foldable")?.as_ref().map_err(Clone::clone)?;
        unsafe{*out=make_value(Some(expr.argument.ty),value.clone());}Ok(())
    })();
    let message=result.err().map(|e|cstring(&e));
    Box::into_raw(Box::new(DuckErrorData{kind:if message.is_some(){17}else{0},message}))
}
fn register_scalar_specs(id:u64,specs:Vec<crate::bindings::foreign_scalar::ScalarSpec>)->Outcome<i32>{
    let conn=connection(id)?;let c=conn.lock().map_err(|_|poisoned())?;
    c.register_foreign_scalars(specs).map_err(db_fault)?;Ok(OK)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_register_scalar_function(conn:*mut DuckHandle,p:*mut DuckScalarFunction)->u32{
    u32::from(boundary(||{
        let id=unsafe{handle_id(conn,1)}.ok_or_else(invalid)?;
        let f=unsafe{p.as_ref()}.ok_or_else(invalid)?;
        let spec=f.spec(&f.name).map_err(|e|fault(ERROR,e))?;
        register_scalar_specs(id,vec![spec])
    })!=OK)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_create_scalar_function_set(name:*const c_char)->*mut DuckScalarSet{
    let Ok(name)=(unsafe{catalog_name(name,None)})else{return ptr::null_mut();};
    Box::into_raw(Box::new(DuckScalarSet{name,functions:Vec::new()}))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_scalar_function_set(p:*mut *mut DuckScalarSet){
    if output(p).is_err(){return;}let v=unsafe{ptr::replace(p,ptr::null_mut())};if !v.is_null(){drop(unsafe{Box::from_raw(v)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_add_scalar_function_to_set(p:*mut DuckScalarSet,f:*mut DuckScalarFunction)->u32{
    let (Some(set),Some(f))=(unsafe{p.as_mut()},unsafe{f.as_ref()})else{return 1;};
    if set.functions.len()>=128||set.functions.iter().any(|a|a.parameters==f.parameters&&a.varargs==f.varargs){return 1;}
    if f.spec(&set.name).is_err(){return 1;}
    set.functions.push(f.clone());0
}
#[no_mangle]pub unsafe extern "C" fn duckdb_register_scalar_function_set(conn:*mut DuckHandle,p:*mut DuckScalarSet)->u32{
    u32::from(boundary(||{
        let id=unsafe{handle_id(conn,1)}.ok_or_else(invalid)?;
        let set=unsafe{p.as_ref()}.ok_or_else(invalid)?;
        let specs=set.functions.iter().map(|f|f.spec(&set.name)).collect::<Result<Vec<_>,_>>().map_err(|e|fault(ERROR,e))?;
        register_scalar_specs(id,specs)
    })!=OK)
}

#[cfg(test)]
mod c_scalar_function_tests{
    use super::*;
    use std::sync::atomic::{AtomicUsize,Ordering};
    static DESTROYED:AtomicUsize=AtomicUsize::new(0);
    unsafe extern "C" fn free_extra(p:*mut c_void){
        if !p.is_null(){drop(unsafe{Box::from_raw(p.cast::<i64>())});}
        DESTROYED.fetch_add(1,Ordering::SeqCst);
    }
    unsafe extern "C" fn plus_extra(info:*mut DuckScalarInfo,input:*mut DuckDataChunk,out:*mut DuckVector){
        unsafe{
            let amount=*duckdb_scalar_function_get_extra_info(info).cast::<i64>();
            let n=duckdb_data_chunk_get_size(input) as usize;
            let col=duckdb_data_chunk_get_vector(input,0);
            let data=duckdb_vector_get_data(col).cast::<i64>();
            let output=duckdb_vector_get_data(out).cast::<i64>();
            for i in 0..n{*output.add(i)=*data.add(i)+amount;}
        }
    }
    unsafe extern "C" fn free_number(p:*mut c_void){
        if !p.is_null(){drop(unsafe{Box::from_raw(p.cast::<i64>())});}
    }
    unsafe extern "C" fn bind_constant(info:*mut DuckScalarBindInfo){
        unsafe{
            let mut context=ptr::null_mut();
            duckdb_scalar_function_get_client_context(info,&mut context);
            let mut expr=duckdb_scalar_function_bind_get_argument(info,0);
            let mut value=ptr::null_mut();
            let mut error=duckdb_expression_fold(context,expr,&mut value);
            if duckdb_error_data_has_error(error)||value.is_null(){
                duckdb_scalar_function_bind_set_error(info,b"constant argument required\0".as_ptr().cast());
            }else{
                let n=duckdb_get_int64(value);
                duckdb_scalar_function_set_bind_data(info,Box::into_raw(Box::new(n)).cast(),Some(free_number));
            }
            duckdb_destroy_error_data(&mut error);duckdb_destroy_value(&mut value);
            duckdb_destroy_expression(&mut expr);duckdb_destroy_client_context(&mut context);
        }
    }
    unsafe extern "C" fn init_counter(info:*mut DuckScalarInitInfo){
        unsafe{
            let bind=duckdb_scalar_function_init_get_bind_data(info).cast::<i64>();
            if bind.is_null(){duckdb_scalar_function_init_set_error(info,b"missing bind data\0".as_ptr().cast());return;}
            duckdb_scalar_function_init_set_state(info,Box::into_raw(Box::new(*bind*2)).cast(),Some(free_number));
        }
    }
    unsafe extern "C" fn bound_worker(info:*mut DuckScalarInfo,input:*mut DuckDataChunk,out:*mut DuckVector){
        unsafe{
            let data=duckdb_scalar_function_get_bind_data(info).cast::<i64>();
            let state=duckdb_scalar_function_get_state(info).cast::<i64>();
            if data.is_null()||state.is_null(){duckdb_scalar_function_set_error(info,b"missing scalar state\0".as_ptr().cast());return;}
            let n=duckdb_data_chunk_get_size(input) as usize;let output=duckdb_vector_get_data(out).cast::<i64>();
            for i in 0..n{*output.add(i)=*data+*state;}
        }
    }
    #[test]fn scalar_bind_expression_fold_and_worker_init(){
        unsafe{
            let(mut db,mut conn)=(ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);assert_eq!(duckdb_connect(db,&mut conn),0);
            let mut f=duckdb_create_scalar_function();let mut ty=duckdb_create_logical_type(5);
            duckdb_scalar_function_set_name(f,b"rd_bound_worker\0".as_ptr().cast());
            duckdb_scalar_function_add_parameter(f,ty);duckdb_scalar_function_set_return_type(f,ty);
            duckdb_scalar_function_set_bind(f,Some(bind_constant));
            duckdb_scalar_function_set_init(f,Some(init_counter));
            duckdb_scalar_function_set_function(f,Some(bound_worker));
            assert_eq!(duckdb_register_scalar_function(conn,f),0);
            duckdb_destroy_scalar_function(&mut f);duckdb_destroy_logical_type(&mut ty);
            let mut result=DuckResult::default();
            assert_eq!(duckdb_query(conn,b"SELECT rd_bound_worker(CAST(7 AS BIGINT))\0".as_ptr().cast(),&mut result),0);
            assert_eq!(duckdb_value_int64(&mut result,0,0),21);duckdb_destroy_result(&mut result);
            assert_eq!(duckdb_query(conn,b"CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (1)\0".as_ptr().cast(),&mut result),0);
            duckdb_destroy_result(&mut result);
            assert_ne!(duckdb_query(conn,b"SELECT rd_bound_worker(x) FROM t\0".as_ptr().cast(),&mut result),0);
            assert!(!duckdb_result_error(&mut result).is_null());duckdb_destroy_result(&mut result);
            duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
    #[test]fn registration_survives_builder_and_is_database_local(){
        unsafe{
            let before=DESTROYED.load(Ordering::SeqCst);
            let(mut db,mut a,mut b,mut other,mut isolated)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut a),0);assert_eq!(duckdb_connect(db,&mut b),0);
            assert_eq!(duckdb_open(ptr::null(),&mut other),0);assert_eq!(duckdb_connect(other,&mut isolated),0);
            let mut f=duckdb_create_scalar_function();let mut ty=duckdb_create_logical_type(5);
            duckdb_scalar_function_set_name(f,b"rd_plus_extra\0".as_ptr().cast());
            duckdb_scalar_function_add_parameter(f,ty);duckdb_scalar_function_set_return_type(f,ty);
            duckdb_scalar_function_set_extra_info(f,Box::into_raw(Box::new(11i64)).cast(),Some(free_extra));
            duckdb_scalar_function_set_function(f,Some(plus_extra));duckdb_destroy_logical_type(&mut ty);
            assert_eq!(duckdb_register_scalar_function(a,f),0);
            duckdb_destroy_scalar_function(&mut f);assert_eq!(DESTROYED.load(Ordering::SeqCst),before);
            let mut r=DuckResult::default();
            let sql=b"SELECT rd_plus_extra(CAST(7 AS BIGINT)), rd_plus_extra(CAST(NULL AS BIGINT))\0";
            assert_eq!(duckdb_query(b,sql.as_ptr().cast(),&mut r),0);
            assert_eq!(duckdb_value_int64(&mut r,0,0),18);assert!(duckdb_value_is_null(&mut r,1,0));
            duckdb_destroy_result(&mut r);
            assert_ne!(duckdb_query(isolated,sql.as_ptr().cast(),&mut r),0);duckdb_destroy_result(&mut r);
            duckdb_disconnect(&mut isolated);duckdb_close(&mut other);
            duckdb_disconnect(&mut a);duckdb_disconnect(&mut b);duckdb_close(&mut db);
            assert_eq!(DESTROYED.load(Ordering::SeqCst),before+1);
        }
    }
}

// Foreign casts use the existing materialized C vector representation.
// Row-local failures retain successful values in TRY_CAST; an ordinary
// CAST reports the first failing row and aborts the statement.
type CastCallback=unsafe extern "C" fn(*mut DuckCastInfo,u64,*mut DuckVector,*mut DuckVector)->bool;
pub struct DuckCastFunction{
    source:Option<T>,target:Option<T>,implicit_cost:i64,callback:Option<CastCallback>,
    extra:Option<Arc<ScalarExtra>>,invalid:bool,
}
pub struct DuckCastInfo{
    extra:usize,try_cast:bool,error:Option<String>,row_error:Option<String>,
    failed_rows:Vec<bool>,output:*mut DuckVector,
}
impl DuckCastFunction{
    fn spec(&self)->Result<crate::bindings::foreign_scalar::CastSpec,String>{
        if self.invalid{return Err("invalid C cast descriptor".into());}
        let source=self.source.ok_or("missing cast source type")?;
        let target=self.target.ok_or("missing cast target type")?;
        let callback=self.callback.ok_or("missing cast callback")?;
        if source==target||self.implicit_cost < -1{return Err("invalid cast signature or implicit cost".into());}
        let input_shape=VectorShape::new(source)?;let output_shape=VectorShape::new(target)?;
        input_shape.cost(C_VECTOR_SIZE)?;output_shape.cost(C_VECTOR_SIZE)?;
        let extra=self.extra.clone();
        let call=Arc::new(move |try_cast:bool,rows:&[Vec<Value>]|->Result<Vec<Value>,String>{
            let mut values=vec![Value::Null;rows.len()];
            if rows.iter().any(|r|r.len()!=1){return Err("cast input width mismatch".into());}
            let selected=(0..rows.len()).filter(|&i|!matches!(rows[i][0],Value::Null)).collect::<Vec<_>>();
            for indices in selected.chunks(C_VECTOR_SIZE){
                let mut input=DuckVector::new(input_shape.clone(),C_VECTOR_SIZE,false)?;
                let mut output=DuckVector::new(output_shape.clone(),C_VECTOR_SIZE,false)?;
                for (i,&row) in indices.iter().enumerate(){input.write_value(i,&rows[row][0])?;}
                let output_ptr=ptr::addr_of_mut!(output);
                let mut info=DuckCastInfo{extra:extra.as_ref().map_or(0,|v|v.data),try_cast,
                    error:None,row_error:None,failed_rows:vec![false;indices.len()],output:output_ptr};
                LAST_ERROR.with(|e|e.borrow_mut().clear());
                let success=unsafe{callback(&mut info,indices.len() as u64,&mut input,output_ptr)};
                let diagnostic=LAST_ERROR.with(|e|e.borrow().clone());
                if !diagnostic.is_empty(){return Err(diagnostic);}
                if let Some(error)=info.error{
                    if try_cast{continue;}else{return Err(error);}
                }
                if !try_cast{
                    if let Some(error)=info.row_error{return Err(error);}
                    if !success{return Err("foreign cast failed".into());}
                }else if !success&&info.row_error.is_none(){
                    // A callback that reports failure without a row index
                    // cannot certify any individual output cell.
                    continue;
                }
                for (i,&row) in indices.iter().enumerate(){
                    if !info.failed_rows[i]{values[row]=output.read_value(i)?;}
                }
            }
            Ok(values)
        });
        Ok(crate::bindings::foreign_scalar::CastSpec{source,target,implicit_cost:self.implicit_cost,call})
    }
}
unsafe fn cast_mut<'a>(p:*mut DuckCastFunction)->Option<&'a mut DuckCastFunction>{
    if p.is_null()||!p.is_aligned(){None}else{unsafe{p.as_mut()}}
}
#[no_mangle]pub extern "C" fn duckdb_create_cast_function()->*mut DuckCastFunction{
    Box::into_raw(Box::new(DuckCastFunction{source:None,target:None,implicit_cost:-1,callback:None,extra:None,invalid:false}))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_destroy_cast_function(p:*mut *mut DuckCastFunction){
    if output(p).is_err(){return;}let v=unsafe{ptr::replace(p,ptr::null_mut())};if !v.is_null(){drop(unsafe{Box::from_raw(v)});}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_cast_function_set_source_type(p:*mut DuckCastFunction,t:*mut DuckHandle){
    if let Some(f)=unsafe{cast_mut(p)}{match unsafe{logical(t)}{Some(t)=>f.source=Some(t),None=>f.invalid=true}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_cast_function_set_target_type(p:*mut DuckCastFunction,t:*mut DuckHandle){
    if let Some(f)=unsafe{cast_mut(p)}{match unsafe{logical(t)}{Some(t)=>f.target=Some(t),None=>f.invalid=true}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_cast_function_set_implicit_cast_cost(p:*mut DuckCastFunction,cost:i64){
    if let Some(f)=unsafe{cast_mut(p)}{if cost>=-1{f.implicit_cost=cost;}else{f.invalid=true;}}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_cast_function_set_function(p:*mut DuckCastFunction,callback:Option<CastCallback>){
    if let Some(f)=unsafe{cast_mut(p)}{f.callback=callback;}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_cast_function_set_extra_info(p:*mut DuckCastFunction,data:*mut c_void,destroy:Option<DeleteCallback>){
    if let Some(f)=unsafe{cast_mut(p)}{f.extra=Some(Arc::new(ScalarExtra{data:data as usize,destroy}));}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_cast_function_get_extra_info(p:*mut DuckCastInfo)->*mut c_void{
    unsafe{p.as_ref()}.map_or(ptr::null_mut(),|p|p.extra as *mut c_void)
}
#[no_mangle]pub unsafe extern "C" fn duckdb_cast_function_get_cast_mode(p:*mut DuckCastInfo)->u32{
    unsafe{p.as_ref()}.map_or(0,|p|u32::from(p.try_cast))
}
#[no_mangle]pub unsafe extern "C" fn duckdb_cast_function_set_error(p:*mut DuckCastInfo,error:*const c_char){
    if let Some(info)=unsafe{p.as_mut()}{info.error=Some(callback_error(error));}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_cast_function_set_row_error(p:*mut DuckCastInfo,error:*const c_char,row:u64,output:*mut DuckVector){
    let Some(info)=(unsafe{p.as_mut()})else{return;};
    let Ok(i)=usize::try_from(row)else{info.error=Some("cast error row overflow".into());return;};
    if output!=info.output||i>=info.failed_rows.len(){
        info.error=Some("invalid cast error output or row".into());return;
    }
    let Some(output)=(unsafe{vector_mut(output)})else{info.error=Some("invalid cast output".into());return;};
    if let Err(e)=output.set_null(i){info.error=Some(e.into());return;}
    info.failed_rows[i]=true;
    if info.row_error.is_none(){info.row_error=Some(callback_error(error));}
}
#[no_mangle]pub unsafe extern "C" fn duckdb_register_cast_function(conn:*mut DuckHandle,p:*mut DuckCastFunction)->u32{
    u32::from(boundary(||{
        let id=unsafe{handle_id(conn,1)}.ok_or_else(invalid)?;
        let f=unsafe{p.as_ref()}.ok_or_else(invalid)?;
        let spec=f.spec().map_err(|e|fault(ERROR,e))?;
        let conn=connection(id)?;let c=conn.lock().map_err(|_|poisoned())?;
        c.register_foreign_cast(spec).map_err(db_fault)?;Ok(OK)
    })!=OK)
}
#[cfg(test)]
mod c_cast_function_tests{
    use super::*;
    unsafe extern "C" fn int_to_text(info:*mut DuckCastInfo,n:u64,input:*mut DuckVector,out:*mut DuckVector)->bool{
        unsafe{
            let data=duckdb_vector_get_data(input).cast::<i64>();
            let mut success=true;
            for i in 0..n as usize{
                let value=*data.add(i);
                if value<0{
                    duckdb_cast_function_set_row_error(info,b"negative input\0".as_ptr().cast(),i as u64,out);
                    success=false;
                }else{
                    let text=format!("rd:{value}");
                    duckdb_vector_assign_string_element_len(out,i as u64,text.as_ptr().cast(),text.len() as u64);
                }
            }
            success
        }
    }
    unsafe extern "C" fn text_identity(_: *mut DuckScalarInfo,input:*mut DuckDataChunk,out:*mut DuckVector){
        unsafe{
            let col=duckdb_data_chunk_get_vector(input,0);
            let n=duckdb_data_chunk_get_size(input) as usize;
            let data=duckdb_vector_get_data(col).cast::<DuckStringT>();
            for i in 0..n{
                let s=data.add(i);
                let len=duckdb_string_t_length(*s);
                duckdb_vector_assign_string_element_len(out,i as u64,duckdb_string_t_data(s),len as u64);
            }
        }
    }
    #[test]fn implicit_cast_and_type_alias_admit_native_sql(){
        unsafe{
            let(mut db,mut conn)=(ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);assert_eq!(duckdb_connect(db,&mut conn),0);
            let(mut source,mut target)=(duckdb_create_logical_type(5),duckdb_create_logical_type(17));
            let mut cast=duckdb_create_cast_function();
            duckdb_cast_function_set_source_type(cast,source);duckdb_cast_function_set_target_type(cast,target);
            duckdb_cast_function_set_implicit_cast_cost(cast,10);
            duckdb_cast_function_set_function(cast,Some(int_to_text));
            assert_eq!(duckdb_register_cast_function(conn,cast),0);duckdb_destroy_cast_function(&mut cast);
            let mut fun=duckdb_create_scalar_function();
            duckdb_scalar_function_set_name(fun,b"rd_accept_text\0".as_ptr().cast());
            duckdb_scalar_function_add_parameter(fun,target);duckdb_scalar_function_set_return_type(fun,target);
            duckdb_scalar_function_set_function(fun,Some(text_identity));
            assert_eq!(duckdb_register_scalar_function(conn,fun),0);duckdb_destroy_scalar_function(&mut fun);
            duckdb_logical_type_set_alias(source,b"rd_number\0".as_ptr().cast());
            let alias=duckdb_logical_type_get_alias(source);
            assert_eq!(CStr::from_ptr(alias).to_bytes(),b"rd_number");duckdb_free(alias.cast());
            assert_eq!(duckdb_register_logical_type(conn,source,ptr::null_mut()),0);
            duckdb_destroy_logical_type(&mut source);duckdb_destroy_logical_type(&mut target);
            let mut result=DuckResult::default();
            assert_eq!(duckdb_query(conn,b"CREATE TABLE t(x rd_number); INSERT INTO t VALUES (7)\0".as_ptr().cast(),&mut result),0);
            duckdb_destroy_result(&mut result);
            assert_eq!(duckdb_query(conn,b"SELECT rd_accept_text(x) FROM t\0".as_ptr().cast(),&mut result),0);
            let text=duckdb_value_varchar(&mut result,0,0);
            assert!(!text.is_null());assert_eq!(CStr::from_ptr(text).to_bytes(),b"rd:7");duckdb_free(text.cast());
            duckdb_destroy_result(&mut result);duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
    #[test]fn cast_and_try_cast_are_database_scoped_and_preserve_good_rows(){
        unsafe{
            let(mut db,mut a,mut b)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut a),0);assert_eq!(duckdb_connect(db,&mut b),0);
            let mut cast=duckdb_create_cast_function();
            let(mut source,mut target)=(duckdb_create_logical_type(5),duckdb_create_logical_type(17));
            duckdb_cast_function_set_source_type(cast,source);duckdb_cast_function_set_target_type(cast,target);
            duckdb_cast_function_set_function(cast,Some(int_to_text));
            assert_eq!(duckdb_register_cast_function(a,cast),0);
            assert_ne!(duckdb_register_cast_function(a,cast),0);
            duckdb_destroy_cast_function(&mut cast);
            duckdb_destroy_logical_type(&mut source);duckdb_destroy_logical_type(&mut target);
            let mut result=DuckResult::default();
            assert_eq!(duckdb_query(b,b"CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (7),(-1),(NULL)\0".as_ptr().cast(),&mut result),0);
            duckdb_destroy_result(&mut result);
            assert_eq!(duckdb_query(b,b"SELECT TRY_CAST(x AS VARCHAR) FROM t ORDER BY x DESC NULLS LAST\0".as_ptr().cast(),&mut result),0);
            let text=duckdb_value_varchar(&mut result,0,0);
            assert!(!text.is_null());assert_eq!(CStr::from_ptr(text).to_bytes(),b"rd:7");duckdb_free(text.cast());
            assert!(duckdb_value_is_null(&mut result,0,1));assert!(duckdb_value_is_null(&mut result,0,2));
            duckdb_destroy_result(&mut result);
            assert_ne!(duckdb_query(b,b"SELECT CAST(x AS VARCHAR) FROM t\0".as_ptr().cast(),&mut result),0);
            duckdb_destroy_result(&mut result);
            duckdb_disconnect(&mut a);duckdb_disconnect(&mut b);duckdb_close(&mut db);
        }
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn upstream_text_accessor_preserves_nonnull_native_domains(){
        unsafe{
            let(mut db,mut conn)=(ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut conn),0);
            let mut r=DuckResult::default();
            let sql=b"SELECT [1,NULL,3] AS l, '00000000-0000-0000-0000-000000000001'::UUID AS u, NULL AS n\0";
            assert_eq!(duckdb_query(conn,sql.as_ptr().cast(),&mut r),0);
            let list=duckdb_value_string(&mut r,0,0);
            assert!(!list.data.is_null());
            assert_eq!(CStr::from_ptr(list.data).to_str().unwrap(),crate::list::format(&[Some(1),None,Some(3)]));
            duckdb_free(list.data.cast());
            let uuid=duckdb_value_string(&mut r,1,0);
            assert!(!uuid.data.is_null());assert_eq!(uuid.size,36);
            assert_eq!(CStr::from_ptr(uuid.data).to_str().unwrap(),"00000000-0000-0000-0000-000000000001");
            duckdb_free(uuid.data.cast());
            let null=duckdb_value_string(&mut r,2,0);
            assert!(null.data.is_null());assert_eq!(null.size,0);
            duckdb_destroy_result(&mut r);duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
    #[test]fn recursive_parameter_metadata_matches_native_ctas_without_running_recursion(){
        unsafe{
            let(mut db,mut c,mut stmt)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut c),0);
            assert_eq!(duckdb_query(c,b"CREATE TABLE seed(k BIGINT,v INTEGER)\0".as_ptr().cast(),ptr::null_mut()),0);
            let sql=b"WITH RECURSIVE r(k,v) USING KEY(k,SUM(v)) AS (SELECT * FROM seed UNION ALL SELECT k,v FROM r WHERE v<?) SELECT v FROM r WHERE v=?\0";
            assert_eq!(duckdb_prepare(c,sql.as_ptr().cast(),&mut stmt),0);
            assert_eq!(duckdb_param_type(stmt,1),4);assert_eq!(duckdb_param_type(stmt,2),16);
            duckdb_destroy_prepare(&mut stmt);
            let sql=b"WITH RECURSIVE r(k,v) AS (SELECT * FROM seed UNION ALL SELECT k,CAST(v AS BIGINT) FROM r WHERE v=?) SELECT v FROM r WHERE v=?\0";
            assert_eq!(duckdb_prepare(c,sql.as_ptr().cast(),&mut stmt),0);
            assert_eq!((duckdb_param_type(stmt,1),duckdb_param_type(stmt,2)),(0,0));
            duckdb_destroy_prepare(&mut stmt);
            let sql=b"CREATE TABLE result AS WITH RECURSIVE r(k,v) USING KEY(k,SUM(v)) AS (SELECT * FROM seed UNION ALL SELECT k,v FROM r WHERE v<0) SELECT v FROM r\0";
            assert_eq!(duckdb_query(c,sql.as_ptr().cast(),ptr::null_mut()),0);
            let sql=b"SELECT v FROM result WHERE v=?\0";
            assert_eq!(duckdb_prepare(c,sql.as_ptr().cast(),&mut stmt),0);
            assert_eq!(duckdb_param_type(stmt,1),16);
            duckdb_destroy_prepare(&mut stmt);duckdb_disconnect(&mut c);duckdb_close(&mut db);
        }
    }
    #[test]fn parameter_metadata_preserves_cte_shadowing_and_derived_schema_aliases(){
        unsafe{
            let(mut db,mut c)=(ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut c),0);
            assert_eq!(duckdb_query(c,b"CREATE TABLE t(id BIGINT); CREATE TABLE u(id INTEGER,v DATE)\0".as_ptr().cast(),ptr::null_mut()),0);
            let mut stmt=ptr::null_mut();
            let sql=b"WITH t AS (SELECT id FROM u WHERE v=?) SELECT a.id FROM t a JOIN main.t b ON a.id=b.id WHERE a.id=? AND b.id=?\0";
            assert_eq!(duckdb_prepare(c,sql.as_ptr().cast(),&mut stmt),0);
            assert_eq!((duckdb_param_type(stmt,1),duckdb_param_type(stmt,2),duckdb_param_type(stmt,3)),(13,4,5));
            duckdb_destroy_prepare(&mut stmt);
            let sql=b"SELECT d.k FROM (SELECT id FROM u WHERE v=?) AS d(k) WHERE d.k=?\0";
            assert_eq!(duckdb_prepare(c,sql.as_ptr().cast(),&mut stmt),0);
            assert_eq!((duckdb_param_type(stmt,1),duckdb_param_type(stmt,2)),(13,4));
            duckdb_destroy_prepare(&mut stmt);
            let sql=b"WITH t AS (SELECT missing AS id FROM u) SELECT id FROM t WHERE id=?\0";
            assert_eq!(duckdb_prepare(c,sql.as_ptr().cast(),&mut stmt),0);
            assert_eq!(duckdb_param_type(stmt,1),0);
            duckdb_destroy_prepare(&mut stmt);
            duckdb_disconnect(&mut c);duckdb_close(&mut db);
        }
    }
    #[test]fn parameter_metadata_uses_join_scopes_and_database_local_scalar_signatures(){
        use crate::bindings::foreign_scalar::ScalarSpec;
        unsafe{
            let(mut db,mut a,mut other,mut isolated)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut a),0);
            assert_eq!(duckdb_open(ptr::null(),&mut other),0);
            assert_eq!(duckdb_connect(other,&mut isolated),0);
            assert_eq!(duckdb_query(a,b"CREATE TABLE t(id BIGINT); CREATE TABLE u(id INTEGER,v DATE)\0".as_ptr().cast(),ptr::null_mut()),0);
            let mut stmt=ptr::null_mut();
            let sql=b"SELECT t.id FROM t JOIN u ON t.id=u.id WHERE t.id=? AND u.v=?\0";
            assert_eq!(duckdb_prepare(a,sql.as_ptr().cast(),&mut stmt),0);
            assert_eq!((duckdb_param_type(stmt,1),duckdb_param_type(stmt,2)),(5,13));
            duckdb_destroy_prepare(&mut stmt);
            {
                let c=connection(handle_id(a,1).unwrap()).unwrap();
                c.lock().unwrap().register_foreign_scalars(vec![ScalarSpec{
                    name:"rd_metadata_c_unique".into(),parameters:vec![T::BigInt,T::Date],varargs:None,result:T::BigInt,
                    prepare:Arc::new(|_,_|panic!("metadata must never invoke bind callbacks")),
                }]).unwrap();
            }
            let sql=b"SELECT rd_metadata_c_unique(?,?)\0";
            assert_eq!(duckdb_prepare(a,sql.as_ptr().cast(),&mut stmt),0);
            assert_eq!((duckdb_param_type(stmt,1),duckdb_param_type(stmt,2)),(5,13));
            duckdb_destroy_prepare(&mut stmt);
            assert_eq!(duckdb_prepare(isolated,sql.as_ptr().cast(),&mut stmt),0);
            assert_eq!((duckdb_param_type(stmt,1),duckdb_param_type(stmt,2)),(0,0));
            duckdb_destroy_prepare(&mut stmt);
            duckdb_disconnect(&mut isolated);duckdb_close(&mut other);
            duckdb_disconnect(&mut a);duckdb_close(&mut db);
        }
    }
    #[test]fn parameter_metadata_infers_snapshot_types_without_running_sql(){
        unsafe{
            let(mut db,mut a,mut b)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut a),0);assert_eq!(duckdb_connect(db,&mut b),0);
            assert_eq!(duckdb_query(a,b"CREATE TABLE t(id BIGINT,s VARCHAR)\0".as_ptr().cast(),ptr::null_mut()),0);
            let mut p=ptr::null_mut();
            assert_eq!(duckdb_prepare(a,b"INSERT INTO t(s,id) VALUES (?,?)\0".as_ptr().cast(),&mut p),0);
            assert_eq!(duckdb_param_type(p,1),17);assert_eq!(duckdb_param_type(p,2),5);
            assert_eq!(duckdb_bind_int8(p,2,7),0);assert_eq!(duckdb_param_type(p,2),5);
            assert_eq!(duckdb_clear_bindings(p),0);assert_eq!(duckdb_param_type(p,2),5);
            assert_eq!(duckdb_query(a,b"BEGIN\0".as_ptr().cast(),ptr::null_mut()),0);
            assert_eq!(duckdb_query(b,b"ALTER TABLE t ALTER COLUMN id TYPE INTEGER\0".as_ptr().cast(),ptr::null_mut()),0);
            assert_eq!(duckdb_param_type(p,2),5);
            assert_eq!(duckdb_query(a,b"COMMIT\0".as_ptr().cast(),ptr::null_mut()),0);
            assert_eq!(duckdb_param_type(p,2),4);duckdb_destroy_prepare(&mut p);
            assert_eq!(duckdb_prepare(a,b"SELECT CAST(? AS DECIMAL(18,3)),?\0".as_ptr().cast(),&mut p),0);
            let mut ty=duckdb_param_logical_type(p,1);assert!(!ty.is_null());
            assert_eq!(duckdb_get_type_id(ty),19);
            assert_eq!((duckdb_decimal_width(ty),duckdb_decimal_scale(ty)),(18,3));
            assert_eq!(duckdb_param_type(p,2),0);
            assert_eq!(duckdb_bind_null(p,1),0);assert_eq!(duckdb_param_type(p,1),19);
            duckdb_destroy_prepare(&mut p);duckdb_destroy_logical_type(&mut ty);
            assert_eq!(duckdb_prepare(a,b"INSERT INTO t VALUES ($x,$x)\0".as_ptr().cast(),&mut p),0);
            assert_eq!(duckdb_param_type(p,1),0);duckdb_destroy_prepare(&mut p);
            let mut r=DuckResult::default();
            assert_eq!(duckdb_query(a,b"SELECT COUNT(*) FROM t\0".as_ptr().cast(),&mut r),0);
            assert_eq!(duckdb_value_int64(&mut r,0,0),0);duckdb_destroy_result(&mut r);
            duckdb_disconnect(&mut b);duckdb_disconnect(&mut a);duckdb_close(&mut db);
        }
    }
    #[test]fn parameter_metadata_preserves_bound_domains_and_failed_rebinds(){
        unsafe{
            let(mut db,mut conn,mut stmt)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut conn),0);
            assert_eq!(duckdb_prepare(conn,b"SELECT ? AS x\0".as_ptr().cast(),&mut stmt),0);
            assert_eq!(duckdb_param_type(stmt,1),0);
            assert!(duckdb_param_logical_type(stmt,0).is_null());
            assert!(duckdb_param_logical_type(stmt,2).is_null());
            assert_eq!(duckdb_bind_int8(stmt,1,7),0);assert_eq!(duckdb_param_type(stmt,1),2);
            assert_eq!(duckdb_bind_int64(stmt,1,7),0);assert_eq!(duckdb_param_type(stmt,1),5);
            assert_eq!(duckdb_bind_uint16(stmt,1,7),0);assert_eq!(duckdb_param_type(stmt,1),7);
            assert_eq!(duckdb_bind_float(stmt,1,1.0),0);assert_eq!(duckdb_param_type(stmt,1),10);
            assert_ne!(duckdb_bind_double(stmt,1,f64::NAN),0);assert_eq!(duckdb_param_type(stmt,1),10);
            assert_eq!(duckdb_bind_decimal(stmt,1,DuckDecimal{width:18,scale:3,value:DuckHugeInt{lower:1234,upper:0}}),0);
            let mut ty=duckdb_param_logical_type(stmt,1);
            assert_eq!(duckdb_get_type_id(ty),19);
            assert_eq!(duckdb_decimal_width(ty),18);assert_eq!(duckdb_decimal_scale(ty),3);
            assert_eq!(duckdb_clear_bindings(stmt),0);assert_eq!(duckdb_param_type(stmt,1),0);
            assert!(duckdb_param_logical_type(stmt,1).is_null());
            assert_eq!(duckdb_bind_date(stmt,1,DuckDate{days:0}),0);assert_eq!(duckdb_param_type(stmt,1),13);
            assert_eq!(duckdb_bind_null(stmt,1),0);assert_eq!(duckdb_param_type(stmt,1),0);
            assert_eq!(duckdb_bind_int32(stmt,1,42),0);
            let mut r=DuckResult::default();assert_eq!(duckdb_execute_prepared(stmt,&mut r),0);
            assert_eq!(duckdb_param_type(stmt,1),4);duckdb_destroy_result(&mut r);
            duckdb_destroy_prepare(&mut stmt);
            // Logical type owns its metadata independently of the statement.
            assert_eq!(duckdb_decimal_scale(ty),3);duckdb_destroy_logical_type(&mut ty);
            duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
    #[test]fn extracted_prepared_and_pending_statements_preserve_native_kind_and_lifetime(){
        unsafe{
            let(mut db,mut conn)=(ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut conn),0);
            let mut extracted=ptr::null_mut();
            let sql=b"; -- comment ;\n CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (?); /* ; */ SELECT ';' AS s;\0";
            assert_eq!(duckdb_extract_statements(conn,sql.as_ptr().cast(),&mut extracted),3);
            assert!(duckdb_extract_statements_error(extracted).is_null());
            let mut ddl=ptr::null_mut();let mut insert=ptr::null_mut();let mut select=ptr::null_mut();
            for (i,p,kind) in [(0,&mut ddl,7),(1,&mut insert,2),(2,&mut select,1)]{
                assert_eq!(duckdb_prepare_extracted_statement(conn,extracted,i,p),0);
                assert_eq!(duckdb_prepared_statement_type(*p),kind);
            }
            let mut bad=ptr::null_mut();
            assert_ne!(duckdb_prepare_extracted_statement(conn,extracted,3,&mut bad),0);
            assert_eq!(duckdb_prepared_statement_type(bad),0);
            assert!(!duckdb_prepare_error(bad).is_null());duckdb_destroy_prepare(&mut bad);
            duckdb_destroy_extracted(&mut extracted);assert!(extracted.is_null());
            let mut r=DuckResult::default();
            assert_eq!(duckdb_execute_prepared(ddl,&mut r),0);
            assert_eq!(duckdb_result_statement_type(r),7);assert_eq!(duckdb_result_return_type(r),2);
            duckdb_destroy_result(&mut r);duckdb_destroy_prepare(&mut ddl);
            assert_eq!(duckdb_bind_int64(insert,1,7),0);
            let mut pending=ptr::null_mut();assert_eq!(duckdb_pending_prepared(insert,&mut pending),0);
            duckdb_destroy_prepare(&mut insert);
            assert_eq!(duckdb_execute_pending(pending,&mut r),0);
            assert_eq!(duckdb_result_statement_type(r),2);assert_eq!(duckdb_result_return_type(r),1);
            duckdb_destroy_result(&mut r);duckdb_destroy_pending(&mut pending);
            assert_eq!(duckdb_execute_prepared(select,&mut r),0);
            assert_eq!(duckdb_result_statement_type(r),1);assert_eq!(duckdb_result_return_type(r),3);
            duckdb_destroy_result(&mut r);duckdb_destroy_prepare(&mut select);
            assert_eq!(duckdb_query(conn,b"SELECT ';'; UPDATE t SET x=8 WHERE x=99\0".as_ptr().cast(),&mut r),0);
            assert_eq!(duckdb_result_statement_type(r),3);assert_eq!(duckdb_result_return_type(r),1);
            assert_eq!(duckdb_rows_changed(&mut r),0);duckdb_destroy_result(&mut r);
            assert_eq!(duckdb_extract_statements(conn,b"SELECT 1; SELECT 'unterminated\0".as_ptr().cast(),&mut extracted),0);
            assert!(!duckdb_extract_statements_error(extracted).is_null());
            duckdb_destroy_extracted(&mut extracted);
            duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
    #[test]fn legacy_internal_string_accessors_keep_result_owned_addresses_stable(){
        unsafe{
            let mut r=DuckResult::default();
            let rows=vec![vec![Value::Text("first".into()),Value::Integer(1)],
                vec![Value::Text("a\0b".into()),Value::Integer(2)],
                vec![Value::Text("".into()),Value::Null],
                vec![Value::Null,Value::Integer(3)]];
            publish_result(&mut r,OwnedResult{#[cfg(feature="arrow")]stream:None,rows:Some(Arc::new(ResultSet::Rows{columns:vec!["s".into(),"i".into()],rows})),
                types:Arc::new(vec![T::Varchar,T::Integer]),names:vec![cstring("s"),cstring("i")],error:None,
                next_chunk:Mutex::new(0),chunk_error:OnceLock::new(),borrowed_strings:Mutex::new(BorrowedStrings::default()),statement_kind:None});
            let first=duckdb_value_string_internal(&mut r,0,0);
            assert!(!first.data.is_null());assert_eq!(first.size,5);
            let nul=duckdb_value_string_internal(&mut r,0,1);
            assert_eq!(nul.size,1);
            assert_eq!(std::slice::from_raw_parts(nul.data.cast::<u8>(),4),b"a\0b\0");
            let empty=duckdb_value_string_internal(&mut r,0,2);
            assert!(!empty.data.is_null());assert_eq!(empty.size,0);
            assert!(duckdb_value_varchar_internal(&mut r,0,3).is_null());
            assert!(duckdb_value_varchar_internal(&mut r,1,0).is_null());
            assert!(duckdb_value_varchar_internal(&mut r,0,4).is_null());
            assert_eq!(first.data,duckdb_value_varchar_internal(&mut r,0,0));
            assert_eq!(CStr::from_ptr(first.data).to_bytes(),b"first");
            assert_eq!(result_state(&r).unwrap().borrowed_strings.lock().unwrap().entries.len(),3);
            // No duckdb_free for internal pointers.
            duckdb_destroy_result(&mut r);
            assert!(duckdb_value_varchar_internal(&mut r,0,0).is_null());
        }
    }
    #[test]fn floating_c_conversions_distinguish_truncation_rounding_and_overflow(){
        for (v,n) in [(1.9,1),(-1.9,-1),(0.5,0),(-0.5,0),(0.0,0)]{
            assert_eq!(signed(duckdb_double_to_hugeint(v)),n);
        }
        assert_eq!(signed(duckdb_double_to_hugeint(-C_I128_LIMIT)),i128::MIN);
        assert_eq!(signed(duckdb_double_to_hugeint(C_I128_LIMIT)),0);
        let edge=f64::from_bits(C_I128_LIMIT.to_bits()-1);
        assert_eq!(signed(duckdb_double_to_hugeint(edge)),edge as i128);
        assert_eq!(unsigned(duckdb_double_to_uhugeint(1.9)),1);
        assert_eq!(unsigned(duckdb_double_to_uhugeint(-0.5)),0);
        assert_eq!(unsigned(duckdb_double_to_uhugeint(C_U128_LIMIT)),0);
        let edge=f64::from_bits(C_U128_LIMIT.to_bits()-1);
        assert_eq!(unsigned(duckdb_double_to_uhugeint(edge)),edge as u128);
        for v in [f64::NAN,f64::INFINITY,f64::NEG_INFINITY]{
            assert_eq!(signed(duckdb_double_to_hugeint(v)),0);
            assert_eq!(unsigned(duckdb_double_to_uhugeint(v)),0);
            assert_eq!(duckdb_double_to_decimal(v,38,2).width,0);
        }
        for (v,n) in [(1.25,13),(-1.25,-13),(0.0,0),(9.94,99)]{
            let d=duckdb_double_to_decimal(v,2,1);
            assert_eq!((d.width,d.scale,signed(d.value)),(2,1,n));
        }
        assert_eq!(duckdb_double_to_decimal(9.96,2,1).width,0);
        assert_eq!(duckdb_double_to_decimal(1.0,39,0).width,0);
        assert_eq!(duckdb_double_to_decimal(1.0,2,3).width,0);
        assert_eq!(duckdb_double_to_decimal(1.0,0,0).width,0);
    }
    #[test]fn upstream_temporal_blob_and_decimal_roundtrip(){
        unsafe{
            let(mut db,mut conn,mut stmt)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut conn),0);
            assert_eq!(duckdb_prepare(conn,b"SELECT ? AS d, ? AS t, ? AS ts, ? AS tz, ? AS iv, ? AS b, CAST(? AS DECIMAL(18,3)) AS n\0".as_ptr().cast(),&mut stmt),0);
            let d=DuckDate{days:-i32::MAX};let t=DuckTime{micros:1_234_567};
            let ts=DuckTimestamp{micros:-1};let tz=DuckTimestamp{micros:-i64::MAX};
            let iv=DuckInterval{months:-2,days:3,micros:-4};let b=[0u8,255,42];
            assert_eq!(duckdb_bind_date(stmt,1,d),0);assert_eq!(duckdb_bind_time(stmt,2,t),0);
            assert_eq!(duckdb_bind_timestamp(stmt,3,ts),0);assert_eq!(duckdb_bind_timestamp_tz(stmt,4,tz),0);
            assert_eq!(duckdb_bind_interval(stmt,5,iv),0);assert_eq!(duckdb_bind_blob(stmt,6,b.as_ptr().cast(),3),0);
            assert_eq!(duckdb_bind_decimal(stmt,7,DuckDecimal{width:18,scale:3,value:DuckHugeInt{lower:12345,upper:0}}),0);
            assert_ne!(duckdb_bind_time(stmt,2,DuckTime{micros:-1}),0);
            assert_ne!(duckdb_bind_blob(stmt,6,ptr::null(),1),0);
            let mut r=DuckResult::default();assert_eq!(duckdb_execute_prepared(stmt,&mut r),0);
            assert_eq!(duckdb_value_date(&mut r,0,0),d);
            assert_eq!(duckdb_value_time(&mut r,1,0),t);
            assert_eq!(duckdb_value_timestamp(&mut r,2,0),ts);
            assert_eq!(duckdb_value_timestamp(&mut r,3,0),tz);
            assert_eq!(duckdb_value_interval(&mut r,4,0),iv);
            let blob=duckdb_value_blob(&mut r,5,0);assert_eq!(blob.size,3);
            assert!(!blob.data.is_null());assert_eq!(std::slice::from_raw_parts(blob.data.cast::<u8>(),3),&b);
            duckdb_free(blob.data);
            let n=duckdb_value_decimal(&mut r,6,0);assert_eq!((n.width,n.scale,signed(n.value)),(18,3,12345));
            assert!(!duckdb_result_is_streaming(r));
            assert!(!duckdb_is_finite_date(d));assert!(!duckdb_is_finite_timestamp(tz));
            assert!(duckdb_is_finite_timestamp(ts));
            duckdb_destroy_result(&mut r);duckdb_destroy_prepare(&mut stmt);duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
    #[test]fn temporal_values_and_vectors_share_upstream_sentinels(){
        unsafe{
            let mut d=duckdb_create_date(DuckDate{days:-i32::MAX});
            assert!(!d.is_null());assert_eq!(duckdb_get_date(d).days,-i32::MAX);
            assert!(matches!(owned_value(d).map(|v|&v.value),Some(Value::Date(i32::MIN))));
            duckdb_destroy_value(&mut d);
            assert!(duckdb_create_date(DuckDate{days:i32::MIN}).is_null());
            assert!(duckdb_create_time(DuckTime{micros:-1}).is_null());
            let mut t=duckdb_create_timestamp_ns(DuckTimestampNs{nanos:-i64::MAX});
            assert!(!t.is_null());assert_eq!(duckdb_get_timestamp_ns(t).nanos,-i64::MAX);
            assert!(matches!(owned_value(t).map(|v|&v.value),Some(Value::TimestampNs(i64::MIN))));
            duckdb_destroy_value(&mut t);
        }
        let mut d=DuckVector::new(VectorShape::new(T::Date).unwrap(),1,true).unwrap();
        d.write_value(0,&Value::Date(i32::MIN)).unwrap();
        assert_eq!(d.read::<i32>(0).unwrap(),-i32::MAX);
        assert_eq!(d.read_value(0).unwrap(),Value::Date(i32::MIN));
        assert!(d.write_value(0,&Value::Date(-i32::MAX)).is_err());
        let mut t=DuckVector::new(VectorShape::new(T::TimestampNs).unwrap(),1,true).unwrap();
        t.write_value(0,&Value::TimestampNs(i64::MIN)).unwrap();
        assert_eq!(t.read::<i64>(0).unwrap(),-i64::MAX);
        assert_eq!(t.read_value(0).unwrap(),Value::TimestampNs(i64::MIN));
        t.write(0,i64::MIN).unwrap();assert!(t.read_value(0).is_err());
    }
    #[test]fn civil_temporal_abi_roundtrips_and_invalid_parts(){
        assert_eq!(std::mem::size_of::<DuckDateParts>(),8);
        assert_eq!(std::mem::size_of::<DuckTimeParts>(),8);
        assert_eq!(std::mem::size_of::<DuckTimestampParts>(),16);
        for d in [-719528,-1,0,11016,20000]{
            let parts=duckdb_from_date(DuckDate{days:d});
            assert_eq!(duckdb_to_date(parts).days,d);
        }
        assert_eq!(duckdb_to_date(DuckDateParts{year:2025,month:2,day:29}).days,0);
        let t=DuckTime{micros:crate::temporal::MICROS_PER_DAY};
        assert_eq!(duckdb_to_time(duckdb_from_time(t)),t);
        assert_eq!(duckdb_to_time(DuckTimeParts{hour:24,min:1,sec:0,micros:0}).micros,0);
        for n in [-86_400_000_001,-1,0,1,1_234_567,i64::MIN+2,i64::MAX-1]{
            let ts=DuckTimestamp{micros:n};
            assert_eq!(duckdb_to_timestamp(duckdb_from_timestamp(ts)),ts);
        }
        assert!(!duckdb_is_finite_timestamp_s(DuckTimestampS{seconds:-i64::MAX}));
        assert!(!duckdb_is_finite_timestamp_ms(DuckTimestampMs{millis:i64::MAX}));
        assert!(duckdb_is_finite_timestamp_ns(DuckTimestampNs{nanos:0}));
    }
    #[test]fn time_tz_c_word_roundtrips_with_native_ordered_coordinate(){
        let mut vector=DuckVector::new(VectorShape::new(T::TimeTz).unwrap(),1,true).unwrap();
        for local in [0,1,43_200_123_456,crate::temporal::MICROS_PER_DAY]{
            for offset in [-57_599,-3600,0,19800,57_599]{
                let bits=duckdb_create_time_tz(local,offset);
                assert_eq!(bits.bits,((local as u64)<<24)|((57_599-offset) as u64));
                let parts=duckdb_from_time_tz(bits);
                assert_eq!(parts.offset,offset);assert_eq!(duckdb_to_time(parts.time).micros,local);
                let native=crate::temporal::encode_time_tz(local,i64::from(offset)).unwrap();
                unsafe{
                    let mut value=duckdb_create_time_tz_value(bits);
                    assert!(!value.is_null());assert_eq!(duckdb_get_time_tz(value),bits);
                    assert_eq!(owned_value(value).unwrap().value,Value::TimeTz(native));
                    duckdb_destroy_value(&mut value);
                }
                vector.write_value(0,&Value::TimeTz(native)).unwrap();
                assert_eq!(vector.read::<u64>(0).unwrap(),bits.bits);
                assert_eq!(vector.read_value(0).unwrap(),Value::TimeTz(native));
            }
        }
        let invalid=DuckTimeTz{bits:0xff_ffff};
        assert!(duckdb_create_time_tz_value(invalid).is_null());
        vector.write(0,invalid.bits).unwrap();assert!(vector.read_value(0).is_err());
    }
    #[test]fn temporal_abi_coordinates_do_not_alias_infinity(){
        assert_eq!(import_date(-i32::MAX),Some(i32::MIN));
        assert_eq!(export_date(i32::MIN),Some(-i32::MAX));assert_eq!(export_date(-i32::MAX),None);
        assert_eq!(import_timestamp(-i64::MAX),Some(i64::MIN));
        assert_eq!(export_timestamp(i64::MIN),Some(-i64::MAX));assert_eq!(export_timestamp(-i64::MAX),None);
        assert_eq!(import_timestamp(i64::MIN),None);
    }
    #[test]fn upstream_query_and_prepared_lifecycle(){
        unsafe{
            let(mut db,mut conn,mut stmt)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut conn),0);
            let mut r=DuckResult::default();
            assert_eq!(duckdb_query(conn,b"SELECT 42::INTEGER AS n\0".as_ptr().cast(),&mut r),0);
            assert_eq!(duckdb_column_count(&mut r),1);
            assert_eq!(duckdb_column_type(&mut r,0),4);
            assert_eq!(duckdb_value_int32(&mut r,0,0),42);
            assert_eq!(CStr::from_ptr(duckdb_column_name(&mut r,0)).to_bytes(),b"n");
            let mut ty=duckdb_column_logical_type(&mut r,0);
            assert_eq!(duckdb_get_type_id(ty),4);duckdb_destroy_logical_type(&mut ty);assert!(ty.is_null());
            duckdb_destroy_result(&mut r);
            assert_eq!(duckdb_prepare(conn,b"SELECT CAST(? AS BIGINT) AS n\0".as_ptr().cast(),&mut stmt),0);
            assert_eq!(duckdb_nparams(stmt),1);assert_eq!(duckdb_bind_int64(stmt,1,7),0);
            assert_eq!(duckdb_execute_prepared(stmt,&mut r),0);assert_eq!(duckdb_value_int64(&mut r,0,0),7);
            duckdb_destroy_result(&mut r);duckdb_destroy_prepare(&mut stmt);
            assert_ne!(duckdb_query(conn,b"INVALID SQL\0".as_ptr().cast(),&mut r),0);
            assert!(!duckdb_result_error(&mut r).is_null());duckdb_destroy_result(&mut r);
            duckdb_disconnect(&mut conn);duckdb_close(&mut db);
            assert!(db.is_null()&&conn.is_null()&&stmt.is_null());
        }
    }
    #[test]fn upstream_nested_logical_type_ownership(){
        unsafe{
            let mut scalar=duckdb_create_logical_type(4);
            let mut list=duckdb_create_list_type(scalar);
            assert_eq!(duckdb_get_type_id(list),24);
            let mut child=duckdb_list_type_child_type(list);
            assert_eq!(duckdb_get_type_id(child),4);
            duckdb_destroy_logical_type(&mut scalar);duckdb_destroy_logical_type(&mut child);
            assert_eq!(duckdb_get_type_id(list),24);duckdb_destroy_logical_type(&mut list);
        }
    }
}

#[cfg(test)]
mod legacy_and_affine_selection_tests{
    use super::*;
    #[test]fn affine_runs_preserve_bits_order_nulls_and_untouched_destination(){
        let shape=VectorShape::new(T::BigInt).unwrap();
        let mut src=DuckVector::new(shape.clone(),150,true).unwrap();
        let mut dst=DuckVector::new(shape,160,true).unwrap();
        for i in 0..150{src.write(i,i as i64-70).unwrap();if i%3==0{src.set_null(i).unwrap();}}
        for i in 0..160{dst.write(i,999i64).unwrap();if i%7==0{dst.set_null(i).unwrap();}}
        let mut indices:Vec<u32>=(29..123).collect();indices.extend([1,1,7,8,9,0]);
        let before:Vec<_>=(0..160).map(|i|dst.read_value(i).unwrap()).collect();
        let expected:Vec<_>=indices.iter().map(|&i|src.read_value(i as usize).unwrap()).collect();
        assert_eq!(fixed_gather(&src,&mut dst,&indices,19).unwrap(),5);
        for i in 0..160{
            let expected=if i>=19&&i<19+indices.len(){&expected[i-19]}else{&before[i]};
            assert_eq!(&dst.read_value(i).unwrap(),expected);
        }
        let before:Vec<_>=(0..160).map(|i|dst.read_value(i).unwrap()).collect();
        assert!(fixed_gather(&src,&mut dst,&[0,150],0).is_err());
        assert_eq!((0..160).map(|i|dst.read_value(i).unwrap()).collect::<Vec<_>>(),before);
        fixed_gather_in_place(&mut dst,&[20,19,20,21,22],19).unwrap();
        for (i,&j) in [20usize,19,20,21,22].iter().enumerate(){
            assert_eq!(dst.read_value(19+i).unwrap(),before[j]);
        }
    }
    #[test]fn raw_float_selection_preserves_nan_payload_and_signed_zero(){
        let shape=VectorShape::new(T::Double).unwrap();
        let mut src=DuckVector::new(shape.clone(),2,true).unwrap();
        let mut dst=DuckVector::new(shape,2,true).unwrap();
        let nan=0x7ff8_1234_5678_9abcu64;
        src.write(0,nan).unwrap();src.write(1,(-0.0f64).to_bits()).unwrap();
        fixed_gather(&src,&mut dst,&[1,0],0).unwrap();
        assert_eq!(dst.read::<u64>(0).unwrap(),(-0.0f64).to_bits());
        assert_eq!(dst.read::<u64>(1).unwrap(),nan);
    }
    fn fixture()->DuckResult{
        let mut r=DuckResult::default();
        let rows=vec![
            vec![Value::Integer(-7),Value::Text("abc".into()),Value::Blob(vec![0,255].into()),Value::TimestampNs(-1234)],
            vec![Value::Null,Value::Null,Value::Blob(Vec::new().into()),Value::TimestampNs(i64::MIN)],
        ];
        let names=vec!["id".into(),"name".into(),"bytes".into(),"time".into()];
        publish_result(&mut r,OwnedResult{#[cfg(feature="arrow")]stream:None,
            rows:Some(Arc::new(ResultSet::Rows{columns:names,rows})),types:Arc::new(vec![T::Integer,T::Varchar,T::Blob,T::TimestampNs]),
            names:["id","name","bytes","time"].iter().map(|n|cstring(n)).collect(),error:None,
            next_chunk:Mutex::new(0),chunk_error:OnceLock::new(),
            borrowed_strings:Mutex::new(BorrowedStrings::default()),statement_kind:None});
        r
    }
    #[test]fn legacy_columns_are_stable_and_have_distinct_c_layouts(){
        unsafe{
            let mut r=fixture();
            let mask=duckdb_nullmask_data(&mut r,0);
            let data=duckdb_column_data(&mut r,0).cast::<i32>();
            assert!(!data.is_null()&&!mask.is_null());assert_eq!(*data,-7);
            assert!(!*mask&&*mask.add(1));
            let strings=duckdb_column_data(&mut r,1).cast::<*mut c_char>();
            assert_eq!(CStr::from_ptr(*strings).to_bytes(),b"abc");assert!((*strings.add(1)).is_null());
            let blobs=duckdb_column_data(&mut r,2).cast::<DuckBlob>();
            assert_eq!(std::slice::from_raw_parts((*blobs).data.cast::<u8>(),2),&[0,255]);
            assert_eq!((*blobs.add(1)).size,0);
            let times=duckdb_column_data(&mut r,3).cast::<i64>();
            assert_eq!(*times,-1);assert_eq!(*times.add(1),-i64::MAX);
            assert_eq!(duckdb_column_data(&mut r,0),data.cast());
            assert_eq!(duckdb_nullmask_data(&mut r,0),mask);
            assert!(duckdb_column_data(&mut r,9).is_null());
            assert_eq!(duckdb_result_chunk_count(std::ptr::read(&r)),0);
            assert!(duckdb_result_get_chunk(std::ptr::read(&r),0).is_null());
            duckdb_destroy_result(&mut r);
            let mut r=fixture();
            let mut chunk=duckdb_result_get_chunk(std::ptr::read(&r),0);
            assert!(!chunk.is_null());
            assert!(duckdb_column_data(&mut r,0).is_null());
            assert!(duckdb_nullmask_data(&mut r,0).is_null());
            duckdb_destroy_data_chunk(&mut chunk);duckdb_destroy_result(&mut r);
        }
    }
}
