//! First upstream C API v1 compatibility slice, using the native engine.
//! Layout and signatures follow duckdb.h at v2.0.1. This is not a
//! complete duckdb_ext_api_v1 table and is never negotiated as one.
use super::*;
use crate::{nested::{self,NestedType as N},types::LogicalType as T};
use std::ffi::{c_char,c_void,CStr,CString};
use std::ptr;

#[repr(C)]
pub struct DuckHandle{pub internal_ptr:*mut c_void}
enum Handle{
    Database(u64),Connection(u64),Prepared(u64,Option<CString>),Logical(T),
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
    let valid=matches!((value,kind),(Handle::Database(_),0)|(Handle::Connection(_),1)|(Handle::Prepared(..),2)|(Handle::Logical(_),3));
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
struct OwnedResult{
    rows:Option<Arc<ResultSet>>,types:Arc<Vec<T>>,names:Vec<CString>,error:Option<CString>,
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
    publish_result(out,OwnedResult{rows:None,types:Arc::new(Vec::new()),names:Vec::new(),error:Some(message)})
}
fn query_success(out:*mut DuckResult,id:u64)->u32{
    match consume_typed(id){
        Ok((rows,types))=>{
            let names=match rows.as_ref(){ResultSet::Rows{columns,..}=>columns.iter().map(|s|cstring(s)).collect(),_=>Vec::new()};
            publish_result(out,OwnedResult{rows:Some(rows),types,names,error:None})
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
    query_success(out,result)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_result(result:*mut DuckResult){
    if result.is_null()||!result.is_aligned(){return;}
    let old=unsafe{ptr::replace(result,DuckResult::default())};
    if !old.internal_data.is_null(){drop(unsafe{Box::from_raw(old.internal_data.cast::<OwnedResult>())});}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_error(result:*mut DuckResult)->*const c_char{
    unsafe{result_state(result)}.and_then(|r|r.error.as_ref()).map_or(ptr::null(),|s|s.as_ptr())
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_error_type(result:*mut DuckResult)->u32{
    if unsafe{result_state(result)}.is_some_and(|r|r.error.is_some()){17}else{0}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_return_type(result:DuckResult)->u32{
    match unsafe{result_state(&result)}.and_then(|r|r.rows.as_deref()){
        Some(ResultSet::Affected(n)) if *n!=0=>1,
        Some(ResultSet::Affected(_))=>2,
        Some(ResultSet::Rows{..})=>3,
        None=>0,
    }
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
    match unsafe{handle(p)}?{Handle::Logical(t)=>Some(*t),_=>None}
}
fn logical_handle(t:Option<T>)->*mut DuckHandle{t.map_or(ptr::null_mut(),|t|make_handle(Handle::Logical(t)))}
unsafe fn schema(p:*mut DuckHandle)->Option<N>{
    nested::catalog_schema(unsafe{logical(p)}?).ok()
}
fn schema_handle(t:N)->*mut DuckHandle{logical_handle(nested::catalog_type(&t).ok())}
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
pub extern "C" fn duckdb_create_logical_type(id:u32)->*mut DuckHandle{logical_handle(scalar_type(id))}
#[no_mangle]
pub extern "C" fn duckdb_create_decimal_type(width:u8,scale:u8)->*mut DuckHandle{
    logical_handle(crate::numeric::DecimalType::new(width,scale).ok().map(T::Decimal))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_get_type_id(p:*mut DuckHandle)->u32{unsafe{logical(p)}.map_or(0,type_id)}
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
unsafe fn bind_bytes(p:*mut DuckHandle,index:u64,kind:u32,bytes:&[u8])->u32{
    let (Some(id),Ok(i))=(unsafe{handle_id(p,2)},usize::try_from(index))else{return 1;};
    u32::from(unsafe{rd_bind(id,i,kind,bytes.as_ptr(),bytes.len())}!=OK)
}
macro_rules! integer_bind{
    ($name:ident,$type:ty,$wide:ty,$kind:expr)=>{
        #[no_mangle]pub unsafe extern "C" fn $name(p:*mut DuckHandle,i:u64,value:$type)->u32{
            unsafe{bind_bytes(p,i,$kind,&(value as $wide).to_le_bytes())}
        }
    };
}
integer_bind!(duckdb_bind_int8,i8,i128,1);
integer_bind!(duckdb_bind_int16,i16,i128,1);
integer_bind!(duckdb_bind_int32,i32,i128,1);
integer_bind!(duckdb_bind_int64,i64,i128,1);
integer_bind!(duckdb_bind_uint8,u8,u128,2);
integer_bind!(duckdb_bind_uint16,u16,u128,2);
integer_bind!(duckdb_bind_uint32,u32,u128,2);
integer_bind!(duckdb_bind_uint64,u64,u128,2);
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
    unsafe{bind_bytes(p,i,1,&signed(v).to_le_bytes())}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_bind_uhugeint(p:*mut DuckHandle,i:u64,v:DuckUHugeInt)->u32{
    unsafe{bind_bytes(p,i,2,&unsigned(v).to_le_bytes())}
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
pub unsafe extern "C" fn duckdb_bind_float(p:*mut DuckHandle,i:u64,v:f32)->u32{unsafe{duckdb_bind_double(p,i,v as f64)}}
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
#[no_mangle]
pub unsafe extern "C" fn duckdb_execute_prepared(p:*mut DuckHandle,out:*mut DuckResult)->u32{
    if !out.is_null()&&output(out).is_err(){return 1;}
    if !out.is_null(){unsafe{out.write(DuckResult::default());}}
    let Some(id)=(unsafe{handle_id(p,2)})else{return query_failure(out,cstring("invalid prepared statement"));};
    let mut result=0;
    if unsafe{rd_execute_prepared_typed(id,&mut result)}!=OK{return query_failure(out,last_error_text());}
    query_success(out,result)
}
unsafe fn cell_value<'a>(result:*mut DuckResult,col:u64,row:u64)->Option<&'a Value>{
    let (Ok(col),Ok(row))=(usize::try_from(col),usize::try_from(row))else{return None;};
    let ResultSet::Rows{rows,..}=(unsafe{result_state(result)})?.rows.as_deref()?else{return None;};
    rows.get(row)?.get(col)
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
pub unsafe extern "C" fn duckdb_result_is_streaming(_result:DuckResult)->bool{false}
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
