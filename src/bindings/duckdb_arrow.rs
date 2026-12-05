//! DuckDB v2.0.1 C Arrow entry points, implemented with the native
//! typed engine and Arrow's C Data Interface. RustedDuck's canonical
//! logical Arrow metadata is retained; extension-specific DuckDB
//! client options are not simulated.
use super::*;
use arrow_array::{Array,RecordBatch,StructArray};
use arrow_array::ffi::{FFI_ArrowArray,FFI_ArrowSchema,from_ffi_and_data_type};
use arrow_schema::{DataType,Field,Schema,SchemaRef};
use crate::database::arrow::{field,batch_from_rows,logical_type,value};

fn fail(e:impl std::fmt::Display)->String{e.to_string()}
fn panic_text()->String{"native Arrow C conversion panicked".into()}
fn status(result:Result<(),String>)->u32{
    match result{Ok(())=>0,Err(e)=>{LAST_ERROR.with(|v|*v.borrow_mut()=e);1}}
}
fn guarded<T>(f:impl FnOnce()->Result<T,String>)->Result<T,String>{
    catch_unwind(AssertUnwindSafe(f)).unwrap_or_else(|_|Err(panic_text()))
}
fn data_error(result:Result<(),String>)->*mut DuckErrorData{
    match result{Ok(())=>ptr::null_mut(),Err(e)=>Box::into_raw(Box::new(DuckErrorData{kind:17,message:Some(cstring(&e))}))}
}
fn schema_for(names:&[String],types:&[T])->Result<SchemaRef,String>{
    if names.len()!=types.len()||types.len()>256{return Err("Arrow C schema width limit".into());}
    let fields=names.iter().zip(types).map(|(n,&t)|field(n,t,true).map_err(fail)).collect::<Result<Vec<_>,_>>()?;
    Ok(Arc::new(Schema::new(fields)))
}
fn array_for(schema:SchemaRef,types:&[T],rows:&[Vec<Value>])->Result<FFI_ArrowArray,String>{
    if types.is_empty(){
        if !rows.is_empty(){return Err("nonempty zero-column Arrow result unsupported".into());}
        return Ok(FFI_ArrowArray::new(&StructArray::from(RecordBatch::new_empty(schema)).to_data()));
    }
    let batch=batch_from_rows(schema,types,rows).map_err(fail)?;
    Ok(FFI_ArrowArray::new(&StructArray::from(batch).to_data()))
}
pub struct DuckArrowResult{result:DuckResult,offset:usize,error:Option<CString>}
impl Drop for DuckArrowResult{fn drop(&mut self){unsafe{duckdb_destroy_result(&mut self.result)}}}
unsafe fn arrow_result<'a>(p:*mut DuckArrowResult)->Option<&'a mut DuckArrowResult>{
    if p.is_null()||!p.is_aligned(){None}else{unsafe{p.as_mut()}}
}
fn result_schema(r:&OwnedResult)->Result<SchemaRef,String>{
    let names=r.names.iter().map(|n|n.to_string_lossy().into_owned()).collect::<Vec<_>>();
    schema_for(&names,&r.types)
}
unsafe fn publish_arrow(out:*mut *mut DuckArrowResult,run:impl FnOnce(*mut DuckResult)->u32)->u32{
    if output(out).is_err(){return 1;}
    unsafe{*out=ptr::null_mut();}
    let mut wrapper=Box::new(DuckArrowResult{result:DuckResult::default(),offset:0,error:None});
    let status=run(&mut wrapper.result);
    unsafe{*out=Box::into_raw(wrapper);}
    status
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_query_arrow(c:*mut DuckHandle,sql:*const c_char,out:*mut *mut DuckArrowResult)->u32{
    unsafe{publish_arrow(out,|r|duckdb_query(c,sql,r))}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_execute_prepared_arrow(p:*mut DuckHandle,out:*mut *mut DuckArrowResult)->u32{
    unsafe{publish_arrow(out,|r|duckdb_execute_prepared(p,r))}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_arrow(out:*mut *mut DuckArrowResult){
    if output(out).is_err(){return;}
    let p=unsafe{ptr::replace(out,ptr::null_mut())};
    if !p.is_null(){drop(unsafe{Box::from_raw(p)});}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_query_arrow_error(p:*mut DuckArrowResult)->*const c_char{
    let Some(r)=(unsafe{arrow_result(p)})else{return ptr::null();};
    r.error.as_ref().map_or_else(||unsafe{duckdb_result_error(&mut r.result)},|e|e.as_ptr())
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_arrow_column_count(p:*mut DuckArrowResult)->u64{
    unsafe{arrow_result(p)}.map_or(0,|r|unsafe{duckdb_column_count(&mut r.result)})
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_arrow_row_count(p:*mut DuckArrowResult)->u64{
    unsafe{arrow_result(p)}.map_or(0,|r|unsafe{duckdb_row_count(&mut r.result)})
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_arrow_rows_changed(p:*mut DuckArrowResult)->u64{
    unsafe{arrow_result(p)}.map_or(0,|r|unsafe{duckdb_rows_changed(&mut r.result)})
}
// Legacy duckdb_arrow_schema/array values point directly at caller
// allocated ArrowSchema/ArrowArray descriptors, not at DuckHandle.
// An output descriptor must be fresh or already released by its owner.
#[no_mangle]
pub unsafe extern "C" fn duckdb_query_arrow_schema(p:*mut DuckArrowResult,out:*mut *mut FFI_ArrowSchema)->u32{
    if out.is_null(){return 0;}
    let Some(r)=(unsafe{arrow_result(p)})else{return 1;};
    let result=guarded(||{
        output(out).map_err(|(_,e)|e)?;
        let target=unsafe{*out};output(target).map_err(|(_,e)|e)?;
        let state=unsafe{result_state(&r.result)}.ok_or("invalid Arrow result")?;
        if state.error.is_some(){return Err("Arrow query failed".into());}
        let schema=result_schema(state)?;
        let ffi=FFI_ArrowSchema::try_from(schema.as_ref()).map_err(fail)?;
        unsafe{target.write(ffi);}
        Ok(())
    });
    if let Err(e)=&result{r.error=Some(cstring(e));}
    status(result)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_prepared_arrow_schema(p:*mut DuckHandle,out:*mut *mut FFI_ArrowSchema)->u32{
    if out.is_null(){return 0;}
    status(guarded(||{
        output(out).map_err(|(_,e)|e)?;let target=unsafe{*out};output(target).map_err(|(_,e)|e)?;
        let id=unsafe{handle_id(p,2)}.ok_or("invalid prepared handle")?;
        let mut count=0usize;
        if unsafe{rd_parameter_count(id,&mut count)}!=OK{return Err("invalid prepared handle".into());}
        if count>65_536{return Err("Arrow parameter schema width limit".into());}
        // As in the upstream ADBC parameter-schema API, parameter
        // domains are unknown (SQLNULL) before argument binding.
        let schema=Schema::new((0..count).map(|i|Field::new(i.to_string(),DataType::Null,true)).collect::<Vec<_>>());
        let ffi=FFI_ArrowSchema::try_from(&schema).map_err(fail)?;
        unsafe{target.write(ffi);}
        Ok(())
    }))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_query_arrow_array(p:*mut DuckArrowResult,out:*mut *mut FFI_ArrowArray)->u32{
    if out.is_null(){return 0;}
    let Some(r)=(unsafe{arrow_result(p)})else{return 1;};
    if r.error.is_some(){return 1;}
    let result=guarded(||{
        output(out).map_err(|(_,e)|e)?;let target=unsafe{*out};output(target).map_err(|(_,e)|e)?;
        let state=unsafe{result_state(&r.result)}.ok_or("invalid Arrow result")?;
        if state.error.is_some(){return Err("Arrow query failed".into());}
        let Some(ResultSet::Rows{rows,..})=state.rows.as_deref()else{
            unsafe{target.write(FFI_ArrowArray::empty());}return Ok(());
        };
        if r.offset>=rows.len(){unsafe{target.write(FFI_ArrowArray::empty());}return Ok(());}
        let end=r.offset.saturating_add(C_VECTOR_SIZE).min(rows.len());
        let ffi=array_for(result_schema(state)?,&state.types,&rows[r.offset..end])?;
        unsafe{target.write(ffi);}r.offset=end;
        Ok(())
    });
    if let Err(e)=&result{r.error=Some(cstring(e));}
    status(result)
}

// Convert the C vector's canonical nested encoding back to the
// native logical Value variant expected by the Arrow bridge.
fn vector_value(v:&DuckVector,row:usize)->Result<Value,String>{
    let value=v.read_value(row).map_err(fail)?;
    let Value::Nested(bytes,encoded)=value else{return Ok(value);};
    let ty=v.shape.ty;
    if ty.is_nested(){return Ok(Value::Nested(bytes,encoded));}
    if let T::Map(k,t)=ty{return Ok(Value::Map(k,t,encoded));}
    let schema=N::decode_schema(bytes).map_err(|e|format!("{e:?}"))?;
    let nested=schema.decode_value(&encoded).map_err(|e|format!("{e:?}"))?;
    use nested::NestedValue as V;
    let V::Sequence(values)=nested else{return Err("invalid Arrow sequence vector".into());};
    let mismatch=||"invalid Arrow sequence element".to_owned();
    macro_rules! collect {($p:pat=>$e:expr,$variant:ident)=>{
        Value::$variant(values.into_iter().map(|v|match v{V::Null=>Ok(None),$p=>($e).map(Some),_=>Err(mismatch())}).collect::<Result<Vec<_>,String>>()?.into())
    }}
    Ok(match ty{
        T::BigIntList|T::BigIntArray(_)=>collect!(V::Integer(n)=>i64::try_from(n).map_err(fail),BigIntList),
        T::UBigIntList|T::UBigIntArray(_)=>collect!(V::Integer(n)=>u64::try_from(n).map_err(fail),UBigIntList),
        T::TextList|T::TextArray(_)=>collect!(V::Text(n)=>Ok(Arc::<str>::from(n)),TextList),
        T::BoolList|T::BoolArray(_)=>collect!(V::Boolean(n)=>Ok(n),BoolList),
        T::FloatList|T::FloatArray(_)=>collect!(V::FloatKey(n)=>Ok(crate::numeric::double_key(crate::numeric::float_from_key(n) as f64)),FloatList),
        T::DoubleList|T::DoubleArray(_)=>collect!(V::FloatKey(n)=>Ok(n),FloatList),
        T::DecimalList(d)|T::DecimalArray(d,_)=>collect!(V::Decimal(n)=>crate::numeric::Decimal::from_scaled(d,n).map_err(|e|format!("{e:?}")),DecimalList),
        _=>return Err("unsupported Arrow sequence vector".into()),
    })
}
fn chunk_array(chunk:&DuckDataChunk)->Result<FFI_ArrowArray,String>{
    if chunk.size>C_VECTOR_SIZE{return Err("Arrow C chunk row limit".into());}
    let types=chunk.vectors.iter().map(|v|v.shape.ty).collect::<Vec<_>>();
    let names=(0..types.len()).map(|i|format!("column{i}")).collect::<Vec<_>>();
    let rows=(0..chunk.size).map(|i|chunk.vectors.iter().map(|v|vector_value(v,i)).collect::<Result<Vec<_>,_>>()).collect::<Result<Vec<_>,_>>()?;
    array_for(schema_for(&names,&types)?,&types,&rows)
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_arrow_array(_result:DuckResult,chunk:*mut DuckDataChunk,out:*mut *mut FFI_ArrowArray){
    if out.is_null(){return;}
    status(guarded(||{
        output(out).map_err(|(_,e)|e)?;let target=unsafe{*out};output(target).map_err(|(_,e)|e)?;
        let chunk=unsafe{chunk.as_ref()}.ok_or("invalid Arrow data chunk")?;
        let ffi=chunk_array(chunk)?;unsafe{target.write(ffi);}
        Ok(())
    }));
}

/// The native C adapter uses fixed canonical Arrow options. This
/// owned handle contains no borrowed connection/context pointer.
pub struct DuckArrowOptions{_private:u8}
#[no_mangle]
pub unsafe extern "C" fn duckdb_connection_get_arrow_options(c:*mut DuckHandle)->*mut DuckArrowOptions{
    let Some(id)=(unsafe{handle_id(c,1)})else{return ptr::null_mut();};
    if connection(id).is_err(){return ptr::null_mut();}
    Box::into_raw(Box::new(DuckArrowOptions{_private:0}))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_result_get_arrow_options(r:*mut DuckResult)->*mut DuckArrowOptions{
    if unsafe{result_state(r)}.is_none(){return ptr::null_mut();}
    Box::into_raw(Box::new(DuckArrowOptions{_private:0}))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_arrow_options(out:*mut *mut DuckArrowOptions){
    if output(out).is_err(){return;}let p=unsafe{ptr::replace(out,ptr::null_mut())};
    if !p.is_null(){drop(unsafe{Box::from_raw(p)});}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_to_arrow_schema(options:*mut DuckArrowOptions,types:*const *mut DuckHandle,names:*const *const c_char,n:u64,out:*mut FFI_ArrowSchema)->*mut DuckErrorData{
    data_error(guarded(||{
        if options.is_null(){return Err("invalid Arrow options".into());}
        output(out).map_err(|(_,e)|e)?;
        let n=usize::try_from(n).map_err(fail)?;
        if n>256||n!=0&&(types.is_null()||names.is_null()||!types.is_aligned()||!names.is_aligned()){return Err("invalid Arrow C schema arguments".into());}
        let mut fields=Vec::with_capacity(n);
        for i in 0..n{
            let name=unsafe{c_input(*names.add(i),MAX_SQL)}.map_err(|(_,e)|e)?;
            let name=std::str::from_utf8(name).map_err(fail)?;
            let ty=unsafe{*types.add(i)};
            let field=if unsafe{duckdb_get_type_id(ty)}==36{Field::new(name,DataType::Null,true)}
                else{field(name,unsafe{logical(ty)}.ok_or("invalid Arrow logical type")?,true).map_err(fail)?};
            fields.push(field);
        }
        let ffi=FFI_ArrowSchema::try_from(&Schema::new(fields)).map_err(fail)?;
        unsafe{out.write(ffi);}Ok(())
    }))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_data_chunk_to_arrow(options:*mut DuckArrowOptions,chunk:*mut DuckDataChunk,out:*mut FFI_ArrowArray)->*mut DuckErrorData{
    data_error(guarded(||{
        if options.is_null(){return Err("invalid Arrow options".into());}
        output(out).map_err(|(_,e)|e)?;
        let chunk=unsafe{chunk.as_ref()}.ok_or("invalid Arrow chunk")?;
        let ffi=chunk_array(chunk)?;unsafe{out.write(ffi);}Ok(())
    }))
}
pub struct DuckArrowConvertedSchema{schema:SchemaRef,types:Vec<T>}
#[no_mangle]
pub unsafe extern "C" fn duckdb_schema_from_arrow(c:*mut DuckHandle,schema:*mut FFI_ArrowSchema,out:*mut *mut DuckArrowConvertedSchema)->*mut DuckErrorData{
    data_error(guarded(||{
        output(out).map_err(|(_,e)|e)?;unsafe{*out=ptr::null_mut();}
        let id=unsafe{handle_id(c,1)}.ok_or("invalid Arrow connection")?;
        connection(id).map_err(|(_,e)|e)?;
        let schema=unsafe{schema.as_ref()}.ok_or("invalid Arrow schema")?;
        let schema=Arc::new(Schema::try_from(schema).map_err(fail)?);
        if schema.fields().len()>256{return Err("Arrow schema column limit".into());}
        let types=schema.fields().iter().map(|f|logical_type(f).map_err(fail)).collect::<Result<Vec<_>,_>>()?;
        unsafe{*out=Box::into_raw(Box::new(DuckArrowConvertedSchema{schema,types}));}Ok(())
    }))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_arrow_converted_schema(out:*mut *mut DuckArrowConvertedSchema){
    if output(out).is_err(){return;}let p=unsafe{ptr::replace(out,ptr::null_mut())};
    if !p.is_null(){drop(unsafe{Box::from_raw(p)});}
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_data_chunk_from_arrow(c:*mut DuckHandle,array:*mut FFI_ArrowArray,converted:*mut DuckArrowConvertedSchema,out:*mut *mut DuckDataChunk)->*mut DuckErrorData{
    data_error(guarded(||{
        output(out).map_err(|(_,e)|e)?;unsafe{*out=ptr::null_mut();}
        let id=unsafe{handle_id(c,1)}.ok_or("invalid Arrow connection")?;
        connection(id).map_err(|(_,e)|e)?;
        let converted=unsafe{converted.as_ref()}.ok_or("invalid converted Arrow schema")?;
        let borrowed=unsafe{array.as_ref()}.ok_or("invalid Arrow array")?;
        if borrowed.is_released()||borrowed.len()>C_VECTOR_SIZE{return Err("Arrow array released or exceeds native vector capacity".into());}
        // Ownership moves into arrow-rs once preliminary checks pass.
        // Native C vectors copy logical values; foreign buffers can
        // therefore be released before returning the chunk.
        let data=unsafe{from_ffi_and_data_type(FFI_ArrowArray::from_raw(array),DataType::Struct(converted.schema.fields().clone()))}.map_err(fail)?;
        let root=StructArray::from(data);
        if root.null_count()!=0||root.num_columns()!=converted.types.len(){return Err("invalid Arrow struct batch".into());}
        let mut rows=Vec::with_capacity(root.len());
        for i in 0..root.len(){
            rows.push(converted.types.iter().zip(root.columns()).map(|(&t,a)|value(a.as_ref(),t,i).map_err(fail)).collect::<Result<Vec<_>,_>>()?);
        }
        let chunk=DuckDataChunk::from_rows(&converted.types,&rows).map_err(fail)?;
        unsafe{*out=Box::into_raw(Box::new(chunk));}Ok(())
    }))
}

// Legacy scan functions borrow their input descriptors. The C
// interface is public repr(C); mirror only those ABI records needed
// to call foreign callbacks without moving the caller's stream.
// Arrow 60.1.0 uses these same fields and order.
use arrow_array::{RecordBatchIterator,RecordBatchReader};
use arrow_array::ffi_stream::FFI_ArrowArrayStream;
use std::collections::BTreeSet;
#[repr(C)]
#[derive(Clone,Copy)]
struct StreamParts{
    get_schema:Option<unsafe extern "C" fn(*mut FFI_ArrowArrayStream,*mut FFI_ArrowSchema)->std::ffi::c_int>,
    get_next:Option<unsafe extern "C" fn(*mut FFI_ArrowArrayStream,*mut FFI_ArrowArray)->std::ffi::c_int>,
    get_last_error:Option<unsafe extern "C" fn(*mut FFI_ArrowArrayStream)->*const c_char>,
    release:Option<unsafe extern "C" fn(*mut FFI_ArrowArrayStream)>,private_data:*mut c_void,
}
#[repr(C)]
#[derive(Clone,Copy)]
struct ArrayParts{
    length:i64,null_count:i64,offset:i64,n_buffers:i64,n_children:i64,
    buffers:*mut *const c_void,children:*mut *mut FFI_ArrowArray,dictionary:*mut FFI_ArrowArray,
    release:Option<unsafe extern "C" fn(*mut FFI_ArrowArray)>,private_data:*mut c_void,
}
const _:()={
    assert!(std::mem::size_of::<StreamParts>()==std::mem::size_of::<FFI_ArrowArrayStream>());
    assert!(std::mem::align_of::<StreamParts>()==std::mem::align_of::<FFI_ArrowArrayStream>());
    assert!(std::mem::size_of::<ArrayParts>()==std::mem::size_of::<FFI_ArrowArray>());
    assert!(std::mem::align_of::<ArrayParts>()==std::mem::align_of::<FFI_ArrowArray>());
};
unsafe extern "C" fn borrowed_array_release(array:*mut FFI_ArrowArray){
    if !array.is_null(){unsafe{(*array.cast::<ArrayParts>()).release=None;}}
}
const COPY_ROWS:usize=1_000_000;
const COPY_BYTES:usize=256*1024*1024;
const COPY_BATCHES:usize=65_536;
struct OwnedArrowInput{schema:SchemaRef,source:DataType,types:Vec<T>,batches:Vec<RecordBatch>,rows:usize,bytes:usize}
impl OwnedArrowInput{
    fn new(schema:&FFI_ArrowSchema)->Result<Self,String>{
        let schema=Schema::try_from(schema).map_err(fail)?;
        if schema.fields().is_empty()||schema.fields().len()>256{return Err("Arrow legacy scan schema width limit".into());}
        let types=schema.fields().iter().map(|f|logical_type(f).map_err(fail)).collect::<Result<Vec<_>,_>>()?;
        let names=schema.fields().iter().map(|f|f.name().to_owned()).collect::<Vec<_>>();
        let output=schema_for(&names,&types)?;
        Ok(Self{schema:output,source:DataType::Struct(schema.fields().clone()),types,batches:Vec::new(),rows:0,bytes:0})
    }
    unsafe fn push(&mut self,array:FFI_ArrowArray)->Result<(),String>{
        if array.len()>COPY_ROWS.saturating_sub(self.rows){return Err("Arrow legacy scan row limit".into());}
        let root=StructArray::from(unsafe{from_ffi_and_data_type(array,self.source.clone())}.map_err(fail)?);
        if root.null_count()!=0||root.num_columns()!=self.types.len()||root.get_array_memory_size()>COPY_BYTES{
            return Err("invalid or oversized Arrow legacy scan struct".into());
        }
        let mut start=0;
        while start<root.len(){
            let end=(start+C_VECTOR_SIZE).min(root.len());
            let mut rows=Vec::with_capacity(end-start);
            for i in start..end{
                rows.push(self.types.iter().zip(root.columns()).map(|(&t,a)|value(a.as_ref(),t,i).map_err(fail)).collect::<Result<Vec<_>,_>>()?);
            }
            let batch=batch_from_rows(self.schema.clone(),&self.types,&rows).map_err(fail)?;
            self.bytes=self.bytes.checked_add(batch.get_array_memory_size()).ok_or("Arrow legacy scan byte overflow")?;
            if self.bytes>COPY_BYTES||self.batches.len()>=COPY_BATCHES{return Err("Arrow legacy scan byte/batch limit".into());}
            self.batches.push(batch);start=end;
        }
        self.rows+=root.len();
        Ok(())
    }
    fn register(&self,id:u64,name:&str)->Result<(),String>{
        // All foreign callbacks have completed before entering the
        // connection lock. The copied Arrow buffers are Rust-owned.
        let reader=RecordBatchIterator::new(self.batches.iter().cloned().map(Ok),self.schema.clone());
        let conn=connection(id).map_err(|(_,e)|e)?;let mut c=conn.lock().map_err(|_|"native connection poisoned")?;
        c.register_arrow(name,reader).map_err(|e|format!("{e:?}"))?;Ok(())
    }
}
unsafe fn scan_arguments(c:*mut DuckHandle,name:*const c_char)->Result<(u64,String),String>{
    let id=unsafe{handle_id(c,1)}.ok_or("invalid Arrow scan connection")?;
    connection(id).map_err(|(_,e)|e)?;
    let bytes=unsafe{c_input(name,MAX_SQL)}.map_err(|(_,e)|e)?;
    Ok((id,std::str::from_utf8(bytes).map_err(fail)?.to_owned()))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_arrow_scan(c:*mut DuckHandle,name:*const c_char,stream:*mut FFI_ArrowArrayStream)->u32{
    status(guarded(||{
        let (id,name)=unsafe{scan_arguments(c,name)}?;
        output(stream).map_err(|(_,e)|e)?;
        let parts=unsafe{*stream.cast::<StreamParts>()};
        if parts.release.is_none(){return Err("Arrow scan stream is released".into());}
        let get_schema=parts.get_schema.ok_or("Arrow stream schema callback missing")?;
        let get_next=parts.get_next.ok_or("Arrow stream next callback missing")?;
        let mut schema=FFI_ArrowSchema::empty();
        if unsafe{get_schema(stream,&mut schema)}!=0{return Err("Arrow stream schema callback failed".into());}
        let mut input=OwnedArrowInput::new(&schema)?;
        // A bounded eager compatibility view. The foreign stream
        // itself remains caller-owned and is never released here.
        for _ in 0..COPY_BATCHES{
            let mut array=FFI_ArrowArray::empty();
            if unsafe{get_next(stream,&mut array)}!=0{return Err("Arrow stream next callback failed".into());}
            if array.is_released(){return input.register(id,&name);}
            unsafe{input.push(array)}?;
        }
        Err("Arrow stream callback count limit".into())
    }))
}
fn streams()->&'static Mutex<BTreeSet<usize>>{
    static STREAMS:OnceLock<Mutex<BTreeSet<usize>>>=OnceLock::new();
    STREAMS.get_or_init(||Mutex::new(BTreeSet::new()))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_arrow_array_scan(c:*mut DuckHandle,name:*const c_char,schema:*mut FFI_ArrowSchema,array:*mut FFI_ArrowArray,out:*mut *mut FFI_ArrowArrayStream)->u32{
    status(guarded(||{
        output(out).map_err(|(_,e)|e)?;unsafe{*out=ptr::null_mut();}
        let (id,name)=unsafe{scan_arguments(c,name)}?;
        output(schema).map_err(|(_,e)|e)?;output(array).map_err(|(_,e)|e)?;
        let mut input=OwnedArrowInput::new(unsafe{&*schema})?;
        let mut parts=unsafe{*array.cast::<ArrayParts>()};
        if parts.release.is_none()||parts.length<0{return Err("invalid or released Arrow array".into());}
        // Borrow the buffers using a temporary descriptor whose
        // release callback does not own the original array. Copy
        // every value while the caller's descriptors are still live.
        parts.release=Some(borrowed_array_release);parts.private_data=ptr::null_mut();
        let borrowed:FFI_ArrowArray=unsafe{std::mem::transmute(parts)};
        unsafe{input.push(borrowed)}?;
        let reader=RecordBatchIterator::new(input.batches.iter().cloned().map(Ok).collect::<Vec<_>>(),input.schema.clone());
        let mut stream=Box::new(FFI_ArrowArrayStream::new(Box::new(reader)));
        let pointer=&mut *stream as *mut FFI_ArrowArrayStream;
        // Reserve registry capacity before publication; on failure
        // no persistent view or foreign ownership has been changed.
        let mut owned=streams().lock().map_err(|_|"Arrow stream registry poisoned")?;
        if owned.len()>=4096{return Err("Arrow stream handle limit".into());}
        input.register(id,&name)?;
        owned.insert(pointer as usize);
        unsafe{*out=Box::into_raw(stream);}Ok(())
    }))
}
#[no_mangle]
pub unsafe extern "C" fn duckdb_destroy_arrow_stream(out:*mut *mut FFI_ArrowArrayStream){
    if output(out).is_err(){return;}
    let p=unsafe{ptr::replace(out,ptr::null_mut())};
    if p.is_null()||!p.is_aligned(){return;}
    let owned=streams().lock().map(|mut set|set.remove(&(p as usize))).unwrap_or(false);
    if owned{
        drop(unsafe{Box::from_raw(p)});
    }else{
        // A foreign stream may use another allocator. Release its
        // contents through its callback, never deallocate the record.
        let parts=unsafe{*p.cast::<StreamParts>()};
        if let Some(release)=parts.release{unsafe{release(p);}}
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use arrow_array::Int64Array;
    #[test]fn legacy_arrow_result_and_converted_chunk_own_independent_buffers(){
        unsafe{
            let(mut db,mut conn)=(ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);
            assert_eq!(duckdb_connect(db,&mut conn),0);
            let mut r=ptr::null_mut();
            assert_eq!(duckdb_query_arrow(conn,c"SELECT 7::BIGINT AS x UNION ALL SELECT NULL::BIGINT AS x".as_ptr(),&mut r),0);
            assert_eq!(duckdb_arrow_row_count(r),2);assert_eq!(duckdb_arrow_column_count(r),1);
            let mut schema=FFI_ArrowSchema::empty();let mut sp=&mut schema as *mut _;
            assert_eq!(duckdb_query_arrow_schema(r,&mut sp),0);
            let mut converted=ptr::null_mut();assert!(duckdb_schema_from_arrow(conn,&mut schema,&mut converted).is_null());
            let mut array=FFI_ArrowArray::empty();let mut ap=&mut array as *mut _;
            assert_eq!(duckdb_query_arrow_array(r,&mut ap),0);assert_eq!(array.len(),2);
            duckdb_destroy_arrow(&mut r);assert!(r.is_null());
            let mut chunk=ptr::null_mut();assert!(duckdb_data_chunk_from_arrow(conn,&mut array,converted,&mut chunk).is_null());
            assert!(array.is_released());assert_eq!(duckdb_data_chunk_get_size(chunk),2);
            duckdb_destroy_arrow_converted_schema(&mut converted);
            let mut options=duckdb_connection_get_arrow_options(conn);assert!(!options.is_null());
            let mut output=FFI_ArrowArray::empty();
            assert!(duckdb_data_chunk_to_arrow(options,chunk,&mut output).is_null());
            duckdb_destroy_data_chunk(&mut chunk);duckdb_destroy_arrow_options(&mut options);
            duckdb_disconnect(&mut conn);duckdb_close(&mut db);
            let dt=DataType::try_from(&schema).unwrap();
            let root=StructArray::from(from_ffi_and_data_type(output,dt).unwrap());
            let values=root.column(0).as_any().downcast_ref::<Int64Array>().unwrap();
            assert_eq!(values.value(0),7);assert!(values.is_null(1));
        }
    }
    #[test]fn legacy_scan_copies_foreign_stream_and_preserves_caller_array(){
        unsafe{
            let(mut db,mut conn)=(ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);assert_eq!(duckdb_connect(db,&mut conn),0);
            let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,true)]));
            let batch=RecordBatch::try_new(schema.clone(),vec![Arc::new(Int64Array::from(vec![Some(3),None,Some(7)]))]).unwrap();
            let reader=RecordBatchIterator::new(vec![Ok(batch.clone())],schema.clone());
            let mut foreign=FFI_ArrowArrayStream::new(Box::new(reader));
            assert_eq!(duckdb_arrow_scan(conn,c"input_stream".as_ptr(),&mut foreign),0);
            // The input stream descriptor was never transferred.
            assert!((*(&mut foreign as *mut FFI_ArrowArrayStream).cast::<StreamParts>()).release.is_some());
            drop(foreign);
            let mut schema=FFI_ArrowSchema::try_from(schema.as_ref()).unwrap();
            let mut array=FFI_ArrowArray::new(&StructArray::from(batch).to_data());
            let mut stream=ptr::null_mut();
            assert_eq!(duckdb_arrow_array_scan(conn,c"input_array".as_ptr(),&mut schema,&mut array,&mut stream),0);
            assert!(!array.is_released());assert!(!stream.is_null());
            duckdb_destroy_arrow_stream(&mut stream);assert!(stream.is_null());drop(array);drop(schema);
            let mut r=DuckResult::default();
            for sql in [c"SELECT SUM(x) AS s FROM input_stream",c"SELECT SUM(x) AS s FROM input_array"]{
                assert_eq!(duckdb_query(conn,sql.as_ptr(),&mut r),0);
                assert_eq!(duckdb_value_int64(&mut r,0,0),10);duckdb_destroy_result(&mut r);
            }
            duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
    #[test]fn legacy_parameter_schema_and_error_result_are_releasable(){
        unsafe{
            let(mut db,mut conn,mut stmt)=(ptr::null_mut(),ptr::null_mut(),ptr::null_mut());
            assert_eq!(duckdb_open(ptr::null(),&mut db),0);assert_eq!(duckdb_connect(db,&mut conn),0);
            assert_eq!(duckdb_prepare(conn,c"SELECT ?, ?".as_ptr(),&mut stmt),0);
            let mut schema=FFI_ArrowSchema::empty();let mut sp=&mut schema as *mut _;
            assert_eq!(duckdb_prepared_arrow_schema(stmt,&mut sp),0);
            let schema=Schema::try_from(&schema).unwrap();
            assert_eq!(schema.fields().len(),2);
            assert!(schema.fields().iter().all(|f|f.data_type()==&DataType::Null));
            let mut r=ptr::null_mut();
            assert_ne!(duckdb_query_arrow(conn,c"SELECT * FROM missing".as_ptr(),&mut r),0);
            assert!(!r.is_null());assert!(!duckdb_query_arrow_error(r).is_null());
            duckdb_destroy_arrow(&mut r);
            duckdb_destroy_prepare(&mut stmt);duckdb_disconnect(&mut conn);duckdb_close(&mut db);
        }
    }
}
