//! Optional Apache Arrow boundary. The native SQL catalog and compressed
//! execution blocks remain authoritative; no Arrow engine is embedded.
use super::{Database,DatabaseError,Entry,LogicalType,ResultSet,Value,error,insert_input_from_value};
use crate::{sql,wide};
use arrow_array::*;
use arrow_array::builder::FixedSizeBinaryBuilder;
use arrow_array::types::IntervalMonthDayNanoType;
use arrow_buffer::{i256,NullBuffer,OffsetBuffer,ScalarBuffer};
use arrow_schema::{ArrowError,DataType,Field,IntervalUnit,Schema,SchemaRef,TimeUnit};
use std::collections::{BTreeSet,HashMap};
use std::io::{Read,Seek,Write};
use std::sync::Arc;
#[path="arrow/nested_bridge.rs"]
mod nested_bridge;
#[path="arrow/scan.rs"]
pub(super) mod scan;
pub use scan::{ArrowScanPredicate,ArrowScanRequest,ArrowScanSource,ArrowSqlScan,IpcScanSource};

pub use arrow_array::{RecordBatch,RecordBatchReader};
pub use arrow_schema::{DataType as ArrowDataType,Schema as ArrowSchema};

const MAX_CELLS:usize=8_388_608;
const MAX_BATCH_BYTES:usize=256*1024*1024;
const MAX_BATCHES:usize=1_048_576;
const LOGICAL:&str="rustedduck.logical_type";
const EXTENSION:&str="ARROW:extension:name";
const TIMETZ_EXT:&str="rustedduck.timetz";
const BITSTRING_EXT:&str="rustedduck.bitstring.v1";

fn invalid(s:impl Into<String>)->ArrowError{ArrowError::InvalidArgumentError(s.into())}
fn db_error(e:DatabaseError)->ArrowError{invalid(format!("RustedDuck: {e:?}"))}
fn arrow_error(e:ArrowError)->DatabaseError{error(format!("Arrow: {e}"))}
fn mismatch()->ArrowError{invalid("logical value does not match Arrow field")}

fn sequence_element(t:LogicalType)->Option<LogicalType>{
    use LogicalType::*;
    Some(match t{
        BigIntList|BigIntArray(_)=>BigInt,UBigIntList|UBigIntArray(_)=>UBigInt,
        TextList|TextArray(_)=>Varchar,BoolList|BoolArray(_)=>Boolean,
        FloatList|FloatArray(_)=>Float,DoubleList|DoubleArray(_)=>Double,
        DecimalList(d)|DecimalArray(d,_)=>Decimal(d),_=>return None,
    })
}
fn sequence_type(t:LogicalType,n:Option<u32>)->Result<LogicalType,ArrowError>{
    use LogicalType::*;
    if n.is_some_and(|x|x==0||x as usize>crate::list::MAX_ELEMENTS){return Err(invalid("Arrow fixed list width limit"));}
    Ok(match (t,n){
        (BigInt,None)=>BigIntList,(BigInt,Some(n))=>BigIntArray(n),
        (UBigInt,None)=>UBigIntList,(UBigInt,Some(n))=>UBigIntArray(n),
        (Varchar,None)=>TextList,(Varchar,Some(n))=>TextArray(n),
        (Boolean,None)=>BoolList,(Boolean,Some(n))=>BoolArray(n),
        (Float,None)=>FloatList,(Float,Some(n))=>FloatArray(n),
        (Double,None)=>DoubleList,(Double,Some(n))=>DoubleArray(n),
        (Decimal(d),None)=>DecimalList(d),(Decimal(d),Some(n))=>DecimalArray(d,n),
        _=>return Err(invalid("unsupported Arrow list child type")),
    })
}
pub(crate) fn field(name:&str,t:LogicalType,nullable:bool)->Result<Field,ArrowError>{
    use LogicalType::*;
    let mut metadata=HashMap::new();
    let data_type=match t{
        TinyInt=>DataType::Int8,SmallInt=>DataType::Int16,Integer=>DataType::Int32,BigInt=>DataType::Int64,
        UTinyInt=>DataType::UInt8,USmallInt=>DataType::UInt16,UInteger=>DataType::UInt32,UBigInt=>DataType::UInt64,
        HugeInt|UHugeInt=>{
            metadata.insert(LOGICAL.to_owned(),if t==HugeInt{"hugeint"}else{"uhugeint"}.to_owned());
            DataType::Decimal256(39,0)
        }
        Boolean=>DataType::Boolean,Float=>DataType::Float32,Double=>DataType::Float64,
        Decimal(d)=>DataType::Decimal128(d.width(),d.scale() as i8),
        Varchar=>DataType::Utf8,Blob=>DataType::Binary,
        TimeTz=>{metadata.insert(EXTENSION.into(),TIMETZ_EXT.into());DataType::Utf8},
        BitString=>{metadata.insert(EXTENSION.into(),BITSTRING_EXT.into());DataType::Binary},
        Date=>DataType::Date32,Time=>DataType::Time64(TimeUnit::Microsecond),
        TimestampS=>DataType::Timestamp(TimeUnit::Second,None),
        TimestampMs=>DataType::Timestamp(TimeUnit::Millisecond,None),
        Timestamp=>DataType::Timestamp(TimeUnit::Microsecond,None),
        TimestampNs=>DataType::Timestamp(TimeUnit::Nanosecond,None),
        TimestampTz=>DataType::Timestamp(TimeUnit::Microsecond,Some("UTC".into())),
        Interval=>DataType::Interval(IntervalUnit::MonthDayNano),
        Uuid=>{metadata.insert(EXTENSION.to_owned(),"arrow.uuid".to_owned());DataType::FixedSizeBinary(16)}
        t if t.is_nested()||t.is_map()=>return nested_bridge::field(name,t,nullable),
        t if sequence_element(t).is_some()=>{
            let child=Arc::new(field("item",sequence_element(t).unwrap(),true)?);
            match t.array_length(){Some(n)=>DataType::FixedSizeList(child,i32::try_from(n).map_err(|_|invalid("fixed list width"))?),
                None=>DataType::List(child)}
        }
        _=>return Err(invalid(format!("unsupported RustedDuck Arrow type {t:?}"))),
    };
    Ok(Field::new(name,data_type,nullable).with_metadata(metadata))
}
pub(crate) fn logical_type(f:&Field)->Result<LogicalType,ArrowError>{logical_type_at(f,0)}
fn logical_type_at(f:&Field,depth:usize)->Result<LogicalType,ArrowError>{
    use LogicalType::*;
    if depth>16{return Err(invalid("Arrow type depth limit"));}
    if let DataType::RunEndEncoded(ends,values)=f.data_type(){
        if !matches!(ends.data_type(),DataType::Int16|DataType::Int32|DataType::Int64){return Err(invalid("invalid Arrow run end type"));}
        return logical_type_at(values,depth+1);
    }
    if nested_bridge::is_structural(f){return nested_bridge::logical_type(f,depth);}
    if let DataType::Dictionary(_,values)=f.data_type(){
        let plain=Field::new(f.name(),values.as_ref().clone(),f.is_nullable()).with_metadata(f.metadata().clone());
        return logical_type_at(&plain,depth+1);
    }
    if let Some(ext)=f.metadata().get(EXTENSION){
        if ext=="arrow.uuid"&&f.data_type()==&DataType::FixedSizeBinary(16){return Ok(Uuid);}
        if ext==TIMETZ_EXT&&matches!(f.data_type(),DataType::Utf8|DataType::LargeUtf8|DataType::Utf8View){return Ok(TimeTz);}
        if ext==BITSTRING_EXT&&matches!(f.data_type(),DataType::Binary|DataType::LargeBinary|DataType::BinaryView){return Ok(BitString);}
        return Err(invalid(format!("unsupported Arrow extension {ext}")));
    }
    if let Some(tag)=f.metadata().get(LOGICAL){
        return match (tag.as_str(),f.data_type()){
            ("hugeint",DataType::Decimal256(39,0))=>Ok(HugeInt),
            ("uhugeint",DataType::Decimal256(39,0))=>Ok(UHugeInt),
            _=>Err(invalid("inconsistent RustedDuck Arrow type metadata")),
        };
    }
    Ok(match f.data_type(){
        DataType::Null=>Integer, // untyped NULL is normalized to nullable INTEGER
        DataType::Int8=>TinyInt,DataType::Int16=>SmallInt,DataType::Int32=>Integer,DataType::Int64=>BigInt,
        DataType::UInt8=>UTinyInt,DataType::UInt16=>USmallInt,DataType::UInt32=>UInteger,DataType::UInt64=>UBigInt,
        DataType::Boolean=>Boolean,DataType::Float16|DataType::Float32=>Float,DataType::Float64=>Double,
        DataType::Decimal32(p,s)|DataType::Decimal64(p,s)|DataType::Decimal128(p,s)|DataType::Decimal256(p,s)=>Decimal(crate::numeric::DecimalType::new(*p,u8::try_from(*s).map_err(|_|invalid("negative decimal scale"))?)
            .map_err(|_|invalid("unsupported decimal precision/scale"))?),
        DataType::Utf8|DataType::LargeUtf8|DataType::Utf8View=>Varchar,
        DataType::Binary|DataType::LargeBinary|DataType::BinaryView|DataType::FixedSizeBinary(_)=>Blob,
        DataType::Date32|DataType::Date64=>Date,
        DataType::Time32(TimeUnit::Second|TimeUnit::Millisecond)|DataType::Time64(TimeUnit::Microsecond|TimeUnit::Nanosecond)=>Time,
        DataType::Timestamp(TimeUnit::Second,None)=>TimestampS,
        DataType::Timestamp(TimeUnit::Millisecond,None)=>TimestampMs,
        DataType::Timestamp(TimeUnit::Microsecond,None)=>Timestamp,
        DataType::Timestamp(TimeUnit::Nanosecond,None)=>TimestampNs,
        DataType::Timestamp(_,Some(tz)) if !tz.is_empty()=>TimestampTz,
        DataType::Interval(_)|DataType::Duration(_)=>Interval,
        DataType::List(child)|DataType::LargeList(child)|DataType::ListView(child)|DataType::LargeListView(child)=>{
            match sequence_type(logical_type_at(child,depth+1)?,None){
                Ok(t)=>t,Err(_)=>return nested_bridge::logical_type(f,depth),
            }
        },
        DataType::FixedSizeList(child,n)=>{
            let n=u32::try_from(*n).map_err(|_|invalid("invalid fixed list width"))?;
            match sequence_type(logical_type_at(child,depth+1)?,Some(n)){
                Ok(t)=>t,Err(_)=>return nested_bridge::logical_type(f,depth),
            }
        },
        t=>return Err(invalid(format!("unsupported Arrow type {t:?}"))),
    })
}
/// Validate the declared source without advancing its iterator.
pub(super) fn registration_schema(schema:&Schema)->Result<(),DatabaseError>{
    registration_columns(schema).map(|_|())
}
/// Bind declared column metadata without opening or consuming a source.
pub(super) fn registration_columns(schema:&Schema)->Result<Vec<(String,LogicalType)>,DatabaseError>{
    if schema.fields().is_empty()||schema.fields().len()>256{return Err(error("Arrow import width limit"));}
    let mut names=BTreeSet::new();let mut types=Vec::new();let mut columns=Vec::new();
    for field in schema.fields(){
        let name=field.name().to_ascii_lowercase();
        if !sql::catalog_identifier(&name)||!names.insert(name.clone()){return Err(error("invalid or duplicate Arrow field name"));}
        let ty=logical_type(field).map_err(arrow_error)?;
        types.push(ty);columns.push((name,ty));
    }
    if wide::width(&types)>256{return Err(error("Arrow native lane limit"));}
    Ok(columns)
}
fn arrow_schema(names:&[String],types:&[LogicalType],nullable:&[bool])->Result<SchemaRef,ArrowError>{
    if names.len()!=types.len()||names.len()!=nullable.len()||names.is_empty(){return Err(invalid("Arrow schema width mismatch"));}
    Ok(Arc::new(Schema::new(names.iter().zip(types).zip(nullable).map(|((n,t),v)|field(n,*t,*v)).collect::<Result<Vec<_>,_>>()?)))
}
fn signed(v:&Value)->Result<i128,ArrowError>{
    match v{Value::Integer(n)=>Ok(*n),Value::Count(n)|Value::Unsigned(n)=>i128::try_from(*n).map_err(|_|mismatch()),_=>Err(mismatch())}
}
fn unsigned(v:&Value)->Result<u128,ArrowError>{
    match v{Value::Count(n)|Value::Unsigned(n)=>Ok(*n),Value::Integer(n)=>u128::try_from(*n).map_err(|_|mismatch()),_=>Err(mismatch())}
}
fn nullable_values<T>(values:&[Value],mut f:impl FnMut(&Value)->Result<T,ArrowError>)->Result<Vec<Option<T>>,ArrowError>{
    values.iter().map(|v|if *v==Value::Null{Ok(None)}else{f(v).map(Some)}).collect()
}
fn flatten(v:&Value,t:LogicalType)->Result<Vec<Value>,ArrowError>{
    Ok(match (v,t){
        (Value::BigIntList(x),LogicalType::BigInt)=>x.iter().map(|v|v.map_or(Value::Null,|n|Value::Integer(n as i128))).collect(),
        (Value::UBigIntList(x),LogicalType::UBigInt)=>x.iter().map(|v|v.map_or(Value::Null,|n|Value::Unsigned(n as u128))).collect(),
        (Value::TextList(x),LogicalType::Varchar)=>x.iter().map(|v|v.clone().map_or(Value::Null,Value::Text)).collect(),
        (Value::BoolList(x),LogicalType::Boolean)=>x.iter().map(|v|v.map_or(Value::Null,Value::Boolean)).collect(),
        (Value::FloatList(x),LogicalType::Float|LogicalType::Double)=>x.iter().map(|v|v.map_or(Value::Null,Value::Float)).collect(),
        (Value::DecimalList(x),LogicalType::Decimal(_))=>x.iter().map(|v|v.map_or(Value::Null,Value::Decimal)).collect(),
        _=>return Err(mismatch()),
    })
}
fn array(t:LogicalType,values:&[Value])->Result<ArrayRef,ArrowError>{
    use LogicalType::*;
    macro_rules! int {($a:ty,$f:ident,$n:ty)=>{Arc::new(<$a>::from(nullable_values(values,|v|<$n>::try_from($f(v)?).map_err(|_|mismatch()))?))};}
    macro_rules! val {($a:ty,$p:pat=>$e:expr)=>{Arc::new(<$a>::from(nullable_values(values,|v|match v{$p=>Ok($e),_=>Err(mismatch())})?))};}
    let result:ArrayRef=match t{
        TinyInt=>int!(Int8Array,signed,i8),SmallInt=>int!(Int16Array,signed,i16),Integer=>int!(Int32Array,signed,i32),BigInt=>int!(Int64Array,signed,i64),
        UTinyInt=>int!(UInt8Array,unsigned,u8),USmallInt=>int!(UInt16Array,unsigned,u16),UInteger=>int!(UInt32Array,unsigned,u32),UBigInt=>int!(UInt64Array,unsigned,u64),
        HugeInt|UHugeInt=>{
            let nums=nullable_values(values,|v|if t==HugeInt{Ok(i256::from_i128(signed(v)?))}else{
                let mut b=[0;32];b[..16].copy_from_slice(&unsigned(v)?.to_le_bytes());Ok(i256::from_le_bytes(b))
            })?;
            Arc::new(Decimal256Array::from(nums).with_precision_and_scale(39,0)?)
        }
        Boolean=>val!(BooleanArray,Value::Boolean(v)=>*v),
        Float=>Arc::new(Float32Array::from(nullable_values(values,|v|v.as_float().map(|n|n as f32).ok_or_else(mismatch))?)),
        Double=>Arc::new(Float64Array::from(nullable_values(values,|v|v.as_float().ok_or_else(mismatch))?)),
        Decimal(d)=>Arc::new(Decimal128Array::from(nullable_values(values,|v|match v{
            Value::Decimal(n) if n.ty().scale()==d.scale()=>crate::numeric::Decimal::from_scaled(d,n.coefficient()).map(|v|v.coefficient()).map_err(|_|mismatch()),_=>Err(mismatch())
        })?).with_precision_and_scale(d.width(),d.scale() as i8)?),
        Varchar=>{let mut b=arrow_array::builder::StringBuilder::new();for v in values{match v{
            Value::Null=>b.append_null(),Value::Text(s)=>b.append_value(s.as_ref()),_=>return Err(mismatch())
        }}Arc::new(b.finish())}
        Blob=>{let mut b=arrow_array::builder::BinaryBuilder::new();for v in values{match v{
            Value::Null=>b.append_null(),Value::Blob(s)=>b.append_value(s.as_ref()),_=>return Err(mismatch())
        }}Arc::new(b.finish())}
        TimeTz=>{
            let mut b=arrow_array::builder::StringBuilder::new();
            for v in values{match v{
                Value::Null=>b.append_null(),
                Value::TimeTz(n) if crate::temporal::decode_time_tz(*n).is_some()=>b.append_value(crate::temporal::format_time_tz(*n)),
                _=>return Err(mismatch()),
            }}
            Arc::new(b.finish())
        }
        BitString=>{
            let mut b=arrow_array::builder::BinaryBuilder::new();
            for v in values{match v{
                Value::Null=>b.append_null(),Value::BitString(n) if crate::bitstring::valid(n)=>b.append_value(n.as_ref()),_=>return Err(mismatch()),
            }}
            Arc::new(b.finish())
        }
        Date=>val!(Date32Array,Value::Date(v)=>*v),
        Time=>Arc::new(Time64MicrosecondArray::from(nullable_values(values,|v|match v{
            Value::Time(n) if (0..crate::temporal::MICROS_PER_DAY).contains(n)=>Ok(*n),_=>Err(mismatch())
        })?)),
        TimestampS=>val!(TimestampSecondArray,Value::TimestampS(v)=>*v),
        TimestampMs=>val!(TimestampMillisecondArray,Value::TimestampMs(v)=>*v),
        Timestamp=>val!(TimestampMicrosecondArray,Value::Timestamp(v)=>*v),
        TimestampNs=>val!(TimestampNanosecondArray,Value::TimestampNs(v)=>*v),
        TimestampTz=>Arc::new(TimestampMicrosecondArray::from(nullable_values(values,|v|match v{
            Value::TimestampTz(n)=>Ok(*n),_=>Err(mismatch())
        })?).with_timezone_utc()),
        Interval=>Arc::new(IntervalMonthDayNanoArray::from(nullable_values(values,|v|match v{
            Value::Interval(n)=>Ok(IntervalMonthDayNanoType::make_value(n.months,n.days,n.micros.checked_mul(1000).ok_or_else(||invalid("interval nanosecond overflow"))?)),_=>Err(mismatch())
        })?)),
        Uuid=>{let mut b=FixedSizeBinaryBuilder::new(16);for v in values{match v{
            Value::Null=>b.append_null(),Value::Uuid(n)=>b.append_value(n.to_be_bytes())?,_=>return Err(mismatch())
        }}Arc::new(b.finish())}
        t if t.is_nested()||t.is_map()=>return nested_bridge::array(t,values),
        t if sequence_element(t).is_some()=>{
            let child=sequence_element(t).unwrap();
            let child_field=Arc::new(field("item",child,true)?);
            let mut flat=Vec::new();let mut offsets=vec![0i32];let mut valid=Vec::with_capacity(values.len());
            let fixed=t.array_length().map(|n|n as usize);
            for v in values{
                let is_null=*v==Value::Null;valid.push(!is_null);
                let items=if is_null{vec![Value::Null;fixed.unwrap_or(0)]}else{flatten(v,child)?};
                if fixed.is_some_and(|n|n!=items.len())||items.len()>crate::list::MAX_ELEMENTS{return Err(mismatch());}
                if items.len()>MAX_CELLS.saturating_sub(flat.len()){return Err(invalid("Arrow list cell limit"));}
                flat.extend(items);offsets.push(i32::try_from(flat.len()).map_err(|_|invalid("Arrow list offset overflow"))?);
            }
            let child_array=array(child,&flat)?;
            let nulls=Some(NullBuffer::from(valid));
            if let Some(n)=fixed{Arc::new(FixedSizeListArray::try_new(child_field,n as i32,child_array,nulls)?)}else{
                Arc::new(ListArray::try_new(child_field,OffsetBuffer::new(ScalarBuffer::from(offsets)),child_array,nulls)?)
            }
        }
        _=>return Err(invalid(format!("unsupported RustedDuck Arrow type {t:?}"))),
    };
    Ok(result)
}
fn down<A:Array+'static>(a:&dyn Array)->Result<&A,ArrowError>{a.as_any().downcast_ref::<A>().ok_or_else(mismatch)}
fn exact_micros(n:i64,unit:&TimeUnit)->Result<i64,ArrowError>{
    match unit{
        TimeUnit::Second=>n.checked_mul(1_000_000).ok_or_else(||invalid("temporal conversion overflow")),
        TimeUnit::Millisecond=>n.checked_mul(1_000).ok_or_else(||invalid("temporal conversion overflow")),
        TimeUnit::Microsecond=>Ok(n),
        TimeUnit::Nanosecond if n%1000==0=>Ok(n/1000),
        TimeUnit::Nanosecond=>Err(invalid("temporal conversion would lose sub-microsecond precision")),
    }
}
fn decimal256_signed(n:i256)->Result<i128,ArrowError>{
    let bytes=n.to_le_bytes();let lo=i128::from_le_bytes(bytes[..16].try_into().unwrap());
    let sign=if lo<0{255}else{0};
    if bytes[16..].iter().any(|b|*b!=sign){return Err(invalid("decimal coefficient exceeds native range"));}
    Ok(lo)
}
// Resolve the run without allocating a dense array; physical indices
// include the logical offset of sliced RunArrays.
fn run_value(a:&dyn Array,i:usize)->Result<(&dyn Array,usize),ArrowError>{
    if i>=a.len(){return Err(invalid("Arrow run index out of bounds"));}
    let DataType::RunEndEncoded(ends,_)=a.data_type()else{return Err(mismatch());};
    macro_rules! run {($t:ty)=>{{
        let r=down::<RunArray<$t>>(a)?;
        let p=r.get_physical_index(i);
        if p>=r.values().len(){return Err(invalid("Arrow run value out of bounds"));}
        Ok((r.values().as_ref(),p))
    }};}
    use arrow_array::types::*;
    match ends.data_type(){
        DataType::Int16=>run!(Int16Type),DataType::Int32=>run!(Int32Type),DataType::Int64=>run!(Int64Type),
        _=>Err(invalid("invalid Arrow run end type")),
    }
}
pub(crate) fn value(a:&dyn Array,t:LogicalType,i:usize)->Result<Value,ArrowError>{
    use LogicalType::*;
    if i>=a.len(){return Err(invalid("Arrow value index out of bounds"));}
    if matches!(a.data_type(),DataType::Null){return Ok(Value::Null);}
    if matches!(a.data_type(),DataType::RunEndEncoded(..)){
        let (values,p)=run_value(a,i)?;
        return value(values,t,p);
    }
    if a.is_null(i){return Ok(Value::Null);}
    if t.is_nested()||t.is_map(){return nested_bridge::value(a,t,i);}
    // Decode dictionary coordinates without expanding an entire array or
    // introducing another Arrow compute dependency.
    if let DataType::Dictionary(keys,_)=a.data_type(){
        macro_rules! dict {($t:ty)=>{{
            let d=down::<DictionaryArray<$t>>(a)?;
            let index=usize::try_from(d.keys().value(i)).map_err(|_|invalid("invalid dictionary index"))?;
            if index>=d.values().len(){return Err(invalid("dictionary index out of bounds"));}
            value(d.values().as_ref(),t,index)
        }};}
        use arrow_array::types::*;
        return match keys.as_ref(){
            DataType::Int8=>dict!(Int8Type),DataType::Int16=>dict!(Int16Type),DataType::Int32=>dict!(Int32Type),DataType::Int64=>dict!(Int64Type),
            DataType::UInt8=>dict!(UInt8Type),DataType::UInt16=>dict!(UInt16Type),DataType::UInt32=>dict!(UInt32Type),DataType::UInt64=>dict!(UInt64Type),
            _=>Err(invalid("unsupported dictionary key type")),
        };
    }
    macro_rules! signed {($a:ty)=>{Value::Integer(down::<$a>(a)?.value(i) as i128)};}
    macro_rules! unsigned {($a:ty)=>{Value::Unsigned(down::<$a>(a)?.value(i) as u128)};}
    macro_rules! val {($a:ty,$v:path)=>{$v(down::<$a>(a)?.value(i))};}
    Ok(match t{
        TinyInt=>signed!(Int8Array),SmallInt=>signed!(Int16Array),Integer=>signed!(Int32Array),BigInt=>signed!(Int64Array),
        UTinyInt=>unsigned!(UInt8Array),USmallInt=>unsigned!(UInt16Array),UInteger=>unsigned!(UInt32Array),UBigInt=>unsigned!(UInt64Array),
        HugeInt|UHugeInt=>{
            let b=down::<Decimal256Array>(a)?.value(i).to_le_bytes();
            let low:[u8;16]=b[..16].try_into().unwrap();
            if t==HugeInt{
                let n=i128::from_le_bytes(low);
                let fill=if n<0{255}else{0};
                if b[16..].iter().any(|x|*x!=fill){return Err(invalid("HUGEINT overflow"));}
                Value::Integer(n)
            }else{
                if b[16..].iter().any(|x|*x!=0){return Err(invalid("UHUGEINT overflow"));}
                Value::Unsigned(u128::from_le_bytes(low))
            }
        }
        Boolean=>val!(BooleanArray,Value::Boolean),
        Float=>Value::float(match a.data_type(){DataType::Float16=>down::<Float16Array>(a)?.value(i).to_f32() as f64,_=>down::<Float32Array>(a)?.value(i) as f64}),
        Double=>Value::float(down::<Float64Array>(a)?.value(i)),
        Decimal(d)=>{
            let coefficient=match a.data_type(){
                DataType::Decimal32(..)=>i128::from(down::<Decimal32Array>(a)?.value(i)),
                DataType::Decimal64(..)=>i128::from(down::<Decimal64Array>(a)?.value(i)),
                DataType::Decimal128(..)=>down::<Decimal128Array>(a)?.value(i),
                DataType::Decimal256(..)=>decimal256_signed(down::<Decimal256Array>(a)?.value(i))?,
                _=>return Err(mismatch()),
            };
            Value::Decimal(crate::numeric::Decimal::from_scaled(d,coefficient).map_err(|_|invalid("decimal coefficient overflow"))?)
        }
        Varchar=>Value::Text(match a.data_type(){DataType::LargeUtf8=>Arc::from(down::<LargeStringArray>(a)?.value(i)),DataType::Utf8View=>Arc::from(down::<StringViewArray>(a)?.value(i)),_=>Arc::from(down::<StringArray>(a)?.value(i))}),
        Blob=>Value::Blob(match a.data_type(){DataType::LargeBinary=>Arc::from(down::<LargeBinaryArray>(a)?.value(i)),DataType::BinaryView=>Arc::from(down::<BinaryViewArray>(a)?.value(i)),DataType::FixedSizeBinary(_)=>Arc::from(down::<FixedSizeBinaryArray>(a)?.value(i)),_=>Arc::from(down::<BinaryArray>(a)?.value(i))}),
        TimeTz=>{
            let Value::Text(s)=value(a,Varchar,i)?else{return Err(mismatch());};
            Value::TimeTz(crate::temporal::parse_time_tz(&s).map_err(invalid)?)
        }
        BitString=>{
            let Value::Blob(b)=value(a,Blob,i)?else{return Err(mismatch());};
            if !crate::bitstring::valid(&b){return Err(invalid("invalid Arrow bitstring payload"));}
            Value::BitString(b)
        }
        Date=>{
            let days=match a.data_type(){
                DataType::Date32=>down::<Date32Array>(a)?.value(i),
                DataType::Date64=>{
                    let ms=down::<Date64Array>(a)?.value(i);
                    if ms%86_400_000!=0{return Err(invalid("Arrow Date64 is not midnight"));}
                    i32::try_from(ms/86_400_000).map_err(|_|invalid("Arrow date range"))?
                }
                _=>return Err(mismatch()),
            };Value::Date(days)
        }
        Time=>{
            let n=match a.data_type(){
                DataType::Time32(TimeUnit::Second)=>exact_micros(i64::from(down::<Time32SecondArray>(a)?.value(i)),&TimeUnit::Second)?,
                DataType::Time32(TimeUnit::Millisecond)=>exact_micros(i64::from(down::<Time32MillisecondArray>(a)?.value(i)),&TimeUnit::Millisecond)?,
                DataType::Time64(TimeUnit::Microsecond)=>down::<Time64MicrosecondArray>(a)?.value(i),
                DataType::Time64(TimeUnit::Nanosecond)=>exact_micros(down::<Time64NanosecondArray>(a)?.value(i),&TimeUnit::Nanosecond)?,
                _=>return Err(mismatch()),
            };
            if !(0..crate::temporal::MICROS_PER_DAY).contains(&n){return Err(invalid("invalid Arrow time"));}
            Value::Time(n)
        }
        TimestampS=>val!(TimestampSecondArray,Value::TimestampS),
        TimestampMs=>val!(TimestampMillisecondArray,Value::TimestampMs),
        Timestamp=>val!(TimestampMicrosecondArray,Value::Timestamp),
        TimestampNs=>val!(TimestampNanosecondArray,Value::TimestampNs),
        TimestampTz=>{
            let DataType::Timestamp(unit,Some(_))=a.data_type()else{return Err(mismatch());};
            let n=match unit{
                TimeUnit::Second=>down::<TimestampSecondArray>(a)?.value(i),
                TimeUnit::Millisecond=>down::<TimestampMillisecondArray>(a)?.value(i),
                TimeUnit::Microsecond=>down::<TimestampMicrosecondArray>(a)?.value(i),
                TimeUnit::Nanosecond=>down::<TimestampNanosecondArray>(a)?.value(i),
            };
            Value::TimestampTz(exact_micros(n,unit)?)
        }
        Interval=>{
            use crate::temporal::Interval as I;
            let n=match a.data_type(){
                DataType::Interval(IntervalUnit::YearMonth)=>I{months:down::<IntervalYearMonthArray>(a)?.value(i),days:0,micros:0},
                DataType::Interval(IntervalUnit::DayTime)=>{
                    let n=down::<IntervalDayTimeArray>(a)?.value(i);
                    I{months:0,days:n.days,micros:i64::from(n.milliseconds)*1000}
                }
                DataType::Interval(IntervalUnit::MonthDayNano)=>{
                    let n=down::<IntervalMonthDayNanoArray>(a)?.value(i);
                    I{months:n.months,days:n.days,micros:exact_micros(n.nanoseconds,&TimeUnit::Nanosecond)?}
                }
                DataType::Duration(unit)=>{
                    let n=match unit{
                        TimeUnit::Second=>down::<DurationSecondArray>(a)?.value(i),
                        TimeUnit::Millisecond=>down::<DurationMillisecondArray>(a)?.value(i),
                        TimeUnit::Microsecond=>down::<DurationMicrosecondArray>(a)?.value(i),
                        TimeUnit::Nanosecond=>down::<DurationNanosecondArray>(a)?.value(i),
                    };
                    I{months:0,days:0,micros:exact_micros(n,unit)?}
                }
                _=>return Err(mismatch()),
            };
            Value::Interval(n)
        }
        Uuid=>Value::Uuid(u128::from_be_bytes(down::<FixedSizeBinaryArray>(a)?.value(i).try_into().map_err(|_|mismatch())?)),
        t if sequence_element(t).is_some()=>{
            let element=sequence_element(t).unwrap();
            let items=match a.data_type(){
                DataType::List(_)=>down::<ListArray>(a)?.value(i),
                DataType::LargeList(_)=>down::<LargeListArray>(a)?.value(i),
                DataType::ListView(_)=>down::<ListViewArray>(a)?.value(i),
                DataType::LargeListView(_)=>down::<LargeListViewArray>(a)?.value(i),
                DataType::FixedSizeList(..)=>down::<FixedSizeListArray>(a)?.value(i),
                _=>return Err(mismatch()),
            };
            if items.len()>crate::list::MAX_ELEMENTS{return Err(invalid("Arrow list element limit"));}
            let decoded=(0..items.len()).map(|i|value(items.as_ref(),element,i)).collect::<Result<Vec<_>,_>>()?;
            macro_rules! list {($v:path,$p:pat=>$e:expr)=>{$v(decoded.into_iter().map(|v|match v{
                Value::Null=>Ok(None),$p=>Ok(Some($e)),_=>Err(mismatch())
            }).collect::<Result<Vec<_>,ArrowError>>()?.into())};}
            match element{
                BigInt=>list!(Value::BigIntList,Value::Integer(n)=>i64::try_from(n).map_err(|_|mismatch())?),
                UBigInt=>list!(Value::UBigIntList,Value::Unsigned(n)=>u64::try_from(n).map_err(|_|mismatch())?),
                Varchar=>list!(Value::TextList,Value::Text(n)=>n),
                Boolean=>list!(Value::BoolList,Value::Boolean(n)=>n),
                Float|Double=>list!(Value::FloatList,Value::Float(n)=>n),
                Decimal(_)=>list!(Value::DecimalList,Value::Decimal(n)=>n),
                _=>return Err(mismatch()),
            }
        }
        _=>return Err(invalid("unsupported Arrow conversion")),
    })
}

fn payload_bytes(v:&Value)->usize{
    match v{
        Value::Text(s)=>s.len(),Value::Blob(b)|Value::BitString(b)=>b.len(),
        Value::Nested(_,b)|Value::Map(_,_,b)=>b.len().saturating_mul(2),
        Value::TextList(v)=>v.iter().map(|x|x.as_ref().map_or(8,|s|s.len().saturating_add(8))).fold(0usize,usize::saturating_add),
        Value::BigIntList(v)=>v.len().saturating_mul(16),
        Value::UBigIntList(v)=>v.len().saturating_mul(16),
        Value::BoolList(v)=>v.len().saturating_mul(2),
        Value::FloatList(v)=>v.len().saturating_mul(16),
        Value::DecimalList(v)=>v.len().saturating_mul(48),
        _=>32,
    }
}
pub(crate) fn batch_from_rows(schema:SchemaRef,types:&[LogicalType],rows:&[Vec<Value>])->Result<RecordBatch,ArrowError>{
    if types.len()!=schema.fields().len()||rows.iter().any(|r|r.len()!=types.len())||
        rows.len().saturating_mul(types.len())>MAX_CELLS{return Err(invalid("Arrow result shape or cell limit"));}
    let payload=rows.iter().flatten().map(payload_bytes).fold(0usize,usize::saturating_add);
    if payload>MAX_BATCH_BYTES{return Err(invalid("Arrow batch payload limit"));}
    let mut columns=Vec::with_capacity(types.len());let mut bytes=0usize;
    for (i,t) in types.iter().enumerate(){
        let column=array(*t,&rows.iter().map(|r|r[i].clone()).collect::<Vec<_>>())?;
        bytes=bytes.saturating_add(column.get_array_memory_size());
        if bytes>MAX_BATCH_BYTES{return Err(invalid("Arrow batch byte limit"));}
        columns.push(column);
    }
    RecordBatch::try_new(schema,columns)
}

/// Export an already-executed typed row result without re-running SQL.
/// The caller controls the unread row offset; empty results retain schema.
pub fn result_to_arrow(types:&[LogicalType],result:&ResultSet,offset:usize)->Result<RecordBatch,DatabaseError>{
    let ResultSet::Rows{columns,rows}=result else{return Err(error("Arrow result requires rows"));};
    let remaining=rows.get(offset..).ok_or_else(||error("Arrow result offset out of bounds"))?;
    let schema=arrow_schema(columns,types,&vec![true;types.len()]).map_err(arrow_error)?;
    batch_from_rows(schema,types,remaining).map_err(arrow_error)
}

/// One native storage block per Arrow batch. Views borrow the catalog,
/// so no SQL mutation can occur while a reader is live.
// The only zero-copy lane admitted here is native Flat BIGINT: signed
// i64 values and LSB-first validity words are already Arrow-compatible.
// Retain a cloned immutable Column, not a pointer into a borrowed table.
#[cfg(target_endian="little")]
#[allow(unsafe_code)]
fn shared_bigint(column:&crate::predicate::Column)->Option<Int64Array>{
    use arrow_buffer::{BooleanBuffer,Buffer,alloc::Allocation};
    use std::ptr::NonNull;
    let values=column.flat_values()?;
    if values.is_empty(){return None;}
    // flat_values() admits only immutable flat native/Arrow buffers.
    // The owner is retained solely for lifetime management, not accessed
    // or mutated by Arrow, including when a consumer unwinds.
    let owner:Arc<dyn Allocation>=Arc::new(std::panic::AssertUnwindSafe(column.clone()));
    let ptr=NonNull::new(values.as_ptr() as *mut u8)?;
    let len=values.len().checked_mul(std::mem::size_of::<i64>())?;
    // SAFETY: the Flat clone retains the exact Arc<[i64]> allocation;
    // values is an immutable aligned in-bounds slice of that allocation.
    let buffer=unsafe{Buffer::from_custom_allocation(ptr,len,owner.clone())};
    let validity=if let Some(nulls)=column.original_arrow_nulls(){Some(nulls)}else if let Some(words)=column.validity_words(){
        let ptr=NonNull::new(words.as_ptr() as *mut u8)?;
        let bytes=words.len().checked_mul(std::mem::size_of::<u64>())?;
        if bytes.checked_mul(8)?<values.len(){return None;}
        // SAFETY: the same clone retains the immutable Arc<[u64]>.
        // On little-endian targets native bit order equals Arrow's.
        let bits=unsafe{Buffer::from_custom_allocation(ptr,bytes,owner)};
        Some(NullBuffer::new(BooleanBuffer::new(bits,0,values.len())))
    }else{None};
    Some(Int64Array::new(ScalarBuffer::new(buffer,0,values.len()),validity))
}
#[cfg(target_endian="little")]
fn shared_physical(column:&crate::predicate::Column,ty:LogicalType)->Option<ArrayRef>{
    use arrow_array::types::*;
    // The logical TIME domain may represent a boundary that Arrow
    // Time64 cannot. Preserve the conversion path's rejection of 24:00.
    if ty==LogicalType::Time&&column.range().is_some_and(|(lo,hi)|lo<0||hi>=crate::temporal::MICROS_PER_DAY){
        return None;
    }
    let a=shared_bigint(column)?;
    macro_rules! typed{($ty:ty)=>{Arc::new(PrimitiveArray::<$ty>::new(a.values().clone(),a.nulls().cloned()))};}
    Some(match ty{
        LogicalType::BigInt=>Arc::new(a),
        LogicalType::Time=>typed!(Time64MicrosecondType),
        LogicalType::TimestampS=>typed!(TimestampSecondType),
        LogicalType::TimestampMs=>typed!(TimestampMillisecondType),
        LogicalType::Timestamp=>typed!(TimestampMicrosecondType),
        LogicalType::TimestampNs=>typed!(TimestampNanosecondType),
        LogicalType::TimestampTz=>Arc::new(TimestampMicrosecondArray::new(a.values().clone(),a.nulls().cloned()).with_timezone("UTC")),
        _=>return None,
    })
}
// Build each column independently. In a mixed block, only columns
// that actually require conversion are decoded to logical values.
fn export_block(schema:SchemaRef,entry:&Entry,block:&crate::predicate::PredicateBlock)->Result<RecordBatch,ArrowError>{
    let projection=(0..entry.types.len()).collect::<Vec<_>>();
    export_projected_block(schema,entry,block,&projection)
}
fn export_projected_block(schema:SchemaRef,entry:&Entry,block:&crate::predicate::PredicateBlock,projection:&[usize])->Result<RecordBatch,ArrowError>{
    if schema.fields().len()!=projection.len()||block.row_count().saturating_mul(projection.len())>MAX_CELLS{return Err(invalid("Arrow batch cell limit"));}
    let mut arrays:Vec<ArrayRef>=Vec::with_capacity(projection.len());
    let mut bytes=0usize;let mut payload=0usize;
    for (out,&i) in projection.iter().enumerate(){
        let ty=*entry.types.get(i).ok_or_else(||invalid("Arrow projection out of range"))?;
        let lane=wide::start(&entry.types,i);
        let column=block.column(lane);
        let shared=column.and_then(|c|{
            if ty.is_wide(){c.shared_arrow_wide(block.column(lane+1)?,ty)}else{c.arrow_native(ty)}
        }).filter(|a|{
            if a.data_type()!=schema.field(out).data_type(){return false;}
            // Native SQL canonicalizes signed zero and NaN payloads.
            // Reuse IEEE values only if their public representation agrees.
            if let Some(f)=a.as_any().downcast_ref::<Float32Array>(){
                return (0..f.len()).all(|i|f.is_null(i)||f.value(i).to_bits()==crate::numeric::float_from_key(crate::numeric::float_key(f.value(i))).to_bits());
            }
            if let Some(f)=a.as_any().downcast_ref::<Float64Array>(){
                return (0..f.len()).all(|i|f.is_null(i)||f.value(i).to_bits()==crate::numeric::double_from_key(crate::numeric::double_key(f.value(i))).to_bits());
            }
            true
        });
        #[cfg(target_endian="little")]
        let shared=shared.or_else(||column.and_then(|c|shared_physical(c,ty)));
        let a=if let Some(a)=shared{a}else{
            let item=sql::ReturnItem::Column(sql::Name{qualifier:None,column:entry.names[i].clone()},None);
            let mut out=super::returning::Output::bind(entry,"",Some(vec![item]),block.row_count()).map_err(db_error)?;
            for row in 0..block.row_count(){
                out.push(&entry.dictionary,|lane|block.column(lane).and_then(|c|c.get(row))).map_err(db_error)?;
            }
            let ResultSet::Rows{rows,..}=out.finish(0)else{return Err(invalid("invalid native block output"));};
            let values=rows.into_iter().map(|mut r|r.pop().ok_or_else(mismatch)).collect::<Result<Vec<_>,_>>()?;
            payload=values.iter().map(payload_bytes).fold(payload,usize::saturating_add);
            if payload>MAX_BATCH_BYTES{return Err(invalid("Arrow batch payload limit"));}
            array(ty,&values)?
        };
        bytes=bytes.saturating_add(a.get_array_memory_size());
        if bytes>MAX_BATCH_BYTES{return Err(invalid("Arrow batch byte limit"));}
        arrays.push(a);
    }
    RecordBatch::try_new(schema,arrays)
}

pub struct ArrowTableReader<'a>{entry:&'a Entry,schema:SchemaRef,block:usize,failed:bool}
impl Iterator for ArrowTableReader<'_>{
    type Item=Result<RecordBatch,ArrowError>;
    fn next(&mut self)->Option<Self::Item>{
        if self.failed||self.block>=self.entry.table.block_count(){return None;}
        let result=(||{
            let block=self.entry.table.block_at(self.block).map_err(|e|db_error(e.into()))?;
            export_block(self.schema.clone(),self.entry,&*block)
        })();
        self.block+=1;if result.is_err(){self.failed=true;}
        Some(result)
    }
}
impl RecordBatchReader for ArrowTableReader<'_>{fn schema(&self)->SchemaRef{self.schema.clone()}}

/// An owned storage snapshot for connection-level or FFI streaming.
pub struct OwnedArrowTableReader{entry:Entry,schema:SchemaRef,block:usize,failed:bool}
impl Iterator for OwnedArrowTableReader{
    type Item=Result<RecordBatch,ArrowError>;
    fn next(&mut self)->Option<Self::Item>{
        let mut reader=ArrowTableReader{entry:&self.entry,schema:self.schema.clone(),block:self.block,failed:self.failed};
        let result=reader.next();
        self.block=reader.block;self.failed=reader.failed;result
    }
}
impl RecordBatchReader for OwnedArrowTableReader{fn schema(&self)->SchemaRef{self.schema.clone()}}

// Share each physically compatible lane independently. Other lanes use
// exactly the same logical-to-native encoder as ordinary SQL INSERT.
fn shared_import_blocks(batch:&RecordBatch,entry:&Entry,dictionary:&mut crate::text::Dictionary)->Result<Vec<crate::predicate::PredicateBlock>,DatabaseError>{
    let types=&entry.types;
    let schema=batch.schema();
    use arrow_array::types::*;
    use crate::predicate::{Column,PredicateBlock};
    fn physical(a:&dyn Array,t:LogicalType)->Option<(ScalarBuffer<i64>,Option<&NullBuffer>)>{
        macro_rules! lane{($ty:ty)=>{{
            let a=a.as_any().downcast_ref::<PrimitiveArray<$ty>>()?;
            Some((a.values().clone(),a.nulls()))
        }};}
        match (t,a.data_type()){
            (LogicalType::BigInt,DataType::Int64)=>lane!(Int64Type),
            (LogicalType::Time,DataType::Time64(TimeUnit::Microsecond))=>lane!(Time64MicrosecondType),
            (LogicalType::TimestampS,DataType::Timestamp(TimeUnit::Second,None))=>lane!(TimestampSecondType),
            (LogicalType::TimestampMs,DataType::Timestamp(TimeUnit::Millisecond,None))=>lane!(TimestampMillisecondType),
            (LogicalType::Timestamp,DataType::Timestamp(TimeUnit::Microsecond,None))=>lane!(TimestampMicrosecondType),
            (LogicalType::TimestampNs,DataType::Timestamp(TimeUnit::Nanosecond,None))=>lane!(TimestampNanosecondType),
            (LogicalType::TimestampTz,DataType::Timestamp(TimeUnit::Microsecond,Some(_)))=>lane!(TimestampMicrosecondType),
            _=>None,
        }
    }
    let lanes=types.iter().enumerate().map(|(i,&ty)|physical(batch.column(i).as_ref(),ty)).collect::<Vec<_>>();
    let mut blocks=Vec::new();
    for start in (0..batch.num_rows()).step_by(crate::query::BLOCK_ROWS){
        let len=crate::query::BLOCK_ROWS.min(batch.num_rows()-start);
        let mut columns=Vec::with_capacity(wide::width(types));
        for (i,(lane,&ty)) in lanes.iter().zip(types).enumerate(){
            let required=entry.not_null[i]||!schema.field(i).is_nullable();
            if let Some((values,nulls))=lane{
                let nulls=nulls.map(|n|n.slice(start,len));
                if required&&nulls.as_ref().is_some_and(|n|n.null_count()!=0){
                    return Err(error("NOT NULL constraint violation"));
                }
                let c=Column::from_arrow_i64(values.slice(start,len),nulls.as_ref())
                    .map_err(|e|error(format!("Arrow physical column: {e:?}")))?;
                if !ty.accepts(c.range())||ty==LogicalType::Time&&c.range().is_some_and(|(_,hi)|hi>=crate::temporal::MICROS_PER_DAY){
                    return Err(error("Arrow physical domain overflow"));
                }
                columns.push(c);
            }else{
                let a=batch.column(i);
                let slice=a.slice(start,len);
                if let Some(wide)=Column::from_arrow_wide(slice.clone(),ty).map_err(crate::query::QueryError::from)?{
                    if required&&wide[0].has_nulls(){return Err(error("NOT NULL constraint violation"));}
                    columns.extend(wide);continue;
                }
                if let Some(c)=Column::from_arrow_native(slice,ty).map_err(crate::query::QueryError::from)?{
                    if required&&c.has_nulls(){return Err(error("NOT NULL constraint violation"));}
                    columns.push(c);continue;
                }
                let width=if ty.is_wide(){2}else{1};
                let mut native=vec![Vec::with_capacity(len);width];
                for row in start..start+len{
                    let v=value(a.as_ref(),ty,row).map_err(arrow_error)?;
                    if required&&v==Value::Null{return Err(error("NOT NULL constraint violation"));}
                    let sql::InsertCell::Value(input)=insert_input_from_value(v)? else{return Err(error("invalid Arrow insert cell"));};
                    let encoded=dictionary.encode(ty,input).map_err(DatabaseError::Sql)?;
                    if encoded.len()!=width{return Err(error("Arrow encoded lane width mismatch"));}
                    for (dst,v) in native.iter_mut().zip(encoded){dst.push(v);}
                }
                columns.extend(native.into_iter().map(crate::representation::choose));
            }
        }
        blocks.push(PredicateBlock::from_columns(len,columns,super::cache_limit())
            .map_err(crate::query::QueryError::from)?);
    }
    Ok(blocks)
}

/// The mode is explicit: CREATE never replaces a table, APPEND never
/// changes its schema. Both are atomic over the complete reader.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum ImportMode{Create,Append}
impl Database{
    pub fn arrow_table(&self,schema:&str,table:&str)->Result<ArrowTableReader<'_>,DatabaseError>{
        let schema=schema.to_ascii_lowercase();let table=table.to_ascii_lowercase();
        if !sql::catalog_identifier(&table)||(schema!="main"&&!sql::schema_name_valid(&schema)){return Err(error("invalid Arrow export name"));}
        let key=sql::object_key(&schema,&table);
        let entry=self.catalog.get(&key).ok_or_else(||error("unknown Arrow export table"))?;
        let nullable=entry.not_null.iter().map(|n|!*n).collect::<Vec<_>>();
        let schema=arrow_schema(&entry.names,&entry.types,&nullable).map_err(arrow_error)?;
        Ok(ArrowTableReader{entry,schema,block:0,failed:false})
    }
    pub fn owned_arrow_table(&self,schema:&str,table:&str)->Result<OwnedArrowTableReader,DatabaseError>{
        let reader=self.arrow_table(schema,table)?;
        Ok(OwnedArrowTableReader{entry:super::mvcc::copy_entry(reader.entry)?,schema:reader.schema(),block:0,failed:false})
    }
    /// Typed SELECT, including empty/all-NULL results. Native SQL
    /// result limits still apply; use arrow_table for large base scans.
    pub fn query_arrow(&mut self,query:&str)->Result<RecordBatch,DatabaseError>{
        let stmt=sql::parse_with_types(query,&self.type_aliases).map_err(DatabaseError::Sql)?;
        let sql::Statement::Select(source)=stmt else{return Err(error("Arrow query requires SELECT"));};
        let (types,result)=self.select_typed(source)?;
        let ResultSet::Rows{columns,rows}=result else{return Err(error("Arrow query requires rows"));};
        let schema=arrow_schema(&columns,&types,&vec![true;types.len()]).map_err(arrow_error)?;
        batch_from_rows(schema,&types,&rows).map_err(arrow_error)
    }
    pub fn import_arrow<R:RecordBatchReader>(&mut self,schema:&str,table:&str,reader:R,mode:ImportMode)->Result<usize,DatabaseError>{
        let schema=schema.to_ascii_lowercase();let table=table.to_ascii_lowercase();
        if !sql::catalog_identifier(&table)||(schema!="main"&&!sql::schema_name_valid(&schema)){return Err(error("invalid Arrow import name"));}
        let key=sql::object_key(&schema,&table);
        self.require_object_schema(&key)?;
        let input=reader.schema();
        if input.fields().is_empty()||input.fields().len()>256{return Err(error("Arrow import width limit"));}
        let mut names=Vec::new();let mut types=Vec::new();let mut unique=BTreeSet::new();
        for f in input.fields(){
            let name=f.name().to_ascii_lowercase();
            if !sql::catalog_identifier(&name)||!unique.insert(name.clone()){return Err(error("invalid or duplicate Arrow field name"));}
            names.push(name);types.push(logical_type(f).map_err(arrow_error)?);
        }
        if wide::width(&types)>256{return Err(error("Arrow native lane limit"));}
        // Stage shared immutable native blocks. A malformed late batch,
        // constraint violation, or reader error leaves the original
        // table and the enclosing transaction completely unchanged.
        let mut staged=super::mvcc::snapshot(self)?;
        match mode{
            ImportMode::Create=>{
                let columns=names.iter().zip(&types).zip(input.fields()).map(|((n,t),f)|(n.clone(),*t,None,!f.is_nullable())).collect();
                staged.execute_statement(sql::Statement::Create(key.clone(),columns,Vec::new(),Vec::new(),Vec::new()))?;
            }
            ImportMode::Append=>{
                let entry=staged.catalog.get(&key).ok_or_else(||error("unknown Arrow append table"))?;
                if entry.names!=names||entry.types!=types{return Err(error("Arrow append schema mismatch"));}
            }
        }
        let existing=staged.catalog[&key].rows;
        let mut total=0usize;
        for (index,next) in reader.enumerate(){
            if index>=MAX_BATCHES{return Err(error("Arrow batch count limit"));}
            let batch=next.map_err(arrow_error)?;
            if batch.schema().as_ref()!=input.as_ref(){return Err(error("Arrow reader schema changed"));}
            if batch.num_rows().saturating_mul(types.len())>MAX_CELLS||
                batch.get_array_memory_size()>MAX_BATCH_BYTES{return Err(error("Arrow batch resource limit"));}
            total=total.checked_add(batch.num_rows()).ok_or_else(||error("Arrow row count overflow"))?;
            if total>self.limits.max_table_rows.saturating_sub(existing){return Err(error("Arrow table row limit"));}
            if batch.num_rows()==0{continue;}
            // Use the ordinary SQL constraint checks on staged immutable
            // blocks, including expression keys and outgoing foreign keys.
            let (first,outgoing)={
                let entry=staged.catalog.get_mut(&key).ok_or_else(||error("missing Arrow import table"))?;
                let first=entry.table.block_count();
                let mut dictionary=entry.dictionary.clone();
                let mut blocks=shared_import_blocks(&batch,entry,&mut dictionary)?;
                let checks=super::compile_checks(&entry.checks,&entry.names,&entry.types,&dictionary,None)?;
                for block in &mut blocks{super::validate_check_block(&checks,block)?;}
                let dirty=(first..first+blocks.len()).collect::<BTreeSet<_>>();
                super::validate_statement_keys(&entry.table,&blocks,&entry.types,&entry.keys,Some(&dirty),self.in_transaction())?;
                entry.table.blocks.extend(blocks);
                entry.rows=existing.checked_add(total).ok_or_else(||error("Arrow row count overflow"))?;
                entry.dictionary=dictionary;
                (first,(0..entry.foreign.len()).collect::<Vec<_>>())
            };
            if !outgoing.is_empty(){super::foreign::validate_impact(&staged.catalog,&key,first,&outgoing,&[])?;}
        }
        let entry=staged.catalog.remove(&key).ok_or_else(||error("missing staged Arrow table"))?;
        self.catalog.insert(key,entry);
        Ok(total)
    }
    pub fn import_arrow_file<R:Read+Seek>(&mut self,schema:&str,table:&str,input:R,mode:ImportMode)->Result<usize,DatabaseError>{
        let reader=arrow_ipc::reader::FileReader::try_new(input,None).map_err(arrow_error)?;
        self.import_arrow(schema,table,reader,mode)
    }
    pub fn import_arrow_stream<R:Read>(&mut self,schema:&str,table:&str,input:R,mode:ImportMode)->Result<usize,DatabaseError>{
        let reader=arrow_ipc::reader::StreamReader::try_new(input,None).map_err(arrow_error)?;
        self.import_arrow(schema,table,reader,mode)
    }
}

/// Write standard Arrow IPC without accumulating all record batches.
pub fn write_arrow_file<W:Write,R:RecordBatchReader>(output:W,reader:R)->Result<(),ArrowError>{
    write_arrow_file_with_options(output,reader,arrow_ipc::writer::IpcWriteOptions::default())
}
pub fn write_arrow_file_with_options<W:Write,R:RecordBatchReader>(output:W,reader:R,options:arrow_ipc::writer::IpcWriteOptions)->Result<(),ArrowError>{
    let schema=reader.schema();let mut w=arrow_ipc::writer::FileWriter::try_new_with_options(output,&schema,options)?;
    for batch in reader{let batch=batch?;if batch.schema().as_ref()!=schema.as_ref(){return Err(invalid("Arrow reader schema changed"));}w.write(&batch)?;}
    w.finish()
}
pub fn write_arrow_stream<W:Write,R:RecordBatchReader>(output:W,reader:R)->Result<(),ArrowError>{
    write_arrow_stream_with_options(output,reader,arrow_ipc::writer::IpcWriteOptions::default())
}
pub fn write_arrow_stream_with_options<W:Write,R:RecordBatchReader>(output:W,reader:R,options:arrow_ipc::writer::IpcWriteOptions)->Result<(),ArrowError>{
    let schema=reader.schema();let mut w=arrow_ipc::writer::StreamWriter::try_new_with_options(output,&schema,options)?;
    for batch in reader{let batch=batch?;if batch.schema().as_ref()!=schema.as_ref(){return Err(invalid("Arrow reader schema changed"));}w.write(&batch)?;}
    w.finish()
}

#[cfg(feature="arrow-ffi")]
pub mod ffi{
    //! Own and transfer Arrow C Stream descriptors using upstream release
    //! callbacks. Native SQL state is not exposed as raw C pointers.
    pub use arrow_array::ffi_stream::{FFI_ArrowArrayStream,RecordBatchStreamReader};
    use super::{RecordBatchReader,ArrowError};
    pub fn export_stream<R:RecordBatchReader+Send+'static>(reader:R)->FFI_ArrowArrayStream{
        FFI_ArrowArrayStream::new(Box::new(reader))
    }
    pub fn import_stream(stream:FFI_ArrowArrayStream)->Result<RecordBatchStreamReader,ArrowError>{
        RecordBatchStreamReader::try_new(stream)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use arrow_array::RecordBatchIterator;
    use std::io::Cursor;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[cfg(target_endian="little")]
    #[test]
    fn native_flat_bigint_shares_values_and_validity_and_retains_allocation(){
        use crate::predicate::Column;
        let native=Column::from_nullable(vec![Some(-5),None,Some(91)]);
        let ptr=native.flat_values().unwrap().as_ptr();
        let bits=native.validity_words().unwrap().as_ptr() as *const u8;
        let a=shared_bigint(&native).unwrap();
        assert_eq!(a.values().as_ptr(),ptr);
        assert_eq!(a.nulls().unwrap().inner().inner().as_ptr(),bits);
        drop(native);
        assert_eq!(a.value(0),-5);
        assert!(a.is_null(1));
        assert_eq!(a.value(2),91);
        assert!(shared_bigint(&Column::constant(Some(4),100)).is_none());
    }
    #[test]
    fn run_end_import_preserves_nulls_and_slices(){
        use arrow_array::types::Int32Type;
        let ends=Int32Array::from(vec![2,5,7]);
        let values=Int64Array::from(vec![Some(7),None,Some(9)]);
        let run=RunArray::<Int32Type>::try_new(&ends,&values).unwrap();
        let a:ArrayRef=Arc::new(run);
        let a=a.slice(1,5);
        let f=Field::new("x",a.data_type().clone(),true);
        assert_eq!(logical_type(&f).unwrap(),LogicalType::BigInt);
        let schema=Arc::new(Schema::new(vec![f]));
        let b=RecordBatch::try_new(schema.clone(),vec![a]).unwrap();
        let mut db=Database::default();
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(b)],schema),ImportMode::Create).unwrap();
        assert_eq!(rows(&mut db,"SELECT x FROM t"),vec![vec![Value::Integer(7)],vec![Value::Null],vec![Value::Null],vec![Value::Null],vec![Value::Integer(9)]]);
    }
    #[test]
    fn untyped_null_import_normalizes_to_nullable_integer(){
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Null,true)]));
        let b=RecordBatch::try_new(schema.clone(),vec![Arc::new(NullArray::new(3))]).unwrap();
        let mut db=Database::default();
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(b)],schema),ImportMode::Create).unwrap();
        assert_eq!(db.column_types("t"),Some(&[LogicalType::Integer][..]));
        assert_eq!(rows(&mut db,"SELECT x FROM t"),vec![vec![Value::Null];3]);
    }
    #[cfg(target_endian="little")]
    #[test]
    fn mixed_export_shares_flat_bigint_and_converts_other_lanes(){
        use crate::predicate::{Column,PredicateBlock};
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x BIGINT,y INTEGER)").unwrap();
        let entry=db.catalog.get_mut("t").unwrap();
        let col=Column::from_values(vec![4,7,9]);let ptr=col.flat_values().unwrap().as_ptr();
        let block=PredicateBlock::from_columns(3,vec![col,Column::constant(Some(2),3)],super::super::cache_limit()).unwrap();
        entry.table.blocks.push(block);entry.rows=3;
        let batch=db.arrow_table("main","t").unwrap().next().unwrap().unwrap();
        let a=down::<Int64Array>(batch.column(0).as_ref()).unwrap();
        assert_eq!(a.values().as_ptr(),ptr);
        assert_eq!(down::<Int32Array>(batch.column(1).as_ref()).unwrap().value(1),2);
    }
    #[test]
    fn arrow_create_retains_producer_value_buffer(){
        let a=Int64Array::from(vec![Some(-5),None,Some(91)]);
        let ptr=a.values().as_ptr();
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,true)]));
        let b=RecordBatch::try_new(schema.clone(),vec![Arc::new(a)]).unwrap();
        let mut db=Database::default();
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(b)],schema),ImportMode::Create).unwrap();
        assert_eq!(db.catalog["t"].table.blocks[0].column(0).unwrap().flat_values().unwrap().as_ptr(),ptr);
        assert_eq!(rows(&mut db,"SELECT x FROM t"),vec![vec![Value::Integer(-5)],vec![Value::Null],vec![Value::Integer(91)]]);
    }
    #[cfg(target_endian="little")]
    #[test]
    fn aligned_arrow_validity_words_share_producer_allocation(){
        use arrow_buffer::{BooleanBuffer,Buffer};
        let bits=Buffer::from_vec(vec![u64::MAX^2,u64::MAX]);
        let ptr=bits.as_ptr();
        let nulls=NullBuffer::new(BooleanBuffer::new(bits,0,128));
        let values=ScalarBuffer::from((0..128i64).collect::<Vec<_>>());
        let data=crate::predicate::Column::from_arrow_i64(values,Some(&nulls)).unwrap();
        assert_eq!(data.validity_words().unwrap().as_ptr() as *const u8,ptr);
        drop(nulls);
        assert_eq!(data.get(0),Some(0));assert_eq!(data.get(1),None);assert_eq!(data.get(127),Some(127));
        let a=shared_bigint(&data).unwrap();
        assert_eq!(a.nulls().unwrap().inner().inner().as_ptr(),ptr);
    }
    #[test]
    fn mixed_create_and_append_retain_matching_buffers_and_check_constraints(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x BIGINT PRIMARY KEY, label VARCHAR NOT NULL, CHECK (x > 0))").unwrap();
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,true),Field::new("label",DataType::Utf8,true)]));
        let batch=|keys:Vec<i64>,labels:Vec<Option<&str>>|{
            let a=Int64Array::from(keys);let ptr=a.values().as_ptr();
            (RecordBatch::try_new(schema.clone(),vec![Arc::new(a),Arc::new(StringArray::from(labels))]).unwrap(),ptr)
        };
        let (b,ptr)=batch(vec![3,8],vec![Some("a"),Some("b")]);
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(b.clone())],schema.clone()),ImportMode::Append).unwrap();
        assert_eq!(db.catalog["t"].table.blocks[0].column(0).unwrap().flat_values().unwrap().as_ptr(),ptr);
        db.import_arrow("main","copy",RecordBatchIterator::new(vec![Ok(b)],schema.clone()),ImportMode::Create).unwrap();
        assert_eq!(db.catalog["copy"].table.blocks[0].column(0).unwrap().flat_values().unwrap().as_ptr(),ptr);
        for (keys,labels) in [(vec![9,8],vec![Some("c"),Some("d")]),(vec![9,-1],vec![Some("c"),Some("d")]),(vec![9,10],vec![Some("c"),None])]{
            let (bad,_)=batch(keys,labels);
            assert!(db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(bad)],schema.clone()),ImportMode::Append).is_err());
        }
        assert_eq!(rows(&mut db,"SELECT x FROM t ORDER BY x"),vec![vec![Value::Integer(3)],vec![Value::Integer(8)]]);
    }
    #[test]
    fn mixed_arrow_append_checks_foreign_keys_and_late_errors_atomically(){
        let mut db=Database::default();
        db.execute("CREATE TABLE parent(x BIGINT PRIMARY KEY)").unwrap();
        db.execute("INSERT INTO parent VALUES (1),(2)").unwrap();
        db.execute("CREATE TABLE child(x BIGINT REFERENCES parent(x), label VARCHAR)").unwrap();
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,true),Field::new("label",DataType::Utf8,true)]));
        let batch=|keys:Vec<i64>|RecordBatch::try_new(schema.clone(),vec![Arc::new(Int64Array::from(keys.clone())),Arc::new(StringArray::from(vec!["v";keys.len()]))]).unwrap();
        let good=batch(vec![1,2]);let bad=batch(vec![1,3]);
        assert!(db.import_arrow("main","child",RecordBatchIterator::new(vec![Ok(good.clone()),Ok(bad)],schema.clone()),ImportMode::Append).is_err());
        assert!(rows(&mut db,"SELECT x FROM child").is_empty());
        db.import_arrow("main","child",RecordBatchIterator::new(vec![Ok(good)],schema),ImportMode::Append).unwrap();
        assert_eq!(rows(&mut db,"SELECT x FROM child"),vec![vec![Value::Integer(1)],vec![Value::Integer(2)]]);
    }
    #[cfg(target_endian="little")]
    #[test]
    fn unaligned_nullable_bigint_roundtrip_retains_original_arrow_bitmap(){
        let mut db=Database::default();
        let base=Int64Array::from(vec![Some(-5),Some(7),None,Some(91),None,Some(23),Some(10)]);
        let a=base.slice(1,5);
        let ptr=a.values().as_ptr();
        let bits=a.nulls().unwrap().inner().inner().as_ptr();
        let offset=a.nulls().unwrap().inner().offset();
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,true)]));
        let batch=RecordBatch::try_new(schema.clone(),vec![Arc::new(a)]).unwrap();
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(batch)],schema),ImportMode::Create).unwrap();
        drop(base);
        let out=db.arrow_table("main","t").unwrap().next().unwrap().unwrap();
        let a=down::<Int64Array>(out.column(0).as_ref()).unwrap();
        assert_eq!(a.values().as_ptr(),ptr);
        assert_eq!(a.nulls().unwrap().inner().inner().as_ptr(),bits);
        assert_eq!(a.nulls().unwrap().inner().offset(),offset);
        assert_eq!(rows(&mut db,"SELECT x FROM t WHERE x IS NOT NULL"),vec![vec![Value::Integer(7)],vec![Value::Integer(91)],vec![Value::Integer(23)]]);
    }
    #[test]
    fn wide_arrow_decimal_uuid_and_integer_roundtrip_share_producer_arrays(){
        let mut db=Database::default();
        let decimals=Decimal128Array::from(vec![Some(-10i128.pow(25)),None,Some(10i128.pow(25)+1)])
            .with_precision_and_scale(30,4).unwrap();
        let signed=Decimal256Array::from(vec![Some(i256::from_i128(i128::MIN)),None,Some(i256::from_i128(i128::MAX))])
            .with_precision_and_scale(39,0).unwrap();
        let mut builder=FixedSizeBinaryBuilder::new(16);
        builder.append_value(0u128.to_be_bytes()).unwrap();builder.append_null();builder.append_value(u128::MAX.to_be_bytes()).unwrap();
        let uuids=builder.finish();
        let schema=Arc::new(Schema::new(vec![
            field("d",LogicalType::Decimal(crate::numeric::DecimalType::new(30,4).unwrap()),true).unwrap(),
            field("h",LogicalType::HugeInt,true).unwrap(),field("u",LogicalType::Uuid,true).unwrap()]));
        let arrays:Vec<ArrayRef>=vec![Arc::new(decimals),Arc::new(signed),Arc::new(uuids)];
        let batch=RecordBatch::try_new(schema.clone(),arrays.clone()).unwrap();
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(batch)],schema),ImportMode::Create).unwrap();
        let out=db.arrow_table("main","t").unwrap().next().unwrap().unwrap();
        for (a,b) in arrays.iter().zip(out.columns()){
            assert_eq!(a.to_data().buffers()[0].as_ptr(),b.to_data().buffers()[0].as_ptr());
            assert_eq!(a.to_data(),b.to_data());
        }
        assert_eq!(rows(&mut db,"SELECT h FROM t WHERE h < 0"),vec![vec![Value::Integer(i128::MIN)]]);
        assert_eq!(rows(&mut db,"SELECT u FROM t WHERE h IS NULL"),vec![vec![Value::Null]]);
    }
    #[test]
    fn transformed_temporal_imports_are_exact_and_atomic(){
        let mut db=Database::default();
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Date64,true),Field::new("y",DataType::Time64(TimeUnit::Nanosecond),true)]));
        let batch=|dates:Vec<i64>,times:Vec<i64>|RecordBatch::try_new(schema.clone(),vec![
            Arc::new(Date64Array::from(dates)),Arc::new(Time64NanosecondArray::from(times))]).unwrap();
        let input=batch(vec![0,-86_400_000],vec![1000,123_456_000]);
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(input)],schema.clone()),ImportMode::Create).unwrap();
        for input in [batch(vec![0,1],vec![1000,2000]),batch(vec![0,86_400_000],vec![1,2000]),batch(vec![0,86_400_000],vec![86_400_000_000_000,0])]{
            assert!(db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(input)],schema.clone()),ImportMode::Append).is_err());
        }
        assert_eq!(rows(&mut db,"SELECT x,y FROM t"),vec![vec![Value::Date(0),Value::Time(1)],vec![Value::Date(-1),Value::Time(123456)]]);
    }
    #[test]
    fn narrow_arrow_arrays_keep_values_and_ordered_native_coordinates(){
        let mut db=Database::default();
        let ints=Int32Array::from(vec![Some(-2),None,Some(9)]);
        let unsigned=UInt64Array::from(vec![0,u64::MAX,1u64<<63]);
        let floats=Float64Array::from(vec![-2.5,0.0,9.0]);
        let bools=BooleanArray::from(vec![Some(true),None,Some(false)]);
        let dates=Date32Array::from(vec![-1,0,9]);
        let p=ints.values().as_ptr();let u=unsigned.values().as_ptr();let f=floats.values().as_ptr();
        let d=dates.values().as_ptr();let b=bools.values().inner().as_ptr();
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int32,true),Field::new("u",DataType::UInt64,true),
            Field::new("f",DataType::Float64,true),Field::new("b",DataType::Boolean,true),Field::new("d",DataType::Date32,true)]));
        let batch=RecordBatch::try_new(schema.clone(),vec![Arc::new(ints),Arc::new(unsigned),Arc::new(floats),Arc::new(bools),Arc::new(dates)]).unwrap();
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(batch)],schema),ImportMode::Create).unwrap();
        let out=db.arrow_table("main","t").unwrap().next().unwrap().unwrap();
        assert_eq!(down::<Int32Array>(out.column(0).as_ref()).unwrap().values().as_ptr(),p);
        assert_eq!(down::<UInt64Array>(out.column(1).as_ref()).unwrap().values().as_ptr(),u);
        assert_eq!(down::<Float64Array>(out.column(2).as_ref()).unwrap().values().as_ptr(),f);
        assert_eq!(down::<BooleanArray>(out.column(3).as_ref()).unwrap().values().inner().as_ptr(),b);
        assert_eq!(down::<Date32Array>(out.column(4).as_ref()).unwrap().values().as_ptr(),d);
        assert_eq!(rows(&mut db,"SELECT x FROM t WHERE u>9223372036854775807 AND f>=0"),vec![vec![Value::Null],vec![Value::Integer(9)]]);
    }
    #[test]
    fn typed_query_keeps_empty_schema_and_nullable_values(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x BIGINT, y VARCHAR, d DECIMAL(20,4))").unwrap();
        let empty=db.query_arrow("SELECT x,y,d FROM t").unwrap();
        assert_eq!(empty.num_rows(),0);
        assert_eq!(empty.schema().field(2).data_type(),&DataType::Decimal128(20,4));
        db.execute("INSERT INTO t VALUES (7,'hello',12.3400),(NULL,NULL,NULL)").unwrap();
        let batch=db.query_arrow("SELECT x,y,d FROM t").unwrap();
        assert_eq!(batch.num_rows(),2);assert_eq!(batch.column(0).null_count(),1);
    }
    #[test]
    fn arrow_file_and_stream_roundtrip_preserves_types_and_values(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x HUGEINT,u UHUGEINT,b BOOLEAN,d DECIMAL(38,4),s VARCHAR,a BIGINT[],f BIGINT[2],ts TIMESTAMP_NS)").unwrap();
        db.execute("INSERT INTO t VALUES (170141183460469231731687303715884105727,340282366920938463463374607431768211455,true,12.3400,'a','[1,NULL,3]','[4,5]','2024-01-02 03:04:05.123456789'),(NULL,NULL,NULL,NULL,NULL,NULL,NULL,NULL)").unwrap();
        let expected=rows(&mut db,"SELECT * FROM t");
        let mut file=Vec::new();write_arrow_file(&mut file,db.arrow_table("main","t").unwrap()).unwrap();
        let mut stream=Vec::new();write_arrow_stream(&mut stream,db.arrow_table("main","t").unwrap()).unwrap();
        assert_eq!(db.import_arrow_file("main","file_copy",Cursor::new(file),ImportMode::Create).unwrap(),2);
        assert_eq!(db.import_arrow_stream("main","stream_copy",stream.as_slice(),ImportMode::Create).unwrap(),2);
        assert_eq!(rows(&mut db,"SELECT * FROM file_copy"),expected);
        assert_eq!(rows(&mut db,"SELECT * FROM stream_copy"),expected);
    }
    #[test]
    fn failed_late_batch_is_atomic_and_append_checks_constraints(){
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,false)]));
        let batch=RecordBatch::try_new(schema.clone(),vec![Arc::new(Int64Array::from(vec![1]))]).unwrap();
        let reader=RecordBatchIterator::new(vec![Ok(batch.clone()),Err(invalid("late failure"))],schema.clone());
        let mut db=Database::default();
        assert!(db.import_arrow("main","broken",reader,ImportMode::Create).is_err());
        assert!(db.column_types("broken").is_none());
        db.execute("CREATE TABLE t(x BIGINT PRIMARY KEY)").unwrap();
        let reader=RecordBatchIterator::new(vec![Ok(batch.clone()),Ok(batch)],schema);
        assert!(db.import_arrow("main","t",reader,ImportMode::Append).is_err());
        assert!(rows(&mut db,"SELECT * FROM t").is_empty());
    }
    #[test]
    fn dictionary_indices_and_null_dictionary_values_are_decoded(){
        use arrow_array::types::Int8Type;
        let keys=Int8Array::from(vec![Some(1),None,Some(0),Some(2)]);
        let values=Arc::new(StringArray::from(vec![Some("a"),Some("b"),None]));
        let d=DictionaryArray::<Int8Type>::try_new(keys,values).unwrap();
        let schema=Arc::new(Schema::new(vec![Field::new("x",d.data_type().clone(),true)]));
        let b=RecordBatch::try_new(schema.clone(),vec![Arc::new(d)]).unwrap();
        let mut db=Database::default();
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(b)],schema),ImportMode::Create).unwrap();
        assert_eq!(rows(&mut db,"SELECT x FROM t"),vec![vec![Value::Text(Arc::from("b"))],vec![Value::Null],vec![Value::Text(Arc::from("a"))],vec![Value::Null]]);
    }
    #[cfg(feature="arrow-ffi")]
    #[test]
    fn c_stream_release_owns_the_snapshot_after_database_drop(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (42)").unwrap();
        let stream=ffi::export_stream(db.owned_arrow_table("main","t").unwrap());
        drop(db);
        let reader=ffi::import_stream(stream).unwrap();
        let batches=reader.collect::<Result<Vec<_>,_>>().unwrap();
        assert_eq!(batches.iter().map(RecordBatch::num_rows).sum::<usize>(),1);
    }
    #[test]
    fn exact_temporal_normalization_and_extended_decimal_widths(){
        let a=Date64Array::from(vec![Some(-86_400_000),Some(1)]);
        assert_eq!(value(&a,LogicalType::Date,0).unwrap(),Value::Date(-1));
        assert!(value(&a,LogicalType::Date,1).is_err());
        let a=Time64NanosecondArray::from(vec![1000,1001]);
        assert_eq!(value(&a,LogicalType::Time,0).unwrap(),Value::Time(1));
        assert!(value(&a,LogicalType::Time,1).is_err());
        let a=TimestampMillisecondArray::from(vec![-2,i64::MAX]).with_timezone("Europe/Berlin");
        assert_eq!(value(&a,LogicalType::TimestampTz,0).unwrap(),Value::TimestampTz(-2000));
        assert!(value(&a,LogicalType::TimestampTz,1).is_err());
        let d=crate::numeric::DecimalType::new(8,3).unwrap();
        let a=Decimal32Array::from(vec![12345]).with_precision_and_scale(8,3).unwrap();
        assert_eq!(value(&a,LogicalType::Decimal(d),0).unwrap(),Value::Decimal(crate::numeric::Decimal::from_scaled(d,12345).unwrap()));
    }
    #[test]
    fn native_special_types_roundtrip_without_discarding_offset_or_bit_length(){
        let bit=crate::bitstring::BitString::parse("00101").unwrap();
        for (t,v) in [(LogicalType::TimeTz,Value::TimeTz(crate::temporal::parse_time_tz("13:00:00.123456+05:30").unwrap())),
            (LogicalType::BitString,Value::BitString(bit.into_bytes().into()))]{
            let f=field("v",t,true).unwrap();let a=array(t,&[v.clone(),Value::Null]).unwrap();
            assert_eq!(logical_type(&f).unwrap(),t);
            assert_eq!(value(a.as_ref(),t,0).unwrap(),v);
            assert_eq!(value(a.as_ref(),t,1).unwrap(),Value::Null);
        }
    }
    #[cfg(feature="arrow-ipc-zstd")]
    #[test]
    fn zstd_stream_options_roundtrip(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(2),(NULL)").unwrap();
        let options=arrow_ipc::writer::IpcWriteOptions::default().try_with_compression(Some(arrow_ipc::CompressionType::ZSTD)).unwrap();
        let mut stream=Vec::new();
        write_arrow_stream_with_options(&mut stream,db.arrow_table("main","t").unwrap(),options).unwrap();
        db.import_arrow_stream("main","copy",stream.as_slice(),ImportMode::Create).unwrap();
        assert_eq!(rows(&mut db,"SELECT * FROM copy"),rows(&mut db,"SELECT * FROM t"));
    }
    #[test]
    fn recursive_arrow_schema_roundtrip_through_ipc_and_native_catalog(){
        use crate::nested::{NestedType as T,NestedValue as V,Field as NField};
        let native=T::Struct(vec![NField{name:"label".into(),ty:T::Scalar(LogicalType::Varchar)},
            NField{name:"items".into(),ty:T::List(Box::new(T::Scalar(LogicalType::Integer)))}]);
        let ty=crate::nested::catalog_type(&native).unwrap();
        let LogicalType::Nested(key)=ty else{panic!("nested type");};
        let bytes:Arc<[u8]>=native.encode_value(&V::Struct(vec![V::Text("x".into()),V::Sequence(vec![V::Integer(3),V::Null])])).unwrap().into();
        let schema=Arc::new(Schema::new(vec![field("v",ty,true).unwrap()]));
        let expected=vec![Value::Nested(key,bytes),Value::Null];
        let b=RecordBatch::try_new(schema.clone(),vec![array(ty,&expected).unwrap()]).unwrap();
        let mut db=Database::default();
        db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(b)],schema),ImportMode::Create).unwrap();
        let mut stream=Vec::new();write_arrow_stream(&mut stream,db.arrow_table("main","t").unwrap()).unwrap();
        db.import_arrow_stream("main","copy",stream.as_slice(),ImportMode::Create).unwrap();
        assert_eq!(db.column_types("copy"),Some(&[ty][..]));
        assert_eq!(rows(&mut db,"SELECT * FROM copy"),expected.into_iter().map(|v|vec![v]).collect::<Vec<_>>());
    }
    #[test]
    fn empty_table_stream_and_transaction_rollback(){
        let mut db=Database::default();
        db.execute("CREATE TABLE empty(x INTEGER NOT NULL)").unwrap();
        let mut bytes=Vec::new();write_arrow_stream(&mut bytes,db.arrow_table("main","empty").unwrap()).unwrap();
        db.execute("BEGIN").unwrap();
        assert_eq!(db.import_arrow_stream("main","copy",bytes.as_slice(),ImportMode::Create).unwrap(),0);
        assert_eq!(db.column_types("copy"),Some(&[LogicalType::Integer][..]));
        db.execute("ROLLBACK").unwrap();assert!(db.column_types("copy").is_none());
    }
}
