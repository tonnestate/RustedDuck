//! Explicit parameter descriptors and lossless JavaScript value conversion.
use napi::{Env,JsUnknown,JsObject,NapiValue,Result};
use napi::bindgen_prelude::{BigInt,Buffer,ToNapiValue};
use napi_derive::napi;
use rd::{database::{ParameterValue,PreparedSql,Value},types::LogicalType};
use crate::{invalid,fail};

// The descriptor makes integer vs DOUBLE vs DECIMAL intent explicit.
// It also avoids silently rounding JavaScript Numbers beyond 2^53.
#[napi(object)]
pub struct Parameter{
    pub kind:String,
    pub integer:Option<BigInt>,
    pub number:Option<f64>,
    pub boolean:Option<bool>,
    pub text:Option<String>,
    pub bytes:Option<Buffer>,
    pub type_sql:Option<String>,
    pub precision:Option<u32>,
    pub scale:Option<u32>,
}
pub(super) fn unsigned(n:u128)->BigInt{
    BigInt{sign_bit:false,words:vec![n as u64,(n>>64)as u64]}
}
fn signed(n:i128)->BigInt{
    let mut result=unsigned(n.unsigned_abs());result.sign_bit=n<0;result
}
fn magnitude(n:&BigInt)->Result<u128>{
    if n.words.iter().skip(2).any(|&v|v!=0){return Err(invalid("integer exceeds native 128-bit domain"));}
    Ok(n.words.first().copied().unwrap_or(0)as u128|
        ((n.words.get(1).copied().unwrap_or(0)as u128)<<64))
}
fn signed_value(n:&BigInt)->Result<i128>{
    let m=magnitude(n)?;
    if n.sign_bit{
        if m==1u128<<127{return Ok(i128::MIN);}
        let n=i128::try_from(m).map_err(|_|invalid("signed integer underflow"))?;
        Ok(-n)
    }else{i128::try_from(m).map_err(|_|invalid("signed integer overflow"))}
}
fn convert(p:Parameter)->Result<ParameterValue>{
    let count=usize::from(p.integer.is_some())+usize::from(p.number.is_some())+
        usize::from(p.boolean.is_some())+usize::from(p.text.is_some())+
        usize::from(p.precision.is_some())+usize::from(p.scale.is_some())+usize::from(p.bytes.is_some())+usize::from(p.type_sql.is_some());
    match p.kind.as_str(){
        "null" if count==0=>Ok(ParameterValue::Null),
        "boolean" if count==1=>p.boolean.map(ParameterValue::Boolean).ok_or_else(||invalid("missing boolean")),
        "integer" if count==1=>{
            let n=p.integer.ok_or_else(||invalid("missing BigInt"))?;
            if !n.sign_bit&&magnitude(&n)?>i128::MAX as u128{
                Ok(ParameterValue::Unsigned(magnitude(&n)?))
            }else{Ok(ParameterValue::Signed(signed_value(&n)?))}
        }
        "unsigned" if count==1=>{
            let n=p.integer.ok_or_else(||invalid("missing BigInt"))?;
            if n.sign_bit&&magnitude(&n)?!=0{return Err(invalid("negative unsigned integer"));}
            Ok(ParameterValue::Unsigned(magnitude(&n)?))
        }
        "double" if count==1=>{
            let n=p.number.ok_or_else(||invalid("missing number"))?;
            if !n.is_finite(){return Err(invalid("nonfinite DOUBLE parameter not supported"));}
            Ok(ParameterValue::Double(n))
        }
        "text" if count==1=>p.text.map(ParameterValue::Text).ok_or_else(||invalid("missing text")),
        "blob" if count==1=>ParameterValue::blob(p.bytes.as_ref().ok_or_else(||invalid("missing Buffer"))?.as_ref()).map_err(invalid),
        "structured" if count==2=>ParameterValue::structured_json(
            &p.type_sql.ok_or_else(||invalid("missing typeSql"))?,
            &p.text.ok_or_else(||invalid("missing structured JSON"))?).map_err(invalid),
        "structured_packet" if count==1=>ParameterValue::structured_packet(p.bytes.as_ref()
            .ok_or_else(||invalid("missing structured packet Buffer"))?.as_ref()).map_err(invalid),
        kind @ ("date"|"time"|"timestamp"|"timestamp_s"|"timestamp_ms"|"timestamp_ns"|"timestamptz"|"timetz"|"uuid"|"interval"|"bitstring") if count==1=>{
            let ty=match kind{
                "date"=>LogicalType::Date,"time"=>LogicalType::Time,"timestamp"=>LogicalType::Timestamp,
                "timestamp_s"=>LogicalType::TimestampS,"timestamp_ms"=>LogicalType::TimestampMs,"timestamp_ns"=>LogicalType::TimestampNs,
                "timestamptz"=>LogicalType::TimestampTz,"timetz"=>LogicalType::TimeTz,"uuid"=>LogicalType::Uuid,
                "interval"=>LogicalType::Interval,_=>LogicalType::BitString,
            };
            ParameterValue::typed_text(ty,&p.text.ok_or_else(||invalid("missing typed text"))?).map_err(invalid)
        },
        "decimal" if count==3=>{
            let precision=p.precision.ok_or_else(||invalid("missing decimal precision"))?;
            let scale=p.scale.ok_or_else(||invalid("missing decimal scale"))?;
            let text=p.text.ok_or_else(||invalid("missing fixed-point decimal text"))?;
            if !(1..=38).contains(&precision)||scale>precision||text.len()>128{
                return Err(invalid("invalid DECIMAL parameter domain"));
            }
            let ty=rd::numeric::DecimalType::new(precision as u8,scale as u8)
                .map_err(|_|invalid("invalid DECIMAL domain"))?;
            rd::numeric::Decimal::parse_exact(ty,&text).map(ParameterValue::Decimal)
                .map_err(|_|invalid("invalid or inexact DECIMAL parameter"))
        }
        _=>Err(invalid("invalid parameter descriptor or unsupported type")),
    }
}
pub(super) fn bind_parameters(p:&PreparedSql,values:Vec<Parameter>)->Result<Vec<ParameterValue>>{
    if values.len()!=p.parameter_count(){return Err(invalid("wrong parameter count"));}
    let mut bytes=0usize;let mut result=Vec::with_capacity(values.len());
    for v in values{
        let value=convert(v)?;
        let size=value.admission_bytes();
        bytes=bytes.checked_add(size).ok_or_else(||invalid("parameter byte budget overflow"))?;
        if bytes>1_048_576{return Err(invalid("parameter byte budget"));}
        result.push(value);
    }
    Ok(result)
}
// Convert only on the JavaScript thread, using the active environment.
// The raw handle is produced by napi-rs itself and wrapped immediately;
// no borrowed JS value or environment crosses the worker boundary.
fn js<T:ToNapiValue>(env:&Env,value:T)->Result<JsUnknown>{
    unsafe{
        let raw=T::to_napi_value(env.raw(),value)?;
        Ok(JsUnknown::from_raw_unchecked(env.raw(),raw))
    }
}
fn sequence<T>(env:&Env,items:&[Option<T>],mut f:impl FnMut(&T)->Result<JsUnknown>)->Result<JsUnknown>{
    let mut a=env.create_array_with_length(items.len())?;
    for (i,v) in items.iter().enumerate(){
        let item=match v{Some(v)=>f(v)?,None=>env.get_null()?.into_unknown()};
        a.set_element(i as u32,item)?;
    }
    Ok(a.into_unknown())
}
pub(super) fn to_js(env:&Env,v:&Value)->Result<JsUnknown>{
    match v{
        Value::Null=>Ok(env.get_null()?.into_unknown()),
        Value::Integer(n)=>js(env,signed(*n)),
        Value::Unsigned(n)|Value::Count(n)=>js(env,unsigned(*n)),
        Value::Boolean(n)=>js(env,*n),
        Value::Float(_)=>js(env,v.as_float().expect("floating value")),
        // Decimal string retains the exact base-10 value and scale.
        Value::Decimal(d)=>js(env,d.to_string()),
        Value::Text(s)=>js(env,s.to_string()),
        Value::Blob(b)=>js(env,Buffer::from(b.to_vec())),
        Value::Date(n)=>js(env,rd::temporal::format_date(*n)),
        Value::Time(n)=>js(env,rd::temporal::format_time(*n)),
        Value::Timestamp(n)=>js(env,rd::temporal::format_timestamp(*n)),
        Value::TimestampS(n)=>js(env,signed(*n as i128)),
        Value::TimestampMs(n)=>js(env,signed(*n as i128)),
        Value::TimestampNs(n)=>js(env,signed(*n as i128)),
        Value::TimestampTz(n)=>js(env,rd::temporal::format_timestamp_tz(*n)),
        Value::TimeTz(n)=>js(env,rd::temporal::format_time_tz(*n)),
        Value::Uuid(n)=>js(env,rd::uuid::format(*n)),
        Value::Interval(n)=>{
            let mut o=env.create_object()?;
            o.set_named_property("months",n.months)?;
            o.set_named_property("days",n.days)?;
            o.set_named_property("microseconds",js(env,signed(n.micros as i128))?)?;
            Ok(o.into_unknown())
        }
        Value::BitString(b)=>js(env,rd::bitstring::format_encoded(b).map_err(|_|fail("invalid BITSTRING result"))?),
        Value::Map(k,v,b)=>js(env,rd::nested::format_catalog_map(*k,*v,b).map_err(|_|fail("invalid MAP result"))?),
        Value::Nested(schema,b)=>js(env,rd::nested::format_catalog_nested(schema,b).map_err(|_|fail("invalid nested result"))?),
        Value::BigIntList(a)=>sequence(env,a,|n|js(env,signed(*n as i128))),
        Value::UBigIntList(a)=>sequence(env,a,|n|js(env,unsigned(*n as u128))),
        Value::BoolList(a)=>sequence(env,a,|n|js(env,*n)),
        Value::FloatList(a)=>sequence(env,a,|n|js(env,rd::numeric::double_from_key(*n))),
        Value::DecimalList(a)=>sequence(env,a,|n|js(env,n.to_string())),
        Value::TextList(a)=>sequence(env,a,|n|js(env,n.to_string())),
    }
}
pub(super) fn type_name(ty:LogicalType)->String{
    use LogicalType::*;
    match ty{
        Decimal(d)=>format!("DECIMAL({},{})",d.width(),d.scale()),
        DecimalList(d)=>format!("DECIMAL({},{})[]",d.width(),d.scale()),
        DecimalArray(d,n)=>format!("DECIMAL({},{})[{n}]",d.width(),d.scale()),
        BigIntArray(n)=>format!("BIGINT[{n}]"),UBigIntArray(n)=>format!("UBIGINT[{n}]"),
        TextArray(n)=>format!("VARCHAR[{n}]"),BoolArray(n)=>format!("BOOLEAN[{n}]"),
        FloatArray(n)=>format!("FLOAT[{n}]"),DoubleArray(n)=>format!("DOUBLE[{n}]"),
        BigIntList=>"BIGINT[]".into(),UBigIntList=>"UBIGINT[]".into(),
        TextList=>"VARCHAR[]".into(),BoolList=>"BOOLEAN[]".into(),
        FloatList=>"FLOAT[]".into(),DoubleList=>"DOUBLE[]".into(),
        TimestampS=>"TIMESTAMP_S".into(),TimestampMs=>"TIMESTAMP_MS".into(),TimestampNs=>"TIMESTAMP_NS".into(),
        TimestampTz=>"TIMESTAMPTZ".into(),TimeTz=>"TIMETZ".into(),
        Nested(_)=>"NESTED".into(),Map(..)=>"MAP".into(),
        other=>format!("{other:?}").to_ascii_uppercase(),
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn parameter(kind:&str)->Parameter{
        Parameter{kind:kind.into(),integer:None,number:None,boolean:None,text:None,bytes:None,type_sql:None,precision:None,scale:None}
    }
    #[test]
    fn explicit_structured_descriptor(){
        let mut p=parameter("structured");p.type_sql=Some("BIGINT[2]".into());p.text=Some("[1,null]".into());
        let ParameterValue::Structured(p)=convert(p).unwrap()else{panic!("structured");};
        assert_eq!(p.logical_type(),LogicalType::BigIntArray(2));
        let mut p=parameter("structured");p.type_sql=Some("BIGINT[2]".into());p.text=Some("[1]".into());assert!(convert(p).is_err());
    }
    #[test]
    fn bigint_preserves_128_bit_boundaries(){
        assert_eq!(signed_value(&signed(i128::MIN)).unwrap(),i128::MIN);
        assert_eq!(signed_value(&signed(i128::MAX)).unwrap(),i128::MAX);
        assert_eq!(magnitude(&unsigned(u128::MAX)).unwrap(),u128::MAX);
        assert!(magnitude(&BigInt{sign_bit:false,words:vec![0,0,1]}).is_err());
        let mut p=parameter("integer");p.integer=Some(unsigned(u128::MAX));
        assert!(matches!(convert(p).unwrap(),ParameterValue::Unsigned(u128::MAX)));
    }
    #[test]
    fn exact_decimal_and_descriptor_validation(){
        let mut p=parameter("decimal");p.text=Some("123456789012345678901.0123".into());
        p.precision=Some(25);p.scale=Some(4);
        let ParameterValue::Decimal(d)=convert(p).unwrap()else{panic!("decimal");};
        assert_eq!(d.to_string(),"123456789012345678901.0123");
        let mut p=parameter("null");p.text=Some("not null".into());assert!(convert(p).is_err());
        let mut p=parameter("double");p.number=Some(f64::INFINITY);assert!(convert(p).is_err());
    }
}
