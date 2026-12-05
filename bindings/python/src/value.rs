//! Client value conversion. Never narrow a 128-bit integer to f64.
use pyo3::{prelude::*,IntoPyObjectExt};
use pyo3::types::{PyBool,PyBytes,PyFloat,PyInt,PyList,PyString,PyTuple};
use rd::{database::{ParameterValue,Value},types::LogicalType};
use crate::{DataError,NotSupportedError};

#[pyclass(module="rustedduck",frozen)]
pub(super) struct Structured{value:rd::database::StructuredParameter}
impl Structured{
    pub(super) fn from_native(value:rd::database::StructuredParameter)->Self{Self{value}}
}
#[pymethods]
impl Structured{
    #[new]
    fn new(type_sql:&str,json:&str)->PyResult<Self>{
        Ok(Self{value:rd::database::StructuredParameter::from_json(type_sql,json).map_err(DataError::new_err)?})
    }
    #[staticmethod]
    fn from_packet(data:&Bound<'_,PyBytes>)->PyResult<Self>{
        Ok(Self{value:rd::database::StructuredParameter::from_packet(data.as_bytes()).map_err(DataError::new_err)?})
    }
    fn packet<'py>(&self,py:Python<'py>)->Bound<'py,PyBytes>{PyBytes::new(py,self.value.packet())}
    fn is_null(&self)->bool{self.value.is_null()}
}
pub(super) fn parameter(value:&Bound<'_,PyAny>)->PyResult<ParameterValue>{
    if let Ok(v)=value.extract::<PyRef<'_,Structured>>(){return Ok(ParameterValue::Structured(v.value.clone()));}
    if value.is_none(){return Ok(ParameterValue::Null);}
    if value.is_instance_of::<PyBool>(){return Ok(ParameterValue::Boolean(value.extract()?));}
    if value.is_instance_of::<PyInt>(){
        if let Ok(n)=value.extract::<i128>(){return Ok(ParameterValue::Signed(n));}
        return value.extract::<u128>().map(ParameterValue::Unsigned)
            .map_err(|_|DataError::new_err("integer outside native 128-bit domain"));
    }
    if value.is_instance_of::<PyFloat>(){
        let n=value.extract::<f64>()?;
        if !n.is_finite(){return Err(NotSupportedError::new_err("nonfinite DOUBLE parameters not supported"));}
        return Ok(ParameterValue::Double(n));
    }
    if value.is_instance_of::<PyString>(){return Ok(ParameterValue::Text(value.extract()?));}
    if let Ok(bytes)=value.cast::<PyBytes>(){
        return ParameterValue::blob(bytes.as_bytes()).map_err(DataError::new_err);
    }
    let dt=value.py().import("datetime")?;
    let ty=if value.is_instance(&dt.getattr("datetime")?)?{
        if value.call_method0("utcoffset")?.is_none(){Some(LogicalType::Timestamp)}else{Some(LogicalType::TimestampTz)}
    }else if value.is_instance(&dt.getattr("date")?)?{Some(LogicalType::Date)}
    else if value.is_instance(&dt.getattr("time")?)?{
        if value.call_method0("utcoffset")?.is_none(){Some(LogicalType::Time)}else{Some(LogicalType::TimeTz)}
    }else{None};
    if let Some(ty)=ty{
        let text=value.call_method0("isoformat")?.extract::<String>()?;
        return ParameterValue::typed_text(ty,&text).map_err(DataError::new_err);
    }
    if value.is_instance(&value.py().import("uuid")?.getattr("UUID")?)?{
        return ParameterValue::typed_text(LogicalType::Uuid,&value.str()?.extract::<String>()?).map_err(DataError::new_err);
    }
    if value.is_instance(&dt.getattr("timedelta")?)?{
        let days=value.getattr("days")?.extract::<i32>()?;
        let seconds=value.getattr("seconds")?.extract::<i64>()?;
        let micros=value.getattr("microseconds")?.extract::<i64>()?;
        let text=format!("0 months {days} days {} microseconds",seconds*1_000_000+micros);
        return ParameterValue::typed_text(LogicalType::Interval,&text).map_err(DataError::new_err);
    }
    let decimal=value.py().import("decimal")?.getattr("Decimal")?;
    if value.is_instance(&decimal)?{
        if !value.call_method0("is_finite")?.extract::<bool>()?{
            return Err(DataError::new_err("nonfinite DECIMAL parameter"));
        }
        // Use exact fixed-point formatting rather than a binary float.
        let text=value.call_method1("__format__",("f",))?.extract::<String>()?;
        let abs=text.trim_start_matches('-');
        let (whole,frac)=abs.split_once('.').unwrap_or((abs,""));
        let scale=frac.len();let width=(whole.trim_start_matches('0').len()+scale).max(1);
        if width>38||scale>38{return Err(DataError::new_err("DECIMAL precision exceeds 38"));}
        let ty=rd::numeric::DecimalType::new(width as u8,scale as u8)
            .map_err(|_|DataError::new_err("invalid DECIMAL parameter domain"))?;
        return rd::numeric::Decimal::parse_exact(ty,&text).map(ParameterValue::Decimal)
            .map_err(|_|DataError::new_err("invalid DECIMAL parameter value"));
    }
    Err(NotSupportedError::new_err("parameter type not yet supported"))
}
fn decimal(py:Python<'_>,d:rd::numeric::Decimal)->PyResult<Py<PyAny>>{
    Ok(py.import("decimal")?.getattr("Decimal")?.call1((d.to_string(),))?.unbind())
}
fn sequence<T>(py:Python<'_>,items:&[Option<T>],mut f:impl FnMut(&T)->PyResult<Py<PyAny>>)->PyResult<Py<PyAny>>{
    let out=items.iter().map(|v|match v{Some(v)=>f(v),None=>Ok(py.None())}).collect::<PyResult<Vec<_>>>()?;
    Ok(PyList::new(py,out)?.into_any().unbind())
}
fn date(py:Python<'_>,days:i32)->PyResult<Py<PyAny>>{
    let dt=py.import("datetime")?;
    let epoch=dt.getattr("date")?.call1((1970,1,1))?;
    let delta=dt.getattr("timedelta")?.call1((days,))?;
    Ok(epoch.call_method1("__add__",(delta,))?.unbind())
}
fn timestamp(py:Python<'_>,micros:i128,utc:bool)->PyResult<Py<PyAny>>{
    let dt=py.import("datetime")?;
    let constructor=dt.getattr("datetime")?;
    let epoch=if utc{constructor.call1((1970,1,1,0,0,0,0,dt.getattr("timezone")?.getattr("utc")?))?}
        else{constructor.call1((1970,1,1))?};
    let days=micros.div_euclid(86_400_000_000);
    let remaining=micros.rem_euclid(86_400_000_000);
    let days=i64::try_from(days).map_err(|_|DataError::new_err("timestamp outside datetime range"))?;
    let delta=dt.getattr("timedelta")?.call1((days,remaining/1_000_000,remaining%1_000_000))?;
    Ok(epoch.call_method1("__add__",(delta,))?.unbind())
}
pub(super) fn python_value(py:Python<'_>,v:&Value)->PyResult<Py<PyAny>>{
    match v{
        Value::Null=>Ok(py.None()),
        Value::Integer(n)=>n.into_py_any(py),
        Value::Unsigned(n)|Value::Count(n)=>n.into_py_any(py),
        Value::Boolean(n)=>n.into_py_any(py),
        Value::Float(_)=>v.as_float().expect("floating value").into_py_any(py),
        Value::Decimal(d)=>decimal(py,*d),
        Value::Text(s)=>s.as_ref().into_py_any(py),
        Value::Blob(b)=>Ok(PyBytes::new(py,b).into_any().unbind()),
        Value::Date(n)=>date(py,*n),
        Value::Time(n)=>{
            if !(0..86_400_000_000).contains(n){return Err(DataError::new_err("TIME outside Python datetime.time range"));}
            let sec=n/1_000_000;
            Ok(py.import("datetime")?.getattr("time")?.call1((sec/3600,(sec/60)%60,sec%60,n%1_000_000))?.unbind())
        }
        Value::Timestamp(n)=>timestamp(py,*n as i128,false),
        Value::TimestampS(n)=>timestamp(py,*n as i128*1_000_000,false),
        Value::TimestampMs(n)=>timestamp(py,*n as i128*1_000,false),
        Value::TimestampTz(n)=>timestamp(py,*n as i128,true),
        // Python datetime cannot preserve nanoseconds or a full calendar
        // interval. Retain the exact coordinates instead of truncating.
        Value::TimestampNs(n)=>n.into_py_any(py),
        Value::TimeTz(n)=>rd::temporal::format_time_tz(*n).into_py_any(py),
        Value::Interval(n)=>Ok(PyTuple::new(py,[
            n.months.into_py_any(py)?,n.days.into_py_any(py)?,n.micros.into_py_any(py)?
        ])?.into_any().unbind()),
        Value::Uuid(n)=>Ok(py.import("uuid")?.getattr("UUID")?.call1((rd::uuid::format(*n),))?.unbind()),
        Value::BitString(b)=>rd::bitstring::format_encoded(b)
            .map_err(|_|DataError::new_err("invalid BITSTRING"))?.into_py_any(py),
        Value::Map(k,v,b)=>rd::nested::format_catalog_map(*k,*v,b)
            .map_err(|_|DataError::new_err("invalid MAP"))?.into_py_any(py),
        Value::Nested(schema,b)=>rd::nested::format_catalog_nested(schema,b)
            .map_err(|_|DataError::new_err("invalid nested value"))?.into_py_any(py),
        Value::BigIntList(a)=>sequence(py,a,|n|n.into_py_any(py)),
        Value::UBigIntList(a)=>sequence(py,a,|n|n.into_py_any(py)),
        Value::BoolList(a)=>sequence(py,a,|n|n.into_py_any(py)),
        Value::FloatList(a)=>sequence(py,a,|n|rd::numeric::double_from_key(*n).into_py_any(py)),
        Value::DecimalList(a)=>sequence(py,a,|n|decimal(py,*n)),
        Value::TextList(a)=>sequence(py,a,|s|s.as_ref().into_py_any(py)),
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
    #[test]
    fn structured_python_binding(){
        Python::attach(|py|{
            let p=Py::new(py,Structured::new("STRUCT(a BIGINT)",r#"{"a":7}"#).unwrap()).unwrap();
            let ParameterValue::Structured(p)=parameter(p.bind(py).as_any()).unwrap()else{panic!("structured");};
            assert!(matches!(p.logical_type(),LogicalType::Nested(_)));
            assert!(Structured::from_packet(&PyBytes::new(py,p.packet())).is_ok());
            assert!(Structured::new("BIGINT[2]","[7]").is_err());
        });
    }
    #[test]
    fn exact_python_integer_decimal_and_null_roundtrip(){
        Python::attach(|py|{
            let n=python_value(py,&Value::Unsigned(u128::MAX)).unwrap();
            assert!(matches!(parameter(n.bind(py)).unwrap(),ParameterValue::Unsigned(u128::MAX)));
            let ty=rd::numeric::DecimalType::new(38,5).unwrap();
            let d=rd::numeric::Decimal::from_scaled(ty,12345678901234567890123456789012345).unwrap();
            let n=python_value(py,&Value::Decimal(d)).unwrap();
            let ParameterValue::Decimal(actual)=parameter(n.bind(py)).unwrap()else{panic!("decimal");};
            assert_eq!(actual.coefficient(),d.coefficient());
            assert!(matches!(parameter(py.None().bind(py)).unwrap(),ParameterValue::Null));
        });
    }
}
