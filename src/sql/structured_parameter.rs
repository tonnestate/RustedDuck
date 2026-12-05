//! Schema-checked structured prepared values. The portable packet uses
//! the native recursive schema/value codec, not dictionary IDs, Rust
//! memory layouts, display text, or a lossy JSON representation.
use super::{LogicalType,Scalar,Token};
use crate::nested::{NestedType as T,NestedValue as V};
use crate::json::{Kind,Node};
use std::sync::Arc;

const MAX_PACKET:usize=256*1024;
const MAX_ADMISSION:usize=1_048_576;
#[derive(Clone,Debug)]
pub struct StructuredParameter{
    ty:LogicalType,
    packet:Arc<[u8]>,
    native:Option<Arc<[u8]>>,
}
impl StructuredParameter{
    /// Packet: u32 LE schema length, native canonical schema bytes,
    /// native canonical value bytes. NULL is a value, not an absent bind.
    pub fn from_packet(packet:&[u8])->Result<Self,String>{
        if packet.len()<5||packet.len()>MAX_PACKET{return Err("structured parameter packet limit".into());}
        let n=u32::from_le_bytes(packet[..4].try_into().expect("length")) as usize;
        let end=4usize.checked_add(n).ok_or("schema length overflow")?;
        if end>=packet.len(){return Err("truncated structured parameter".into());}
        let schema=T::decode_schema(&packet[4..end]).map_err(|e|format!("parameter schema: {e:?}"))?;
        if matches!(&schema,T::Scalar(_)){return Err("structured parameter requires a compound domain".into());}
        let value=schema.decode_value(&packet[end..]).map_err(|e|format!("parameter value: {e:?}"))?;
        if schema.encode_schema().map_err(|e|format!("parameter schema: {e:?}"))?.as_slice()!=&packet[4..end]||
            schema.encode_value(&value).map_err(|e|format!("parameter value: {e:?}"))?.as_slice()!=&packet[end..]{
            return Err("noncanonical structured parameter".into());
        }
        let ty=crate::nested::catalog_type(&schema).map_err(|e|format!("parameter domain: {e:?}"))?;
        if crate::nested::catalog_schema(ty).map_err(|e|format!("parameter domain: {e:?}"))?!=schema{
            return Err("structured parameter schema changed during binding".into());
        }
        let native=if value==V::Null{None}
            else if ty.is_sequence(){
                let V::Sequence(values)=value else{return Err("invalid structured sequence".into());};
                let child=crate::list::sequence_element(ty).ok_or("invalid sequence element")?;
                Some(crate::list::map_child_list(child,&values)?)
            }else{Some(packet[end..].to_vec())};
        if let Some(b)=&native{if !crate::list::valid_binary_for(ty,b){return Err("invalid native structured parameter".into());}}
        let result=Self{ty,packet:Arc::from(packet),native:native.map(Arc::from)};
        if result.admission_bytes()>MAX_ADMISSION{return Err("structured parameter expanded byte limit".into());}
        Ok(result)
    }
    pub fn new(schema:&T,value:&V)->Result<Self,String>{
        if matches!(schema,T::Scalar(_)){return Err("structured parameter requires a compound domain".into());}
        let s=schema.encode_schema().map_err(|e|format!("parameter schema: {e:?}"))?;
        let v=schema.encode_value(value).map_err(|e|format!("parameter value: {e:?}"))?;
        if s.len().saturating_add(v.len()).saturating_add(4)>MAX_PACKET{return Err("structured parameter packet limit".into());}
        let mut bytes=Vec::with_capacity(4+s.len()+v.len());
        bytes.extend_from_slice(&(s.len() as u32).to_le_bytes());bytes.extend_from_slice(&s);bytes.extend_from_slice(&v);
        Self::from_packet(&bytes)
    }
    /// Explicit built-in SQL type + strict JSON data. Maps are arrays
    /// of key/value pairs; unions are one-key objects naming the member.
    pub fn from_json(type_sql:&str,json:&str)->Result<Self,String>{
        if type_sql.len()>16*1024||json.len()>MAX_PACKET{return Err("structured parameter input limit".into());}
        let ty=super::parse_type_expression(type_sql)?;
        let schema=crate::nested::catalog_schema(ty).map_err(|e|format!("parameter schema: {e:?}"))?;
        let root=crate::json::parse(json).map_err(|e|format!("parameter JSON: {e:?}"))?;
        let value=convert(&schema,&root,json,1)?;
        let p=Self::new(&schema,&value)?;
        if p.ty!=ty{return Err("structured parameter type identity mismatch".into());}
        Ok(p)
    }
    /// Recover a schema-preserving packet from a typed materialized
    /// cell, including typed SQL NULL and the tag of a UNION member.
    pub fn from_value(ty:LogicalType,value:&crate::database::Value)->Result<Self,String>{
        use crate::database::Value;
        let schema=crate::nested::catalog_schema(ty).map_err(|e|format!("structured result schema: {e:?}"))?;
        if matches!(&schema,T::Scalar(_)){return Err("result is not a compound domain".into());}
        let mismatch=||"structured result value/type mismatch".to_owned();
        let v=match value{
            Value::Null=>V::Null,
            Value::Nested(s,b) if matches!(ty,LogicalType::Nested(expected) if expected==*s)=>
                schema.decode_value(b).map_err(|e|format!("nested result: {e:?}"))?,
            Value::Map(k,v,b) if ty==LogicalType::Map(*k,*v)=>
                schema.decode_value(b).map_err(|e|format!("MAP result: {e:?}"))?,
            Value::BigIntList(a) if ty.is_bigint_sequence()=>V::Sequence(a.iter().map(|x|x.map_or(V::Null,|x|V::Integer(i128::from(x)))).collect()),
            Value::UBigIntList(a) if ty.is_ubigint_sequence()=>V::Sequence(a.iter().map(|x|x.map_or(V::Null,|x|V::Integer(i128::from(x)))).collect()),
            Value::BoolList(a) if ty.is_bool_sequence()=>V::Sequence(a.iter().map(|x|x.map_or(V::Null,V::Boolean)).collect()),
            Value::TextList(a) if ty.is_text_sequence()=>V::Sequence(a.iter().map(|x|x.as_ref().map_or(V::Null,|s|V::Text(s.to_string()))).collect()),
            Value::FloatList(a) if ty.float_element().is_some()=>{
                let child=crate::list::sequence_element(ty).ok_or_else(mismatch)?;
                V::Sequence(a.iter().map(|x|x.map_or(V::Null,|k|V::FloatKey(if child==LogicalType::Float{
                    crate::numeric::float_key(crate::numeric::double_from_key(k)as f32)
                }else{k}))).collect())
            }
            Value::DecimalList(a) if ty.decimal_element().is_some()=>{
                let d=ty.decimal_element().ok_or_else(mismatch)?;
                V::Sequence(a.iter().map(|x|match x{
                    None=>Ok(V::Null),Some(x) if x.ty()==d=>Ok(V::Decimal(x.coefficient())),_=>Err(mismatch()),
                }).collect::<Result<Vec<_>,String>>()?)
            }
            _=>return Err(mismatch()),
        };
        let p=Self::new(&schema,&v)?;
        if p.ty!=ty{return Err(mismatch());}Ok(p)
    }
    pub fn is_null(&self)->bool{self.native.is_none()}
    pub fn packet(&self)->&[u8]{&self.packet}
    pub fn logical_type(&self)->LogicalType{self.ty}
    pub fn admission_bytes(&self)->usize{
        self.packet.len().saturating_mul(2).saturating_add(self.native.as_ref().map_or(0,|b|b.len().saturating_mul(2))).saturating_add(128)
    }
    pub(crate) fn native(&self)->Option<&[u8]>{self.native.as_deref()}
    pub(crate) fn sql_literal(&self)->String{format!("rd_structured_literal('{}')",crate::blob::key(&self.packet))}
    pub(super) fn tokens(&self)->Vec<Token>{
        vec![Token::Word("rd_structured_literal".into()),Token::L,Token::Text(crate::blob::key(&self.packet)),Token::R]
    }
    pub(crate) fn scalar(&self)->Scalar{
        let value=match self.native(){
            None=>Scalar::Literal(None),
            Some(bytes)=>Scalar::Cast(Box::new(Scalar::TextLiteral(crate::blob::key(bytes))),LogicalType::Blob,false),
        };
        Scalar::BinaryCall(crate::blob::Function::PreparedScalar(self.ty),vec![value])
    }
}
fn convert(t:&T,n:&Node,src:&str,depth:usize)->Result<V,String>{
    if depth>crate::nested::MAX_DEPTH{return Err("structured parameter depth limit".into());}
    if matches!(&n.kind,Kind::Null){return Ok(V::Null);}
    let fail=||"structured parameter JSON does not match declared schema".to_owned();
    let number=||match &n.kind{Kind::Number=>Ok(n.raw(src)),Kind::String(s)=>Ok(s.as_str()),_=>Err(fail())};
    let text=||match &n.kind{Kind::String(s)=>Ok(s.as_str()),_=>Err(fail())};
    Ok(match t{
        T::Scalar(ty) if ty.signed()||ty.unsigned()=>V::Integer(number()?.parse::<i128>().map_err(|_|fail())?),
        T::Scalar(LogicalType::Boolean)=>match &n.kind{Kind::Bool=>V::Boolean(n.raw(src)=="true"),_=>return Err(fail())},
        T::Scalar(LogicalType::Varchar)=>V::Text(text()?.to_owned()),
        T::Scalar(LogicalType::Blob)=>V::Blob(crate::blob::parse(text()?)?),
        T::Scalar(LogicalType::Decimal(d))=>V::Decimal(crate::numeric::Decimal::parse_exact(*d,number()?).map_err(|_|"inexact or out-of-range structured DECIMAL")?.coefficient()),
        T::Scalar(LogicalType::Float)=>{
            let v=number()?.parse::<f32>().map_err(|_|fail())?;if !v.is_finite(){return Err(fail());}V::FloatKey(crate::numeric::float_key(v))
        }
        T::Scalar(LogicalType::Double)=>{
            let v=number()?.parse::<f64>().map_err(|_|fail())?;if !v.is_finite(){return Err(fail());}V::FloatKey(crate::numeric::double_key(v))
        }
        T::Json=>V::Json(n.compact(src)),
        T::Enum(labels)=>{let label=text()?;V::Enum(u16::try_from(labels.iter().position(|v|v==label).ok_or_else(fail)?).map_err(|_|fail())?)},
        T::List(child)|T::Array(child,_)=>{
            let Kind::Array(items)=&n.kind else{return Err(fail());};
            if items.len()>crate::nested::MAX_ELEMENTS{return Err("structured parameter element limit".into());}
            if let T::Array(_,size)=t{if items.len()!=*size as usize{return Err("structured ARRAY dimension mismatch".into());}}
            V::Sequence(items.iter().map(|n|convert(child,n,src,depth+1)).collect::<Result<Vec<_>,_>>()?)
        }
        T::Tuple(children)=>{
            let Kind::Array(items)=&n.kind else{return Err(fail());};
            if items.len()!=children.len(){return Err(fail());}
            V::Struct(children.iter().zip(items).map(|(t,n)|convert(t,n,src,depth+1)).collect::<Result<Vec<_>,_>>()?)
        }
        T::Struct(fields)=>{
            let Kind::Object(items)=&n.kind else{return Err(fail());};
            let mut by_name=std::collections::BTreeMap::new();
            for (name,node) in items{if by_name.insert(name.as_str(),node).is_some(){return Err("duplicate STRUCT field".into());}}
            if by_name.len()!=fields.len(){return Err("STRUCT requires exactly the declared fields".into());}
            V::Struct(fields.iter().map(|f|convert(&f.ty,by_name.get(f.name.as_str()).copied().ok_or_else(fail)?,src,depth+1)).collect::<Result<Vec<_>,_>>()?)
        }
        T::Union(fields)=>{
            let Kind::Object(items)=&n.kind else{return Err(fail());};
            let [(name,node)]=items.as_slice()else{return Err("UNION requires exactly one named member".into());};
            let index=fields.iter().position(|f|f.name==*name).ok_or_else(fail)?;
            V::Union(u8::try_from(index).map_err(|_|fail())?,Box::new(convert(&fields[index].ty,node,src,depth+1)?))
        }
        T::Map(key,val)=>{
            let Kind::Array(items)=&n.kind else{return Err("MAP requires key/value pair array".into());};
            if items.len()>crate::nested::MAX_ELEMENTS{return Err("MAP element limit".into());}
            let mut entries=Vec::with_capacity(items.len());
            for n in items{
                let Kind::Array(pair)=&n.kind else{return Err(fail());};
                let [k,v]=pair.as_slice()else{return Err(fail());};
                entries.push((convert(key,k,src,depth+1)?,convert(val,v,src,depth+1)?));
            }
            V::Map(entries)
        }
        _=>return Err(fail()),
    })
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::database::{MvccDatabase,ParameterValue,PreparedSql,ResultSet,Value};
    #[test]fn native_packet_and_strict_json_preserve_union_null_tag(){
        let p=StructuredParameter::from_json("UNION(a BIGINT,b VARCHAR)",r#"{"b":null}"#).unwrap();
        let q=StructuredParameter::from_packet(p.packet()).unwrap();
        assert_eq!(p.logical_type(),q.logical_type());assert_eq!(p.native(),q.native());
        let schema=crate::nested::catalog_schema(p.ty).unwrap();
        assert_eq!(schema.decode_value(p.native().unwrap()).unwrap(),V::Union(1,Box::new(V::Null)));
        assert!(StructuredParameter::from_json("UNION(a BIGINT,b VARCHAR)",r#"{"a":1,"b":"x"}"#).is_err());
    }
    #[test]fn list_array_map_and_struct_validation(){
        assert!(StructuredParameter::from_json("BIGINT[2]","[1]").is_err());
        assert!(StructuredParameter::from_json("MAP(BIGINT,VARCHAR)",r#"[[1,"x"],[1,"y"]]"#).is_err());
        assert!(StructuredParameter::from_json("MAP(BIGINT,VARCHAR)",r#"[[null,"x"]]"#).is_err());
        assert!(StructuredParameter::from_json("STRUCT(a BIGINT)",r#"{"a":1,"a":2}"#).is_err());
        assert!(StructuredParameter::from_json("DECIMAL(8,2)[]",r#"["1.001"]"#).is_err());
        let p=StructuredParameter::from_json("BIGINT[2]","[1,null]").unwrap();
        assert_eq!(p.logical_type(),LogicalType::BigIntArray(2));
        assert_eq!(crate::list::decode(p.native().unwrap()).unwrap(),vec![Some(1),None]);
        let mut bad=p.packet().to_vec();bad.push(0);assert!(StructuredParameter::from_packet(&bad).is_err());
    }
    #[test]fn prepared_insert_update_select_and_exact_schema_guard(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(s STRUCT(a BIGINT),l BIGINT[2],m MAP(BIGINT,VARCHAR),u UNION(a BIGINT,b VARCHAR))").unwrap();
        let vals=vec![("STRUCT(a BIGINT)",r#"{"a":7}"#),("BIGINT[2]","[1,null]"),
            ("MAP(BIGINT,VARCHAR)",r#"[[1,"x"]]"#),("UNION(a BIGINT,b VARCHAR)",r#"{"b":null}"#)]
            .into_iter().map(|(t,v)|ParameterValue::structured_json(t,v).unwrap()).collect::<Vec<_>>();
        let insert=PreparedSql::new("INSERT INTO t VALUES (?,?,?,?)").unwrap();
        c.execute_prepared(&insert,&vals).unwrap();
        let query=PreparedSql::new("SELECT ? AS s,? AS l,? AS m,? AS u FROM t").unwrap();
        let (types,ResultSet::Rows{rows,..})=c.execute_prepared_typed(&query,&vals).unwrap()else{panic!("rows");};
        let (stored_types,ResultSet::Rows{rows:stored,..})=c.execute_typed("SELECT s,l,m,u FROM t").unwrap()else{panic!("rows");};
        assert_eq!(types,stored_types);assert_eq!(rows,stored);
        let update=PreparedSql::new("UPDATE t SET s=?").unwrap();
        let wrong=ParameterValue::structured_json("STRUCT(b BIGINT)",r#"{"b":9}"#).unwrap();
        assert!(c.execute_prepared(&update,&[wrong]).is_err());
        c.execute_prepared(&update,&[ParameterValue::structured_json("STRUCT(a BIGINT)","null").unwrap()]).unwrap();
        let ResultSet::Rows{rows,..}=c.execute("SELECT s FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Null]]);
    }
    #[test]fn materialized_cells_roundtrip_packet_and_typed_null(){
        let p=StructuredParameter::from_json("UNION(a BIGINT,b VARCHAR)",r#"{"b":null}"#).unwrap();
        let LogicalType::Nested(s)=p.logical_type()else{panic!("union");};
        let v=Value::Nested(s,Arc::from(p.native().unwrap()));
        assert_eq!(StructuredParameter::from_value(p.ty,&v).unwrap().packet(),p.packet());
        let p=StructuredParameter::from_value(LogicalType::BigIntArray(2),&Value::BigIntList(Arc::from([Some(7),None]))).unwrap();
        assert_eq!(p.packet(),StructuredParameter::from_json("BIGINT[2]","[7,null]").unwrap().packet());
        let null=StructuredParameter::from_value(p.ty,&Value::Null).unwrap();
        assert!(null.is_null());assert_eq!(null.ty,p.ty);
        assert!(StructuredParameter::from_value(LogicalType::BigInt,&Value::Null).is_err());
    }
    #[test]fn sql_literal_bridge_accepts_bound_json_and_rejects_sql_type_injection(){
        let db=MvccDatabase::default();let mut c=db.connect();
        let p=PreparedSql::new("SELECT rd_structured_json('VARCHAR[]',?) AS v").unwrap();
        let (_,ResultSet::Rows{rows,..})=c.execute_prepared_typed(&p,&[ParameterValue::Text(r#"["a'; --",null]"#.into())]).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::TextList(Arc::from(vec![Some(Arc::<str>::from("a'; --")),None]))]]);
        assert!(ParameterValue::structured_json("BIGINT[]; DROP TABLE t","[]").is_err());
    }
}
