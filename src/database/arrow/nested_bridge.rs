//! Structural Arrow interoperability using the canonical native schema/value codec.
use super::*;
use crate::nested::{self,NestedType as T,NestedValue as V};
use arrow_schema::{Fields,UnionFields,UnionMode};

const ENUM_SCHEMA:&str="rustedduck.enum_schema";
const NULL_ARM:&str="rustedduck.union_null_arm";
const TUPLE:&str="rustedduck.tuple";
const WIDE_UNION:&str="rustedduck.wide_union.v1";
const UNION_GROUP_SIZE:usize=127;
const HEX:&[u8;16]=b"0123456789abcdef";

fn nested_error(e:nested::NestedError)->ArrowError{invalid(format!("native nested Arrow value: {e:?}"))}
fn encode_hex(bytes:&[u8])->String{
    let mut s=String::with_capacity(bytes.len()*2);
    for b in bytes{s.push(HEX[(b>>4)as usize] as char);s.push(HEX[(b&15)as usize] as char);}
    s
}
fn decode_hex(s:&str)->Result<Vec<u8>,ArrowError>{
    if s.len()%2!=0||s.len()>2*nested::MAX_ENCODED_BYTES{return Err(invalid("invalid enum metadata size"));}
    fn digit(b:u8)->Result<u8,ArrowError>{match b{b'0'..=b'9'=>Ok(b-b'0'),b'a'..=b'f'=>Ok(b-b'a'+10),_=>Err(invalid("invalid enum metadata"))}}
    s.as_bytes().chunks_exact(2).map(|p|Ok(digit(p[0])?*16+digit(p[1])?)).collect()
}
fn fields_for(fields:&[nested::Field])->Result<Fields,ArrowError>{
    Ok(fields.iter().map(|f|Ok(Arc::new(structural_field(&f.name,&f.ty,true)?))).collect::<Result<Vec<_>,ArrowError>>()?.into())
}
fn union_fields(fields:&[nested::Field])->Result<UnionFields,ArrowError>{
    // Arrow type ids are nonnegative i8. One additional child encodes
    // the native outer NULL separately from a selected nullable member.
    if fields.len()>127{return Err(invalid("Arrow union member limit (127 plus outer NULL)"));}
    let mut members=fields_for(fields)?.iter().cloned().collect::<Vec<_>>();
    members.push(Arc::new(Field::new("$rustedduck_null",DataType::Null,true).with_metadata(HashMap::from([(NULL_ARM.into(),"1".into())]))));
    UnionFields::try_new((0..members.len()).map(|i|i as i8),members)
}
fn union_groups(fields:&[nested::Field])->Vec<nested::Field>{
    fields.chunks(UNION_GROUP_SIZE).enumerate().map(|(i,chunk)|nested::Field{
        name:format!("$rustedduck_group_{i}"),ty:T::Union(chunk.to_vec())
    }).collect()
}
fn structural_field(name:&str,t:&T,nullable:bool)->Result<Field,ArrowError>{
    let mut metadata=HashMap::new();
    let dtype=match t{
        T::Scalar(t)=>return super::field(name,*t,nullable),
        T::Struct(fields)=>DataType::Struct(fields_for(fields)?),
        T::Tuple(types)=>{
            if types.is_empty(){return Err(invalid("empty tuple has no Arrow representation in this adapter"));}
            metadata.insert(TUPLE.into(),"1".into());
            DataType::Struct(types.iter().enumerate().map(|(i,t)|Ok(Arc::new(structural_field(&format!("f{i}"),t,true)?))).collect::<Result<Vec<_>,ArrowError>>()?.into())
        }
        T::Union(fields) if fields.len()>UNION_GROUP_SIZE=>{
            metadata.insert(WIDE_UNION.into(),"1".into());
            DataType::Union(union_fields(&union_groups(fields))?,UnionMode::Dense)
        }
        T::Union(fields)=>DataType::Union(union_fields(fields)?,UnionMode::Dense),
        T::Enum(_)=>{
            metadata.insert(ENUM_SCHEMA.into(),encode_hex(&t.encode_schema().map_err(nested_error)?));
            DataType::Dictionary(Box::new(DataType::UInt16),Box::new(DataType::Utf8))
        }
        T::Json=>{metadata.insert(EXTENSION.into(),"arrow.json".into());DataType::Utf8}
        T::List(child)=>DataType::List(Arc::new(structural_field("item",child,true)?)),
        T::Array(child,n)=>DataType::FixedSizeList(Arc::new(structural_field("item",child,true)?),i32::try_from(*n).map_err(|_|invalid("fixed list width"))?),
        T::Map(k,v)=>{
            let fields:Fields=vec![Arc::new(structural_field("key",k,false)?),Arc::new(structural_field("value",v,true)?)].into();
            DataType::Map(Arc::new(Field::new("entries",DataType::Struct(fields),false)),false)
        }
    };
    Ok(Field::new(name,dtype,nullable).with_metadata(metadata))
}
pub(super) fn field(name:&str,ty:LogicalType,nullable:bool)->Result<Field,ArrowError>{
    structural_field(name,&nested::catalog_schema(ty).map_err(nested_error)?,nullable)
}
fn is_null_arm(f:&Field)->bool{f.data_type()==&DataType::Null&&f.metadata().get(NULL_ARM).is_some_and(|s|s=="1")}
pub(super) fn is_structural(f:&Field)->bool{
    f.metadata().contains_key(ENUM_SCHEMA)||f.metadata().get(EXTENSION).is_some_and(|v|v=="arrow.json")||
        matches!(f.data_type(),DataType::Struct(_)|DataType::Map(..)|DataType::Union(..))
}
fn from_field(f:&Field,depth:usize)->Result<T,ArrowError>{
    if depth>nested::MAX_DEPTH{return Err(invalid("Arrow nested schema depth limit"));}
    if let DataType::RunEndEncoded(ends,values)=f.data_type(){
        if !matches!(ends.data_type(),DataType::Int16|DataType::Int32|DataType::Int64){return Err(mismatch());}
        return from_field(values,depth+1);
    }
    if f.metadata().get(WIDE_UNION).is_some_and(|s|s=="1"){
        let DataType::Union(groups,UnionMode::Dense)=f.data_type()else{return Err(mismatch());};
        let mut members=Vec::new();
        for (_,child) in groups.iter(){
            if is_null_arm(child){continue;}
            if child.metadata().contains_key(WIDE_UNION)||!matches!(child.data_type(),DataType::Union(_,UnionMode::Dense)){return Err(mismatch());}
            let T::Union(chunk)=from_field(child,depth)?else{return Err(mismatch());};
            members.extend(chunk);
            if members.len()>255{return Err(invalid("wide union member limit"));}
        }
        if members.len()<=UNION_GROUP_SIZE{return Err(mismatch());}
        let t=T::Union(members);
        t.validate().map_err(nested_error)?;
        if structural_field(f.name(),&t,f.is_nullable())?.data_type()!=f.data_type(){return Err(invalid("noncanonical wide union layout"));}
        return Ok(t);
    }
    if let Some(hex)=f.metadata().get(ENUM_SCHEMA){
        if !matches!(f.data_type(),DataType::Dictionary(_,v) if matches!(v.as_ref(),DataType::Utf8|DataType::LargeUtf8|DataType::Utf8View)){
            return Err(invalid("ENUM requires a string dictionary"));
        }
        let t=T::decode_schema(&decode_hex(hex)?).map_err(nested_error)?;
        if !matches!(t,T::Enum(_)){return Err(invalid("invalid enum schema metadata"));}
        return Ok(t);
    }
    if let Some(ext)=f.metadata().get(EXTENSION){
        if ext=="arrow.json"&&matches!(f.data_type(),DataType::Utf8|DataType::LargeUtf8|DataType::Utf8View){return Ok(T::Json);}
        if ext=="arrow.json"{return Err(invalid("JSON requires UTF-8 storage"));}
    }
    let ty=match f.data_type(){
        DataType::Dictionary(_,v)=>{
            let plain=Field::new(f.name(),v.as_ref().clone(),f.is_nullable()).with_metadata(f.metadata().clone());
            return from_field(&plain,depth+1);
        }
        DataType::Struct(fields)=>{
            if fields.len()>nested::MAX_FIELDS{return Err(invalid("Arrow struct field limit"));}
            if f.metadata().get(TUPLE).is_some_and(|v|v=="1"){
                T::Tuple(fields.iter().map(|f|from_field(f,depth+1)).collect::<Result<Vec<_>,_>>()?)
            }else{
                T::Struct(fields.iter().map(|f|Ok(nested::Field{name:f.name().clone(),ty:from_field(f,depth+1)?})).collect::<Result<Vec<_>,ArrowError>>()?)
            }
        }
        DataType::Union(fields,_)=>{
            if fields.len()>128{return Err(invalid("Arrow union field limit"));}
            let mut members=Vec::new();let mut null_arm=false;
            for (_,f) in fields.iter(){
                if is_null_arm(f){if null_arm{return Err(invalid("duplicate union null arm"));}null_arm=true;continue;}
                members.push(nested::Field{name:f.name().clone(),ty:from_field(f,depth+1)?});
            }
            T::Union(members)
        }
        DataType::Map(entries,_)=>{
            let DataType::Struct(fields)=entries.data_type()else{return Err(invalid("invalid map entries"));};
            if fields.len()!=2||entries.is_nullable()||fields[0].is_nullable(){return Err(invalid("invalid Arrow map field schema"));}
            T::Map(Box::new(from_field(&fields[0],depth+1)?),Box::new(from_field(&fields[1],depth+1)?))
        }
        DataType::List(child)|DataType::LargeList(child)|DataType::ListView(child)|DataType::LargeListView(child)=>T::List(Box::new(from_field(child,depth+1)?)),
        DataType::FixedSizeList(child,n)=>T::Array(Box::new(from_field(child,depth+1)?),u32::try_from(*n).map_err(|_|invalid("fixed list width"))?),
        _=>T::Scalar(super::logical_type_at(f,depth+1)?),
    };
    ty.validate().map_err(nested_error)?;
    Ok(ty)
}
pub(super) fn logical_type(f:&Field,depth:usize)->Result<LogicalType,ArrowError>{
    nested::catalog_type(&from_field(f,depth)?).map_err(nested_error)
}
fn scalar_to_value(t:LogicalType,v:&V)->Result<Value,ArrowError>{
    Ok(match v{
        V::Null=>Value::Null,
        V::Integer(n) if t.unsigned()=>Value::Unsigned(u128::try_from(*n).map_err(|_|mismatch())?),
        V::Integer(n)=>Value::Integer(*n),V::Boolean(b)=>Value::Boolean(*b),
        V::Text(s)=>Value::Text(Arc::from(s.as_str())),V::Blob(b)=>Value::Blob(Arc::from(b.as_slice())),
        V::FloatKey(k) if t==LogicalType::Float=>Value::float(crate::numeric::float_from_key(*k) as f64),
        V::FloatKey(k) if t==LogicalType::Double=>Value::float(crate::numeric::double_from_key(*k)),
        V::Decimal(n)=>{let LogicalType::Decimal(d)=t else{return Err(mismatch());};
            Value::Decimal(crate::numeric::Decimal::from_scaled(d,*n).map_err(|_|mismatch())?)}
        _=>return Err(mismatch()),
    })
}
fn scalar_from_value(t:LogicalType,v:Value)->Result<V,ArrowError>{
    Ok(match v{
        Value::Null=>V::Null,Value::Integer(n)=>V::Integer(n),
        Value::Unsigned(n)|Value::Count(n)=>V::Integer(i128::try_from(n).map_err(|_|mismatch())?),
        Value::Boolean(b)=>V::Boolean(b),Value::Text(s)=>V::Text(s.to_string()),Value::Blob(b)=>V::Blob(b.to_vec()),
        Value::Float(k) if t==LogicalType::Float=>V::FloatKey(crate::numeric::float_key(crate::numeric::double_from_key(k) as f32)),
        Value::Float(k) if t==LogicalType::Double=>V::FloatKey(k),
        Value::Decimal(d)=>V::Decimal(d.coefficient()),_=>return Err(mismatch()),
    })
}
fn charge(left:&mut usize,n:usize)->Result<(),ArrowError>{
    *left=left.checked_sub(n).ok_or_else(||invalid("Arrow nested cell limit"))?;Ok(())
}
fn product_array(fields:Fields,types:&[&T],values:&[V],left:&mut usize)->Result<ArrayRef,ArrowError>{
    let mut children=Vec::with_capacity(types.len());
    for (j,t) in types.iter().enumerate(){
        let column=values.iter().map(|v|match v{
            V::Null=>Ok(V::Null),V::Struct(items) if items.len()==types.len()=>Ok(items[j].clone()),_=>Err(mismatch())
        }).collect::<Result<Vec<_>,_>>()?;
        children.push(encode(t,&column,left)?);
    }
    Ok(Arc::new(StructArray::try_new(fields,children,Some(NullBuffer::from(values.iter().map(|v|*v!=V::Null).collect::<Vec<_>>())))?))
}
fn encode(t:&T,values:&[V],left:&mut usize)->Result<ArrayRef,ArrowError>{
    charge(left,values.len())?;
    let result:ArrayRef=match t{
        T::Scalar(t)=>super::array(*t,&values.iter().map(|v|scalar_to_value(*t,v)).collect::<Result<Vec<_>,_>>()?)?,
        T::Struct(fields)=>product_array(fields_for(fields)?,&fields.iter().map(|f|&f.ty).collect::<Vec<_>>(),values,left)?,
        T::Tuple(types)=>{
            let f=structural_field("",t,true)?;
            let DataType::Struct(fields)=f.data_type()else{return Err(mismatch());};
            product_array(fields.clone(),&types.iter().collect::<Vec<_>>(),values,left)?
        }
        T::Json=>{
            let strings=values.iter().map(|v|match v{V::Null=>Ok(Value::Null),V::Json(s)=>Ok(Value::Text(Arc::from(s.as_str()))),_=>Err(mismatch())}).collect::<Result<Vec<_>,_>>()?;
            super::array(LogicalType::Varchar,&strings)?
        }
        T::Enum(labels)=>{
            let keys=values.iter().map(|v|match v{V::Null=>Ok(None),V::Enum(n) if (*n as usize)<labels.len()=>Ok(Some(*n)),_=>Err(mismatch())}).collect::<Result<Vec<_>,_>>()?;
            let strings=Arc::new(StringArray::from(labels.iter().map(String::as_str).collect::<Vec<_>>()));
            Arc::new(DictionaryArray::<arrow_array::types::UInt16Type>::try_new(UInt16Array::from(keys),strings)?)
        }
        T::Union(fields) if fields.len()>UNION_GROUP_SIZE=>{
            let grouped=T::Union(union_groups(fields));
            let grouped_values=values.iter().map(|v|match v{
                V::Null=>Ok(V::Null),
                V::Union(tag,payload) if (*tag as usize)<fields.len()=>{
                    let group=(*tag as usize)/UNION_GROUP_SIZE;
                    let local=(*tag as usize)%UNION_GROUP_SIZE;
                    Ok(V::Union(group as u8,Box::new(V::Union(local as u8,payload.clone()))))
                }
                _=>Err(mismatch()),
            }).collect::<Result<Vec<_>,ArrowError>>()?;
            encode(&grouped,&grouped_values,left)?
        }
        T::Union(fields)=>{
            let layout=union_fields(fields)?;
            let mut buffers=vec![Vec::<V>::new();fields.len()];
            let mut ids=Vec::with_capacity(values.len());let mut offsets=Vec::with_capacity(values.len());let mut nulls=0usize;
            for v in values{
                let (id,offset)=match v{
                    V::Null=>{let i=nulls;nulls+=1;(fields.len(),i)},
                    V::Union(tag,value)=>{
                        let id=*tag as usize;let b=buffers.get_mut(id).ok_or_else(mismatch)?;
                        let i=b.len();b.push((**value).clone());(id,i)
                    },_=>return Err(mismatch()),
                };
                ids.push(id as i8);offsets.push(i32::try_from(offset).map_err(|_|invalid("union offset overflow"))?);
            }
            let mut arrays=fields.iter().zip(buffers).map(|(f,b)|encode(&f.ty,&b,left)).collect::<Result<Vec<_>,_>>()?;
            charge(left,nulls)?;arrays.push(Arc::new(NullArray::new(nulls)));
            Arc::new(UnionArray::try_new(layout,ScalarBuffer::from(ids),Some(ScalarBuffer::from(offsets)),arrays)?)
        }
        T::List(child)|T::Array(child,_)=>{
            let fixed=if let T::Array(_,n)=t{Some(*n as usize)}else{None};
            let mut flat=Vec::new();let mut offsets=vec![0i32];let mut valid=Vec::with_capacity(values.len());
            for v in values{
                let items=match v{
                    V::Null=>{valid.push(false);None},
                    V::Sequence(items)=>{valid.push(true);Some(items.as_slice())},_=>return Err(mismatch())
                };
                let n=items.map_or(fixed.unwrap_or(0),|v|v.len());
                if n>nested::MAX_ELEMENTS||fixed.is_some_and(|x|x!=n)||n>left.saturating_sub(flat.len()){return Err(invalid("Arrow nested list limit"));}
                if let Some(items)=items{flat.extend_from_slice(items);}else{flat.resize(flat.len()+n,V::Null);}
                offsets.push(i32::try_from(flat.len()).map_err(|_|invalid("Arrow nested offset overflow"))?);
            }
            let f=Arc::new(structural_field("item",child,true)?);let array=encode(child,&flat,left)?;
            let nulls=Some(NullBuffer::from(valid));
            if let Some(n)=fixed{Arc::new(FixedSizeListArray::try_new(f,n as i32,array,nulls)?)}else{
                Arc::new(ListArray::try_new(f,OffsetBuffer::new(ScalarBuffer::from(offsets)),array,nulls)?)
            }
        }
        T::Map(k,v)=>{
            let mut keys=Vec::new();let mut vals=Vec::new();let mut offsets=vec![0i32];let mut valid=Vec::with_capacity(values.len());
            for item in values{
                match item{
                    V::Null=>valid.push(false),
                    V::Map(entries)=>{
                        if entries.len()>nested::MAX_ELEMENTS||entries.len()>left.saturating_sub(keys.len().saturating_mul(2))/2{return Err(invalid("Arrow nested map limit"));}
                        valid.push(true);
                        for (a,b) in entries{if *a==V::Null{return Err(invalid("NULL map key"));}keys.push(a.clone());vals.push(b.clone());}
                    }
                    _=>return Err(mismatch()),
                }
                offsets.push(i32::try_from(keys.len()).map_err(|_|invalid("Arrow map offset overflow"))?);
            }
            let fields:Fields=vec![Arc::new(structural_field("key",k,false)?),Arc::new(structural_field("value",v,true)?)].into();
            let entries=StructArray::try_new(fields.clone(),vec![encode(k,&keys,left)?,encode(v,&vals,left)?],None)?;
            let f=Arc::new(Field::new("entries",DataType::Struct(fields),false));
            Arc::new(MapArray::try_new(f,OffsetBuffer::new(ScalarBuffer::from(offsets)),entries,Some(NullBuffer::from(valid)),false)?)
        }
    };
    Ok(result)
}
pub(super) fn array(ty:LogicalType,values:&[Value])->Result<ArrayRef,ArrowError>{
    let schema=nested::catalog_schema(ty).map_err(nested_error)?;
    let mut decoded=Vec::with_capacity(values.len());
    for v in values{
        decoded.push(match v{
            Value::Null=>V::Null,
            Value::Nested(s,b) if ty==LogicalType::Nested(s)=>schema.decode_value(b).map_err(nested_error)?,
            Value::Map(k,v,b) if ty==LogicalType::Map(*k,*v)=>schema.decode_value(b).map_err(nested_error)?,
            _=>return Err(mismatch()),
        });
    }
    encode(&schema,&decoded,&mut MAX_CELLS.clone())
}
fn decode(t:&T,a:&dyn Array,i:usize,left:&mut usize)->Result<V,ArrowError>{
    charge(left,1)?;
    if i>=a.len(){return Err(invalid("Arrow child index out of bounds"));}
    if matches!(a.data_type(),DataType::RunEndEncoded(..)){
        let (values,p)=super::run_value(a,i)?;
        return decode(t,values,p,left);
    }
    if a.is_null(i){return Ok(V::Null);}
    if let DataType::Dictionary(keys,_)=a.data_type(){
        macro_rules! dict {($t:ty)=>{{
            let d=down::<DictionaryArray<$t>>(a)?;
            let index=usize::try_from(d.keys().value(i)).map_err(|_|invalid("invalid dictionary key"))?;
            decode(t,d.values().as_ref(),index,left)
        }};}
        use arrow_array::types::*;
        return match keys.as_ref(){
            DataType::Int8=>dict!(Int8Type),DataType::Int16=>dict!(Int16Type),DataType::Int32=>dict!(Int32Type),DataType::Int64=>dict!(Int64Type),
            DataType::UInt8=>dict!(UInt8Type),DataType::UInt16=>dict!(UInt16Type),DataType::UInt32=>dict!(UInt32Type),DataType::UInt64=>dict!(UInt64Type),
            _=>Err(invalid("invalid dictionary key type")),
        };
    }
    Ok(match t{
        T::Scalar(t)=>scalar_from_value(*t,super::value(a,*t,i)?)?,
        T::Json=>{let Value::Text(s)=super::value(a,LogicalType::Varchar,i)?else{return Err(mismatch());};V::Json(s.to_string())}
        T::Enum(labels)=>{
            let Value::Text(s)=super::value(a,LogicalType::Varchar,i)?else{return Err(mismatch());};
            let index=labels.iter().position(|v|v==s.as_ref()).ok_or_else(||invalid("unknown Arrow enum label"))?;
            V::Enum(u16::try_from(index).map_err(|_|mismatch())?)
        }
        T::Struct(fields)=>{
            let a=down::<StructArray>(a)?;
            if a.num_columns()!=fields.len(){return Err(mismatch());}
            V::Struct(fields.iter().enumerate().map(|(j,f)|decode(&f.ty,a.column(j).as_ref(),i,left)).collect::<Result<Vec<_>,_>>()?)
        }
        T::Tuple(types)=>{
            let a=down::<StructArray>(a)?;
            if a.num_columns()!=types.len(){return Err(mismatch());}
            V::Struct(types.iter().enumerate().map(|(j,t)|decode(t,a.column(j).as_ref(),i,left)).collect::<Result<Vec<_>,_>>()?)
        }
        T::Union(members) if members.len()>UNION_GROUP_SIZE && structural_field("",t,true)?.data_type()==a.data_type()=>{
            let grouped=T::Union(union_groups(members));
            match decode(&grouped,a,i,left)?{
                V::Null=>V::Null,
                V::Union(group,inner)=>{
                    let V::Union(local,payload)=*inner else{return Err(mismatch());};
                    let tag=usize::from(group)*UNION_GROUP_SIZE+usize::from(local);
                    if tag>=members.len(){return Err(mismatch());}
                    V::Union(u8::try_from(tag).map_err(|_|mismatch())?,payload)
                }
                _=>return Err(mismatch()),
            }
        }
        T::Union(members)=>{
            let a=down::<UnionArray>(a)?;
            let DataType::Union(fields,_)=a.data_type()else{return Err(mismatch());};
            let id=a.type_id(i);let mut ordinal=0usize;let mut selected=None;
            for (tag,f) in fields.iter(){
                if is_null_arm(f){if tag==id{return Ok(V::Null);}continue;}
                if tag==id{selected=Some(ordinal);break;}ordinal+=1;
            }
            let ordinal=selected.ok_or_else(mismatch)?;
            let field=members.get(ordinal).ok_or_else(mismatch)?;
            V::Union(u8::try_from(ordinal).map_err(|_|mismatch())?,Box::new(decode(&field.ty,a.child(id).as_ref(),a.value_offset(i),left)?))
        }
        T::List(child)|T::Array(child,_)=>{
            let items=match a.data_type(){
                DataType::List(_)=>down::<ListArray>(a)?.value(i),DataType::LargeList(_)=>down::<LargeListArray>(a)?.value(i),
                DataType::ListView(_)=>down::<ListViewArray>(a)?.value(i),DataType::LargeListView(_)=>down::<LargeListViewArray>(a)?.value(i),
                DataType::FixedSizeList(..)=>down::<FixedSizeListArray>(a)?.value(i),_=>return Err(mismatch())
            };
            if items.len()>nested::MAX_ELEMENTS||items.len()>*left{return Err(invalid("Arrow nested list limit"));}
            V::Sequence((0..items.len()).map(|i|decode(child,items.as_ref(),i,left)).collect::<Result<Vec<_>,_>>()?)
        }
        T::Map(k,v)=>{
            let items=down::<MapArray>(a)?.value(i);
            if items.num_columns()!=2||items.len()>nested::MAX_ELEMENTS||items.len()>*left/2{return Err(invalid("Arrow nested map limit"));}
            V::Map((0..items.len()).map(|i|{
                if items.is_null(i){return Err(invalid("NULL map entry"));}
                Ok((decode(k,items.column(0).as_ref(),i,left)?,decode(v,items.column(1).as_ref(),i,left)?))
            }).collect::<Result<Vec<_>,ArrowError>>()?)
        }
    })
}
pub(super) fn value(a:&dyn Array,ty:LogicalType,i:usize)->Result<Value,ArrowError>{
    let schema=nested::catalog_schema(ty).map_err(nested_error)?;
    let mut left=nested::MAX_VALUE_NODES;
    let v=decode(&schema,a,i,&mut left)?;
    if v==V::Null{return Ok(Value::Null);}
    let bytes:Arc<[u8]>=schema.encode_value(&v).map_err(nested_error)?.into();
    Ok(match ty{
        LogicalType::Nested(s)=>Value::Nested(s,bytes),
        LogicalType::Map(k,v)=>Value::Map(k,v,bytes),
        _=>return Err(mismatch()),
    })
}

#[cfg(test)]
mod tests{
    use super::*;
    fn scalar(t:LogicalType)->T{T::Scalar(t)}
    fn member(name:&str,ty:T)->nested::Field{nested::Field{name:name.into(),ty}}
    fn roundtrip(t:T,values:Vec<V>){
        let ty=nested::catalog_type(&t).unwrap();
        let data=values.iter().map(|v|if *v==V::Null{Value::Null}else{
            let b:Arc<[u8]>=t.encode_value(v).unwrap().into();
            match ty{LogicalType::Nested(s)=>Value::Nested(s,b),LogicalType::Map(k,v)=>Value::Map(k,v,b),_=>panic!("test type")}
        }).collect::<Vec<_>>();
        let f=field("v",ty,true).unwrap();let a=array(ty,&data).unwrap();
        assert_eq!(f.data_type(),a.data_type());
        assert_eq!(logical_type(&f,0).unwrap(),ty);
        for (i,v) in data.iter().enumerate(){assert_eq!(&value(a.as_ref(),ty,i).unwrap(),v);}
    }
    #[test]
    fn struct_map_and_recursive_array_preserve_empty_and_null(){
        let t=T::Struct(vec![member("name",scalar(LogicalType::Varchar)),member("items",T::List(Box::new(T::Map(Box::new(scalar(LogicalType::BigInt)),Box::new(T::Array(Box::new(scalar(LogicalType::Integer)),2))))))]);
        roundtrip(t,vec![V::Null,V::Struct(vec![V::Text("x".into()),V::Sequence(vec![V::Map(vec![(V::Integer(1),V::Sequence(vec![V::Integer(7),V::Null]))]),V::Map(vec![]),V::Null])])]);
    }
    #[test]
    fn union_null_is_distinct_from_selected_null_and_enum_domain_is_stable(){
        let t=T::Union(vec![member("code",T::Enum(vec!["z".into(),"a".into(),"unused".into()])),member("json",T::Json)]);
        roundtrip(t,vec![V::Null,V::Union(0,Box::new(V::Null)),V::Union(0,Box::new(V::Enum(1))),V::Union(1,Box::new(V::Json("{\"x\":1}".into())))]);
    }
    #[test]
    fn wide_union_preserves_all_native_tags_and_outer_null(){
        for n in [128usize,254,255]{
            let t=T::Union((0..n).map(|i|member(&format!("v{i}"),scalar(LogicalType::BigInt))).collect());
            let mut values=vec![V::Null];
            for i in 0..n{
                values.push(V::Union(i as u8,Box::new(V::Integer(i as i128))));
                values.push(V::Union(i as u8,Box::new(V::Null)));
            }
            roundtrip(t,values);
        }
    }
    #[test]
    fn native_map_rejects_duplicate_and_null_keys(){
        let t=T::Map(Box::new(scalar(LogicalType::BigInt)),Box::new(scalar(LogicalType::Varchar)));
        let ty=nested::catalog_type(&t).unwrap();
        let a=encode(&t,&[V::Map(vec![(V::Integer(1),V::Text("a".into())),(V::Integer(1),V::Null)])],&mut 100).unwrap();
        assert!(value(a.as_ref(),ty,0).is_err());
    }
}
