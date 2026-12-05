//! Schema-aware ordered storage for recursive nested domains.
//! The existing SQL catalog uses Copy logical types; this independent,
//! owned descriptor is the foundation for extending that catalog.
//! Values are interpreted with their schema, never by dictionary ID.
use crate::{numeric::{self,Decimal,DecimalType},types::LogicalType};
use std::collections::BTreeSet;

pub const MAX_DEPTH:usize=16;
pub const MAX_FIELDS:usize=256;
pub const MAX_SCHEMA_NODES:usize=4096;
pub const MAX_VALUE_NODES:usize=1_048_576;
pub const MAX_ELEMENTS:usize=65_536;
pub const MAX_NAME_BYTES:usize=255;
pub const MAX_ENCODED_BYTES:usize=crate::text::MAX_BYTES;

#[derive(Clone,Debug,PartialEq,Eq)]
pub struct Field{pub name:String,pub ty:NestedType}

#[derive(Clone,Debug,PartialEq,Eq)]
pub enum NestedType{
    Scalar(LogicalType),
    Struct(Vec<Field>),
    Union(Vec<Field>),
    Enum(Vec<String>),
    Json,
    /// Unnamed ordered product; unlike STRUCT, field names do not exist.
    Tuple(Vec<NestedType>),
    List(Box<NestedType>),
    Array(Box<NestedType>,u32),
    Map(Box<NestedType>,Box<NestedType>),
}

#[derive(Clone,Debug,PartialEq,Eq)]
pub enum NestedValue{
    Null,
    Integer(i128),
    Boolean(bool),
    Text(String),
    Blob(Vec<u8>),
    /// Canonical native ordered coordinate in the declared precision.
    FloatKey(i64),
    /// Exact coefficient at the declared DECIMAL scale.
    Decimal(i128),
    Struct(Vec<NestedValue>),
    Union(u8,Box<NestedValue>),
    Enum(u16),
    Json(String),
    Sequence(Vec<NestedValue>),
    Map(Vec<(NestedValue,NestedValue)>),
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum NestedError{
    InvalidSchema,DuplicateField,UnknownField,TypeMismatch,
    DimensionMismatch,InvalidEncoding,Limit,NullKey,DuplicateKey,
}

fn integer(t:LogicalType)->bool{
    t.signed()||t.unsigned()||t==LogicalType::HugeInt
}
fn supported(t:LogicalType)->bool{
    integer(t)||t.is_float()||t.is_decimal()||
        matches!(t,LogicalType::Boolean|LogicalType::Varchar|LogicalType::Blob)
}
fn tick(nodes:&mut usize,max:usize)->Result<(),NestedError>{
    if *nodes>=max{return Err(NestedError::Limit);}
    *nodes+=1;Ok(())
}
fn append(out:&mut Vec<u8>,b:&[u8])->Result<(),NestedError>{
    if b.len()>MAX_ENCODED_BYTES.saturating_sub(out.len()){return Err(NestedError::Limit);}
    out.extend_from_slice(b);Ok(())
}
fn byte(out:&mut Vec<u8>,b:u8)->Result<(),NestedError>{append(out,&[b])}

impl NestedType{
    pub fn validate(&self)->Result<(),NestedError>{self.validate_at(1,&mut 0)}
    fn validate_at(&self,depth:usize,nodes:&mut usize)->Result<(),NestedError>{
        if depth>MAX_DEPTH{return Err(NestedError::Limit);}
        tick(nodes,MAX_SCHEMA_NODES)?;
        match self{
            Self::Scalar(t)=>if !supported(*t){return Err(NestedError::InvalidSchema);},
            Self::Struct(fields)|Self::Union(fields)=>{
                if matches!(self,Self::Union(_))&&fields.len()>255{return Err(NestedError::Limit);}
                if fields.is_empty(){return Err(NestedError::InvalidSchema);}
                if fields.len()>MAX_FIELDS{return Err(NestedError::Limit);}
                let mut names=BTreeSet::new();
                for f in fields{
                    if f.name.is_empty()||f.name.contains('\0'){return Err(NestedError::InvalidSchema);}
                    if f.name.len()>MAX_NAME_BYTES{return Err(NestedError::Limit);}
                    if !names.insert(f.name.to_ascii_lowercase()){return Err(NestedError::DuplicateField);}
                    f.ty.validate_at(depth+1,nodes)?;
                }
            }
            Self::Json=>{},
            Self::Enum(labels)=>{
                if labels.is_empty(){return Err(NestedError::InvalidSchema);}
                if labels.len()>MAX_ELEMENTS{return Err(NestedError::Limit);}
                let mut seen=BTreeSet::new();
                let mut bytes=0usize;
                for label in labels{
                    bytes=bytes.checked_add(label.len()).and_then(|n|n.checked_add(4)).ok_or(NestedError::Limit)?;
                    if bytes>MAX_ENCODED_BYTES{return Err(NestedError::Limit);}
                    if !seen.insert(label){return Err(NestedError::DuplicateField);}
                }
            }
            Self::Tuple(children)=>{
                if children.len()>MAX_FIELDS{return Err(NestedError::Limit);}
                for child in children{child.validate_at(depth+1,nodes)?;}
            }
            Self::List(t)=>t.validate_at(depth+1,nodes)?,
            Self::Map(k,v)=>{k.validate_at(depth+1,nodes)?;v.validate_at(depth+1,nodes)?;}
            Self::Array(t,n)=>{
                if *n==0{return Err(NestedError::InvalidSchema);}
                if *n as usize>MAX_ELEMENTS{return Err(NestedError::Limit);}
                t.validate_at(depth+1,nodes)?;
            }
        }
        Ok(())
    }
    pub fn field(&self,name:&str)->Result<(usize,&NestedType),NestedError>{
        let Self::Struct(fields)=self else{return Err(NestedError::TypeMismatch);};
        fields.iter().enumerate().find(|(_,f)|f.name.eq_ignore_ascii_case(name))
            .map(|(i,f)|(i,&f.ty)).ok_or(NestedError::UnknownField)
    }
    /// Versioned canonical schema bytes. Field order and spelling survive
    /// reconstruction; duplicate case-insensitive names are rejected.
    pub fn encode_schema(&self)->Result<Vec<u8>,NestedError>{
        self.validate()?;
        let mut out=vec![1];
        self.write_schema(&mut out)?;
        Ok(out)
    }
    fn write_schema(&self,out:&mut Vec<u8>)->Result<(),NestedError>{
        match self{
            Self::Scalar(t)=>{
                byte(out,0)?;byte(out,t.tag())?;
                if let LogicalType::Decimal(d)=t{append(out,&[d.width(),d.scale()])?;}
            }
            Self::Struct(fields)|Self::Union(fields)=>{
                byte(out,if matches!(self,Self::Union(_)){6}else{1})?;append(out,&(fields.len() as u16).to_be_bytes())?;
                for f in fields{
                    byte(out,f.name.len() as u8)?;append(out,f.name.as_bytes())?;
                    f.ty.write_schema(out)?;
                }
            }
            Self::Json=>byte(out,8)?,
            Self::Enum(labels)=>{
                byte(out,7)?;append(out,&(labels.len() as u32).to_be_bytes())?;
                for label in labels{
                    append(out,&(label.len() as u32).to_be_bytes())?;
                    append(out,label.as_bytes())?;
                }
            }
            Self::Tuple(children)=>{
                byte(out,5)?;append(out,&(children.len() as u16).to_be_bytes())?;
                for child in children{child.write_schema(out)?;}
            }
            Self::List(t)=>{byte(out,2)?;t.write_schema(out)?;}
            Self::Array(t,n)=>{byte(out,3)?;append(out,&n.to_be_bytes())?;t.write_schema(out)?;}
            Self::Map(k,v)=>{byte(out,4)?;k.write_schema(out)?;v.write_schema(out)?;}
        }
        Ok(())
    }
    pub fn decode_schema(bytes:&[u8])->Result<Self,NestedError>{
        let mut r=Reader::new(bytes)?;
        if r.byte()?!=1{return Err(NestedError::InvalidEncoding);}
        let result=Self::read_schema(&mut r,1,&mut 0)?;
        r.finish()?;result.validate()?;Ok(result)
    }
    fn read_schema(r:&mut Reader<'_>,depth:usize,nodes:&mut usize)->Result<Self,NestedError>{
        if depth>MAX_DEPTH{return Err(NestedError::Limit);}
        tick(nodes,MAX_SCHEMA_NODES)?;
        let tag=r.byte()?;
        Ok(match tag{
            0=>{
                let tag=r.byte()?;
                let t=if tag==14{
                    let width=r.byte()?;let scale=r.byte()?;
                    LogicalType::Decimal(DecimalType::new(width,scale).map_err(|_|NestedError::InvalidSchema)?)
                }else{LogicalType::from_tag(tag).ok_or(NestedError::InvalidSchema)?};
                if !supported(t){return Err(NestedError::InvalidSchema);}
                Self::Scalar(t)
            }
            1|6=>{
                let n=u16::from_be_bytes(r.fixed()?) as usize;
                if tag==6&&n>255{return Err(NestedError::Limit);}
                if n==0{return Err(NestedError::InvalidSchema);}
                if n>MAX_FIELDS{return Err(NestedError::Limit);}
                let mut fields=Vec::with_capacity(n);
                for _ in 0..n{
                    let size=r.byte()? as usize;
                    let name=std::str::from_utf8(r.take(size)?).map_err(|_|NestedError::InvalidEncoding)?.to_owned();
                    let ty=Self::read_schema(r,depth+1,nodes)?;
                    fields.push(Field{name,ty});
                }
                if tag==6{Self::Union(fields)}else{Self::Struct(fields)}
            }
            8=>Self::Json,
            7=>{
                let n=u32::from_be_bytes(r.fixed()?) as usize;
                if n==0{return Err(NestedError::InvalidSchema);}
                if n>MAX_ELEMENTS{return Err(NestedError::Limit);}
                let mut labels=Vec::with_capacity(n);
                for _ in 0..n{
                    let len=u32::from_be_bytes(r.fixed()?) as usize;
                    labels.push(std::str::from_utf8(r.take(len)?).map_err(|_|NestedError::InvalidEncoding)?.to_owned());
                }
                Self::Enum(labels)
            }
            5=>{
                let n=u16::from_be_bytes(r.fixed()?) as usize;
                if n>MAX_FIELDS{return Err(NestedError::Limit);}
                let mut children=Vec::with_capacity(n);
                for _ in 0..n{children.push(Self::read_schema(r,depth+1,nodes)?);}
                Self::Tuple(children)
            }
            2=>Self::List(Box::new(Self::read_schema(r,depth+1,nodes)?)),
            4=>Self::Map(Box::new(Self::read_schema(r,depth+1,nodes)?),Box::new(Self::read_schema(r,depth+1,nodes)?)),
            3=>{
                let n=u32::from_be_bytes(r.fixed()?);
                if n==0{return Err(NestedError::InvalidSchema);}
                if n as usize>MAX_ELEMENTS{return Err(NestedError::Limit);}
                Self::Array(Box::new(Self::read_schema(r,depth+1,nodes)?),n)
            }
            _=>return Err(NestedError::InvalidEncoding),
        })
    }

    /// The encoding is lexicographically ordered for values of the
    /// same schema: end=0, non-NULL=1, NULL=2. Signed integers use a
    /// sign-bit transform, and variable bytes use zero escaping.
    pub fn encode_value(&self,value:&NestedValue)->Result<Vec<u8>,NestedError>{
        self.validate()?;
        let mut out=Vec::new();
        self.write_value(value,&mut out,&mut 0)?;
        Ok(out)
    }
    fn write_value(&self,value:&NestedValue,out:&mut Vec<u8>,nodes:&mut usize)->Result<(),NestedError>{
        tick(nodes,MAX_VALUE_NODES)?;
        if *value==NestedValue::Null{return byte(out,2);}
        byte(out,1)?;
        match (self,value){
            (Self::Scalar(t),NestedValue::Integer(v)) if integer(*t)=>{
                let (lo,hi)=t.logical_bounds().ok_or(NestedError::TypeMismatch)?;
                if *v<lo||*v>hi{return Err(NestedError::TypeMismatch);}
                append(out,&((*v as u128)^(1u128<<127)).to_be_bytes())?;
            }
            (Self::Scalar(LogicalType::Boolean),NestedValue::Boolean(v))=>byte(out,u8::from(*v))?,
            (Self::Scalar(LogicalType::Varchar),NestedValue::Text(v))=>escape_bytes(out,v.as_bytes())?,
            (Self::Scalar(LogicalType::Blob),NestedValue::Blob(v))=>escape_bytes(out,v)?,
            (Self::Scalar(t),NestedValue::FloatKey(v)) if t.is_float()=>{
                if !numeric::canonical_key(*t,*v){return Err(NestedError::TypeMismatch);}
                if *t==LogicalType::Float{append(out,&((*v as i32 as u32)^(1u32<<31)).to_be_bytes())?;}
                else{append(out,&((*v as u64)^(1u64<<63)).to_be_bytes())?;}
            }
            (Self::Scalar(LogicalType::Decimal(d)),NestedValue::Decimal(v))=>{
                Decimal::from_scaled(*d,*v).map_err(|_|NestedError::TypeMismatch)?;
                if d.physical_lanes()==1{append(out,&((*v as i64 as u64)^(1u64<<63)).to_be_bytes())?;}
                else{append(out,&((*v as u128)^(1u128<<127)).to_be_bytes())?;}
            }
            (Self::Map(key,value),NestedValue::Map(entries))=>{
                if entries.len()>MAX_ELEMENTS{return Err(NestedError::Limit);}
                // Preserve insertion order, but check equality on canonical
                // typed key bytes rather than presentation strings.
                let mut seen=BTreeSet::<Vec<u8>>::new();
                for (k,v) in entries{
                    if *k==NestedValue::Null{return Err(NestedError::NullKey);}
                    let start=out.len();
                    key.write_value(k,out,nodes)?;
                    if !seen.insert(out[start..].to_vec()){return Err(NestedError::DuplicateKey);}
                    value.write_value(v,out,nodes)?;
                }
                byte(out,0)?;
            }
            (Self::Json,NestedValue::Json(v))=>{
                crate::json::parse(v).map_err(|_|NestedError::InvalidEncoding)?;
                escape_bytes(out,v.as_bytes())?;
            }
            (Self::Enum(labels),NestedValue::Enum(index))=>{
                if (*index as usize)>=labels.len(){return Err(NestedError::TypeMismatch);}
                if labels.len()<=256{byte(out,*index as u8)?;}
                else{append(out,&index.to_be_bytes())?;}
            }
            (Self::Union(fields),NestedValue::Union(tag,value))=>{
                let field=fields.get(*tag as usize).ok_or(NestedError::TypeMismatch)?;
                byte(out,*tag)?;
                field.ty.write_value(value,out,nodes)?;
            }
            (Self::Tuple(children),NestedValue::Struct(values))=>{
                if children.len()!=values.len(){return Err(NestedError::DimensionMismatch);}
                for (child,v) in children.iter().zip(values){child.write_value(v,out,nodes)?;}
            }
            (Self::Struct(fields),NestedValue::Struct(values))=>{
                if fields.len()!=values.len(){return Err(NestedError::DimensionMismatch);}
                for (f,v) in fields.iter().zip(values){f.ty.write_value(v,out,nodes)?;}
            }
            (Self::List(t),NestedValue::Sequence(values))|
            (Self::Array(t,_),NestedValue::Sequence(values))=>{
                if values.len()>MAX_ELEMENTS{return Err(NestedError::Limit);}
                if let Self::Array(_,n)=self{
                    if values.len()!=*n as usize{return Err(NestedError::DimensionMismatch);}
                }
                for v in values{t.write_value(v,out,nodes)?;}
                byte(out,0)?;
            }
            _=>return Err(NestedError::TypeMismatch),
        }
        Ok(())
    }
    pub fn decode_value(&self,bytes:&[u8])->Result<NestedValue,NestedError>{
        self.validate()?;
        let mut r=Reader::new(bytes)?;
        let value=self.read_value(&mut r,&mut 0)?;
        r.finish()?;Ok(value)
    }
    fn read_value(&self,r:&mut Reader<'_>,nodes:&mut usize)->Result<NestedValue,NestedError>{
        tick(nodes,MAX_VALUE_NODES)?;
        match r.byte()?{2=>return Ok(NestedValue::Null),1=>{},_=>return Err(NestedError::InvalidEncoding)}
        Ok(match self{
            Self::Scalar(t) if integer(*t)=>{
                let v=(u128::from_be_bytes(r.fixed()?)^(1u128<<127)) as i128;
                let (lo,hi)=t.logical_bounds().ok_or(NestedError::InvalidSchema)?;
                if v<lo||v>hi{return Err(NestedError::InvalidEncoding);}
                NestedValue::Integer(v)
            }
            Self::Scalar(LogicalType::Boolean)=>match r.byte()?{
                0=>NestedValue::Boolean(false),1=>NestedValue::Boolean(true),_=>return Err(NestedError::InvalidEncoding),
            },
            Self::Scalar(LogicalType::Varchar)=>NestedValue::Text(String::from_utf8(r.escaped()?).map_err(|_|NestedError::InvalidEncoding)?),
            Self::Scalar(LogicalType::Blob)=>NestedValue::Blob(r.escaped()?),
            Self::Scalar(t) if t.is_float()=>{
                let k=if *t==LogicalType::Float{(u32::from_be_bytes(r.fixed()?)^(1u32<<31))as i32 as i64}
                    else{(u64::from_be_bytes(r.fixed()?)^(1u64<<63))as i64};
                if !numeric::canonical_key(*t,k){return Err(NestedError::InvalidEncoding);}
                NestedValue::FloatKey(k)
            }
            Self::Scalar(LogicalType::Decimal(d))=>{
                let v=if d.physical_lanes()==1{((u64::from_be_bytes(r.fixed()?)^(1u64<<63))as i64)as i128}
                    else{(u128::from_be_bytes(r.fixed()?)^(1u128<<127))as i128};
                Decimal::from_scaled(*d,v).map_err(|_|NestedError::InvalidEncoding)?;
                NestedValue::Decimal(v)
            }
            Self::Json=>{
                let v=String::from_utf8(r.escaped()?).map_err(|_|NestedError::InvalidEncoding)?;
                crate::json::parse(&v).map_err(|_|NestedError::InvalidEncoding)?;
                NestedValue::Json(v)
            }
            Self::Enum(labels)=>{
                let index=if labels.len()<=256{u16::from(r.byte()?)}else{u16::from_be_bytes(r.fixed()?)};
                if index as usize>=labels.len(){return Err(NestedError::InvalidEncoding);}
                NestedValue::Enum(index)
            }
            Self::Union(fields)=>{
                let tag=r.byte()?;
                let field=fields.get(tag as usize).ok_or(NestedError::InvalidEncoding)?;
                NestedValue::Union(tag,Box::new(field.ty.read_value(r,nodes)?))
            }
            Self::Struct(fields)=>{
                let mut v=Vec::with_capacity(fields.len());
                for f in fields{v.push(f.ty.read_value(r,nodes)?);}
                NestedValue::Struct(v)
            }
            Self::Tuple(children)=>{
                let mut values=Vec::with_capacity(children.len());
                for child in children{values.push(child.read_value(r,nodes)?);}
                NestedValue::Struct(values)
            }
            Self::Map(key,value)=>{
                let mut entries=Vec::new();
                let mut seen=BTreeSet::<&[u8]>::new();
                loop{
                    if r.peek()?==0{r.byte()?;break;}
                    if entries.len()>=MAX_ELEMENTS{return Err(NestedError::Limit);}
                    let start=r.at;
                    let k=key.read_value(r,nodes)?;
                    if k==NestedValue::Null{return Err(NestedError::NullKey);}
                    if !seen.insert(&r.bytes[start..r.at]){return Err(NestedError::DuplicateKey);}
                    let v=value.read_value(r,nodes)?;
                    entries.push((k,v));
                }
                NestedValue::Map(entries)
            }
            Self::List(t)|Self::Array(t,_)=>{
                let mut v=Vec::new();
                loop{
                    if r.peek()?==0{r.byte()?;break;}
                    if v.len()>=MAX_ELEMENTS{return Err(NestedError::Limit);}
                    if let Self::Array(_,n)=self{
                        if v.len()>=*n as usize{return Err(NestedError::DimensionMismatch);}
                    }
                    v.push(t.read_value(r,nodes)?);
                }
                if let Self::Array(_,n)=self{
                    if v.len()!=*n as usize{return Err(NestedError::DimensionMismatch);}
                }
                NestedValue::Sequence(v)
            }
            _=>return Err(NestedError::InvalidSchema),
        })
    }
    /// MAP construction from parallel sequences, preserving entry order.
    /// The caller can distinguish NULL maps from empty maps.
    pub fn map_from_sequences(&self,keys:&NestedValue,values:&NestedValue)->Result<NestedValue,NestedError>{
        if !matches!(self,Self::Map(..)){return Err(NestedError::TypeMismatch);}
        self.validate()?;
        if *keys==NestedValue::Null||*values==NestedValue::Null{return Ok(NestedValue::Null);}
        let (NestedValue::Sequence(keys),NestedValue::Sequence(values))=(keys,values)else{return Err(NestedError::TypeMismatch);};
        if keys.len()!=values.len(){return Err(NestedError::DimensionMismatch);}
        if keys.len()>MAX_ELEMENTS{return Err(NestedError::Limit);}
        let map=NestedValue::Map(keys.iter().cloned().zip(values.iter().cloned()).collect());
        self.encode_value(&map)?;
        Ok(map)
    }
    /// Missing key => None; present key with a NULL value => Some(Null).
    /// A NULL map or lookup key also yields None. Validate the entire
    /// value, including any entries following a successful lookup.
    pub fn map_lookup(&self,bytes:&[u8],needle:&NestedValue)->Result<Option<NestedValue>,NestedError>{
        let Self::Map(key,value)=self else{return Err(NestedError::TypeMismatch);};
        let cells=map_cells(self,bytes)?;
        if *needle==NestedValue::Null{return Ok(None);}
        let target=key.encode_value(needle)?;
        let Some(cells)=cells else{return Ok(None);};
        cells.into_iter().find(|(k,_)|*k==target.as_slice())
            .map(|(_,v)|value.decode_value(v)).transpose()
    }
    pub fn map_keys(&self,bytes:&[u8])->Result<NestedValue,NestedError>{
        let Self::Map(key,_)=self else{return Err(NestedError::TypeMismatch);};
        let Some(cells)=map_cells(self,bytes)? else{return Ok(NestedValue::Null);};
        cells.into_iter().map(|(k,_)|key.decode_value(k)).collect::<Result<Vec<_>,_>>().map(NestedValue::Sequence)
    }
    pub fn map_values(&self,bytes:&[u8])->Result<NestedValue,NestedError>{
        let Self::Map(_,value)=self else{return Err(NestedError::TypeMismatch);};
        let Some(cells)=map_cells(self,bytes)? else{return Ok(NestedValue::Null);};
        cells.into_iter().map(|(_,v)|value.decode_value(v)).collect::<Result<Vec<_>,_>>().map(NestedValue::Sequence)
    }
    /// Typed field extraction. A NULL struct produces a NULL field.
    /// Full validation is intentional; a later SQL integration can add
    /// a certified offset index without changing the encoding.
    pub fn field_at(&self,i:usize)->Result<&NestedType,NestedError>{
        match self{
            Self::Struct(fields)=>fields.get(i).map(|f|&f.ty),
            Self::Tuple(children)=>children.get(i),
            _=>return Err(NestedError::TypeMismatch),
        }.ok_or(NestedError::UnknownField)
    }
    pub fn extract_at(&self,bytes:&[u8],i:usize)->Result<NestedValue,NestedError>{
        self.field_at(i)?;
        match self.decode_value(bytes)?{
            NestedValue::Null=>Ok(NestedValue::Null),
            NestedValue::Struct(values)=>values.into_iter().nth(i).ok_or(NestedError::InvalidEncoding),
            _=>Err(NestedError::TypeMismatch),
        }
    }
    pub fn extract_field(&self,bytes:&[u8],name:&str)->Result<NestedValue,NestedError>{
        let (i,_)=self.field(name)?;
        self.extract_at(bytes,i)
    }
}

fn escape_bytes(out:&mut Vec<u8>,v:&[u8])->Result<(),NestedError>{
    for &b in v{byte(out,b)?;if b==0{byte(out,1)?;}}
    append(out,&[0,0])
}
struct Reader<'a>{bytes:&'a[u8],at:usize}
impl<'a> Reader<'a>{
    fn new(bytes:&'a[u8])->Result<Self,NestedError>{
        if bytes.len()>MAX_ENCODED_BYTES{return Err(NestedError::Limit);}
        Ok(Self{bytes,at:0})
    }
    fn take(&mut self,n:usize)->Result<&'a[u8],NestedError>{
        let end=self.at.checked_add(n).ok_or(NestedError::InvalidEncoding)?;
        let b=self.bytes.get(self.at..end).ok_or(NestedError::InvalidEncoding)?;
        self.at=end;Ok(b)
    }
    fn fixed<const N:usize>(&mut self)->Result<[u8;N],NestedError>{
        self.take(N)?.try_into().map_err(|_|NestedError::InvalidEncoding)
    }
    fn byte(&mut self)->Result<u8,NestedError>{Ok(self.take(1)?[0])}
    fn peek(&self)->Result<u8,NestedError>{self.bytes.get(self.at).copied().ok_or(NestedError::InvalidEncoding)}
    fn finish(&self)->Result<(),NestedError>{
        if self.at==self.bytes.len(){Ok(())}else{Err(NestedError::InvalidEncoding)}
    }
    fn escaped(&mut self)->Result<Vec<u8>,NestedError>{
        let mut out=Vec::new();
        loop{
            let b=self.byte()?;
            if b==0{
                match self.byte()?{0=>return Ok(out),1=>out.push(0),_=>return Err(NestedError::InvalidEncoding)}
            }else{out.push(b);}
        }
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn field(name:&str,ty:NestedType)->Field{Field{name:name.into(),ty}}
    fn scalar(t:LogicalType)->NestedType{NestedType::Scalar(t)}
    #[test]
    fn recursive_schema_and_values_roundtrip(){
        let d=DecimalType::new(38,2).unwrap();
        let ty=NestedType::Struct(vec![
            field("Name",scalar(LogicalType::Varchar)),
            field("items",NestedType::List(Box::new(NestedType::Struct(vec![
                field("amount",scalar(LogicalType::Decimal(d))),
                field("flags",NestedType::Array(Box::new(scalar(LogicalType::Boolean)),2)),
            ])))),
        ]);
        let v=NestedValue::Struct(vec![
            NestedValue::Text("ü\0,[]".into()),
            NestedValue::Sequence(vec![NestedValue::Struct(vec![
                NestedValue::Decimal(10i128.pow(38)-1),
                NestedValue::Sequence(vec![NestedValue::Boolean(false),NestedValue::Null]),
            ]),NestedValue::Null]),
        ]);
        let s=ty.encode_schema().unwrap();
        assert_eq!(NestedType::decode_schema(&s),Ok(ty.clone()));
        let b=ty.encode_value(&v).unwrap();
        assert_eq!(ty.decode_value(&b),Ok(v));
        assert_eq!(ty.extract_field(&b,"NAME"),Ok(NestedValue::Text("ü\0,[]".into())));
        assert_eq!(ty.extract_field(&ty.encode_value(&NestedValue::Null).unwrap(),"items"),Ok(NestedValue::Null));
        for n in 0..b.len(){assert!(ty.decode_value(&b[..n]).is_err());}
        let mut bad=b;bad.push(0);assert!(ty.decode_value(&bad).is_err());
    }
    #[test]
    fn ordering_and_null_identity(){
        let ty=NestedType::List(Box::new(scalar(LogicalType::Varchar)));
        let vals=vec![
            NestedValue::Sequence(vec![]),
            NestedValue::Sequence(vec![NestedValue::Text("".into())]),
            NestedValue::Sequence(vec![NestedValue::Text("\0".into())]),
            NestedValue::Sequence(vec![NestedValue::Text("a".into())]),
            NestedValue::Sequence(vec![NestedValue::Text("a".into()),NestedValue::Null]),
            NestedValue::Sequence(vec![NestedValue::Text("aa".into())]),
            NestedValue::Sequence(vec![NestedValue::Null]),NestedValue::Null,
        ];
        let bytes=vals.iter().map(|v|ty.encode_value(v).unwrap()).collect::<Vec<_>>();
        assert!(bytes.windows(2).all(|p|p[0]<p[1]));
        let int=scalar(LogicalType::HugeInt);
        let b=[i128::MIN,-1,0,1,i128::MAX].iter().map(|&v|int.encode_value(&NestedValue::Integer(v)).unwrap()).collect::<Vec<_>>();
        assert!(b.windows(2).all(|p|p[0]<p[1]));
    }
    #[test]
    fn schema_and_value_rejections(){
        let t=scalar(LogicalType::BigInt);
        let dup=NestedType::Struct(vec![field("a",t.clone()),field("A",t.clone())]);
        assert_eq!(dup.validate(),Err(NestedError::DuplicateField));
        let arr=NestedType::Array(Box::new(t.clone()),2);
        assert_eq!(arr.encode_value(&NestedValue::Sequence(vec![NestedValue::Integer(1)])),Err(NestedError::DimensionMismatch));
        assert_eq!(t.encode_value(&NestedValue::Integer(i128::MAX)),Err(NestedError::TypeMismatch));
        assert_eq!(t.decode_value(&[0]),Err(NestedError::InvalidEncoding));
        let mut deep=t;
        for _ in 0..MAX_DEPTH{deep=NestedType::List(Box::new(deep));}
        assert_eq!(deep.validate(),Err(NestedError::Limit));
        let mut s=arr.encode_schema().unwrap();s.push(0);
        assert!(NestedType::decode_schema(&s).is_err());
    }
    #[test]
    fn dictionary_reuses_encoded_payloads(){
        let t=NestedType::Struct(vec![field("x",scalar(LogicalType::BigInt))]);
        let v=NestedValue::Struct(vec![NestedValue::Integer(42)]);
        let mut dictionary=crate::text::Dictionary::default();
        let id=dictionary.intern_nested(&t,&v).unwrap();
        assert_eq!(dictionary.intern_nested(&t,&v),Ok(id));
        assert_eq!(dictionary.blob_len(),1);
        assert_eq!(dictionary.get_nested(&t,id),Ok(v));
        assert!(dictionary.get_nested(&t,-1).is_err());
    }
}


#[cfg(test)]
mod map_tests{
    use super::*;
    fn scalar(t:LogicalType)->Box<NestedType>{Box::new(NestedType::Scalar(t))}
    #[test]
    fn recursive_map_roundtrip_and_lookup(){
        let d=DecimalType::new(38,2).unwrap();
        let ty=NestedType::Map(scalar(LogicalType::Varchar),Box::new(NestedType::List(scalar(LogicalType::Decimal(d)))));
        let a=NestedValue::Text("z\0".into());
        let b=NestedValue::Text("a".into());
        let value=NestedValue::Map(vec![(a.clone(),NestedValue::Null),(b.clone(),NestedValue::Sequence(vec![NestedValue::Decimal(10i128.pow(38)-1)]))]);
        let schema=ty.encode_schema().unwrap();
        assert_eq!(NestedType::decode_schema(&schema),Ok(ty.clone()));
        let bytes=ty.encode_value(&value).unwrap();
        assert_eq!(ty.decode_value(&bytes),Ok(value));
        assert_eq!(ty.map_lookup(&bytes,&a),Ok(Some(NestedValue::Null)));
        assert_eq!(ty.map_lookup(&bytes,&NestedValue::Text("absent".into())),Ok(None));
        assert_eq!(ty.map_keys(&bytes),Ok(NestedValue::Sequence(vec![a,b])));
        for n in 0..bytes.len(){assert!(ty.decode_value(&bytes[..n]).is_err());}
        let mut bad=bytes;bad.push(0);assert!(ty.decode_value(&bad).is_err());
    }
    #[test]
    fn map_constraints_and_null_identity(){
        let ty=NestedType::Map(scalar(LogicalType::BigInt),scalar(LogicalType::Varchar));
        let k=NestedValue::Integer(7);let v=NestedValue::Text("x".into());
        let entry=(k.clone(),v.clone());
        assert_eq!(ty.encode_value(&NestedValue::Map(vec![entry.clone(),entry.clone()])),Err(NestedError::DuplicateKey));
        assert_eq!(ty.encode_value(&NestedValue::Map(vec![(NestedValue::Null,v.clone())])),Err(NestedError::NullKey));
        assert_eq!(ty.map_from_sequences(&NestedValue::Sequence(vec![k.clone()]),&NestedValue::Sequence(vec![])),Err(NestedError::DimensionMismatch));
        assert_eq!(ty.map_from_sequences(&NestedValue::Null,&NestedValue::Sequence(vec![])),Ok(NestedValue::Null));
        let empty=ty.encode_value(&NestedValue::Map(vec![])).unwrap();
        let null=ty.encode_value(&NestedValue::Null).unwrap();
        assert_ne!(empty,null);
        assert_eq!(ty.map_values(&empty),Ok(NestedValue::Sequence(vec![])));
        assert_eq!(ty.map_values(&null),Ok(NestedValue::Null));
        // Handcrafted invalid encoded map: duplicate key must be
        // rejected by the decoder, not just by the constructor.
        let one=ty.encode_value(&NestedValue::Map(vec![entry])).unwrap();
        let mut duplicate=vec![1];duplicate.extend_from_slice(&one[1..one.len()-1]);duplicate.extend_from_slice(&one[1..one.len()-1]);duplicate.push(0);
        assert_eq!(ty.decode_value(&duplicate),Err(NestedError::DuplicateKey));
        assert_eq!(ty.decode_value(&[1,2,2,0]),Err(NestedError::NullKey));
    }
    #[test]
    fn map_dictionary_roundtrip(){
        let ty=NestedType::Map(scalar(LogicalType::BigInt),scalar(LogicalType::UBigInt));
        let value=NestedValue::Map(vec![(NestedValue::Integer(-1),NestedValue::Integer(u64::MAX as i128))]);
        let mut d=crate::text::Dictionary::default();
        let id=d.intern_nested(&ty,&value).unwrap();
        assert_eq!(d.intern_nested(&ty,&value),Ok(id));
        assert_eq!(d.get_nested(&ty,id),Ok(value));
    }
}


/// Bridge between flat SQL catalog descriptors and the recursive codec.
pub(crate) fn catalog_map_schema(t:LogicalType)->Option<NestedType>{
    let (k,v)=t.map_children()?;
    Some(NestedType::Map(Box::new(NestedType::Scalar(k)),Box::new(NestedType::Scalar(v))))
}
pub(crate) fn valid_catalog_map(t:LogicalType,b:&[u8])->bool{
    catalog_map_schema(t).is_some_and(|s|matches!(s.decode_value(b),Ok(NestedValue::Map(_))))
}
pub(crate) fn catalog_map_cardinality(t:LogicalType,b:&[u8])->Result<usize,NestedError>{
    let schema=catalog_schema(t)?;
    map_cells(&schema,b)?.map(|v|v.len()).ok_or(NestedError::TypeMismatch)
}
/// Human-readable flat MAP formatting; not used as the persisted codec.
pub fn format_catalog_map(key:u16,value:u16,b:&[u8])->Result<String,NestedError>{
    let t=LogicalType::Map(key,value);
    let (k,v)=t.map_children().ok_or(NestedError::InvalidSchema)?;
    let schema=catalog_map_schema(t).ok_or(NestedError::InvalidSchema)?;
    fn scalar(t:LogicalType,v:NestedValue)->Result<String,NestedError>{
        Ok(match v{
            NestedValue::Null=>"NULL".into(),
            NestedValue::Integer(v)=>v.to_string(),
            NestedValue::Boolean(v)=>v.to_string(),
            NestedValue::Text(v)=>v,
            NestedValue::FloatKey(v)=>if t==LogicalType::Float{numeric::float_from_key(v).to_string()}else{numeric::double_from_key(v).to_string()},
            NestedValue::Decimal(v)=>{
                let LogicalType::Decimal(d)=t else{return Err(NestedError::TypeMismatch);};
                Decimal::from_scaled(d,v).map_err(|_|NestedError::TypeMismatch)?.to_string()
            }
            _=>return Err(NestedError::TypeMismatch),
        })
    }
    let NestedValue::Map(entries)=schema.decode_value(b)?else{return Err(NestedError::TypeMismatch);};
    let mut out=String::from("{");
    for (i,(a,z)) in entries.into_iter().enumerate(){
        if i>0{out.push_str(", ");}
        out.push_str(&scalar(k,a)?);out.push('=');out.push_str(&scalar(v,z)?);
        if out.len()>MAX_ENCODED_BYTES{return Err(NestedError::Limit);}
    }
    out.push('}');Ok(out)
}


// Merge maps in argument order, preserving the original position of
// each key. The last occurrence replaces only the associated value.
pub(crate) fn catalog_map_concat(t:LogicalType,inputs:&[Option<&[u8]>])->Result<Option<Vec<u8>>,NestedError>{
    let schema=catalog_schema(t)?;
    let mut positions=std::collections::BTreeMap::<&[u8],usize>::new();
    let mut entries:Vec<(&[u8],&[u8])>=Vec::new();
    let mut seen=false;
    for bytes in inputs.iter().flatten(){
        let map=map_cells(&schema,bytes)?.ok_or(NestedError::TypeMismatch)?;
        seen=true;
        for (k,v) in map{
            if let Some(&i)=positions.get(k){entries[i].1=v;}
            else{
                if entries.len()>=MAX_ELEMENTS{return Err(NestedError::Limit);}
                positions.insert(k,entries.len());
                entries.push((k,v));
            }
        }
    }
    if !seen{return Ok(None);}
    let mut out=vec![1];
    for (k,v) in entries{append(&mut out,k)?;append(&mut out,v)?;}
    byte(&mut out,0)?;
    // Combining independently valid maps can exceed the cumulative node
    // budget. Validate the result before exposing it.
    map_cells(&schema,&out)?.ok_or(NestedError::TypeMismatch)?;
    Ok(Some(out))
}
#[cfg(test)]
mod catalog_map_concat_tests{
    use super::*;
    #[test]
    fn stable_order_last_value_and_null_maps(){
        let t=LogicalType::map_type(LogicalType::BigInt,LogicalType::Varchar).unwrap();
        let schema=catalog_map_schema(t).unwrap();
        let a=NestedValue::Map(vec![(NestedValue::Integer(3),NestedValue::Text("a".into())),(NestedValue::Integer(1),NestedValue::Text("b".into()))]);
        let b=NestedValue::Map(vec![(NestedValue::Integer(3),NestedValue::Null),(NestedValue::Integer(2),NestedValue::Text("c".into()))]);
        let x=schema.encode_value(&a).unwrap();let y=schema.encode_value(&b).unwrap();
        let out=catalog_map_concat(t,&[Some(&x),None,Some(&y)]).unwrap().unwrap();
        assert_eq!(schema.decode_value(&out),Ok(NestedValue::Map(vec![(NestedValue::Integer(3),NestedValue::Null),(NestedValue::Integer(1),NestedValue::Text("b".into())),(NestedValue::Integer(2),NestedValue::Text("c".into()))])));
        assert_eq!(catalog_map_concat(t,&[None,None]),Ok(None));
        let empty=schema.encode_value(&NestedValue::Map(vec![])).unwrap();
        assert_eq!(catalog_map_concat(t,&[None,Some(&empty)]),Ok(Some(empty.clone())));
        assert_eq!(catalog_map_concat(t,&[Some(&x),Some(&empty)]),Ok(Some(x)));
    }
}


impl NestedType{
    /// Exact entry membership: a NULL field is equal to a NULL field,
    /// matching equality of STRUCT values. An absent key is never a match.
    pub fn map_contains_entry(&self,bytes:&[u8],needle_key:&NestedValue,needle_value:&NestedValue)->Result<Option<bool>,NestedError>{
        let Self::Map(k,v)=self else{return Err(NestedError::TypeMismatch);};
        let key=k.encode_value(needle_key)?;
        let value=v.encode_value(needle_value)?;
        Ok(map_cells(self,bytes)?.map(|cells|cells.into_iter().any(|(k,v)|k==key.as_slice()&&v==value.as_slice())))
    }
    /// Empty collections return false. A NULL needle on a nonempty
    /// collection returns NULL; stored NULL values do not match.
    pub fn map_contains_child(&self,bytes:&[u8],needle:&NestedValue,values:bool)->Result<Option<bool>,NestedError>{
        let Self::Map(k,v)=self else{return Err(NestedError::TypeMismatch);};
        let child=if values{v}else{k};
        let target=child.encode_value(needle)?;
        let Some(cells)=map_cells(self,bytes)? else{return Ok(None);};
        if cells.is_empty(){return Ok(Some(false));}
        if *needle==NestedValue::Null{return Ok(None);}
        Ok(Some(cells.into_iter().any(|(k,v)|if values{v==target.as_slice()}else{k==target.as_slice()})))
    }
    /// MAP_ENTRIES has the logical result LIST<STRUCT<key: K,value: V>>.
    pub fn map_entries_type(&self)->Result<NestedType,NestedError>{
        let Self::Map(k,v)=self else{return Err(NestedError::TypeMismatch);};
        self.validate()?;
        let result=Self::List(Box::new(Self::Struct(vec![
            Field{name:"key".into(),ty:(**k).clone()},
            Field{name:"value".into(),ty:(**v).clone()},
        ])));
        result.validate()?;
        Ok(result)
    }
    pub fn map_entries(&self,bytes:&[u8])->Result<NestedValue,NestedError>{
        let ty=self.map_entries_type()?;
        let result=match self.decode_value(bytes)?{
            NestedValue::Null=>NestedValue::Null,
            NestedValue::Map(entries)=>NestedValue::Sequence(entries.into_iter().map(|(k,v)|NestedValue::Struct(vec![k,v])).collect()),
            _=>return Err(NestedError::TypeMismatch),
        };
        ty.encode_value(&result)?;
        Ok(result)
    }
    /// Reverse conversion. Validate every entry and reject NULL or
    /// repeated keys, preserving the original entry order.
    pub fn map_from_entries(&self,entries:&NestedValue)->Result<NestedValue,NestedError>{
        let ty=self.map_entries_type()?;
        ty.encode_value(entries)?;
        let result=match entries{
            NestedValue::Null=>NestedValue::Null,
            NestedValue::Sequence(values)=>{
                let mut out=Vec::with_capacity(values.len());
                for entry in values{
                    match entry{
                        NestedValue::Null=>return Err(NestedError::NullKey),
                        NestedValue::Struct(pair) if pair.len()==2=>out.push((pair[0].clone(),pair[1].clone())),
                        _=>return Err(NestedError::TypeMismatch),
                    }
                }
                NestedValue::Map(out)
            }
            _=>return Err(NestedError::TypeMismatch),
        };
        self.encode_value(&result)?;
        Ok(result)
    }
}

#[cfg(test)]
mod native_map_entry_tests{
    use super::*;
    #[test]
    fn null_safe_entry_and_scalar_membership(){
        let ty=NestedType::Map(Box::new(NestedType::Scalar(LogicalType::BigInt)),Box::new(NestedType::Scalar(LogicalType::Varchar)));
        let k=NestedValue::Integer(1);let v=NestedValue::Text("x".into());
        let b=ty.encode_value(&NestedValue::Map(vec![(k.clone(),NestedValue::Null),(NestedValue::Integer(2),v.clone())])).unwrap();
        assert_eq!(ty.map_contains_entry(&b,&k,&NestedValue::Null),Ok(Some(true)));
        assert_eq!(ty.map_contains_entry(&b,&k,&v),Ok(Some(false)));
        assert_eq!(ty.map_contains_entry(&b,&NestedValue::Null,&NestedValue::Null),Ok(Some(false)));
        assert_eq!(ty.map_contains_child(&b,&v,true),Ok(Some(true)));
        assert_eq!(ty.map_contains_child(&b,&NestedValue::Null,true),Ok(None));
        assert_eq!(ty.map_contains_child(&b,&NestedValue::Null,false),Ok(None));
        let empty=ty.encode_value(&NestedValue::Map(vec![])).unwrap();
        assert_eq!(ty.map_contains_child(&empty,&NestedValue::Null,true),Ok(Some(false)));
        assert_eq!(ty.map_contains_child(&empty,&NestedValue::Null,false),Ok(Some(false)));
        let null=ty.encode_value(&NestedValue::Null).unwrap();
        assert_eq!(ty.map_contains_entry(&null,&k,&v),Ok(None));
        assert_eq!(ty.map_contains_child(&null,&v,true),Ok(None));
        let mut malformed=b.clone();malformed.push(0);
        assert!(ty.map_contains_entry(&malformed,&k,&NestedValue::Null).is_err());
    }
    #[test]
    fn entries_roundtrip_and_key_constraints(){
        let ty=NestedType::Map(Box::new(NestedType::Scalar(LogicalType::UBigInt)),Box::new(NestedType::Scalar(LogicalType::Varchar)));
        let k=NestedValue::Integer(i128::from(u64::MAX));
        let v=NestedValue::Text("ü\0".into());
        let entries=NestedValue::Sequence(vec![NestedValue::Struct(vec![k.clone(),v]),NestedValue::Struct(vec![NestedValue::Integer(0),NestedValue::Null])]);
        let map=ty.map_from_entries(&entries).unwrap();
        let b=ty.encode_value(&map).unwrap();
        assert_eq!(ty.map_entries(&b),Ok(entries.clone()));
        let schema=ty.map_entries_type().unwrap();
        assert_eq!(schema.decode_value(&schema.encode_value(&entries).unwrap()),Ok(entries));
        assert_eq!(ty.map_from_entries(&NestedValue::Null),Ok(NestedValue::Null));
        assert_eq!(ty.map_from_entries(&NestedValue::Sequence(vec![])),Ok(NestedValue::Map(vec![])));
        assert_eq!(ty.map_from_entries(&NestedValue::Sequence(vec![NestedValue::Null])),Err(NestedError::NullKey));
        let e=NestedValue::Struct(vec![k,NestedValue::Null]);
        assert_eq!(ty.map_from_entries(&NestedValue::Sequence(vec![e.clone(),e])),Err(NestedError::DuplicateKey));
    }
}


// The catalog retains Copy descriptors. Intern only canonical schema
// bytes, with a process-wide hard bound; no runtime ID is persisted.
pub(crate) const MAX_CATALOG_SCHEMAS:usize=4096;
pub(crate) const MAX_CATALOG_SCHEMA_BYTES:usize=16*1024*1024;
#[derive(Default)]
struct SchemaPool{bytes:usize,schemas:BTreeSet<&'static [u8]>}
static CATALOG_SCHEMAS:std::sync::OnceLock<std::sync::Mutex<SchemaPool>>=std::sync::OnceLock::new();
pub(crate) fn intern_catalog_schema(schema:&NestedType)->Result<LogicalType,NestedError>{
    if matches!(schema,NestedType::Scalar(_)){return Err(NestedError::InvalidSchema);}
    let bytes=schema.encode_schema()?;
    let mut pool=CATALOG_SCHEMAS.get_or_init(||std::sync::Mutex::new(SchemaPool::default())).lock().map_err(|_|NestedError::Limit)?;
    if let Some(&known)=pool.schemas.get(bytes.as_slice()){return Ok(LogicalType::Nested(known));}
    if pool.schemas.len()>=MAX_CATALOG_SCHEMAS||bytes.len()>MAX_CATALOG_SCHEMA_BYTES.saturating_sub(pool.bytes){return Err(NestedError::Limit);}
    pool.bytes+=bytes.len();
    let stable:&'static [u8]=Box::leak(bytes.into_boxed_slice());
    pool.schemas.insert(stable);
    Ok(LogicalType::Nested(stable))
}
pub(crate) fn catalog_schema(t:LogicalType)->Result<NestedType,NestedError>{
    if let LogicalType::Nested(bytes)=t{return NestedType::decode_schema(bytes);}
    if t.is_map(){return catalog_map_schema(t).ok_or(NestedError::InvalidSchema);}
    if let Some(child)=crate::list::sequence_element(t){
        let child=Box::new(NestedType::Scalar(child));
        return Ok(if let Some(n)=t.array_length(){NestedType::Array(child,n)}else{NestedType::List(child)});
    }
    // UHUGEINT and HUGEINT are not yet wired to nested SQL lanes.
    if t==LogicalType::UHugeInt||t==LogicalType::HugeInt{return Err(NestedError::InvalidSchema);}
    let result=NestedType::Scalar(t);
    result.validate()?;
    Ok(result)
}
pub(crate) fn catalog_type(schema:&NestedType)->Result<LogicalType,NestedError>{
    match schema{
        NestedType::Scalar(t)=>{catalog_schema(*t)?;Ok(*t)}
        NestedType::Map(k,v)=>{
            if let (NestedType::Scalar(k),NestedType::Scalar(v))=(&**k,&**v){
                if let Some(t)=LogicalType::map_type(*k,*v){return Ok(t);}
            }
            intern_catalog_schema(schema)
        }
        NestedType::List(t)|NestedType::Array(t,_)=>{
            if let NestedType::Scalar(child)=&**t{
                let n=if let NestedType::Array(_,n)=schema{Some(*n)}else{None};
                if let Some(ty)=crate::list::sequence_construct_type(*child,n){
                    // Do not widen INTEGER[] implicitly during schema decoding.
                    if crate::list::sequence_element(ty)==Some(*child){return Ok(ty);}
                }
            }
            intern_catalog_schema(schema)
        }
        _=>intern_catalog_schema(schema),
    }
}
pub(crate) fn valid_catalog_nested(t:LogicalType,b:&[u8])->bool{
    t.is_nested()&&catalog_schema(t).is_ok_and(|s|s.decode_value(b).is_ok_and(|v|v!=NestedValue::Null))
}
/// SQL spelling for materialized CREATE journal records. Current lexer
/// accepts unquoted ASCII identifiers only, so reject unsupported names.
pub(crate) fn catalog_sql_type(t:LogicalType)->Result<String,NestedError>{
    fn spelling(s:&NestedType)->Result<String,NestedError>{
        Ok(match s{
            NestedType::Scalar(t)=>match t{
                LogicalType::Decimal(d)=>format!("DECIMAL({},{})",d.width(),d.scale()),
                LogicalType::Varchar=>"VARCHAR".into(),LogicalType::Boolean=>"BOOLEAN".into(),
                LogicalType::BigInt=>"BIGINT".into(),LogicalType::UBigInt=>"UBIGINT".into(),
                LogicalType::TinyInt=>"TINYINT".into(),LogicalType::SmallInt=>"SMALLINT".into(),LogicalType::Integer=>"INTEGER".into(),
                LogicalType::UTinyInt=>"UTINYINT".into(),LogicalType::USmallInt=>"USMALLINT".into(),LogicalType::UInteger=>"UINTEGER".into(),
                LogicalType::Float=>"FLOAT".into(),LogicalType::Double=>"DOUBLE".into(),LogicalType::Blob=>"BLOB".into(),
                _=>return Err(NestedError::InvalidSchema),
            },
            NestedType::Struct(fields)|NestedType::Union(fields)=>{
                let mut out=Vec::new();
                for f in fields{
                    if !crate::sql::catalog_identifier(&f.name){return Err(NestedError::InvalidSchema);}
                    out.push(format!("{} {}",crate::sql::quote_identifier(&f.name),spelling(&f.ty)?));
                }
                format!("{}({})",if matches!(s,NestedType::Union(_)){"UNION"}else{"STRUCT"},out.join(","))
            }
            NestedType::Json=>"JSON".into(),
            NestedType::Enum(labels)=>{
                format!("ENUM({})",labels.iter().map(|label|format!("'{}'",label.replace('\'',"''"))).collect::<Vec<_>>().join(","))
            }
            NestedType::Tuple(children)=>{
                if children.is_empty(){"TUPLE".into()}
                else{format!("TUPLE({})",children.iter().map(spelling).collect::<Result<Vec<_>,_>>()?.join(","))}
            }
            NestedType::List(t)=>format!("{}[]",spelling(t)?),
            NestedType::Array(t,n)=>format!("{}[{n}]",spelling(t)?),
            NestedType::Map(k,v)=>format!("MAP({},{})",spelling(k)?,spelling(v)?),
        })
    }
    spelling(&catalog_schema(t)?)
}
/// Render catalog-encoded values as typed JSON, not SQL display text.
/// The native decoder validates the descriptor and payload before export.
pub fn json_catalog_nested(schema_bytes:&[u8],bytes:&[u8])->Result<String,NestedError>{
    let schema=NestedType::decode_schema(schema_bytes)?;
    let value=schema.decode_value(bytes)?;
    crate::json::to_json(&schema,&value).map_err(|e|match e{
        crate::json::Error::Limit=>NestedError::Limit,
        _=>NestedError::InvalidEncoding,
    })
}
pub fn json_catalog_map(key:u16,value:u16,bytes:&[u8])->Result<String,NestedError>{
    let schema=catalog_map_schema(LogicalType::Map(key,value)).ok_or(NestedError::InvalidSchema)?;
    let decoded=schema.decode_value(bytes)?;
    crate::json::to_json(&schema,&decoded).map_err(|e|match e{
        crate::json::Error::Limit=>NestedError::Limit,
        _=>NestedError::InvalidEncoding,
    })
}

#[cfg(test)]
mod nested_json_export_tests{
    use super::*;
    #[test]
    fn struct_list_union_enum_map_and_json_are_typed(){
        let text=NestedType::Scalar(LogicalType::Varchar);
        let schema=NestedType::Struct(vec![
            Field{name:"items".into(),ty:NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)))},
            Field{name:"map".into(),ty:NestedType::Map(Box::new(text.clone()),Box::new(NestedType::Json))},
            Field{name:"choice".into(),ty:NestedType::Union(vec![
                Field{name:"number".into(),ty:NestedType::Scalar(LogicalType::BigInt)},
                Field{name:"text".into(),ty:text.clone()},
            ])},
            Field{name:"label".into(),ty:NestedType::Enum(vec!["blue".into(),"red".into()])},
            Field{name:"blob".into(),ty:NestedType::Scalar(LogicalType::Blob)},
        ]);
        let value=NestedValue::Struct(vec![
            NestedValue::Sequence(vec![NestedValue::Integer(7),NestedValue::Null]),
            NestedValue::Map(vec![(NestedValue::Text("x".into()),NestedValue::Json("{\"ok\":true}".into()))]),
            NestedValue::Union(1,Box::new(NestedValue::Text("a\"b".into()))),
            NestedValue::Enum(1),
            NestedValue::Blob(vec![0x41]),
        ]);
        let descriptor=schema.encode_schema().unwrap();
        let data=schema.encode_value(&value).unwrap();
        let json=json_catalog_nested(&descriptor,&data).unwrap();
        assert_eq!(json,r#"{"items":[7,null],"map":{"x":{"ok":true}},"choice":"a\"b","label":"red","blob":"A"}"#);
        assert!(json_catalog_nested(&descriptor,&[]).is_err());
    }
}

pub fn format_catalog_nested(schema_bytes:&[u8],bytes:&[u8])->Result<String,NestedError>{
    let schema=NestedType::decode_schema(schema_bytes)?;
    fn render(s:&NestedType,v:&NestedValue)->Result<String,NestedError>{
        if *v==NestedValue::Null{return Ok("NULL".into());}
        Ok(match (s,v){
            (_,NestedValue::Integer(v))=>v.to_string(),
            (_,NestedValue::Boolean(v))=>v.to_string(),
            (_,NestedValue::Text(v))=>format!("'{}'",v.replace('\'',"''")),
            (_,NestedValue::Blob(v))=>crate::blob::format(v),
            (NestedType::Scalar(t),NestedValue::FloatKey(k))=>if *t==LogicalType::Float{numeric::float_from_key(*k).to_string()}else{numeric::double_from_key(*k).to_string()},
            (NestedType::Scalar(LogicalType::Decimal(d)),NestedValue::Decimal(v))=>Decimal::from_scaled(*d,*v).map_err(|_|NestedError::TypeMismatch)?.to_string(),
            (NestedType::Struct(fields),NestedValue::Struct(values))=>{
                let mut out=Vec::new();for (f,v) in fields.iter().zip(values){out.push(format!("{}: {}",f.name,render(&f.ty,v)?));}
                format!("{{{}}}",out.join(", "))
            }
            (NestedType::Json,NestedValue::Json(v))=>v.clone(),
            (NestedType::Enum(labels),NestedValue::Enum(index))=>{
                let label=labels.get(*index as usize).ok_or(NestedError::TypeMismatch)?;
                format!("'{}'",label.replace('\'',"''"))
            }
            (NestedType::Union(fields),NestedValue::Union(tag,value))=>{
                let f=fields.get(*tag as usize).ok_or(NestedError::TypeMismatch)?;
                render(&f.ty,value)?
            }
            (NestedType::Tuple(children),NestedValue::Struct(values))=>{
                let out=children.iter().zip(values).map(|(t,v)|render(t,v)).collect::<Result<Vec<_>,_>>()?;
                format!("({}{})",out.join(", "),if out.len()==1{","}else{""})
            }
            (NestedType::List(t)|NestedType::Array(t,_),NestedValue::Sequence(values))=>format!("[{}]",values.iter().map(|v|render(t,v)).collect::<Result<Vec<_>,_>>()?.join(", ")),
            (NestedType::Map(k,v),NestedValue::Map(entries))=>{
                let mut out=Vec::new();for (a,b) in entries{out.push(format!("{}={}",render(k,a)?,render(v,b)?));}
                format!("{{{}}}",out.join(", "))
            }
            _=>return Err(NestedError::TypeMismatch),
        })
    }
    render(&schema,&schema.decode_value(bytes)?)
}


#[cfg(test)]
mod catalog_descriptor_tests{
    use super::*;
    #[test]
    fn canonical_schema_interning_and_field_names(){
        let ty=NestedType::Struct(vec![Field{name:"x".into(),ty:NestedType::Scalar(LogicalType::BigInt)},Field{name:"items".into(),ty:NestedType::List(Box::new(NestedType::Scalar(LogicalType::UBigInt)))}]);
        let a=intern_catalog_schema(&ty).unwrap();
        let b=intern_catalog_schema(&NestedType::decode_schema(&ty.encode_schema().unwrap()).unwrap()).unwrap();
        assert_eq!(a,b);
        let (LogicalType::Nested(a),LogicalType::Nested(b))=(a,b)else{panic!("nested descriptor")};
        assert_eq!(a.as_ptr(),b.as_ptr());
        assert_eq!(catalog_sql_type(LogicalType::Nested(a)).unwrap(),"STRUCT(x BIGINT,items UBIGINT[])");
        let v=NestedValue::Struct(vec![NestedValue::Integer(3),NestedValue::Sequence(vec![NestedValue::Integer(i128::from(u64::MAX))])]);
        let bytes=ty.encode_value(&v).unwrap();
        assert!(valid_catalog_nested(LogicalType::Nested(a),&bytes));
        assert_eq!(ty.decode_value(&bytes),Ok(v));
    }
}


/// A bound field source is either an entire argument or a child of a
/// STRUCT argument. A NULL STRUCT contributes NULL for each child.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) struct StructSource{pub arg:usize,pub field:Option<usize>}
pub(crate) fn struct_edit_plan(base:&NestedType,changes:&[Field],update:bool)->Result<(NestedType,Vec<StructSource>),NestedError>{
    let NestedType::Struct(existing)=base else{return Err(NestedError::TypeMismatch);};
    base.validate()?;
    let mut fields=existing.clone();
    let mut sources=(0..existing.len()).map(|i|StructSource{arg:0,field:Some(i)}).collect::<Vec<_>>();
    let mut seen=BTreeSet::new();
    for (i,field) in changes.iter().enumerate(){
        if !seen.insert(field.name.to_ascii_lowercase()){return Err(NestedError::DuplicateField);}
        let source=StructSource{arg:i+1,field:None};
        if let Some(position)=fields.iter().position(|f|f.name.eq_ignore_ascii_case(&field.name)){
            if !update{return Err(NestedError::DuplicateField);}
            fields[position].ty=field.ty.clone();
            sources[position]=source;
        }else{
            fields.push(field.clone());sources.push(source);
        }
    }
    let schema=NestedType::Struct(fields);
    schema.validate()?;
    Ok((schema,sources))
}
pub(crate) fn struct_concat_plan(inputs:&[NestedType])->Result<(NestedType,Vec<StructSource>),NestedError>{
    if matches!(inputs.first(),Some(NestedType::Tuple(_))){
        let mut fields=Vec::new();let mut sources=Vec::new();
        for (arg,schema) in inputs.iter().enumerate(){
            let NestedType::Tuple(children)=schema else{return Err(NestedError::TypeMismatch);};
            schema.validate()?;
            if children.len()>MAX_FIELDS.saturating_sub(fields.len()){return Err(NestedError::Limit);}
            for (i,child) in children.iter().enumerate(){
                fields.push(child.clone());sources.push(StructSource{arg,field:Some(i)});
            }
        }
        let schema=NestedType::Tuple(fields);
        schema.validate()?;
        return Ok((schema,sources));
    }
    let mut fields=Vec::new();let mut sources=Vec::new();
    for (arg,schema) in inputs.iter().enumerate(){
        let NestedType::Struct(children)=schema else{return Err(NestedError::TypeMismatch);};
        schema.validate()?;
        if children.len()>MAX_FIELDS.saturating_sub(fields.len()){return Err(NestedError::Limit);}
        for (i,field) in children.iter().enumerate(){
            fields.push(field.clone());sources.push(StructSource{arg,field:Some(i)});
        }
    }
    let schema=NestedType::Struct(fields);
    schema.validate()?;
    Ok((schema,sources))
}
/// Materialize the statically resolved projection, without searching
/// field names or coercing child types at row-evaluation time.
pub(crate) fn struct_project(values:&[NestedValue],sources:&[StructSource])->Result<NestedValue,NestedError>{
    let mut out=Vec::with_capacity(sources.len());
    for src in sources{
        let arg=values.get(src.arg).ok_or(NestedError::TypeMismatch)?;
        let value=match src.field{
            None=>arg.clone(),
            Some(i)=>match arg{
                NestedValue::Null=>NestedValue::Null,
                NestedValue::Struct(children)=>children.get(i).ok_or(NestedError::TypeMismatch)?.clone(),
                _=>return Err(NestedError::TypeMismatch),
            },
        };
        out.push(value);
    }
    Ok(NestedValue::Struct(out))
}
#[cfg(test)]
mod struct_edit_tests{
    use super::*;
    fn field(name:&str,t:LogicalType)->Field{Field{name:name.into(),ty:NestedType::Scalar(t)}}
    #[test]
    fn update_order_type_and_duplicate_rules(){
        let base=NestedType::Struct(vec![field("a",LogicalType::BigInt),field("b",LogicalType::Boolean)]);
        let changes=vec![field("c",LogicalType::UBigInt),field("A",LogicalType::Varchar)];
        let (ty,plan)=struct_edit_plan(&base,&changes,true).unwrap();
        assert_eq!(ty,NestedType::Struct(vec![field("a",LogicalType::Varchar),field("b",LogicalType::Boolean),field("c",LogicalType::UBigInt)]));
        let v=struct_project(&[NestedValue::Struct(vec![NestedValue::Integer(1),NestedValue::Boolean(true)]),NestedValue::Integer(i128::from(u64::MAX)),NestedValue::Text("x".into())],&plan).unwrap();
        assert_eq!(v,NestedValue::Struct(vec![NestedValue::Text("x".into()),NestedValue::Boolean(true),NestedValue::Integer(i128::from(u64::MAX))]));
        assert_eq!(ty.decode_value(&ty.encode_value(&v).unwrap()),Ok(v));
        assert_eq!(struct_edit_plan(&base,&changes,false),Err(NestedError::DuplicateField));
        assert_eq!(struct_edit_plan(&base,&[field("x",LogicalType::BigInt),field("X",LogicalType::BigInt)],true),Err(NestedError::DuplicateField));
    }
    #[test]
    fn concat_null_children_and_conflicts(){
        let a=NestedType::Struct(vec![field("a",LogicalType::BigInt)]);
        let b=NestedType::Struct(vec![field("b",LogicalType::Varchar)]);
        let (ty,plan)=struct_concat_plan(&[a.clone(),b]).unwrap();
        let v=struct_project(&[NestedValue::Null,NestedValue::Struct(vec![NestedValue::Text("v".into())])],&plan).unwrap();
        assert_eq!(v,NestedValue::Struct(vec![NestedValue::Null,NestedValue::Text("v".into())]));
        assert_eq!(ty.decode_value(&ty.encode_value(&v).unwrap()),Ok(v));
        assert_eq!(struct_concat_plan(&[a.clone(),a]),Err(NestedError::DuplicateField));
    }
}


#[cfg(test)]
mod native_tuple_tests{
    use super::*;
    #[test]
    fn tuple_schema_is_distinct_and_roundtrips(){
        let t=NestedType::Tuple(vec![NestedType::Scalar(LogicalType::UBigInt),NestedType::Scalar(LogicalType::Varchar)]);
        let named=NestedType::Struct(vec![Field{name:"a".into(),ty:NestedType::Scalar(LogicalType::UBigInt)},Field{name:"b".into(),ty:NestedType::Scalar(LogicalType::Varchar)}]);
        assert_ne!(t.encode_schema().unwrap(),named.encode_schema().unwrap());
        let schema=t.encode_schema().unwrap();
        assert_eq!(NestedType::decode_schema(&schema),Ok(t.clone()));
        let v=NestedValue::Struct(vec![NestedValue::Integer(i128::from(u64::MAX)),NestedValue::Text("x".into())]);
        let b=t.encode_value(&v).unwrap();
        assert_eq!(t.decode_value(&b),Ok(v.clone()));
        assert_eq!(t.extract_at(&b,0),Ok(NestedValue::Integer(i128::from(u64::MAX))));
        assert_eq!(t.extract_at(&b,1),Ok(NestedValue::Text("x".into())));
        assert!(t.extract_field(&b,"a").is_err());
        assert!(t.extract_at(&b,2).is_err());
        assert_eq!(t.extract_at(&[2],0),Ok(NestedValue::Null));
        assert_eq!(catalog_sql_type(intern_catalog_schema(&t).unwrap()).unwrap(),"TUPLE(UBIGINT,VARCHAR)");
        for n in 0..schema.len(){assert!(NestedType::decode_schema(&schema[..n]).is_err());}
        for n in 0..b.len(){assert!(t.decode_value(&b[..n]).is_err());}
    }
    #[test]
    fn empty_single_and_concat_tuple_identity(){
        let empty=NestedType::Tuple(vec![]);
        let single=NestedType::Tuple(vec![NestedType::Scalar(LogicalType::BigInt)]);
        let v=NestedValue::Struct(vec![]);
        let b=empty.encode_value(&v).unwrap();
        assert_eq!(empty.decode_value(&b),Ok(v.clone()));
        assert_ne!(b,empty.encode_value(&NestedValue::Null).unwrap());
        assert_eq!(format_catalog_nested(&empty.encode_schema().unwrap(),&b).unwrap(),"()");
        let x=NestedValue::Struct(vec![NestedValue::Integer(42)]);
        assert_eq!(format_catalog_nested(&single.encode_schema().unwrap(),&single.encode_value(&x).unwrap()).unwrap(),"(42,)");
        let (ty,plan)=struct_concat_plan(&[empty,single.clone(),single]).unwrap();
        let value=struct_project(&[v,x,NestedValue::Null],&plan).unwrap();
        assert_eq!(value,NestedValue::Struct(vec![NestedValue::Integer(42),NestedValue::Null]));
        assert_eq!(ty.decode_value(&ty.encode_value(&value).unwrap()),Ok(value));
    }
}


/// Return the element schema of a LIST or fixed ARRAY, including
/// nested catalog types. The dimension is a separate constraint.
pub(crate) fn sequence_child(t:&NestedType)->Option<&NestedType>{
    match t{NestedType::List(c)|NestedType::Array(c,_)=>Some(c),_=>None}
}
pub(crate) fn recursive_sequence(f:crate::list::Function,args:Vec<NestedValue>)->Result<NestedValue,NestedError>{
    use crate::list::Function as F;
    use NestedValue as V;
    if matches!(f,F::Concat|F::StrictConcat){
        let mut out=Vec::new();
        for v in args{
            match v{
                V::Null if f==F::StrictConcat=>return Ok(V::Null),
                V::Null=>{},
                V::Sequence(v)=>{
                    if v.len()>MAX_ELEMENTS.saturating_sub(out.len()){return Err(NestedError::Limit);}
                    out.extend(v);
                }
                _=>return Err(NestedError::TypeMismatch),
            }
        }
        return Ok(V::Sequence(out));
    }
    let mut args=args.into_iter();
    let base=args.next().ok_or(NestedError::TypeMismatch)?;
    let extra=args.next();
    if f==F::Append||f==F::Prepend{
        let mut values=match base{V::Null=>Vec::new(),V::Sequence(v)=>v,_=>return Err(NestedError::TypeMismatch)};
        if values.len()>=MAX_ELEMENTS{return Err(NestedError::Limit);}
        let v=extra.ok_or(NestedError::TypeMismatch)?;
        if f==F::Prepend{values.insert(0,v);}else{values.push(v);}
        return Ok(V::Sequence(values));
    }
    if base==V::Null{return Ok(V::Null);}
    let V::Sequence(mut values)=base else{return Err(NestedError::TypeMismatch);};
    Ok(match f{
        F::Length=>V::Integer(values.len() as i128),
        F::Count=>V::Integer(values.iter().filter(|v|**v!=V::Null).count() as i128),
        F::Extract=>{
            match extra{
                Some(V::Null)=>V::Null,
                Some(V::Integer(i))=>crate::list::index(i64::try_from(i).map_err(|_|NestedError::TypeMismatch)?,values.len())
                    .and_then(|i|values.into_iter().nth(i)).unwrap_or(V::Null),
                _=>return Err(NestedError::TypeMismatch),
            }
        }
        F::First=>values.into_iter().next().unwrap_or(V::Null),
        F::Last=>values.pop().unwrap_or(V::Null),
        F::AnyValue=>values.into_iter().find(|v|*v!=V::Null).unwrap_or(V::Null),
        F::Reverse=>{values.reverse();V::Sequence(values)},
        F::Contains|F::Position=>{
            let needle=extra.ok_or(NestedError::TypeMismatch)?;
            if needle==V::Null{V::Null}else{
                let i=values.iter().position(|v|v==&needle);
                if f==F::Contains{V::Boolean(i.is_some())}else{i.map_or(V::Null,|i|V::Integer(i as i128+1))}
            }
        }
        _=>return Err(NestedError::TypeMismatch),
    })
}
#[cfg(test)]
mod recursive_list_tests{
    use super::*;
    use crate::list::Function as F;
    #[test]
    fn exact_recursive_search_and_nulls(){
        let a=NestedValue::Struct(vec![NestedValue::Integer(1),NestedValue::Null]);
        let b=NestedValue::Struct(vec![NestedValue::Integer(2),NestedValue::Text("x".into())]);
        let v=NestedValue::Sequence(vec![a.clone(),NestedValue::Null,b.clone(),a.clone()]);
        let run=|f,extra:Vec<NestedValue>|recursive_sequence(f,std::iter::once(v.clone()).chain(extra).collect()).unwrap();
        assert_eq!(run(F::Length,vec![]),NestedValue::Integer(4));
        assert_eq!(run(F::Count,vec![]),NestedValue::Integer(3));
        assert_eq!(run(F::Extract,vec![NestedValue::Integer(-2)]),b);
        assert_eq!(run(F::Extract,vec![NestedValue::Integer(i64::MIN as i128)]),NestedValue::Null);
        assert_eq!(run(F::Position,vec![a.clone()]),NestedValue::Integer(1));
        assert_eq!(run(F::Contains,vec![NestedValue::Null]),NestedValue::Null);
        assert_eq!(run(F::Last,vec![]),a);
        assert_eq!(run(F::Reverse,vec![]),NestedValue::Sequence(vec![a.clone(),b,NestedValue::Null,a]));
        assert_eq!(recursive_sequence(F::Concat,vec![NestedValue::Null,v.clone()]),Ok(v.clone()));
        assert_eq!(recursive_sequence(F::StrictConcat,vec![NestedValue::Null,v]),Ok(NestedValue::Null));
    }
}


/// Validate the whole recursive sequence while retaining borrowed canonical
/// element spans. Only one decoded child is live during validation.
pub(crate) fn recursive_cells<'a>(schema:&NestedType,bytes:&'a[u8])->Result<Option<Vec<&'a[u8]>>,NestedError>{
    schema.validate()?;
    let child=sequence_child(schema).ok_or(NestedError::TypeMismatch)?;
    let mut r=Reader::new(bytes)?;
    match r.byte()?{
        2=>{r.finish()?;return Ok(None);}
        1=>{},
        _=>return Err(NestedError::InvalidEncoding),
    }
    let mut nodes=1usize;
    let mut cells=Vec::new();
    while r.peek()?!=0{
        if cells.len()>=MAX_ELEMENTS{return Err(NestedError::Limit);}
        let start=r.at;
        // The existing decoder checks bounds, canonical scalar encodings,
        // nested map constraints, UTF-8 and the cumulative node limit.
        child.read_value(&mut r,&mut nodes)?;
        cells.push(&bytes[start..r.at]);
    }
    r.byte()?;r.finish()?;
    if let NestedType::Array(_,n)=schema{
        if cells.len()!=*n as usize{return Err(NestedError::DimensionMismatch);}
    }
    Ok(Some(cells))
}
fn recursive_gather<'a>(cells:impl IntoIterator<Item=&'a[u8]>)->Result<Vec<u8>,NestedError>{
    let mut out=vec![1];
    for cell in cells{append(&mut out,cell)?;}
    byte(&mut out,0)?;
    Ok(out)
}
pub(crate) enum RecursiveKeyOutput{
    Null, Count(usize), Grade(Vec<u8>), List(Vec<u8>),
}
/// Operations on canonical element spans. Top-level NULL ordering is
/// independent of direction; nested NULL fields keep the native order.
/// DISTINCT returns canonical ascending order (DuckDB leaves it unspecified).
pub(crate) fn recursive_key_op(schema:&NestedType,bytes:&[u8],f:crate::list::Function,descending:bool,null_first:bool)->Result<RecursiveKeyOutput,NestedError>{
    use crate::list::Function as F;
    use std::cmp::Ordering;
    let Some(cells)=recursive_cells(schema,bytes)? else{return Ok(RecursiveKeyOutput::Null);};
    let nonnull=|cell:&[u8]|cell.first()==Some(&1);
    Ok(match f{
        F::Unique|F::Distinct=>{
            let keys=cells.iter().filter(|cell|nonnull(cell)).copied().collect::<BTreeSet<_>>();
            if f==F::Unique{RecursiveKeyOutput::Count(keys.len())}
            else{RecursiveKeyOutput::List(recursive_gather(keys.into_iter())?)}
        }
        F::Sort|F::ReverseSort|F::GradeUp=>{
            let mut order=(0..cells.len()).collect::<Vec<_>>();
            order.sort_unstable_by(|&a,&b|{
                let x=cells[a];let y=cells[b];
                let cmp=match(x[0]==2,y[0]==2){
                    (true,true)=>Ordering::Equal,
                    (true,false)=>if null_first{Ordering::Less}else{Ordering::Greater},
                    (false,true)=>if null_first{Ordering::Greater}else{Ordering::Less},
                    (false,false)=>if descending{y.cmp(x)}else{x.cmp(y)},
                };
                cmp.then_with(||a.cmp(&b))
            });
            if f==F::GradeUp{
                RecursiveKeyOutput::Grade(crate::list::encode(&order.into_iter().map(|i|Some(i as i64+1)).collect::<Vec<_>>()))
            }else{
                RecursiveKeyOutput::List(recursive_gather(order.into_iter().map(|i|cells[i]))?)
            }
        }
        _=>return Err(NestedError::TypeMismatch),
    })
}
#[cfg(test)]
mod recursive_key_tests{
    use super::*;
    use crate::list::Function as F;
    use NestedValue as V;
    #[test]
    fn canonical_nested_sort_grade_distinct_and_validation(){
        let child=NestedType::Tuple(vec![NestedType::Scalar(LogicalType::BigInt),NestedType::Scalar(LogicalType::Varchar)]);
        let schema=NestedType::List(Box::new(child));
        let a=V::Struct(vec![V::Integer(-1),V::Text("a\0".into())]);
        let b=V::Struct(vec![V::Integer(3),V::Null]);
        let c=V::Struct(vec![V::Integer(3),V::Text("b".into())]);
        let values=V::Sequence(vec![b.clone(),V::Null,a.clone(),b.clone(),c.clone()]);
        let bytes=schema.encode_value(&values).unwrap();
        let run=|f,d,n|recursive_key_op(&schema,&bytes,f,d,n).unwrap();
        let RecursiveKeyOutput::List(sorted)=run(F::Sort,false,false)else{panic!("list")};
        assert_eq!(schema.decode_value(&sorted),Ok(V::Sequence(vec![a.clone(),c.clone(),b.clone(),b.clone(),V::Null])));
        let RecursiveKeyOutput::List(sorted)=run(F::ReverseSort,true,true)else{panic!("list")};
        assert_eq!(schema.decode_value(&sorted),Ok(V::Sequence(vec![V::Null,b.clone(),b.clone(),c.clone(),a.clone()])));
        let RecursiveKeyOutput::Grade(grade)=run(F::GradeUp,false,false)else{panic!("grade")};
        assert_eq!(crate::list::decode(&grade),Some(vec![Some(3),Some(5),Some(1),Some(4),Some(2)]));
        let RecursiveKeyOutput::List(distinct)=run(F::Distinct,false,false)else{panic!("list")};
        assert_eq!(schema.decode_value(&distinct),Ok(V::Sequence(vec![a,c,b])));
        assert!(matches!(run(F::Unique,false,false),RecursiveKeyOutput::Count(3)));
        for i in 0..bytes.len(){assert!(recursive_key_op(&schema,&bytes[..i],F::Unique,false,false).is_err());}
        let mut malformed=bytes;malformed.push(0);
        assert!(recursive_key_op(&schema,&malformed,F::Sort,false,false).is_err());
    }
    #[test]
    fn nested_list_prefix_order_and_array_dimension(){
        let child=NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)));
        let schema=NestedType::Array(Box::new(child.clone()),4);
        let empty=V::Sequence(vec![]);
        let a=V::Sequence(vec![V::Integer(1)]);
        let b=V::Sequence(vec![V::Integer(1),V::Integer(-1)]);
        let bytes=schema.encode_value(&V::Sequence(vec![b.clone(),a.clone(),empty.clone(),V::Null])).unwrap();
        let RecursiveKeyOutput::List(sorted)=recursive_key_op(&schema,&bytes,F::Sort,false,false).unwrap()else{panic!("list")};
        assert_eq!(NestedType::List(Box::new(child)).decode_value(&sorted),Ok(V::Sequence(vec![empty,a,b,V::Null])));
        let invalid=NestedType::Array(Box::new(NestedType::Scalar(LogicalType::BigInt)),2);
        assert!(recursive_key_op(&invalid,&[1,0],F::Unique,false,false).is_err());
        assert!(matches!(recursive_key_op(&schema,&[2],F::Distinct,false,false),Ok(RecursiveKeyOutput::Null)));
    }
}


/// Exact set operations over validated borrowed recursive element spans.
/// NULL elements are ignored; NULL sequence values propagate separately.
/// Intersection preserves first occurrence in the left input.
pub(crate) fn recursive_set_op(
    left_schema:&NestedType,left:&[u8],right_schema:&NestedType,right:&[u8],
    f:crate::list::Function,
)->Result<RecursiveKeyOutput,NestedError>{
    use crate::list::Function as F;
    let child=sequence_child(left_schema).ok_or(NestedError::TypeMismatch)?;
    if sequence_child(right_schema)!=Some(child){return Err(NestedError::TypeMismatch);}
    let a=recursive_cells(left_schema,left)?;
    let b=recursive_cells(right_schema,right)?;
    let (Some(a),Some(b))=(a,b)else{return Ok(RecursiveKeyOutput::Null);};
    let nonnull=|cell:&&[u8]|cell.first()==Some(&1);
    Ok(match f{
        F::HasAny|F::HasAll=>{
            let set=a.into_iter().filter(nonnull).collect::<BTreeSet<_>>();
            let mut rhs=b.into_iter().filter(nonnull);
            let result=if f==F::HasAny{rhs.any(|v|set.contains(v))}
                else{rhs.all(|v|set.contains(v))};
            RecursiveKeyOutput::Count(if result{1}else{0})
        }
        F::Intersect=>{
            let mut set=b.into_iter().filter(nonnull).collect::<BTreeSet<_>>();
            RecursiveKeyOutput::List(recursive_gather(a.into_iter().filter(nonnull).filter(|v|set.remove(*v)))?)
        }
        _=>return Err(NestedError::TypeMismatch),
    })
}

#[cfg(test)]
mod recursive_set_tests{
    use super::*;
    use crate::list::Function as F;
    use NestedValue as V;
    #[test]
    fn exact_recursive_sets_and_nulls(){
        let child=NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)));
        let list=NestedType::List(Box::new(child.clone()));
        let array=NestedType::Array(Box::new(child),4);
        let x=V::Sequence(vec![V::Integer(1),V::Null]);
        let y=V::Sequence(vec![V::Integer(1)]);
        let z=V::Sequence(vec![]);
        let a=list.encode_value(&V::Sequence(vec![x.clone(),y.clone(),x.clone(),V::Null,z.clone()])).unwrap();
        let b=array.encode_value(&V::Sequence(vec![z.clone(),x.clone(),V::Null,x.clone()])).unwrap();
        let run=|f|recursive_set_op(&list,&a,&array,&b,f).unwrap();
        assert!(matches!(run(F::HasAny),RecursiveKeyOutput::Count(1)));
        assert!(matches!(run(F::HasAll),RecursiveKeyOutput::Count(1)));
        let RecursiveKeyOutput::List(out)=run(F::Intersect)else{panic!("list")};
        assert_eq!(list.decode_value(&out),Ok(V::Sequence(vec![x,z])));
        assert!(matches!(recursive_set_op(&array,&b,&list,&a,F::HasAll),Ok(RecursiveKeyOutput::Count(0))));
        let empty=list.encode_value(&V::Sequence(vec![V::Null])).unwrap();
        assert!(matches!(recursive_set_op(&list,&a,&list,&empty,F::HasAll),Ok(RecursiveKeyOutput::Count(1))));
        assert!(matches!(recursive_set_op(&list,&a,&list,&empty,F::HasAny),Ok(RecursiveKeyOutput::Count(0))));
        assert!(matches!(recursive_set_op(&list,&[2],&array,&b,F::Intersect),Ok(RecursiveKeyOutput::Null)));
        for i in 0..b.len(){assert!(recursive_set_op(&list,&a,&array,&b[..i],F::HasAny).is_err());}
        let other=NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)));
        assert!(recursive_set_op(&list,&a,&other,&[1,0],F::Intersect).is_err());
    }
}


/// Selection arguments carry logical positions, not dictionary coordinates.
pub(crate) enum RecursiveSelection<'a>{
    Slice(Option<i64>,Option<i64>,Option<i64>),
    Select(&'a [Option<i64>]),
    Where(&'a [Option<bool>]),
    Resize(Option<i64>,&'a [u8]),
}

/// Gather validated canonical spans without materializing the full sequence.
/// Revalidate the output because repeating a valid child can exceed the
/// cumulative nested value-node limit even when each child is individually valid.
pub(crate) fn recursive_selection(
    schema:&NestedType,bytes:&[u8],op:RecursiveSelection<'_>,
)->Result<Option<Vec<u8>>,NestedError>{
    let child=sequence_child(schema).ok_or(NestedError::TypeMismatch)?;
    let Some(cells)=recursive_cells(schema,bytes)? else{return Ok(None);};
    let null=&[2u8][..];
    let out=match op{
        RecursiveSelection::Slice(begin,end,step)=>{
            let (Some(begin),Some(end),Some(step))=(begin,end,step)else{return Ok(None);};
            if step==0{return Err(NestedError::TypeMismatch);}
            let bounds=if step<0{crate::list::slice_bounds(cells.len(),end,begin)}
                else{crate::list::slice_bounds(cells.len(),begin,end)};
            let stride=i128::from(step).abs();
            let count=if bounds.is_empty(){0}else{(bounds.len() as i128-1)/stride+1};
            let first=if step<0{bounds.end as i128-1}else{bounds.start as i128};
            recursive_gather((0..count).map(|i|cells[(first+i*i128::from(step)) as usize]))?
        }
        RecursiveSelection::Select(indices)=>{
            if indices.len()>MAX_ELEMENTS{return Err(NestedError::Limit);}
            if indices.iter().any(Option::is_none){return Err(NestedError::TypeMismatch);}
            recursive_gather(indices.iter().map(|idx|idx.and_then(|i|i.checked_sub(1))
                .and_then(|i|usize::try_from(i).ok()).and_then(|i|cells.get(i).copied()).unwrap_or(null)))?
        }
        RecursiveSelection::Where(mask)=>{
            if mask.len()>MAX_ELEMENTS{return Err(NestedError::Limit);}
            if mask.iter().any(Option::is_none){return Err(NestedError::TypeMismatch);}
            recursive_gather(mask.iter().enumerate().filter_map(|(i,m)|
                if *m==Some(true){Some(cells.get(i).copied().unwrap_or(null))}else{None}))?
        }
        RecursiveSelection::Resize(size,fill)=>{
            let size=usize::try_from(size.unwrap_or(0)).map_err(|_|NestedError::TypeMismatch)?;
            if size>MAX_ELEMENTS{return Err(NestedError::Limit);}
            child.decode_value(fill)?;
            let keep=size.min(cells.len());
            recursive_gather(cells[..keep].iter().copied().chain(std::iter::repeat(fill).take(size-keep)))?
        }
    };
    let output=NestedType::List(Box::new(child.clone()));
    recursive_cells(&output,&out)?;
    Ok(Some(out))
}

#[cfg(test)]
mod recursive_selection_tests{
    use super::*;
    use NestedValue as V;
    use RecursiveSelection as S;
    #[test]
    fn exact_recursive_selection_and_array_conversion(){
        let child=NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)));
        let input=NestedType::Array(Box::new(child.clone()),4);
        let output=NestedType::List(Box::new(child.clone()));
        let a=V::Sequence(vec![V::Integer(1)]);
        let b=V::Sequence(vec![V::Integer(2),V::Null]);
        let c=V::Sequence(vec![]);
        let bytes=input.encode_value(&V::Sequence(vec![a.clone(),V::Null,b.clone(),c.clone()])).unwrap();
        let run=|op|output.decode_value(&recursive_selection(&input,&bytes,op).unwrap().unwrap()).unwrap();
        assert_eq!(run(S::Slice(Some(-1),Some(1),Some(-2))),V::Sequence(vec![c.clone(),V::Null]));
        assert_eq!(run(S::Slice(Some(1),Some(4),Some(2))),V::Sequence(vec![a.clone(),b.clone()]));
        assert_eq!(run(S::Slice(Some(4),Some(1),Some(i64::MIN))),V::Sequence(vec![c.clone()]));
        assert_eq!(run(S::Select(&[Some(3),Some(1),Some(3),Some(0),Some(-1),Some(i64::MIN)])),
            V::Sequence(vec![b.clone(),a.clone(),b.clone(),V::Null,V::Null,V::Null]));
        assert_eq!(run(S::Where(&[Some(true),Some(false),Some(true),Some(false),Some(true)])),
            V::Sequence(vec![a.clone(),b.clone(),V::Null]));
        let fill=child.encode_value(&a).unwrap();
        assert_eq!(run(S::Resize(Some(5),&fill)),V::Sequence(vec![a.clone(),V::Null,b,c,a]));
        assert_eq!(run(S::Resize(None,&[2])),V::Sequence(vec![]));
        assert_eq!(recursive_selection(&input,&bytes,S::Slice(None,Some(1),Some(1))),Ok(None));
        assert_eq!(recursive_selection(&input,&[2],S::Select(&[Some(1)])),Ok(None));
        assert!(recursive_selection(&input,&bytes,S::Slice(Some(1),Some(4),Some(0))).is_err());
        assert!(recursive_selection(&input,&bytes,S::Select(&[None])).is_err());
        assert!(recursive_selection(&input,&bytes,S::Where(&[None])).is_err());
        assert!(recursive_selection(&input,&bytes,S::Resize(Some(-1),&[2])).is_err());
        assert!(recursive_selection(&input,&bytes,S::Resize(Some(MAX_ELEMENTS as i64+1),&[2])).is_err());
        assert!(recursive_selection(&input,&bytes,S::Resize(Some(5),&[1])).is_err());
        for i in 0..bytes.len(){assert!(recursive_selection(&input,&bytes[..i],S::Select(&[])).is_err());}
    }
}


/// Incremental canonical LIST encoding for lambda results. Every child
/// shares the same total byte, element and value-node budgets.
pub(crate) struct RecursiveListWriter<'a>{
    child:&'a NestedType,
    bytes:Vec<u8>,
    nodes:usize,
    count:usize,
}
impl<'a> RecursiveListWriter<'a>{
    pub(crate) fn new(schema:&'a NestedType)->Result<Self,NestedError>{
        schema.validate()?;
        let NestedType::List(child)=schema else{return Err(NestedError::TypeMismatch);};
        Ok(Self{child,bytes:vec![1],nodes:1,count:0})
    }
    pub(crate) fn push(&mut self,value:&NestedValue)->Result<(),NestedError>{
        if self.count>=MAX_ELEMENTS{return Err(NestedError::Limit);}
        let start=self.bytes.len();
        let nodes=self.nodes;
        if let Err(e)=self.child.write_value(value,&mut self.bytes,&mut self.nodes){
            self.bytes.truncate(start);
            self.nodes=nodes;
            return Err(e);
        }
        self.count+=1;
        Ok(())
    }
    pub(crate) fn finish(mut self)->Result<Vec<u8>,NestedError>{
        byte(&mut self.bytes,0)?;
        Ok(self.bytes)
    }
}

/// SQL FILTER keeps only true predicates. Unlike LIST_WHERE, NULL
/// predicates reject the element instead of rejecting the whole operation.
pub(crate) fn recursive_lambda_filter(schema:&NestedType,bytes:&[u8],mask:&crate::predicate::Column)->Result<Vec<u8>,NestedError>{
    let cells=recursive_cells(schema,bytes)?.ok_or(NestedError::TypeMismatch)?;
    if mask.len()!=cells.len(){return Err(NestedError::DimensionMismatch);}
    let mut kept=Vec::new();
    for (i,cell) in cells.into_iter().enumerate(){
        match mask.get(i){
            Some(1)=>kept.push(cell),
            Some(0)|None=>{},
            _=>return Err(NestedError::TypeMismatch),
        }
    }
    // A subsequence of a validated input cannot grow the node count.
    recursive_gather(kept)
}
#[cfg(test)]
mod recursive_lambda_codec_tests{
    use super::*;
    use NestedValue as V;
    #[test]
    fn streaming_results_and_filter_unknown(){
        let child=NestedType::Tuple(vec![NestedType::Scalar(LogicalType::BigInt)]);
        let schema=NestedType::List(Box::new(child.clone()));
        let a=V::Struct(vec![V::Integer(7)]);
        let b=V::Struct(vec![V::Null]);
        let values=vec![a.clone(),V::Null,b.clone(),a.clone()];
        let mut writer=RecursiveListWriter::new(&schema).unwrap();
        writer.push(&a).unwrap();
        assert!(writer.push(&V::Integer(5)).is_err());
        for v in &values[1..]{writer.push(v).unwrap();}
        let bytes=writer.finish().unwrap();
        assert_eq!(schema.decode_value(&bytes),Ok(V::Sequence(values)));
        let mask=crate::representation::choose(vec![Some(1),None,Some(0),Some(1)]);
        let out=recursive_lambda_filter(&schema,&bytes,&mask).unwrap();
        assert_eq!(schema.decode_value(&out),Ok(V::Sequence(vec![a.clone(),a])));
        assert!(recursive_lambda_filter(&schema,&bytes,&crate::representation::choose(vec![Some(1)])).is_err());
        assert!(recursive_lambda_filter(&schema,&bytes,&crate::representation::choose(vec![Some(2),None,None,None])).is_err());
        let array=NestedType::Array(Box::new(child),4);
        assert!(RecursiveListWriter::new(&array).is_err());
        assert_eq!(recursive_lambda_filter(&array,&bytes,&mask),Ok(out));
    }
    #[test]
    fn streaming_writer_enforces_element_limit(){
        let schema=NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)));
        let mut writer=RecursiveListWriter::new(&schema).unwrap();
        for _ in 0..MAX_ELEMENTS{writer.push(&V::Null).unwrap();}
        assert_eq!(writer.push(&V::Null),Err(NestedError::Limit));
        let out=writer.finish().unwrap();
        assert_eq!(recursive_cells(&schema,&out).unwrap().unwrap().len(),MAX_ELEMENTS);
    }
}


/// Aggregate recursive element spans using exact canonical key equality.
/// MIN/MAX are streaming comparisons; frequency statistics retain one
/// borrowed key per distinct non-NULL child. MODE ties retain first input
/// occurrence, matching the existing scalar-list implementation.
pub(crate) fn recursive_aggregate(schema:&NestedType,bytes:&[u8],f:crate::list::Function)->Result<NestedValue,NestedError>{
    use crate::list::Function as F;
    use NestedValue as V;
    let child=sequence_child(schema).ok_or(NestedError::TypeMismatch)?;
    let Some(cells)=recursive_cells(schema,bytes)? else{return Ok(V::Null);};
    let keys=cells.into_iter().filter(|v|v.first()==Some(&1));
    if matches!(f,F::Min|F::Max){
        let key=if f==F::Min{keys.min()}else{keys.max()};
        return key.map(|v|child.decode_value(v)).transpose().map(|v|v.unwrap_or(V::Null));
    }
    let mut frequencies=std::collections::BTreeMap::<&[u8],(usize,usize)>::new();
    let mut total=0usize;
    for (i,key) in keys.enumerate(){
        let state=frequencies.entry(key).or_insert((0,i));
        state.0+=1;
        total+=1;
    }
    Ok(match f{
        F::Mode=>{
            let mut best:Option<(&[u8],usize,usize)>=None;
            for (key,(count,first)) in frequencies{
                if best.is_none_or(|(_,n,i)|count>n||(count==n&&first<i)){
                    best=Some((key,count,first));
                }
            }
            best.map(|(key,_,_)|child.decode_value(key)).transpose()?.unwrap_or(V::Null)
        }
        F::Entropy=>{
            let mut sum=0.0f64;
            let mut error=0.0f64;
            if total>0&&frequencies.len()>1{
                for (count,_) in frequencies.into_values(){
                    let p=count as f64/total as f64;
                    let y= -p*p.log2()-error;
                    let next=sum+y;
                    error=(next-sum)-y;
                    sum=next;
                }
            }
            V::FloatKey(numeric::double_key(sum))
        }
        F::Histogram=>{
            if frequencies.is_empty(){V::Null}
            else{
                let map_schema=NestedType::Map(Box::new(child.clone()),Box::new(NestedType::Scalar(LogicalType::UBigInt)));
                // A MAP adds one count node per distinct key. Bound
                // cumulative encoding as entries are constructed, rather
                // than allocating a complete unbounded decoded result.
                map_schema.validate()?;
                let count_schema=NestedType::Scalar(LogicalType::UBigInt);
                let mut encoded=vec![1];
                let mut nodes=1usize;
                let mut entries=Vec::with_capacity(frequencies.len());
                for (key,(count,_)) in frequencies{
                    let value=child.decode_value(key)?;
                    let count=V::Integer(count as i128);
                    child.write_value(&value,&mut encoded,&mut nodes)?;
                    count_schema.write_value(&count,&mut encoded,&mut nodes)?;
                    entries.push((value,count));
                }
                byte(&mut encoded,0)?;
                V::Map(entries)
            }
        }
        _=>return Err(NestedError::TypeMismatch),
    })
}
#[cfg(test)]
mod recursive_aggregate_tests{
    use super::*;
    use NestedValue as V;
    use crate::list::Function as F;
    #[test]
    fn exact_recursive_frequency_and_extrema(){
        let child=NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)));
        let schema=NestedType::List(Box::new(child));
        let a=V::Sequence(vec![V::Integer(1)]);
        let b=V::Sequence(vec![V::Integer(1),V::Null]);
        let c=V::Sequence(vec![]);
        let bytes=schema.encode_value(&V::Sequence(vec![b.clone(),a.clone(),V::Null,a.clone(),b.clone(),c.clone()])).unwrap();
        let run=|f|recursive_aggregate(&schema,&bytes,f).unwrap();
        assert_eq!(run(F::Min),c);
        assert_eq!(run(F::Max),b);
        assert_eq!(run(F::Mode),b);
        assert_eq!(run(F::Histogram),V::Map(vec![(c,V::Integer(1)),(a,V::Integer(2)),(b,V::Integer(2))]));
        let expected= -2.0f64*0.4*0.4f64.log2()-0.2*0.2f64.log2();
        let V::FloatKey(key)=run(F::Entropy)else{panic!("entropy")};
        assert!((key as i128-i128::from(numeric::double_key(expected))).abs()<=2);
    }
    #[test]
    fn empty_null_and_invalid_recursive_inputs(){
        let schema=NestedType::List(Box::new(NestedType::Tuple(vec![NestedType::Scalar(LogicalType::BigInt)])));
        for input in [vec![],vec![V::Null]]{
            let bytes=schema.encode_value(&V::Sequence(input)).unwrap();
            for f in [F::Min,F::Max,F::Mode,F::Histogram]{
                assert_eq!(recursive_aggregate(&schema,&bytes,f),Ok(V::Null));
            }
            assert_eq!(recursive_aggregate(&schema,&bytes,F::Entropy),Ok(V::FloatKey(numeric::double_key(0.0))));
        }
        for f in [F::Min,F::Max,F::Mode,F::Histogram,F::Entropy]{
            assert_eq!(recursive_aggregate(&schema,&[2],f),Ok(V::Null));
            assert!(recursive_aggregate(&schema,&[1],f).is_err());
        }
    }
}


/// Validate a complete MAP while retaining only borrowed key/value spans.
/// The decoder verifies canonical children and cumulative node limits.
fn map_cells<'a>(schema:&NestedType,bytes:&'a[u8])->Result<Option<Vec<(&'a[u8],&'a[u8])>>,NestedError>{
    schema.validate()?;
    let NestedType::Map(key,value)=schema else{return Err(NestedError::TypeMismatch);};
    let mut r=Reader::new(bytes)?;
    match r.byte()?{
        2=>{r.finish()?;return Ok(None);}
        1=>{},
        _=>return Err(NestedError::InvalidEncoding),
    }
    let mut nodes=1usize;
    let mut seen=BTreeSet::<&[u8]>::new();
    let mut cells=Vec::new();
    while r.peek()?!=0{
        if cells.len()>=MAX_ELEMENTS{return Err(NestedError::Limit);}
        let start=r.at;
        if key.read_value(&mut r,&mut nodes)?==NestedValue::Null{return Err(NestedError::NullKey);}
        let k=&bytes[start..r.at];
        if !seen.insert(k){return Err(NestedError::DuplicateKey);}
        let start=r.at;
        value.read_value(&mut r,&mut nodes)?;
        cells.push((k,&bytes[start..r.at]));
    }
    r.byte()?;r.finish()?;
    Ok(Some(cells))
}

#[cfg(test)]
mod recursive_map_execution_tests{
    use super::*;
    use NestedValue as V;
    #[test]
    fn recursive_concat_overwrites_without_reordering(){
        let child=NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)));
        let schema=NestedType::Map(Box::new(child.clone()),Box::new(child));
        let ty=catalog_type(&schema).unwrap();
        let a=V::Sequence(vec![V::Integer(1)]);
        let b=V::Sequence(vec![V::Integer(2)]);
        let c=V::Sequence(vec![V::Integer(3)]);
        let x=schema.encode_value(&V::Map(vec![(a.clone(),b.clone()),(b.clone(),V::Null)])).unwrap();
        let y=schema.encode_value(&V::Map(vec![(a.clone(),V::Null),(c.clone(),a.clone())])).unwrap();
        let out=catalog_map_concat(ty,&[Some(&x),None,Some(&y)]).unwrap().unwrap();
        assert_eq!(schema.decode_value(&out),Ok(V::Map(vec![(a.clone(),V::Null),(b,V::Null),(c,a)])));
        assert_eq!(catalog_map_cardinality(ty,&out),Ok(3));
        assert_eq!(catalog_map_concat(ty,&[None,None]),Ok(None));
        for i in 0..x.len(){assert!(catalog_map_concat(ty,&[Some(&x[..i]),Some(&y)]).is_err());}
        assert!(catalog_map_cardinality(ty,&[2]).is_err());
    }
}


#[cfg(test)]
mod recursive_map_span_tests{
    use super::*;
    use NestedValue as V;
    #[test]
    fn exact_lookup_distinguishes_null_value_and_missing_key(){
        let child=NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)));
        let schema=NestedType::Map(Box::new(child.clone()),Box::new(child));
        let a=V::Sequence(vec![V::Integer(1)]);
        let b=V::Sequence(vec![V::Integer(1),V::Null]);
        let c=V::Sequence(vec![]);
        let bytes=schema.encode_value(&V::Map(vec![(a.clone(),V::Null),(b.clone(),c.clone())])).unwrap();
        assert_eq!(schema.map_lookup(&bytes,&a),Ok(Some(V::Null)));
        assert_eq!(schema.map_lookup(&bytes,&b),Ok(Some(c.clone())));
        assert_eq!(schema.map_lookup(&bytes,&c),Ok(None));
        assert_eq!(schema.map_contains_entry(&bytes,&a,&V::Null),Ok(Some(true)));
        assert_eq!(schema.map_contains_child(&bytes,&V::Null,true),Ok(None));
        assert_eq!(schema.map_keys(&bytes),Ok(V::Sequence(vec![a.clone(),b])));
        assert_eq!(schema.map_values(&bytes),Ok(V::Sequence(vec![V::Null,c])));
        let mut malformed=bytes;malformed.push(0);
        assert!(schema.map_lookup(&malformed,&a).is_err());
    }
}


pub(crate) fn union_member<'a>(schema:&'a NestedType,name:&str)->Result<(usize,&'a NestedType),NestedError>{
    let NestedType::Union(fields)=schema else{return Err(NestedError::TypeMismatch);};
    fields.iter().enumerate().find(|(_,f)|f.name.eq_ignore_ascii_case(name))
        .map(|(i,f)|(i,&f.ty)).ok_or(NestedError::UnknownField)
}
/// Exact-schema cast planning; never guess between compatible alternatives.
pub(crate) fn union_cast_plan(src:&NestedType,dst:&NestedType)->Result<Vec<u8>,NestedError>{
    let NestedType::Union(fields)=dst else{return Err(NestedError::TypeMismatch);};
    if let NestedType::Union(source)=src{
        source.iter().map(|f|{
            let (i,t)=union_member(dst,&f.name)?;
            if t!=&f.ty{return Err(NestedError::TypeMismatch);}
            u8::try_from(i).map_err(|_|NestedError::Limit)
        }).collect()
    }else{
        let mut candidates=fields.iter().enumerate().filter(|(_,f)|&f.ty==src);
        let (i,_)=candidates.next().ok_or(NestedError::TypeMismatch)?;
        if candidates.next().is_some(){return Err(NestedError::TypeMismatch);}
        Ok(vec![u8::try_from(i).map_err(|_|NestedError::Limit)?])
    }
}
#[cfg(test)]
mod union_codec_tests{
    use super::*;
    use NestedValue as V;
    #[test]
    fn union_schema_and_tagged_null_roundtrip(){
        let a=Field{name:"num".into(),ty:NestedType::Scalar(LogicalType::BigInt)};
        let b=Field{name:"txt".into(),ty:NestedType::Scalar(LogicalType::Varchar)};
        let t=NestedType::Union(vec![a.clone(),b.clone()]);
        let bytes=t.encode_schema().unwrap();
        assert_eq!(NestedType::decode_schema(&bytes),Ok(t.clone()));
        let null=V::Union(1,Box::new(V::Null));
        let v=t.encode_value(&null).unwrap();
        assert_eq!(t.decode_value(&v),Ok(null));
        assert_ne!(v,t.encode_value(&V::Null).unwrap());
        assert!(t.decode_value(&[1,2,2]).is_err());
        assert!(t.encode_value(&V::Union(0,Box::new(V::Text("x".into())))).is_err());
        assert_eq!(union_cast_plan(&t,&NestedType::Union(vec![b,a.clone()])),Ok(vec![1,0]));
        assert!(union_cast_plan(&a.ty,&NestedType::Union(vec![a.clone(),Field{name:"other".into(),ty:a.ty.clone()}])).is_err());
        assert!(NestedType::Union(vec![]).validate().is_err());
        assert!(NestedType::Union(vec![a.clone(),a]).validate().is_err());
    }
}


/// Labels are schema data, not per-row payload. Their declaration order
/// is the exact ordinal coordinate; label matching is case sensitive.
pub(crate) fn enum_index(schema:&NestedType,label:&str)->Result<u16,NestedError>{
    let NestedType::Enum(labels)=schema else{return Err(NestedError::TypeMismatch);};
    let i=labels.iter().position(|v|v==label).ok_or(NestedError::UnknownField)?;
    u16::try_from(i).map_err(|_|NestedError::Limit)
}
pub(crate) fn enum_label(schema:&NestedType,index:u16)->Result<&str,NestedError>{
    let NestedType::Enum(labels)=schema else{return Err(NestedError::TypeMismatch);};
    labels.get(index as usize).map(String::as_str).ok_or(NestedError::TypeMismatch)
}
pub(crate) fn enum_input(t:LogicalType,label:&str)->Result<Option<Vec<u8>>,NestedError>{
    if !t.is_nested(){return Ok(None);}
    let schema=catalog_schema(t)?;
    if !matches!(&schema,NestedType::Enum(_)){return Ok(None);}
    let index=enum_index(&schema,label)?;
    schema.encode_value(&NestedValue::Enum(index)).map(Some)
}
#[cfg(test)]
mod enum_codec_tests{
    use super::*;
    use NestedValue as V;
    #[test]
    fn ordinal_encoding_boundaries_and_labels(){
        for n in [1usize,255,256,257,65536]{
            let schema=NestedType::Enum((0..n).map(|i|format!("label_{i}")).collect());
            let bytes=schema.encode_schema().unwrap();
            assert_eq!(NestedType::decode_schema(&bytes),Ok(schema.clone()));
            let index=(n-1) as u16;
            let value=schema.encode_value(&V::Enum(index)).unwrap();
            assert_eq!(value.len(),if n<=256{2}else{3});
            assert_eq!(schema.decode_value(&value),Ok(V::Enum(index)));
            assert_eq!(enum_index(&schema,&format!("label_{}",n-1)),Ok(index));
            assert_eq!(enum_label(&schema,index).unwrap(),format!("label_{}",n-1));
            if n>1{assert!(schema.encode_value(&V::Enum(0)).unwrap()<value);}
            if n<65536{assert!(schema.encode_value(&V::Enum(n as u16)).is_err());}
        }
        let schema=NestedType::Enum(vec!["z".into(),"a".into(),"A".into(),"it's".into(),"".into()]);
        let ty=catalog_type(&schema).unwrap();
        assert_eq!(catalog_sql_type(ty).unwrap(),"ENUM('z','a','A','it''s','')");
        assert_eq!(enum_index(&schema,"a"),Ok(1));
        assert_eq!(enum_index(&schema,"A"),Ok(2));
        assert!(enum_index(&schema,"missing").is_err());
        assert!(NestedType::Enum(vec!["a".into(),"a".into()]).validate().is_err());
        assert!(NestedType::Enum(vec![]).validate().is_err());
    }
}


pub(crate) fn enum_range_labels(schema:&NestedType,lo:Option<u16>,hi:Option<u16>)->Result<&[String],NestedError>{
    let NestedType::Enum(labels)=schema else{return Err(NestedError::TypeMismatch);};
    let lo=lo.map_or(0,usize::from);
    let hi=hi.map_or(labels.len().checked_sub(1).ok_or(NestedError::InvalidSchema)?,usize::from);
    if lo>=labels.len()||hi>=labels.len(){return Err(NestedError::TypeMismatch);}
    if lo>hi{return Ok(&labels[0..0]);}
    Ok(&labels[lo..=hi])
}
#[cfg(test)]
mod enum_range_tests{
    use super::*;
    #[test]
    fn inclusive_bounds_and_empty_ranges(){
        let t=NestedType::Enum(vec!["z".into(),"a".into(),"m".into()]);
        assert_eq!(enum_range_labels(&t,None,None).unwrap(),&["z","a","m"]);
        assert_eq!(enum_range_labels(&t,None,Some(1)).unwrap(),&["z","a"]);
        assert_eq!(enum_range_labels(&t,Some(1),None).unwrap(),&["a","m"]);
        assert_eq!(enum_range_labels(&t,Some(2),Some(2)).unwrap(),&["m"]);
        assert!(enum_range_labels(&t,Some(2),Some(0)).unwrap().is_empty());
        assert!(enum_range_labels(&t,Some(3),None).is_err());
    }
}


pub(crate) fn schema_contains(schema:&NestedType,needle:&NestedType)->bool{
    if schema==needle{return true;}
    match schema{
        NestedType::Struct(fields)|NestedType::Union(fields)=>fields.iter().any(|f|schema_contains(&f.ty,needle)),
        NestedType::Tuple(children)=>children.iter().any(|c|schema_contains(c,needle)),
        NestedType::List(c)|NestedType::Array(c,_)=>schema_contains(c,needle),
        NestedType::Map(k,v)=>schema_contains(k,needle)||schema_contains(v,needle),
        _=>false,
    }
}


/// A list layer contributes rows; a STRUCT layer contributes fields.
/// Recursion through a STRUCT never expands lists inside that STRUCT.
#[derive(Clone,Debug)]
pub(crate) struct UnnestPlan{
    pub fields:Vec<(Option<String>,NestedType)>,
    pub expands_rows:bool,
    lists:usize,struct_depth:usize,
}
impl UnnestPlan{
    pub(crate) fn new(schema:&NestedType,depth:usize)->Result<Self,NestedError>{
        if depth==0||depth>MAX_DEPTH{return Err(NestedError::Limit);}
        schema.validate()?;
        let mut child=schema;
        let mut remaining=depth;
        let mut lists=0;
        while remaining>0{
            if let Some(next)=sequence_child(child){child=next;lists+=1;remaining-=1;}else{break;}
        }
        let expands_rows=lists>0;
        if !expands_rows&&!matches!(child,NestedType::Struct(_)){return Err(NestedError::TypeMismatch);}
        let mut fields=Vec::new();
        fn field_plan(t:&NestedType,name:Option<String>,depth:usize,out:&mut Vec<(Option<String>,NestedType)>)->Result<(),NestedError>{
            if depth>0{
                if let NestedType::Struct(fields)=t{
                    for f in fields{field_plan(&f.ty,Some(f.name.clone()),depth-1,out)?;}
                    return Ok(());
                }
            }
            if out.len()>=MAX_FIELDS{return Err(NestedError::Limit);}
            out.push((name,t.clone()));Ok(())
        }
        field_plan(child,None,remaining,&mut fields)?;
        Ok(Self{fields,expands_rows,lists,struct_depth:remaining})
    }
    pub(crate) fn expand(&self,schema:&NestedType,value:NestedValue)->Result<Vec<Vec<NestedValue>>,NestedError>{
        fn fields(t:&NestedType,v:NestedValue,depth:usize,out:&mut Vec<NestedValue>)->Result<(),NestedError>{
            if depth>0{
                if let NestedType::Struct(f)=t{
                    match v{
                        NestedValue::Null=>for field in f{fields(&field.ty,NestedValue::Null,depth-1,out)?;},
                        NestedValue::Struct(v) if v.len()==f.len()=>for (field,val) in f.iter().zip(v){fields(&field.ty,val,depth-1,out)?;},
                        _=>return Err(NestedError::TypeMismatch),
                    }
                    return Ok(());
                }
            }
            out.push(v);Ok(())
        }
        fn visit(t:&NestedType,v:NestedValue,lists:usize,depth:usize,out:&mut Vec<Vec<NestedValue>>,work:&mut usize)->Result<(),NestedError>{
            tick(work,MAX_VALUE_NODES)?;
            if lists>0{
                let c=sequence_child(t).ok_or(NestedError::TypeMismatch)?;
                match v{
                    NestedValue::Null=>{},
                    NestedValue::Sequence(values)=>for v in values{visit(c,v,lists-1,depth,out,work)?;},
                    _=>return Err(NestedError::TypeMismatch),
                }
            }else{
                if out.len()>=MAX_ELEMENTS{return Err(NestedError::Limit);}
                let mut row=Vec::new();fields(t,v,depth,&mut row)?;
                out.push(row);
            }
            Ok(())
        }
        let mut out=Vec::new();
        visit(schema,value,self.lists,self.struct_depth,&mut out,&mut 0)?;
        Ok(out)
    }
}
#[cfg(test)]
mod unnest_plan_tests{
    use super::*;
    use NestedValue as V;
    #[test]
    fn recursion_depth_and_struct_fields(){
        let t=NestedType::List(Box::new(NestedType::List(Box::new(NestedType::Scalar(LogicalType::BigInt)))));
        let v=V::Sequence(vec![V::Sequence(vec![V::Integer(1),V::Integer(2)]),V::Null,V::Sequence(vec![V::Integer(3)])]);
        let shallow=UnnestPlan::new(&t,1).unwrap();
        assert_eq!(shallow.expand(&t,v.clone()).unwrap().len(),3);
        let deep=UnnestPlan::new(&t,2).unwrap();
        assert_eq!(deep.expand(&t,v).unwrap(),vec![vec![V::Integer(1)],vec![V::Integer(2)],vec![V::Integer(3)]]);
        assert!(deep.expand(&t,V::Null).unwrap().is_empty());
        let s=NestedType::Struct(vec![Field{name:"x".into(),ty:t.clone()},Field{name:"y".into(),ty:NestedType::Struct(vec![Field{name:"z".into(),ty:NestedType::Scalar(LogicalType::BigInt)}])}]);
        let plan=UnnestPlan::new(&s,MAX_DEPTH).unwrap();
        assert_eq!(plan.fields.len(),2);
        assert_eq!(plan.fields[0].1,t);
        assert_eq!(plan.expand(&s,V::Null).unwrap(),vec![vec![V::Null,V::Null]]);
    }
}
