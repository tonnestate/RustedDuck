//! Exact bag algebra over logical projected tuples. Native constant
//! blocks contribute one run plus multiplicity; result rows are only
//! expanded after the final set operator and ORDER/LIMIT/OFFSET.
use super::{bind_order,compare_rows,error,mutation,wide_select,Database,DatabaseError,LogicalType,ResultSet,Value};
use crate::predicate::{Column,FilterProgram};
use crate::query::QueryError;
use crate::sql::{Item,Name,Select,SetKind,SetOp};
use crate::wide;
use std::collections::{HashMap,HashSet};

pub(super) fn has_named(s:&Select)->bool{
    s.set_ops.iter().any(|(op,rhs)|op.by_name||has_named(rhs))
}
#[derive(Clone,Debug,PartialEq,Eq)]
struct Schema{names:Vec<String>,types:Vec<LogicalType>,untyped:Vec<bool>}
struct Alignment{output:Schema,left:Vec<Option<usize>>,right:Vec<Option<usize>>}
struct NamedPlan{core:Schema,steps:Vec<(SetOp,NamedPlan,Alignment)>,output:Schema}

fn alignment(op:SetOp,left:&Schema,right:&Schema)->Result<Alignment,DatabaseError>{
    let (names,l,r)=if op.by_name{
        // Names are folded by the existing unquoted identifier parser.
        // Duplicate names on either side cannot define a function.
        let index=|names:&[String]|->Result<HashMap<String,usize>,DatabaseError>{
            let mut out=HashMap::new();
            for (i,n) in names.iter().enumerate(){
                if out.insert(n.clone(),i).is_some(){return Err(error("duplicate UNION BY NAME column"));}
            }
            Ok(out)
        };
        let li=index(&left.names)?;let ri=index(&right.names)?;
        let mut names=left.names.clone();
        names.extend(right.names.iter().filter(|n|!li.contains_key(*n)).cloned());
        if names.len()>256{return Err(error("UNION BY NAME width limit"));}
        let l:Vec<_>=names.iter().map(|n|li.get(n).copied()).collect();
        let r:Vec<_>=names.iter().map(|n|ri.get(n).copied()).collect();
        (names,l,r)
    }else{
        if left.types.len()!=right.types.len(){return Err(error("set operation column count mismatch"));}
        let positions:Vec<_>=(0..left.types.len()).map(Some).collect();
        (left.names.clone(),positions.clone(),positions)
    };
    let mut types=Vec::with_capacity(names.len());let mut untyped=Vec::with_capacity(names.len());
    for (&a,&b) in l.iter().zip(&r){
        let (ty,unknown)=match(a,b){
            (Some(a),Some(b))=>merge_domain(left.types[a],left.untyped[a],right.types[b],right.untyped[b])?,
            (Some(a),None)=>(left.types[a],left.untyped[a]),(None,Some(b))=>(right.types[b],right.untyped[b]),
            _=>return Err(error("invalid UNION BY NAME mapping")),
        };
        types.push(ty);untyped.push(unknown);
    }
    if wide::width(&types)>256{return Err(error("set operation physical width limit"));}
    Ok(Alignment{output:Schema{names,types,untyped},left:l,right:r})
}

/// Schema-only use of exactly the same positional and named alignment
/// as execution. Both inputs contain only proven, non-untyped domains.
pub(super) fn metadata_alignment(op:SetOp,left:&[(String,LogicalType)],right:&[(String,LogicalType)])
    ->Result<Vec<(String,LogicalType)>,DatabaseError>{
    let schema=|columns:&[(String,LogicalType)]|Schema{
        names:columns.iter().map(|(n,_)|n.clone()).collect(),
        types:columns.iter().map(|(_,t)|*t).collect(),
        untyped:vec![false;columns.len()],
    };
    let aligned=alignment(op,&schema(left),&schema(right))?.output;
    Ok(aligned.names.into_iter().zip(aligned.types).collect())
}

#[cfg(feature="arrow")]
pub(super) fn streaming_alignment(op:SetOp,left:(&[String],&[LogicalType],&[bool]),right:(&[String],&[LogicalType],&[bool]))
    ->Result<(Vec<String>,Vec<LogicalType>,Vec<bool>,Vec<Option<usize>>,Vec<Option<usize>>),DatabaseError>{
    let schema=|(names,types,untyped):(&[String],&[LogicalType],&[bool])|Schema{names:names.to_vec(),types:types.to_vec(),untyped:untyped.to_vec()};
    let a=alignment(op,&schema(left),&schema(right))?;
    Ok((a.output.names,a.output.types,a.output.untyped,a.left,a.right))
}

// A schema mapping changes one run, not every occurrence. The fast
// identity case keeps all existing row storage and multiplicities.
fn remap(runs:Runs,source:&Schema,target:&Schema,map:&[Option<usize>])->Result<Runs,QueryError>{
    if runs.width!=source.types.len()||map.len()!=target.types.len(){return Err(QueryError::InvalidBindings);}
    let identity=map.len()==source.types.len()&&map.iter().enumerate().all(|(i,&c)|c==Some(i));
    if source.types==target.types&&identity{return Ok(runs);}
    // The name and positional alignments are injective on occupied
    // slots. Validate once before consuming values from each row.
    let mut used=vec![false;source.types.len()];
    for &slot in map.iter().flatten(){
        let seen=used.get_mut(slot).ok_or(QueryError::InvalidBindings)?;
        if *seen{return Err(QueryError::InvalidBindings);}
        *seen=true;
    }
    let mut out=Runs::new(target.types.len());
    for (mut row,n) in runs.items{
        if row.len()!=source.types.len(){return Err(QueryError::InvalidBindings);}
        if identity{
            // Widen in the existing tuple allocation.
            for (i,&ty) in target.types.iter().enumerate(){
                if source.types[i]!=ty{
                    row[i]=normalize(std::mem::replace(&mut row[i],Value::Null),ty)?;
                }
            }
            out.push(row,n)?;
        }else{
            let mut values=Vec::with_capacity(map.len());
            for (&slot,&ty) in map.iter().zip(&target.types){
                values.push(match slot{
                    Some(i)=>{
                        let v=std::mem::replace(&mut row[i],Value::Null);
                        if source.types[i]==ty{v}else{normalize(v,ty)?}
                    }
                    None=>Value::Null,
                });
            }
            out.push(values,n)?;
        }
    }
    Ok(out)
}

const MAX_RUN_CELLS:usize=8_388_608;
type Row=Vec<Value>;
struct Runs{width:usize,items:Vec<(Row,usize)>,has_interval:bool}
impl Runs{
    fn new(width:usize)->Self{Self{width,items:Vec::new(),has_interval:false}}
    fn push(&mut self,row:Row,n:usize)->Result<(),QueryError>{
        if n==0{return Ok(());}
        if row.len()!=self.width{return Err(QueryError::InvalidBindings);}
        if let Some((last,count))=self.items.last_mut(){
            if *last==row{*count=count.checked_add(n).ok_or(QueryError::Overflow)?;return Ok(());}
        }
        if self.items.len()>=MAX_RUN_CELLS/(self.width+1){return Err(QueryError::JoinOutputLimit);}
        self.has_interval|=row.iter().any(|v|matches!(v,Value::Interval(_)));
        self.items.push((row,n));Ok(())
    }
}
pub(super) fn common_schema(left:&[LogicalType],right:&[LogicalType])->Result<Vec<LogicalType>,DatabaseError>{
    if left.len()!=right.len(){return Err(error("set operation column count mismatch"));}
    left.iter().zip(right).map(|(&a,&b)|common(a,b).ok_or_else(||
        error("set operation requires a lossless common type; use explicit CAST"))).collect()
}
// A syntactically bare NULL is an untyped observation, not evidence
// that the entire column has an integer domain. Keep its unresolved
// flag through compound branches and name alignment. CAST(NULL AS T)
// is intentionally a real declared type and does not enter this rule.
fn merge_domain(a:LogicalType,au:bool,b:LogicalType,bu:bool)->Result<(LogicalType,bool),DatabaseError>{
    match (au,bu){
        (true,true)=>Ok((LogicalType::BigInt,true)),
        (true,false)=>Ok((b,false)),
        (false,true)=>Ok((a,false)),
        (false,false)=>common(a,b).map(|t|(t,false)).ok_or_else(||error("set operation requires a lossless common type; use explicit CAST")),
    }
}
// Naive timestamp coordinates are signed counts since the same
// epoch. A DATE contributes midnight. Select the finer resolution,
// with checked conversion of each finite value and explicit infinity
// handling. Do not mix zoned and unzoned instants implicitly here.
fn timestamp_units(t:LogicalType)->Option<i128>{t.timestamp_units().map(i128::from)}
fn timestamp_common(a:LogicalType,b:LogicalType)->Option<LogicalType>{
    match (timestamp_units(a),timestamp_units(b)){
        (Some(x),Some(y))=>Some(if x>=y{a}else{b}),
        (Some(_),None) if b==LogicalType::Date=>Some(a),
        (None,Some(_)) if a==LogicalType::Date=>Some(b),
        _=>None,
    }
}
fn normalize_timestamp(value:Value,target:LogicalType)->Result<Value,QueryError>{
    let units=timestamp_units(target).ok_or(QueryError::InvalidBindings)?;
    let (n,from)=match value{
        Value::Date(d)=>{
            let v=if d==i32::MIN{i64::MIN}else if d==i32::MAX{i64::MAX}else{i64::from(d)*86_400};
            (v,1)
        }
        Value::TimestampS(n)=>(n,1),
        Value::TimestampMs(n)=>(n,1_000),
        Value::Timestamp(n)=>(n,1_000_000),
        Value::TimestampNs(n)=>(n,1_000_000_000),
        _=>return Err(QueryError::InvalidBindings),
    };
    let n=if n==i64::MIN||n==i64::MAX{n}else{
        let product=i128::from(n).checked_mul(units).ok_or(QueryError::Overflow)?;
        if product%from!=0{return Err(QueryError::InvalidBindings);}
        let result=i64::try_from(product/from).map_err(|_|QueryError::Overflow)?;
        if result==i64::MIN||result==i64::MAX{return Err(QueryError::Overflow);}
        result
    };
    Ok(match target{
        LogicalType::TimestampS=>Value::TimestampS(n),
        LogicalType::TimestampMs=>Value::TimestampMs(n),
        LogicalType::Timestamp=>Value::Timestamp(n),
        LogicalType::TimestampNs=>Value::TimestampNs(n),
        _=>return Err(QueryError::InvalidBindings),
    })
}
// Fixed lengths are preserved only when both inputs have the same
// length. Otherwise the common sequence is a LIST. Identical element
// domains share their logical payload, independent of the source codec.
// The existing float keys are double coordinates; DECIMAL needs an
// exact element-wise rescale before tuple equality and hashing.
fn sequence_common(a:LogicalType,b:LogicalType)->Option<LogicalType>{
    use LogicalType::*;
    let length=match (a.array_length(),b.array_length()){
        (Some(a),Some(b)) if a==b=>Some(a),_=>None,
    };
    if a.is_bigint_sequence()&&b.is_bigint_sequence(){return Some(length.map_or(BigIntList,BigIntArray));}
    if a.is_ubigint_sequence()&&b.is_ubigint_sequence(){return Some(length.map_or(UBigIntList,UBigIntArray));}
    if a.is_text_sequence()&&b.is_text_sequence(){return Some(length.map_or(TextList,TextArray));}
    if a.is_bool_sequence()&&b.is_bool_sequence(){return Some(length.map_or(BoolList,BoolArray));}
    if let (Some(a),Some(b))=(a.float_element(),b.float_element()){
        return Some(if a==Float&&b==Float{length.map_or(FloatList,FloatArray)}else{length.map_or(DoubleList,DoubleArray)});
    }
    if let (Some(a),Some(b))=(a.decimal_element(),b.decimal_element()){
        let Decimal(d)=common(Decimal(a),Decimal(b))?else{return None;};
        return Some(length.map_or(DecimalList(d),|n|DecimalArray(d,n)));
    }
    None
}
fn normalize_decimal_sequence(value:Value,target:LogicalType)->Result<Value,QueryError>{
    let d=target.decimal_element().ok_or(QueryError::InvalidBindings)?;
    let Value::DecimalList(values)=value else{return Err(QueryError::InvalidBindings);};
    if target.array_length().is_some_and(|n|values.len()!=n as usize){return Err(QueryError::InvalidBindings);}
    if values.iter().flatten().all(|v|v.ty()==d){return Ok(Value::DecimalList(values));}
    let converted=values.iter().map(|v|v.map(|d0|d0.rescale_exact(d).map_err(|_|QueryError::Overflow)).transpose())
        .collect::<Result<Vec<_>,_>>()?;
    Ok(Value::DecimalList(converted.into()))
}
// Recursive common domains for schema-backed values. STRUCT uses
// the union of names, retaining left order and appending new fields.
// MAP keys may widen only by an exact scalar embedding. The
// target codec independently validates key uniqueness.
fn nested_common(a:&crate::nested::NestedType,b:&crate::nested::NestedType)->Option<crate::nested::NestedType>{
    use crate::nested::{Field,NestedType as N};
    if a==b{return Some(a.clone());}
    Some(match(a,b){
        (N::Scalar(a),N::Scalar(b))=>N::Scalar(common(*a,*b)?),
        (N::Struct(a),N::Struct(b))=>{
            let mut fields=a.clone();
            for right in b{
                if let Some(left)=fields.iter_mut().find(|f|f.name.eq_ignore_ascii_case(&right.name)){
                    left.ty=nested_common(&left.ty,&right.ty)?;
                }else{
                    if fields.len()>=crate::nested::MAX_FIELDS{return None;}
                    fields.push(Field{name:right.name.clone(),ty:right.ty.clone()});
                }
            }
            N::Struct(fields)
        }
        (N::Tuple(a),N::Tuple(b)) if a.len()==b.len()=>N::Tuple(a.iter().zip(b).map(|(a,b)|nested_common(a,b)).collect::<Option<Vec<_>>>()?),
        (N::Array(a,n),N::Array(b,m)) if n==m=>N::Array(Box::new(nested_common(a,b)?),*n),
        (N::List(a)|N::Array(a,_),N::List(b)|N::Array(b,_))=>N::List(Box::new(nested_common(a,b)?)),
        (N::Map(ak,av),N::Map(bk,bv))=>N::Map(Box::new(map_key_common(ak,bk)?),Box::new(nested_common(av,bv)?)),
        _=>return None,
    })
}
fn map_key_common(a:&crate::nested::NestedType,b:&crate::nested::NestedType)->Option<crate::nested::NestedType>{
    use crate::nested::NestedType as N;
    if a==b{return Some(a.clone());}
    let (N::Scalar(a),N::Scalar(b))=(a,b)else{return None;};
    if super::relational::numeric_key_family(*a,*b).is_none(){return None;}
    Some(N::Scalar(common(*a,*b)?))
}
fn schema_backed(t:LogicalType)->bool{matches!(t,LogicalType::Nested(_)|LogicalType::Map(..))}
fn nested_common_domain(a:LogicalType,b:LogicalType)->Option<LogicalType>{
    if !schema_backed(a)||!schema_backed(b){return None;}
    let a=crate::nested::catalog_schema(a).ok()?;
    let b=crate::nested::catalog_schema(b).ok()?;
    let common=nested_common(&a,&b)?;
    let t=crate::nested::catalog_type(&common).ok()?;
    schema_backed(t).then_some(t)
}
// Common type selection is left-order preserving, not commutative
// in its field layout. Test directional inclusion by field name
// rather than requiring identical serialized common schemas.
fn nested_embeds(src:&crate::nested::NestedType,dst:&crate::nested::NestedType)->bool{
    use crate::nested::NestedType as N;
    if src==dst{return true;}
    match(src,dst){
        (N::Scalar(a),N::Scalar(b))=>common(*a,*b)==Some(*b),
        (N::Struct(a),N::Struct(b))=>a.iter().all(|f|
            b.iter().find(|g|g.name.eq_ignore_ascii_case(&f.name)).is_some_and(|g|nested_embeds(&f.ty,&g.ty))),
        (N::Tuple(a),N::Tuple(b))=>a.len()==b.len()&&a.iter().zip(b).all(|(a,b)|nested_embeds(a,b)),
        (N::Array(a,n),N::Array(b,m))=>n==m&&nested_embeds(a,b),
        (N::List(a)|N::Array(a,_),N::List(b))=>nested_embeds(a,b),
        (N::Map(ak,av),N::Map(bk,bv))=>map_key_common(ak,bk).as_ref()==Some(bk.as_ref())&&nested_embeds(av,bv),
        _=>false,
    }
}
fn embed_nested(src:&crate::nested::NestedType,dst:&crate::nested::NestedType,value:crate::nested::NestedValue)
    ->Result<crate::nested::NestedValue,QueryError>{
    use crate::nested::{NestedType as N,NestedValue as V};
    if src==dst||value==V::Null{return Ok(value);}
    Ok(match(src,dst,value){
        (N::Scalar(a),N::Scalar(LogicalType::Decimal(d)),V::Integer(n)) if a.logical_bounds().is_some()&&*a!=LogicalType::Boolean=>{
            let Value::Decimal(v)=normalize(Value::Integer(n),LogicalType::Decimal(*d))?else{return Err(QueryError::InvalidBindings);};
            V::Decimal(v.coefficient())
        }
        (N::Scalar(LogicalType::Decimal(a)),N::Scalar(LogicalType::Decimal(b)),V::Decimal(n))=>{
            let d=crate::numeric::Decimal::from_scaled(*a,n).map_err(|_|QueryError::Overflow)?
                .rescale_exact(*b).map_err(|_|QueryError::Overflow)?;
            V::Decimal(d.coefficient())
        }
        (N::Scalar(LogicalType::Float),N::Scalar(LogicalType::Double),V::FloatKey(k))=>
            V::FloatKey(crate::numeric::double_key(f64::from(crate::numeric::float_from_key(k)))),
        (N::Scalar(a),N::Scalar(b),V::Integer(n)) if a.logical_bounds().is_some()&&b.logical_bounds().is_some()&&
            *a!=LogicalType::Boolean&&*b!=LogicalType::Boolean=>{
            let Value::Integer(v)=normalize(Value::Integer(n),*b)?else{return Err(QueryError::InvalidBindings);};
            V::Integer(v)
        }
        (N::Struct(a),N::Struct(b),V::Struct(mut values)) if a.len()==values.len()=>{
            V::Struct(b.iter().map(|target|{
                if let Some(i)=a.iter().position(|f|f.name.eq_ignore_ascii_case(&target.name)){
                    let v=std::mem::replace(&mut values[i],V::Null);
                    embed_nested(&a[i].ty,&target.ty,v)
                }else{Ok(V::Null)}
            }).collect::<Result<Vec<_>,_>>()?)
        }
        (N::Tuple(a),N::Tuple(b),V::Struct(values)) if a.len()==b.len()&&a.len()==values.len()=>{
            V::Struct(a.iter().zip(b).zip(values).map(|((a,b),v)|embed_nested(a,b,v)).collect::<Result<Vec<_>,_>>()?)
        }
        (N::List(a)|N::Array(a,_),N::List(b)|N::Array(b,_),V::Sequence(values))=>
            V::Sequence(values.into_iter().map(|v|embed_nested(a,b,v)).collect::<Result<Vec<_>,_>>()?),
        (N::Map(ak,av),N::Map(bk,bv),V::Map(entries)) if map_key_common(ak,bk).as_ref()==Some(bk.as_ref())=>
            V::Map(entries.into_iter().map(|(k,v)|Ok((embed_nested(ak,bk,k)?,embed_nested(av,bv,v)?))).collect::<Result<Vec<_>,QueryError>>()?),
        _=>return Err(QueryError::InvalidBindings),
    })
}
fn normalize_nested(value:Value,target:LogicalType)->Result<Value,QueryError>{
    let source=match &value{
        Value::Nested(s,_)=>LogicalType::Nested(*s),
        Value::Map(k,v,_)=>LogicalType::Map(*k,*v),
        _=>return Err(QueryError::InvalidBindings),
    };
    if source==target{return Ok(value);}
    let bytes=match value{Value::Nested(_,b)|Value::Map(_,_,b)=>b,_=>unreachable!()};
    let src=crate::nested::catalog_schema(source).map_err(|_|QueryError::InvalidBindings)?;
    let dst=crate::nested::catalog_schema(target).map_err(|_|QueryError::InvalidBindings)?;
    // Only the exact common-domain embedding is implicit.
    if !nested_embeds(&src,&dst){return Err(QueryError::InvalidBindings);}
    let v=src.decode_value(&bytes).map_err(|_|QueryError::InvalidBindings)?;
    let v=embed_nested(&src,&dst,v)?;
    let bytes=dst.encode_value(&v).map_err(|_|QueryError::InvalidBindings)?;
    Ok(match target{
        LogicalType::Nested(s)=>Value::Nested(s,bytes.into()),
        LogicalType::Map(k,v)=>Value::Map(k,v,bytes.into()),
        _=>return Err(QueryError::InvalidBindings),
    })
}
fn common(a:LogicalType,b:LogicalType)->Option<LogicalType>{
    use LogicalType::*;
    if a==b{return Some(a);}
    if a==Interval||b==Interval{return None;}
    if let Some(t)=timestamp_common(a,b){return Some(t);}
    if a.is_sequence()||b.is_sequence(){return sequence_common(a,b);}
    if schema_backed(a)||schema_backed(b){return nested_common_domain(a,b);}
    if a.is_temporal()||b.is_temporal()||a==LogicalType::Uuid||b==LogicalType::Uuid||matches!(a,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_))||matches!(b,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_))||a.is_sequence()||b.is_sequence(){return None;}
    if a.is_decimal()||b.is_decimal(){
        // All exact integer/decimal embeddings share the arithmetic
        // domain rule. Never introduce a floating comparison surrogate.
        if super::relational::numeric_key_family(a,b)!=Some(true){return None;}
        return super::typed_arithmetic::math_common_domain(&[a,b]).ok();
    }
    if a.is_float()||b.is_float(){return (a.is_float()&&b.is_float()).then_some(Double);}
    if matches!(a,Varchar|Boolean)||matches!(b,Varchar|Boolean){return None;}
    if a==UHugeInt||b==UHugeInt{
        let other=if a==UHugeInt{b}else{a};
        return other.unsigned().then_some(UHugeInt);
    }
    let (a0,a1)=a.logical_bounds()?;let (b0,b1)=b.logical_bounds()?;
    let lo=a0.min(b0);let hi=a1.max(b1);
    // Keep unsigned-only combinations unsigned; otherwise widen to
    // a signed domain that covers BOTH entire declared domains.
    let candidates:&[LogicalType]=if lo>=0{&[UTinyInt,USmallInt,UInteger,UBigInt]}
        else{&[TinyInt,SmallInt,Integer,BigInt,HugeInt]};
    candidates.iter().copied().find(|t|{
        let (l,h)=t.logical_bounds().expect("integer bounds");l<=lo&&h>=hi
    })
}
pub(super) fn normalize(value:Value,ty:LogicalType)->Result<Value,QueryError>{
    if value==Value::Null{return Ok(value);}
    match ty{
        LogicalType::Decimal(t)=>{
            if let Value::Decimal(d)=&value{return d.rescale_exact(t).map(Value::Decimal).map_err(|_|QueryError::Overflow);}
            let n=match value{
                Value::Integer(n)=>n,
                Value::Unsigned(n)|Value::Count(n)=>i128::try_from(n).map_err(|_|QueryError::Overflow)?,
                _=>return Err(QueryError::InvalidBindings),
            };
            let coefficient=n.checked_mul(10i128.pow(u32::from(t.scale()))).ok_or(QueryError::Overflow)?;
            crate::numeric::Decimal::from_scaled(t,coefficient).map(Value::Decimal).map_err(|_|QueryError::Overflow)
        },
        LogicalType::Float|LogicalType::Double=>value.as_float().map(|v|Value::float(if ty==LogicalType::Float{f64::from(v as f32)}else{v})).ok_or(QueryError::InvalidBindings),
        LogicalType::Varchar=>if matches!(&value,Value::Text(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::Date=>if matches!(&value,Value::Date(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::Time=>if matches!(&value,Value::Time(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::Interval=>if matches!(&value,Value::Interval(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::Timestamp|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs=>normalize_timestamp(value,ty),
        LogicalType::TimestampTz=>if matches!(&value,Value::TimestampTz(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::TimeTz=>if matches!(&value,Value::TimeTz(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::Uuid=>if matches!(&value,Value::Uuid(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::Blob=>if matches!(&value,Value::Blob(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::Nested(_)|LogicalType::Map(..)=>normalize_nested(value,ty),
        LogicalType::BitString=>if matches!(&value,Value::BitString(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::UBigIntList=>if matches!(&value,Value::UBigIntList(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::UBigIntArray(n)=>if matches!(&value,Value::UBigIntList(v) if v.len()==n as usize){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::BigIntList=>if matches!(&value,Value::BigIntList(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)=>normalize_decimal_sequence(value,ty),
        LogicalType::FloatList|LogicalType::DoubleList=>if matches!(&value,Value::FloatList(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::FloatArray(n)|LogicalType::DoubleArray(n)=>if matches!(&value,Value::FloatList(v) if v.len()==n as usize){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::BoolList=>if matches!(&value,Value::BoolList(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::BoolArray(n)=>if matches!(&value,Value::BoolList(v) if v.len()==n as usize){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::TextList=>if matches!(&value,Value::TextList(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::TextArray(n)=>if matches!(&value,Value::TextList(v) if v.len()==n as usize){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::BigIntArray(n)=>if matches!(&value,Value::BigIntList(v) if v.len()==n as usize){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::Boolean=>if matches!(&value,Value::Boolean(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::UHugeInt=>{
            let n=match value{Value::Count(n)|Value::Unsigned(n)=>n,
                Value::Integer(n)=>u128::try_from(n).map_err(|_|QueryError::Overflow)?,
                _=>return Err(QueryError::InvalidBindings)};
            Ok(Value::Unsigned(n))
        }
        _=>{
            let n=match value{Value::Integer(n)=>n,
                Value::Count(n)|Value::Unsigned(n)=>i128::try_from(n).map_err(|_|QueryError::Overflow)?,
                _=>return Err(QueryError::InvalidBindings)};
            let (lo,hi)=ty.logical_bounds().ok_or(QueryError::InvalidBindings)?;
            if n<lo||n>hi{return Err(QueryError::Overflow);}
            Ok(Value::Integer(n))
        }
    }
}
pub(super) fn normalize_row(row:Row,types:&[LogicalType])->Result<Row,QueryError>{
    if row.len()!=types.len(){return Err(QueryError::InvalidBindings);}
    row.into_iter().zip(types).map(|(v,&t)|normalize(v,t)).collect()
}
fn constant(c:&Column)->bool{
    match c.range(){None=>true,Some((a,b))=>a==b&&c.validity_words().is_none()}
}
// Calendar arithmetic needs the original three fields. Set equality
// instead compares months as 30 days and days as 24 hours. i128 is
// sufficient even for the full signed storage range of all fields.
pub(super) fn interval_key(v:&crate::temporal::Interval)->i128{
    (i128::from(v.months)*30+i128::from(v.days))*i128::from(crate::temporal::MICROS_PER_DAY)+i128::from(v.micros)
}
#[derive(Clone)]
pub(super) struct SetRowKey(pub(super) Vec<Value>);
impl PartialEq for SetRowKey{
    fn eq(&self,other:&Self)->bool{
        self.0.len()==other.0.len()&&self.0.iter().zip(&other.0).all(|(a,b)|match(a,b){
            (Value::Interval(a),Value::Interval(b))=>interval_key(a)==interval_key(b),
            _=>a==b,
        })
    }
}
impl Eq for SetRowKey{}
impl std::hash::Hash for SetRowKey{
    fn hash<H:std::hash::Hasher>(&self,state:&mut H){
        use std::hash::Hash;
        self.0.len().hash(state);
        for v in &self.0{
            match v{
                Value::Interval(v)=>{true.hash(state);interval_key(v).hash(state);}
                _=>{false.hash(state);v.hash(state);}
            }
        }
    }
}
fn apply_interval(op:SetOp,left:Runs,right:Runs)->Result<Runs,QueryError>{
    let mut out=Runs::new(left.width);
    if op.kind==SetKind::Union{
        let mut seen=HashSet::new();
        for (row,_) in left.items.into_iter().chain(right.items){
            if seen.insert(SetRowKey(row.clone())){out.push(row,1)?;}
        }
        return Ok(out);
    }
    let mut counts=HashMap::<SetRowKey,usize>::new();
    for (row,n) in right.items{
        let count=counts.entry(SetRowKey(row)).or_default();
        if op.all{*count=count.checked_add(n).ok_or(QueryError::Overflow)?;}else{*count=1;}
    }
    let mut emitted=HashSet::new();
    for (row,n) in left.items{
        let key=SetRowKey(row.clone());
        if op.all{
            let matched=counts.get_mut(&key).map_or(0,|c|{let m=n.min(*c);*c-=m;m});
            out.push(row,if op.kind==SetKind::Intersect{matched}else{n-matched})?;
        }else if counts.contains_key(&key)==(op.kind==SetKind::Intersect)&&emitted.insert(key){
            out.push(row,1)?;
        }
    }
    Ok(out)
}
fn apply(op:SetOp,mut left:Runs,right:Runs)->Result<Runs,QueryError>{
    if left.width!=right.width{return Err(QueryError::InvalidBindings);}
    // UNION ALL is an append in the bag algebra. Keep the existing
    // left directory and merge adjacent identical runs at the boundary.
    // Rebuilding all previous runs on every VALUES row is quadratic.
    if op.kind==SetKind::Union&&op.all{
        for (row,n) in right.items{left.push(row,n)?;}
        return Ok(left);
    }
    if left.has_interval||right.has_interval{
        return apply_interval(op,left,right);
    }
    let mut out=Runs::new(left.width);
    match op.kind{
        SetKind::Union=>{
            let mut seen=HashSet::new();
            for (row,_) in left.items.into_iter().chain(right.items){
                if seen.insert(row.clone()){out.push(row,1)?;}
            }
        }
        SetKind::Intersect|SetKind::Except=>{
            let mut counts=HashMap::<Row,usize>::new();
            for (row,n) in right.items{
                let count=counts.entry(row).or_default();
                if op.all{*count=count.checked_add(n).ok_or(QueryError::Overflow)?;}else{*count=1;}
            }
            let mut emitted=HashSet::new();
            for (row,n) in left.items{
                if op.all{
                    let mut matched=0;
                    if let Some(count)=counts.get_mut(&row){matched=n.min(*count);*count-=matched;}
                    let keep=if op.kind==SetKind::Intersect{matched}else{n-matched};
                    out.push(row,keep)?;
                }else{
                    let present=counts.contains_key(&row);
                    if present==(op.kind==SetKind::Intersect)&&emitted.insert(row.clone()){
                        out.push(row,1)?;
                    }
                }
            }
        }
    }
    Ok(out)
}
fn finish(mut runs:Runs,headings:Vec<String>,order:&[super::SortKey],offset:usize,limit:Option<usize>,max:usize)
    ->Result<ResultSet,DatabaseError>
{
    if !order.is_empty(){runs.items.sort_unstable_by(|(a,_),(b,_)|compare_rows(a,b,order));}
    let mut rows=Vec::new();let mut skip=offset;
    let cap=limit.unwrap_or(usize::MAX);
    let cell_cap=MAX_RUN_CELLS/runs.width.max(1);
    for (row,n) in runs.items{
        let dropped=skip.min(n);skip-=dropped;
        let n=(n-dropped).min(cap.saturating_sub(rows.len()));
        if n>max.min(cell_cap).saturating_sub(rows.len()){return Err(QueryError::JoinOutputLimit.into());}
        // Emit n-1 copies and move the final occurrence. In the
        // common unique-row case this needs no tuple clone at all.
        if n!=0{
            rows.reserve(n);
            for _ in 1..n{rows.push(row.clone());}
            rows.push(row);
        }
        if rows.len()==cap{break;}
    }
    Ok(ResultSet::Rows{columns:headings,rows})
}
impl Database{
    fn set_core_untyped(&self,s:&Select,width:usize)->Result<Vec<bool>,DatabaseError>{
        let visible=if s.joins.first().is_some_and(|j|j.existence()){1}else{s.relations.len()};
        let mut flags=Vec::with_capacity(width);
        for item in &s.items{
            if matches!(item,Item::Star){
                for rel in s.relations.iter().take(visible){
                    let entry=self.catalog.get(&rel.table).ok_or_else(||error("unknown set operand table"))?;
                    flags.extend(std::iter::repeat(false).take(entry.types.len()));
                }
            }else{
                flags.push(matches!(item,Item::Expression(crate::sql::Scalar::Literal(None))));
            }
        }
        if flags.len()!=width{return Err(error("set operand type mask mismatch"));}
        Ok(flags)
    }
    // Preserve untyped NULL through nested positional operands until
    // the outer query boundary resolves the public schema.
    pub(super) fn positional_set_domains(&self,s:&Select)->Result<(Vec<LogicalType>,Vec<bool>),DatabaseError>{
        let mut types=self.ctas_core_types(s)?;
        let mut unknown=self.set_core_untyped(s,types.len())?;
        for (_,rhs) in &s.set_ops{
            let (right,ru)=self.positional_set_domains(rhs)?;
            if types.len()!=right.len(){return Err(error("set operation column count mismatch"));}
            for i in 0..types.len(){
                (types[i],unknown[i])=merge_domain(types[i],unknown[i],right[i],ru[i])?;
            }
        }
        if wide::width(&types)>256{return Err(error("set operation physical width limit"));}
        Ok((types,unknown))
    }
    // Build the complete alignment plan before reading any data.
    // Even an empty branch contributes names and declared types.
    fn named_plan(&self,s:&Select)->Result<NamedPlan,DatabaseError>{
        let types=self.ctas_core_types(s)?;
        let visible=if s.joins.first().is_some_and(|j|j.existence()){1}else{s.relations.len()};
        let mut names=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{
                    for rel in s.relations.iter().take(visible){
                        names.extend(self.catalog.get(&rel.table).ok_or_else(||error("unknown set operand table"))?.names.iter().cloned());
                    }
                }
                Item::Column(n)=>names.push(alias.clone().unwrap_or_else(||n.column.clone())),
                _=>names.push(alias.clone().ok_or_else(||error("UNION BY NAME expressions require AS aliases"))?),
            }
        }
        if names.len()!=types.len(){return Err(error("set operand schema mismatch"));}
        let untyped=self.set_core_untyped(s,types.len())?;
        let core=Schema{names,types,untyped};
        let mut output=core.clone();let mut steps=Vec::new();
        for &(op,ref rhs) in &s.set_ops{
            let plan=self.named_plan(rhs)?;
            let mapping=alignment(op,&output,&plan.output)?;
            output=mapping.output.clone();
            steps.push((op,plan,mapping));
        }
        Ok(NamedPlan{core,steps,output})
    }
    pub(super) fn named_set_types(&self,s:&Select)->Result<Vec<LogicalType>,DatabaseError>{
        Ok(self.named_plan(s)?.output.types)
    }
    fn named_runs(&mut self,mut s:Select,plan:NamedPlan)->Result<Runs,DatabaseError>{
        let ops=std::mem::take(&mut s.set_ops);
        let NamedPlan{core,steps,output:_}=plan;
        let (_,mut runs)=self.set_operand(s,&core.types)?;
        let mut schema=core;
        if ops.len()!=steps.len(){return Err(error("set operation plan mismatch"));}
        for ((_,rhs),(op,rplan,mapping)) in ops.into_iter().zip(steps){
            let right_schema=rplan.output.clone();
            let right=self.named_runs(rhs,rplan)?;
            runs=remap(runs,&schema,&mapping.output,&mapping.left)?;
            let right=remap(right,&right_schema,&mapping.output,&mapping.right)?;
            runs=apply(op,runs,right)?;
            schema=mapping.output;
        }
        Ok(runs)
    }
    // A private scalar-unit relation has one row. For plain exact
    // integer, Boolean, text and NULL literals, the logical tuple is
    // already present in the bound SQL tree. No expression program
    // or physical scan is required. Casts, computed expressions,
    // filters and aggregates retain the ordinary evaluator.
    fn scalar_literal_run(&self,s:&Select,types:&[LogicalType])->Result<Option<(Vec<String>,Runs)>,DatabaseError>{
        if !s.set_ops.is_empty()||!s.ctes.is_empty()||s.relations.len()!=1||
            !s.joins.is_empty()||s.filter.is_some()||s.distinct.is_some()||!s.groups.is_empty()||
            s.grouping_sets.is_some()||s.having.is_some()||s.qualify.is_some()||
            !s.order.is_empty()||s.limit.is_some()||s.offset!=0||
            s.items.len()!=types.len()||s.aliases.len()!=s.items.len(){
            return Ok(None);
        }
        let rel=&s.relations[0];
        if rel.alias!="\0.scalar_unit"||!self.catalog.get(&rel.table).is_some_and(|e|
            e.rows==1&&e.names.len()==1&&e.names[0]=="_scalar_unit"&&e.types.as_slice()==[LogicalType::BigInt]){
            return Ok(None);
        }
        let mut row=Vec::with_capacity(types.len());let mut names=Vec::with_capacity(types.len());
        use crate::sql::Scalar;
        for ((item,alias),&ty) in s.items.iter().zip(&s.aliases).zip(types){
            let Item::Expression(e)=item else{return Ok(None);};
            let v=match e{
                Scalar::Literal(n)=>Value::from(*n),
                Scalar::Boolean(v)=>Value::Boolean(*v),
                // The lexer bounds the entire statement to 1 MiB,
                // below the existing single evaluation dictionary
                // byte limit; result runs retain owned logical text.
                Scalar::TextLiteral(v)=>Value::Text(v.as_str().into()),
                _=>return Ok(None),
            };
            row.push(normalize(v,ty)?);
            names.push(alias.clone().unwrap_or_else(||e.label()));
        }
        let mut runs=Runs::new(types.len());runs.push(row,1)?;
        Ok(Some((names,runs)))
    }
    // This path avoids the intermediate client-result-row limit for
    // simple scans. Complex admitted operands retain existing SELECT
    // execution and its bounds.
    fn set_operand(&mut self,s:Select,types:&[LogicalType])->Result<(Vec<String>,Runs),DatabaseError>{
        if !s.set_ops.is_empty()&&s.order.is_empty()&&s.limit.is_none()&&s.offset==0{
            // A nested INTERSECT term is still a bag, not a client
            // result. Preserve multiplicities across precedence levels.
            return self.set_runs(s,types);
        }
        if let Some(result)=self.scalar_literal_run(&s,types)?{return Ok(result);}
        let native=s.set_ops.is_empty()&&s.relations.len()==1&&s.groups.is_empty()&&s.distinct.is_none()&&s.grouping_sets.is_none()&&s.having.is_none()
            &&s.order.is_empty()&&s.limit.is_none()&&s.offset==0
            &&s.items.iter().all(|i|matches!(i,Item::Star|Item::Column(_)));
        if !native{
            let ResultSet::Rows{columns,rows}=self.select(s)?else{return Err(error("set operation requires rows"));};
            let mut runs=Runs::new(types.len());
            for row in rows{runs.push(normalize_row(row,types)?,1)?;}
            return Ok((columns,runs));
        }
        let r=&s.relations[0];
        let entry=self.catalog.get_mut(&r.table).ok_or_else(||error("unknown set operand table"))?;
        let bind=|n:&Name|{
            if n.qualifier.as_ref().is_some_and(|q|q!=&r.alias){return Err(error("unknown set operand qualifier"));}
            entry.names.iter().position(|c|c==&n.column).ok_or_else(||error("unknown set operand column"))
        };
        let mut columns=Vec::new();let mut projection=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{columns.extend(entry.names.iter().cloned());projection.extend(0..entry.names.len());}
                Item::Column(n)=>{projection.push(bind(n)?);columns.push(alias.clone().unwrap_or_else(||n.column.clone()));}
                _=>return Err(error("invalid set projection")),
            }
        }
        if projection.len()!=types.len(){return Err(error("set projection width mismatch"));}
        let filter=s.filter.as_ref().map(|f|mutation::predicate(f,&r.alias,&entry.names,&entry.types,&entry.dictionary)).transpose()?;
        let program=filter.as_ref().map(|p|FilterProgram::compile(entry.table.column_count(),p))
            .transpose().map_err(QueryError::from)?;
        let source_types=&entry.types;let dictionary=&entry.dictionary;
        let mut runs=Runs::new(types.len());
        entry.table.visit_indexed(program.as_ref(),|_,block,selection|{
            let uniform=projection.iter().all(|&c|{
                let ty=source_types[c];let lane=wide::start(source_types,c);
                constant(block.column(lane).expect("bound column"))
                    &&(!ty.is_wide()||constant(block.column(lane+1).expect("bound wide column")))
            });
            let read=|row|->Result<Row,QueryError>{
                projection.iter().zip(types).map(|(&c,&target)|{
                    normalize(wide_select::read_value_at(block,source_types[c],dictionary,wide::start(source_types,c),row),target)
                }).collect()
            };
            if uniform{
                if let Some(row)=selection.rows().next(){runs.push(read(row)?,selection.selected_count())?;}
            }else{
                for row in selection.rows(){runs.push(read(row)?,1)?;}
            }
            Ok(())
        })?;
        Ok((columns,runs))
    }
    fn set_runs(&mut self,mut s:Select,types:&[LogicalType])->Result<(Vec<String>,Runs),DatabaseError>{
        let ops=std::mem::take(&mut s.set_ops);
        let (headings,mut result)=self.set_operand(s,types)?;
        for (op,rhs) in ops{
            let (_,right)=self.set_operand(rhs,types)?;
            result=apply(op,result,right)?;
        }
        Ok((headings,result))
    }
    pub(super) fn select_set(&mut self,mut s:Select)->Result<ResultSet,DatabaseError>{
        fn has_qualify(s:&Select)->bool{s.qualify.is_some()||s.set_ops.iter().any(|(_,q)|has_qualify(q))}
        if has_qualify(&s){return Err(error("QUALIFY with set operations not yet supported"));}

        if has_named(&s){
            let plan=self.named_plan(&s)?;
            let headings=plan.output.names.clone();
            let order=std::mem::take(&mut s.order);let limit=s.limit.take();let offset=std::mem::take(&mut s.offset);
            let keys=bind_order(&order,&headings,|_|Err(error("set ORDER BY requires an output column")))?;
            let runs=self.named_runs(s,plan)?;
            return finish(runs,headings,&keys,offset,limit,self.limits.max_result_rows);
        }
        let types=self.ctas_types(&s)?;
        let order=std::mem::take(&mut s.order);let limit=s.limit.take();let offset=std::mem::take(&mut s.offset);
        let (headings,result)=self.set_runs(s,&types)?;
        let keys=bind_order(&order,&headings,|_|Err(error("set ORDER BY requires an output column")))?;
        finish(result,headings,&keys,offset,limit,self.limits.max_result_rows)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn large_constant_bags_do_not_expand_before_slice(){
        let mut a=Runs::new(1);let mut b=Runs::new(1);
        a.push(vec![Value::Null],1_000_000).unwrap();
        b.push(vec![Value::Null],999_997).unwrap();
        let r=apply(SetOp{kind:SetKind::Except,all:true,by_name:false},a,b).unwrap();
        assert_eq!(r.items,vec![(vec![Value::Null],3)]);
    }
}


#[cfg(test)]
mod exact_numeric_set_port_tests{
    use super::*;
    use crate::numeric::{Decimal,DecimalType};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn exact_decimal_common_type_and_overflow_guard(){
        let d=LogicalType::Decimal(DecimalType::new(20,2).unwrap());
        let target=DecimalType::new(21,2).unwrap();
        assert_eq!(common_schema(&[LogicalType::BigInt],&[d]).unwrap(),vec![LogicalType::Decimal(target)]);
        assert_eq!(normalize(Value::Integer(9007199254740993),LogicalType::Decimal(target)).unwrap(),
            Value::Decimal(Decimal::from_scaled(target,900719925474099300).unwrap()));
        assert!(normalize(Value::Unsigned(u128::MAX),LogicalType::Decimal(target)).is_err());
        assert!(common_schema(&[LogicalType::BigInt],&[LogicalType::Decimal(DecimalType::new(38,38).unwrap())]).is_err());
        assert!(common_schema(&[LogicalType::Double],&[d]).is_err());
    }
    #[test]
    fn values_and_union_normalize_before_exact_deduplication(){
        let mut db=Database::default();
        let t=DecimalType::new(21,2).unwrap();
        let d=|n|vec![Value::Decimal(Decimal::from_scaled(t,n).unwrap())];
        let q="VALUES (CAST(9007199254740993 AS BIGINT)),(CAST(9007199254740993.00 AS DECIMAL(20,2))),(CAST(9007199254740993.01 AS DECIMAL(20,2)))";
        db.execute(&format!("CREATE TABLE v AS {q}")).unwrap();
        assert_eq!(db.column_types("v"),Some(&[LogicalType::Decimal(t)][..]));
        assert_eq!(rows(&mut db,"SELECT * FROM v ORDER BY 1"),vec![d(900719925474099300),d(900719925474099300),d(900719925474099301)]);
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x DECIMAL(20,2))").unwrap();
        db.execute("INSERT INTO a VALUES (9007199254740993)").unwrap();
        db.execute("INSERT INTO b VALUES (9007199254740993.00),(9007199254740993.01)").unwrap();
        assert_eq!(rows(&mut db,"TABLE a UNION TABLE b ORDER BY 1"),vec![d(900719925474099300),d(900719925474099301)]);
        assert_eq!(rows(&mut db,"TABLE a INTERSECT TABLE b"),vec![d(900719925474099300)]);
        assert!(rows(&mut db,"TABLE a EXCEPT TABLE b").is_empty());
        assert_eq!(rows(&mut db,"TABLE a UNION BY NAME TABLE b ORDER BY 1"),vec![d(900719925474099300),d(900719925474099301)]);
    }
}


#[cfg(test)]
mod append_bag_tests{
    use super::*;
    #[test]
    fn append_preserves_order_and_merges_boundary_only(){
        let mut a=Runs::new(1);let mut b=Runs::new(1);
        let x=vec![Value::Integer(1)];let y=vec![Value::Null];
        a.push(x.clone(),4).unwrap();a.push(y.clone(),2).unwrap();
        b.push(y.clone(),3).unwrap();b.push(x.clone(),7).unwrap();
        let result=apply(SetOp{kind:SetKind::Union,all:true,by_name:false},a,b).unwrap();
        assert_eq!(result.items,vec![(x.clone(),4),(y,5),(x,7)]);
    }
    #[test]
    fn append_checks_boundary_multiplicity_overflow(){
        let mut a=Runs::new(1);let mut b=Runs::new(1);
        a.push(vec![Value::Null],usize::MAX).unwrap();
        b.push(vec![Value::Null],1).unwrap();
        assert!(matches!(apply(SetOp{kind:SetKind::Union,all:true,by_name:false},a,b),Err(QueryError::Overflow)));
    }
}


#[cfg(test)]
mod untyped_set_null_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn null_literals_adopt_declared_text_and_boolean_domains(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t AS VALUES (NULL),(CAST('a' AS VARCHAR)),(NULL)").unwrap();
        assert_eq!(db.column_types("t"),Some(&[LogicalType::Varchar][..]));
        assert_eq!(rows(&mut db,"TABLE t ORDER BY 1 NULLS LAST"),vec![vec![Value::Text("a".into())],vec![Value::Null],vec![Value::Null]]);
        db.execute("CREATE TABLE b AS VALUES (NULL),(TRUE),(FALSE)").unwrap();
        assert_eq!(db.column_types("b"),Some(&[LogicalType::Boolean][..]));
        assert_eq!(rows(&mut db,"TABLE b ORDER BY 1 NULLS LAST"),vec![vec![Value::Boolean(false)],vec![Value::Boolean(true)],vec![Value::Null]]);
    }
    #[test]
    fn named_missing_and_unknown_columns_resolve_later(){
        let mut db=Database::default();
        db.execute("CREATE TABLE n AS SELECT NULL AS x UNION ALL BY NAME SELECT TRUE AS y UNION ALL BY NAME SELECT 'a' AS x").unwrap();
        assert_eq!(db.column_types("n"),Some(&[LogicalType::Varchar,LogicalType::Boolean][..]));
        assert_eq!(rows(&mut db,"TABLE n"),vec![vec![Value::Null,Value::Null],vec![Value::Null,Value::Boolean(true)],vec![Value::Text("a".into()),Value::Null]]);
        assert!(db.execute("SELECT CAST(NULL AS BIGINT) AS x UNION SELECT 'a' AS x").is_err());
    }
    #[test]
    fn null_set_equality_and_declared_type_are_distinct_rules(){
        let mut db=Database::default();
        assert_eq!(rows(&mut db,"SELECT NULL UNION SELECT NULL UNION SELECT 'a' ORDER BY 1 NULLS LAST"),vec![vec![Value::Text("a".into())],vec![Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT NULL INTERSECT VALUES (NULL),('a')"),vec![vec![Value::Null]]);
        assert!(rows(&mut db,"SELECT NULL EXCEPT VALUES (NULL),('a')").is_empty());
        assert_eq!(merge_domain(LogicalType::BigInt,true,LogicalType::Boolean,false).unwrap(),(LogicalType::Boolean,false));
    }
}


#[cfg(test)]
mod scalar_literal_run_tests{
    use super::*;
    #[test]
    fn exact_literals_use_run_boundary_and_keep_computed_fallback(){
        let mut db=Database::default();
        let data=vec!["(7,NULL)";512].join(",");
        let q=format!("VALUES {data} UNION ALL VALUES (3+4,NULL) ORDER BY 1 LIMIT 2 OFFSET 511");
        let ResultSet::Rows{columns,rows}=db.execute(&q).unwrap()else{panic!("rows");};
        assert_eq!(columns,vec!["col0","col1"]);
        assert_eq!(rows,vec![vec![Value::Integer(7),Value::Null];2]);
        assert!(db.catalog.is_empty());
    }
    #[test]
    fn literal_runs_adopt_numeric_and_boolean_target_domains(){
        let mut db=Database::default();
        let q="VALUES (NULL,TRUE),(7,FALSE),(7,FALSE) UNION VALUES (CAST(7 AS DECIMAL(21,2)),FALSE)";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        let d=crate::numeric::DecimalType::new(21,2).unwrap();
        assert_eq!(rows,vec![vec![Value::Null,Value::Boolean(true)],
            vec![Value::Decimal(crate::numeric::Decimal::from_scaled(d,700).unwrap()),Value::Boolean(false)]]);
    }
}


#[cfg(test)]
mod temporal_set_embedding_tests{
    use super::*;
    #[test]
    fn exact_resolution_and_infinity_conversion(){
        use LogicalType::*;
        assert_eq!(common_schema(&[TimestampS,Date],&[TimestampMs,TimestampNs]).unwrap(),vec![TimestampMs,TimestampNs]);
        assert_eq!(normalize(Value::TimestampS(-1),TimestampNs).unwrap(),Value::TimestampNs(-1_000_000_000));
        assert_eq!(normalize(Value::Date(-1),Timestamp).unwrap(),Value::Timestamp(-86_400_000_000));
        assert_eq!(normalize(Value::Date(i32::MIN),TimestampNs).unwrap(),Value::TimestampNs(i64::MIN));
        assert_eq!(normalize(Value::TimestampS(i64::MAX),TimestampMs).unwrap(),Value::TimestampMs(i64::MAX));
        assert!(normalize(Value::TimestampS(i64::MAX-1),TimestampNs).is_err());
        assert!(normalize(Value::TimestampNs(-1),Timestamp).is_err());
        assert!(common_schema(&[TimestampTz],&[Timestamp]).is_err());
    }
    #[test]
    fn set_equality_uses_common_timestamp_resolution(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(t TIMESTAMP_S)").unwrap();
        db.execute("CREATE TABLE b(t TIMESTAMP_MS)").unwrap();
        db.execute("INSERT INTO a VALUES ('1969-12-31 23:59:59'),('1970-01-01 00:00:00'),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES ('1969-12-31 23:59:59.000'),('1970-01-01 00:00:00.001'),(NULL)").unwrap();
        db.execute("CREATE TABLE c AS TABLE a UNION TABLE b").unwrap();
        assert_eq!(db.column_types("c"),Some(&[LogicalType::TimestampMs][..]));
        let ResultSet::Rows{rows,..}=db.execute("TABLE c ORDER BY 1 NULLS LAST").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::TimestampMs(-1000)],vec![Value::TimestampMs(0)],vec![Value::TimestampMs(1)],vec![Value::Null]]);
        let ResultSet::Rows{rows,..}=db.execute("TABLE a INTERSECT TABLE b ORDER BY 1 NULLS LAST").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::TimestampMs(-1000)],vec![Value::Null]]);
    }
}


#[cfg(test)]
mod sequence_set_embedding_tests{
    use super::*;
    use crate::numeric::{Decimal,DecimalType};
    #[test]
    fn sequence_schema_preserves_fixed_length_only_when_shared(){
        use LogicalType::*;
        let d=DecimalType::new(8,2).unwrap();let e=DecimalType::new(10,4).unwrap();
        assert_eq!(common_schema(&[BigIntArray(2),BoolArray(3),FloatArray(2)],&[BigIntArray(3),BoolList,DoubleArray(2)]).unwrap(),
            vec![BigIntList,BoolList,DoubleArray(2)]);
        assert_eq!(common_schema(&[DecimalArray(d,2)],&[DecimalArray(e,2)]).unwrap(),vec![DecimalArray(e,2)]);
        assert!(common_schema(&[BigIntList],&[TextList]).is_err());
    }
    #[test]
    fn array_and_list_union_keep_nulls_length_and_multiplicity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT[2])").unwrap();
        db.execute("CREATE TABLE b(x BIGINT[])").unwrap();
        db.execute("INSERT INTO a VALUES ([1,NULL]),([1,NULL]),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES ([1,NULL]),([2,3,4]),(NULL)").unwrap();
        db.execute("CREATE TABLE u AS TABLE a UNION TABLE b").unwrap();
        assert_eq!(db.column_types("u"),Some(&[LogicalType::BigIntList][..]));
        let ResultSet::Rows{rows,..}=db.execute("TABLE a INTERSECT ALL TABLE b").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::BigIntList(vec![Some(1),None].into())],vec![Value::Null]]);
        let ResultSet::Rows{rows,..}=db.execute("TABLE u").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::BigIntList(vec![Some(1),None].into())],vec![Value::Null],
            vec![Value::BigIntList(vec![Some(2),Some(3),Some(4)].into())]]);
    }
    #[test]
    fn decimal_sequence_normalization_precedes_deduplication(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x DECIMAL(8,2)[2])").unwrap();
        db.execute("CREATE TABLE b(x DECIMAL(10,4)[])").unwrap();
        db.execute("INSERT INTO a VALUES ([1.25,NULL])").unwrap();
        db.execute("INSERT INTO b VALUES ([1.2500,NULL]),([1.2501,NULL])").unwrap();
        db.execute("CREATE TABLE c AS TABLE a UNION TABLE b").unwrap();
        let d=DecimalType::new(10,4).unwrap();
        assert_eq!(db.column_types("c"),Some(&[LogicalType::DecimalList(d)][..]));
        let ResultSet::Rows{rows,..}=db.execute("TABLE c").unwrap()else{panic!("rows");};
        let row=|n|vec![Value::DecimalList(vec![Some(Decimal::from_scaled(d,n).unwrap()),None].into())];
        assert_eq!(rows,vec![row(12500),row(12501)]);
        assert!(normalize(Value::DecimalList(vec![None].into()),LogicalType::DecimalArray(d,2)).is_err());
    }
}


#[cfg(test)]
mod moved_set_payload_tests{
    use super::*;
    #[test]
    fn remap_moves_existing_payload_and_preserves_run_multiplicity(){
        use LogicalType::*;
        let source=Schema{names:vec!["x".into(),"y".into()],types:vec![BigInt,Varchar],untyped:vec![false,false]};
        let target=Schema{names:vec!["y".into(),"z".into(),"x".into()],types:vec![Varchar,Boolean,HugeInt],untyped:vec![false,false,false]};
        let text:std::sync::Arc<str>="payload".into();
        let mut runs=Runs::new(2);
        runs.push(vec![Value::Integer(7),Value::Text(text.clone())],4).unwrap();
        let result=remap(runs,&source,&target,&[Some(1),None,Some(0)]).unwrap();
        assert_eq!(result.items,vec![(vec![Value::Text(text.clone()),Value::Null,Value::Integer(7)],4)]);
        let Value::Text(value)=&result.items[0].0[0]else{panic!("text");};
        assert!(std::sync::Arc::ptr_eq(value,&text));
        let mut invalid=Runs::new(2);invalid.push(vec![Value::Integer(7),Value::Text(text)],1).unwrap();
        assert!(remap(invalid,&source,&target,&[Some(1),Some(1),Some(0)]).is_err());
    }
    #[test]
    fn identity_type_change_and_finish_preserve_the_unique_row_allocation(){
        use LogicalType::*;
        let a=Schema{names:vec!["x".into()],types:vec![BigInt],untyped:vec![false]};
        let b=Schema{names:a.names.clone(),types:vec![HugeInt],untyped:vec![false]};
        let row=vec![Value::Integer(7)];let ptr=row.as_ptr();
        let mut runs=Runs::new(1);runs.push(row,1).unwrap();
        let runs=remap(runs,&a,&b,&[Some(0)]).unwrap();
        assert_eq!(runs.items[0].0.as_ptr(),ptr);
        let ResultSet::Rows{rows,..}=finish(runs,b.names,&[],0,None,1).unwrap()else{panic!("rows");};
        assert_eq!(rows[0].as_ptr(),ptr);
    }
    #[test]
    fn text_literal_sets_preserve_unicode_null_and_duplicates(){
        let mut db=Database::default();
        let q="VALUES ('ä'),('東京'),('ä'),(NULL) UNION ALL VALUES ('O''Brien') ORDER BY 1 NULLS LAST";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("O'Brien".into())],vec![Value::Text("ä".into())],
            vec![Value::Text("ä".into())],vec![Value::Text("東京".into())],vec![Value::Null]]);
    }
}


#[cfg(test)]
mod interval_set_tests{
    use super::*;
    use crate::temporal::Interval;
    fn v(months:i32,days:i32,micros:i64)->Value{Value::Interval(Interval{months,days,micros})}
    #[test]
    fn interval_equivalence_does_not_destroy_calendar_payload(){
        let a=v(1,0,0);let b=v(0,30,0);let c=v(0,29,crate::temporal::MICROS_PER_DAY);
        let mut l=Runs::new(1);let mut r=Runs::new(1);
        l.push(vec![a.clone()],2).unwrap();r.push(vec![b.clone()],1).unwrap();
        let all=apply(SetOp{kind:SetKind::Union,all:true,by_name:false},l,r).unwrap();
        assert_eq!(all.items,vec![(vec![a.clone()],2),(vec![b],1)]);
        let mut r=Runs::new(1);r.push(vec![c],1).unwrap();
        let result=apply(SetOp{kind:SetKind::Except,all:true,by_name:false},all,r).unwrap();
        assert_eq!(result.items.iter().map(|(_,n)|n).sum::<usize>(),2);
        let mut l=Runs::new(1);let mut r=Runs::new(1);
        l.push(vec![v(1,-4,0)],1).unwrap();r.push(vec![v(0,26,0)],1).unwrap();
        let result=apply(SetOp{kind:SetKind::Intersect,all:false,by_name:false},l,r).unwrap();
        assert_eq!(result.items.len(),1);
    }
    #[test]
    fn interval_set_sql_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x INTERVAL)").unwrap();
        db.execute("CREATE TABLE b(x INTERVAL)").unwrap();
        db.execute("INSERT INTO a VALUES ('1 month'),('30 days'),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES ('720 hours'),(NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("TABLE a UNION TABLE b").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![v(1,0,0)],vec![Value::Null]]);
        let ResultSet::Rows{rows,..}=db.execute("TABLE a INTERSECT ALL TABLE b").unwrap()else{panic!("rows");};
        assert_eq!(rows.len(),2);
        db.execute("CREATE TABLE out AS TABLE a UNION ALL TABLE b").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Interval][..]));
        let ResultSet::Rows{rows,..}=db.execute("TABLE out").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![v(1,0,0)],vec![v(0,30,0)],vec![Value::Null],vec![v(0,0,2_592_000_000_000)],vec![Value::Null]]);
    }
    #[test]
    fn interval_key_handles_full_storage_range(){
        let a=Interval{months:i32::MAX,days:i32::MAX,micros:i64::MAX};
        let b=Interval{months:i32::MIN,days:i32::MIN,micros:i64::MIN};
        assert!(interval_key(&a)>i128::from(i64::MAX));
        assert!(interval_key(&b)<i128::from(i64::MIN));
        assert!(common_schema(&[LogicalType::Interval],&[LogicalType::BigInt]).is_err());
    }
}


#[cfg(test)]
mod nested_set_domains_tests{
    use super::*;
    use crate::nested::{Field,NestedType as N,NestedValue as V,catalog_type,catalog_schema};
    fn field(name:&str,t:N)->Field{Field{name:name.into(),ty:t}}
    fn scalar(t:LogicalType)->N{N::Scalar(t)}
    fn encode(s:&N,v:&V)->Value{
        let bytes=s.encode_value(v).unwrap().into();
        match catalog_type(s).unwrap(){
            LogicalType::Nested(t)=>Value::Nested(t,bytes),
            LogicalType::Map(k,v)=>Value::Map(k,v,bytes),
            _=>panic!("schema-backed type"),
        }
    }
    #[test]
    fn nested_struct_and_sequence_widen_exactly(){
        let a=N::Struct(vec![field("id",scalar(LogicalType::Integer)),field("v",N::Array(Box::new(scalar(LogicalType::Integer)),2))]);
        let b=N::Struct(vec![field("id",scalar(LogicalType::BigInt)),field("v",N::List(Box::new(scalar(LogicalType::BigInt))))]);
        let at=catalog_type(&a).unwrap();let bt=catalog_type(&b).unwrap();
        assert_eq!(common_schema(&[at],&[bt]).unwrap(),vec![bt]);
        let v=V::Struct(vec![V::Integer(7),V::Sequence(vec![V::Integer(9),V::Null])]);
        assert_eq!(normalize(encode(&a,&v),bt).unwrap(),encode(&b,&v));
        let extra=N::Struct(vec![field("other",scalar(LogicalType::BigInt))]);
        let target=common_schema(&[at],&[catalog_type(&extra).unwrap()]).unwrap()[0];
        let N::Struct(fields)=catalog_schema(target).unwrap()else{panic!("struct");};
        assert_eq!(fields.iter().map(|f|f.name.as_str()).collect::<Vec<_>>(),vec!["id","v","other"]);
    }
    #[test]
    fn map_value_widening_preserves_keys_and_nulls(){
        let key=Box::new(scalar(LogicalType::BigInt));
        let a=N::Map(key.clone(),Box::new(scalar(LogicalType::Integer)));
        let b=N::Map(key,Box::new(scalar(LogicalType::BigInt)));
        let at=catalog_type(&a).unwrap();let bt=catalog_type(&b).unwrap();
        let target=common_schema(&[at],&[bt]).unwrap()[0];
        assert_eq!(catalog_schema(target).unwrap(),b);
        let v=V::Map(vec![(V::Integer(1),V::Integer(2)),(V::Integer(3),V::Null)]);
        assert_eq!(normalize(encode(&a,&v),target).unwrap(),encode(&b,&v));
        let mixed=N::Map(Box::new(scalar(LogicalType::Integer)),Box::new(scalar(LogicalType::BigInt)));
        assert_eq!(common_schema(&[at],&[catalog_type(&mixed).unwrap()]).unwrap(),vec![bt]);
        let bad=N::Map(Box::new(scalar(LogicalType::Varchar)),Box::new(scalar(LogicalType::BigInt)));
        assert!(common_schema(&[at],&[catalog_type(&bad).unwrap()]).is_err());
    }
    #[test]
    fn struct_union_normalizes_before_deduplication(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x INTEGER)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(2)").unwrap();
        db.execute("CREATE TABLE c AS SELECT struct_pack(x:=x) AS s FROM a UNION SELECT struct_pack(x:=x) AS s FROM b").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT struct_extract(s,'x') FROM c ORDER BY 1 NULLS LAST").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1)],vec![Value::Integer(2)],vec![Value::Null]]);
    }
}


#[cfg(test)]
mod struct_set_field_union_tests{
    use super::*;
    use crate::nested::{Field,NestedType as N,NestedValue as V,catalog_type,catalog_schema};
    fn field(name:&str,t:LogicalType)->Field{Field{name:name.into(),ty:N::Scalar(t)}}
    #[test]
    fn reorder_and_null_extend_without_dropping_fields(){
        let a=N::Struct(vec![field("x",LogicalType::Integer),field("y",LogicalType::Varchar)]);
        let b=N::Struct(vec![field("Y",LogicalType::Varchar),field("z",LogicalType::Boolean),field("x",LogicalType::BigInt)]);
        let expected=N::Struct(vec![field("x",LogicalType::BigInt),field("y",LogicalType::Varchar),field("z",LogicalType::Boolean)]);
        let t=common_schema(&[catalog_type(&a).unwrap()],&[catalog_type(&b).unwrap()]).unwrap()[0];
        assert_eq!(catalog_schema(t).unwrap(),expected);
        assert!(nested_embeds(&b,&expected));
        assert!(!nested_embeds(&expected,&a));
        assert_eq!(embed_nested(&a,&expected,V::Struct(vec![V::Integer(1),V::Text("x".into())])).unwrap(),
            V::Struct(vec![V::Integer(1),V::Text("x".into()),V::Null]));
        assert_eq!(embed_nested(&b,&expected,V::Struct(vec![V::Text("y".into()),V::Boolean(true),V::Integer(2)])).unwrap(),
            V::Struct(vec![V::Integer(2),V::Text("y".into()),V::Boolean(true)]));
        assert_eq!(embed_nested(&a,&expected,V::Null).unwrap(),V::Null);
    }
    #[test]
    fn set_sql_matches_fields_by_name_and_fills_missing_fields(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x INTEGER,y VARCHAR)").unwrap();
        db.execute("CREATE TABLE b(y VARCHAR,x BIGINT,z BOOLEAN)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'a'),(2,'b')").unwrap();
        db.execute("INSERT INTO b VALUES ('a',1,NULL),('c',3,TRUE)").unwrap();
        db.execute("CREATE TABLE c AS SELECT struct_pack(x:=x,y:=y) AS s FROM a UNION SELECT struct_pack(y:=y,x:=x,z:=z) AS s FROM b").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT struct_extract(s,'x'),struct_extract(s,'y'),struct_extract(s,'z') FROM c ORDER BY 1").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("a".into()),Value::Null],
            vec![Value::Integer(2),Value::Text("b".into()),Value::Null],
            vec![Value::Integer(3),Value::Text("c".into()),Value::Boolean(true)]]);
    }
}


#[cfg(test)]
mod exact_map_key_embedding_tests{
    use super::*;
    use crate::nested::{NestedType as N,NestedValue as V,catalog_type,catalog_schema};
    #[test]
    fn exact_numeric_keys_and_values_widen_together(){
        let a=N::Map(Box::new(N::Scalar(LogicalType::Integer)),Box::new(N::Scalar(LogicalType::SmallInt)));
        let b=N::Map(Box::new(N::Scalar(LogicalType::BigInt)),Box::new(N::Scalar(LogicalType::BigInt)));
        let at=catalog_type(&a).unwrap();let bt=catalog_type(&b).unwrap();
        assert_eq!(common_schema(&[at],&[bt]).unwrap(),vec![bt]);
        let v=V::Map(vec![(V::Integer(-1),V::Integer(7)),(V::Integer(1),V::Null)]);
        let encoded=a.encode_value(&v).unwrap();
        let source=match at{LogicalType::Map(k,v)=>Value::Map(k,v,encoded.into()),LogicalType::Nested(s)=>Value::Nested(s,encoded.into()),_=>panic!("map")};
        let normalized=normalize(source,bt).unwrap();
        let bytes=match normalized{Value::Map(_,_,b)|Value::Nested(_,b)=>b,_=>panic!("map")};
        assert_eq!(catalog_schema(bt).unwrap().decode_value(&bytes).unwrap(),v);
    }
    #[test]
    fn decimal_key_embedding_preserves_adjacent_large_keys(){
        use crate::numeric::DecimalType;
        let a=N::Map(Box::new(N::Scalar(LogicalType::BigInt)),Box::new(N::Scalar(LogicalType::Boolean)));
        let b=N::Map(Box::new(N::Scalar(LogicalType::Decimal(DecimalType::new(21,2).unwrap()))),Box::new(N::Scalar(LogicalType::Boolean)));
        let at=catalog_type(&a).unwrap();let bt=catalog_type(&b).unwrap();
        assert_eq!(common_schema(&[at],&[bt]).unwrap(),vec![bt]);
        let v=V::Map(vec![(V::Integer(9007199254740992),V::Boolean(true)),(V::Integer(9007199254740993),V::Null)]);
        let v=embed_nested(&a,&b,v).unwrap();
        assert_eq!(v,V::Map(vec![(V::Decimal(900719925474099200),V::Boolean(true)),(V::Decimal(900719925474099300),V::Null)]));
        assert!(b.encode_value(&v).is_ok());
        let bad=N::Map(Box::new(N::Scalar(LogicalType::Double)),Box::new(N::Scalar(LogicalType::Boolean)));
        assert!(nested_common(&a,&bad).is_none());
    }
}
