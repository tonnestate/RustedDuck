//! Bounded logical projection over the mutation's existing row access.
//! No second SELECT, no complete-row decoding for a partial projection.
use super::{error,DatabaseError,Entry,LogicalType,ResultSet,Value};
use crate::sql::ReturnItem;
use crate::text::Dictionary;
use crate::query::QueryError;
use crate::wide::{self,Integer};

const MAX_FIELDS:usize=256;
const MAX_RESULT_CELLS:usize=8_388_608;
struct Field{lane:usize,ty:LogicalType}
pub(super) struct Output{
    fields:Vec<Field>,names:Vec<String>,rows:Vec<Vec<Value>>,limit:usize,active:bool,
}
impl Output{
    pub(super) fn bind(entry:&Entry,table:&str,items:Option<Vec<ReturnItem>>,max_rows:usize)
        ->Result<Self,DatabaseError>
    {
        let active=items.is_some();
        let mut out=Self{fields:Vec::new(),names:Vec::new(),rows:Vec::new(),limit:max_rows,active};
        for item in items.unwrap_or_default(){
            match item{
                ReturnItem::Star=>{
                    for (i,name) in entry.names.iter().enumerate(){out.add(entry,i,name.clone())?;}
                }
                ReturnItem::Column(name,alias)=>{
                    if name.qualifier.as_deref().is_some_and(|q|q!=crate::sql::object_leaf(table)){
                        return Err(error("unknown RETURNING qualifier"));
                    }
                    let i=entry.names.iter().position(|c|c==&name.column)
                        .ok_or_else(||error("unknown RETURNING column"))?;
                    out.add(entry,i,alias.unwrap_or(name.column))?;
                }
            }
        }
        if active{
            if out.fields.is_empty(){return Err(error("empty RETURNING projection"));}
            out.limit=out.limit.min(MAX_RESULT_CELLS/out.fields.len());
        }
        Ok(out)
    }
    fn add(&mut self,entry:&Entry,i:usize,name:String)->Result<(),DatabaseError>{
        if self.fields.len()>=MAX_FIELDS{return Err(error("RETURNING field limit"));}
        self.fields.push(Field{lane:wide::start(&entry.types,i),ty:entry.types[i]});
        self.names.push(name);Ok(())
    }
    pub(super) fn active(&self)->bool{self.active}
    pub(super) fn reserve_rows(&self,count:usize)->Result<(),DatabaseError>{
        if self.active&&count>self.limit.saturating_sub(self.rows.len()){
            return Err(QueryError::JoinOutputLimit.into());
        }
        Ok(())
    }
    pub(super) fn push(&mut self,dictionary:&Dictionary,get:impl Fn(usize)->Option<i64>)
        ->Result<(),DatabaseError>
    {
        if !self.active{return Ok(());}
        self.reserve_rows(1)?;
        let mut row=Vec::with_capacity(self.fields.len());
        for f in &self.fields{
            let value=match get(f.lane){
                None=>Value::Null,
                Some(h) if f.ty.decimal_element().is_some()=>Value::DecimalList(crate::list::decimal_decode(f.ty,dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?).ok_or(QueryError::InvalidBindings)?.into()),
                Some(h) if f.ty.float_element().is_some()=>Value::FloatList(crate::list::float_value_keys(f.ty,dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?).ok_or(QueryError::InvalidBindings)?.into()),
                Some(h) if f.ty.is_bool_sequence()=>Value::BoolList(crate::list::bool_decode(dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?).ok_or(QueryError::InvalidBindings)?.into()),
                Some(h) if f.ty.is_text_sequence()=>Value::TextList(crate::list::text_decode(dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?).ok_or(QueryError::InvalidBindings)?.into()),
                Some(h) if f.ty.is_ubigint_sequence()=>Value::UBigIntList(crate::list::unsigned_decode(dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?).ok_or(QueryError::InvalidBindings)?.into()),
                Some(h) if f.ty.is_bigint_sequence()=>Value::BigIntList(crate::list::decode(dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?).ok_or(QueryError::InvalidBindings)?.into()),
                Some(h) if f.ty.is_nested()=>{
                    let LogicalType::Nested(schema)=f.ty else{return Err(QueryError::InvalidBindings.into());};
                    Value::Nested(schema,dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?.clone())
                },
                Some(h) if f.ty.is_map()=>{
                    let LogicalType::Map(k,v)=f.ty else{return Err(QueryError::InvalidBindings.into());};
                    Value::Map(k,v,dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?.clone())
                },
                Some(h) if f.ty==LogicalType::BitString=>Value::BitString(dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?.clone()),
                Some(h) if f.ty==LogicalType::Blob=>Value::Blob(dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?.clone()),
                Some(h) if f.ty==LogicalType::Varchar=>{
                    Value::Text(dictionary.get(h).ok_or(QueryError::InvalidBindings)?.clone())
                }
                Some(h) if f.ty==LogicalType::Boolean=>Value::Boolean(h!=0),
                Some(h) if f.ty==LogicalType::Date=>Value::Date(i32::try_from(h).map_err(|_|QueryError::InvalidBindings)?),
                Some(h) if f.ty==LogicalType::Time=>Value::Time(h),
                Some(h) if f.ty==LogicalType::Timestamp=>Value::Timestamp(h),
                Some(h) if f.ty==LogicalType::TimestampS=>Value::TimestampS(h),
                Some(h) if f.ty==LogicalType::TimestampMs=>Value::TimestampMs(h),
                Some(h) if f.ty==LogicalType::TimestampNs=>Value::TimestampNs(h),
                Some(h) if f.ty==LogicalType::TimestampTz=>Value::TimestampTz(h),
                Some(h) if f.ty==LogicalType::TimeTz=>Value::TimeTz(h),
                Some(h) if f.ty==LogicalType::Uuid=>Value::Uuid(crate::uuid::decode(h,get(f.lane+1).ok_or(QueryError::InvalidBindings)?)),
                Some(h) if f.ty==LogicalType::Interval=>Value::Interval(crate::temporal::Interval::from_lanes(h,get(f.lane+1).ok_or(QueryError::InvalidBindings)?)),
                Some(h) if f.ty.is_float()=>Value::Float(crate::numeric::logical_key(f.ty,h)),
                Some(h) if f.ty.is_decimal()=>{
                    let LogicalType::Decimal(d)=f.ty else{unreachable!()};
                    let l=if f.ty.is_wide(){get(f.lane+1)}else{None};
                    Value::Decimal(crate::numeric::decode_decimal(d,h,l).ok_or(QueryError::InvalidBindings)?)
                }
                Some(h) if f.ty.is_wide()=>{
                    let l=get(f.lane+1).ok_or(QueryError::InvalidBindings)?;
                    match wide::combine(f.ty,h,l).ok_or(QueryError::InvalidBindings)?{
                        Integer::Signed(v)=>Value::Integer(v),
                        Integer::Unsigned(v)=>Value::Unsigned(v),
                    }
                }
                Some(h)=>Value::Integer(f.ty.decode(h)),
            };
            row.push(value);
        }
        self.rows.push(row);Ok(())
    }
    pub(super) fn finish(self,affected:usize)->ResultSet{
        if self.active{ResultSet::Rows{columns:self.names,rows:self.rows}}
        else{ResultSet::Affected(affected)}
    }
}
