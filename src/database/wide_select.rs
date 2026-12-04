//! Wide typed output and aggregation over the existing Table visitor.
use super::*;
use crate::predicate::FilterProgram;

// Preserve the existing two-lane key width for an INTERVAL but
// replace raw calendar fields by an ordered exact comparison coordinate.
// Other fixed-domain columns retain their native lane identities.
pub(super) enum GroupKeyField{Raw(usize),Interval(usize)}
pub(super) fn group_key_fields(types:&[LogicalType],columns:&[usize])->Vec<GroupKeyField>{
    let mut fields=Vec::new();
    for &c in columns{
        let lane=wide::start(types,c);
        if types[c]==LogicalType::Interval{fields.push(GroupKeyField::Interval(lane));}
        else{
            fields.push(GroupKeyField::Raw(lane));
            if types[c].is_wide(){fields.push(GroupKeyField::Raw(lane+1));}
        }
    }
    fields
}
pub(super) fn group_key(block:&PredicateBlock,fields:&[GroupKeyField],row:usize)->Vec<Option<i64>>{
    let mut out=Vec::with_capacity(fields.len());
    let read=|lane|block.column(lane).expect("bound grouping lane").get(row);
    for field in fields{
        match *field{
            GroupKeyField::Raw(lane)=>out.push(read(lane)),
            GroupKeyField::Interval(lane)=>{
                if let (Some(h),Some(l))=(read(lane),read(lane+1)){
                    let n=super::set_ops::interval_key(&crate::temporal::Interval::from_lanes(h,l));
                    out.push(Some((n>>64) as i64));
                    out.push(Some(((n as u64)^(1u64<<63)) as i64));
                }else{out.push(None);out.push(None);}
            }
        }
    }
    out
}
fn read_value(block:&PredicateBlock,types:&[LogicalType],dictionary:&Dictionary,c:usize,row:usize)->Value{
    read_value_at(block,types[c],dictionary,wide::start(types,c),row)
}
// Decode a logical field from an arbitrary projected native lane offset.
// Used by both the typed scan and the physical relational join.
pub(super) fn read_value_at(block:&PredicateBlock,t:LogicalType,dictionary:&Dictionary,lane:usize,row:usize)->Value{
    let Some(h)=block.column(lane).and_then(|c|c.get(row))else{return Value::Null;};
    if t.decimal_element().is_some(){return Value::DecimalList(crate::list::decimal_decode(t,dictionary.get_blob(h).expect("validated decimal LIST ID")).expect("validated decimal LIST bytes").into());}
    if t.float_element().is_some(){return Value::FloatList(crate::list::float_value_keys(t,dictionary.get_blob(h).expect("validated float LIST ID")).expect("validated float LIST bytes").into());}
    if t.is_bool_sequence(){return Value::BoolList(crate::list::bool_decode(dictionary.get_blob(h).expect("validated boolean LIST ID")).expect("validated boolean LIST bytes").into());}
    if t.is_text_sequence(){return Value::TextList(crate::list::text_decode(dictionary.get_blob(h).expect("validated text LIST ID")).expect("validated text LIST bytes").into());}
    if t.is_ubigint_sequence(){return Value::UBigIntList(crate::list::unsigned_decode(dictionary.get_blob(h).expect("validated UBIGINT LIST ID")).expect("validated UBIGINT LIST bytes").into());}
    if t.is_bigint_sequence(){return Value::BigIntList(crate::list::decode(dictionary.get_blob(h).expect("validated LIST ID")).expect("validated LIST bytes").into());}
    if let LogicalType::Nested(schema)=t{return Value::Nested(schema,dictionary.get_blob(h).expect("validated nested ID").clone());}
    if let LogicalType::Map(k,v)=t{return Value::Map(k,v,dictionary.get_blob(h).expect("validated MAP ID").clone());}
    if t==LogicalType::BitString{return Value::BitString(dictionary.get_blob(h).expect("validated BITSTRING ID").clone());}
    if t==LogicalType::Blob{return Value::Blob(dictionary.get_blob(h).expect("validated BLOB ID").clone());}
    if t==LogicalType::Varchar{return Value::Text(dictionary.get(h).expect("validated dictionary ID").clone());}
    if t==LogicalType::Boolean{return Value::Boolean(h!=0);}
    if t==LogicalType::Date{return Value::Date(i32::try_from(h).expect("validated DATE coordinate"));}
    if t==LogicalType::Time{return Value::Time(h);}
    if t==LogicalType::Timestamp{return Value::Timestamp(h);}
    if t==LogicalType::TimestampS{return Value::TimestampS(h);}
    if t==LogicalType::TimestampMs{return Value::TimestampMs(h);}
    if t==LogicalType::TimestampNs{return Value::TimestampNs(h);}
    if t==LogicalType::TimestampTz{return Value::TimestampTz(h);}
    if t==LogicalType::TimeTz{return Value::TimeTz(h);}
    if t==LogicalType::Uuid{return Value::Uuid(crate::uuid::decode(h,block.column(lane+1).and_then(|c|c.get(row)).expect("UUID low lane")));}
    if t==LogicalType::Interval{return Value::Interval(crate::temporal::Interval::from_lanes(h,block.column(lane+1).and_then(|c|c.get(row)).expect("validated INTERVAL lanes")));}
    if t.is_float(){return Value::Float(crate::numeric::logical_key(t,h));}
    if let LogicalType::Decimal(d)=t{
        let l=if t.is_wide(){block.column(lane+1).and_then(|c|c.get(row))}else{None};
        return Value::Decimal(crate::numeric::decode_decimal(d,h,l).expect("validated decimal coefficient"));
    }
    let value=if t.is_wide(){
        block.column(lane+1).and_then(|c|c.get(row)).and_then(|l|wide::combine(t,h,l))
    }else{Some(wide::Integer::Signed(t.decode(h)))};
    match value{
        None=>Value::Null,Some(wide::Integer::Signed(v))=>Value::Integer(v),
        Some(wide::Integer::Unsigned(v))=>Value::Unsigned(v),
    }
}
enum Projection{Column(usize),Regex(usize,Option<std::sync::Arc<[i64]>>),Transform(usize,std::sync::Arc<[Value]>),Pattern(usize,Option<std::sync::Arc<[i64]>>,bool)}
impl Projection{
    fn read(&self,block:&PredicateBlock,types:&[LogicalType],dictionary:&Dictionary,row:usize)->Value{
        match self{
            Self::Column(c)=>read_value(block,types,dictionary,*c,row),
            Self::Regex(c,Some(ids))=>block.column(wide::start(types,*c)).and_then(|c|c.get(row))
                .map_or(Value::Null,|id|Value::Boolean(ids.binary_search(&id).is_ok())),
            Self::Regex(_,None)=>Value::Null,
            Self::Pattern(c,Some(ids),negated)=>block.column(wide::start(types,*c)).and_then(|c|c.get(row))
                .map_or(Value::Null,|id|Value::Boolean(ids.binary_search(&id).is_ok()!=*negated)),
            Self::Pattern(_,None,_)=>Value::Null,
            Self::Transform(c,values)=>block.column(wide::start(types,*c)).and_then(|c|c.get(row))
                .map_or(Value::Null,|id|values[id as usize].clone()),
        }
    }
}
#[derive(Clone,Copy)]
enum Output{Key(usize),Agg(usize)}
#[derive(Clone,Copy)]
struct Operation{kind:Agg,column:Option<usize>}
fn initial(op:Operation)->Value{if op.kind==Agg::Count{Value::Count(0)}else{Value::Null}}
fn accumulate(dst:&mut Value,op:Operation,block:&PredicateBlock,types:&[LogicalType],dictionary:&Dictionary,row:usize)->Result<(),QueryError>{
    let value=op.column.map_or(Value::Integer(1),|c|read_value(block,types,dictionary,c,row));
    accumulate_value(dst,op.kind,value)
}
pub(super) fn accumulate_value(dst:&mut Value,kind:Agg,value:Value)->Result<(),QueryError>{
    if kind==Agg::Avg{return Err(QueryError::InvalidBindings);}
    if value==Value::Null{return Ok(());}
    if kind==Agg::Count{
        let Value::Count(n)=dst else{return Err(QueryError::InvalidBindings);};
        *n=n.checked_add(1).ok_or(QueryError::Overflow)?;return Ok(());
    }
    if kind==Agg::Sum{
        if let Value::Decimal(v)=&value{
            let target=crate::numeric::DecimalType::new(38,v.ty().scale()).expect("valid scale");
            let prior=match dst{
                Value::Null=>0,
                Value::Decimal(d) if d.ty()==target=>d.coefficient(),
                _=>return Err(QueryError::InvalidBindings),
            };
            let n=prior.checked_add(v.coefficient()).ok_or(QueryError::Overflow)?;
            *dst=Value::Decimal(crate::numeric::Decimal::from_scaled(target,n).map_err(|_|QueryError::Overflow)?);
            return Ok(());
        }
        if let Some(v)=value.as_float(){
            let prior=if *dst==Value::Null{0.0}else{dst.as_float().ok_or(QueryError::InvalidBindings)?};
            *dst=Value::float(prior+v);return Ok(());
        }
        let v=match value{Value::Integer(v)=>v,Value::Boolean(v)=>if v{1}else{0},_=>return Err(QueryError::InvalidBindings)};
        let prior=match dst{Value::Null=>0,Value::Integer(v)=>*v,_=>return Err(QueryError::InvalidBindings)};
        *dst=Value::Integer(prior.checked_add(v).ok_or(QueryError::Overflow)?);return Ok(());
    }
    if *dst==Value::Null || compare_values(&value,dst,kind==Agg::Max,false)==Ordering::Less{*dst=value;}
    Ok(())
}
impl Database{
    pub(super) fn select_wide(&mut self,s:&Select,schema:&[String],types:&[LogicalType],
        bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,filter:Option<&Predicate>)
        ->Result<ResultSet,DatabaseError>
    {
        let dictionary=self.catalog[&s.relations[0].table].dictionary.clone();
        let group:Vec<usize>=s.groups.iter().map(|n|bind(n).map(|c|c.column)).collect::<Result<_,_>>()?;
        let aggregated=!group.is_empty()||s.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..)));
        let mut headings=Vec::new();let mut projection=Vec::new();
        let mut operations=Vec::new();let mut output=Vec::new();
        let mut transform_budget=crate::text::TransformBudget::new();
        let mut transforms=BTreeMap::<(Option<String>,String,crate::sql::TextOp),std::sync::Arc<[Value]>>::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{
                    if aggregated{return Err(error("star in aggregate projection"));}
                    headings.extend(schema.iter().cloned());projection.extend((0..schema.len()).map(Projection::Column));
                }
                Item::Column(n)=>{
                    let c=bind(n)?.column;headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                    if aggregated{
                        let key=group.iter().position(|&i|i==c).ok_or_else(||error("column must appear in GROUP BY"))?;
                        output.push(Output::Key(key));
                    }else{projection.push(Projection::Column(c));}
                }
                Item::Regex(spec)=>{
                    if aggregated{return Err(error("regex aggregate projection not yet supported"));}
                    let c=bind(&spec.column)?.column;
                    if types[c]!=LogicalType::Varchar{return Err(error("regex requires VARCHAR"));}
                    let ids=dictionary.regex_ids(spec).map_err(DatabaseError::Sql)?;
                    projection.push(Projection::Regex(c,ids));
                    headings.push(alias.clone().unwrap_or_else(||if spec.full{"regexp_full_match".into()}else{"regexp_matches".into()}));
                }
                Item::Pattern(spec)=>{
                    if aggregated{return Err(error("pattern aggregate projection not yet supported"));}
                    let c=bind(&spec.column)?.column;
                    if types[c]!=LogicalType::Varchar{return Err(error("pattern requires VARCHAR"));}
                    let ids=dictionary.pattern_ids(spec).map_err(DatabaseError::Sql)?;
                    projection.push(Projection::Pattern(c,ids,spec.negated));
                    headings.push(alias.clone().unwrap_or_else(||spec.label().into()));
                }
                Item::TextTransform(spec)=>{
                    if aggregated{return Err(error("regex transform aggregate projection not yet supported"));}
                    let c=bind(&spec.column)?.column;
                    if types[c]!=LogicalType::Varchar{return Err(error("regex requires VARCHAR"));}
                    let key=(spec.pattern.clone(),spec.options.clone(),spec.op.clone());
                    let values=if let Some(values)=transforms.get(&key){values.clone()}else{
                        let values=dictionary.transform(spec,&mut transform_budget).map_err(DatabaseError::Sql)?;
                        transforms.insert(key,values.clone());values
                    };
                    projection.push(Projection::Transform(c,values));
                    headings.push(alias.clone().unwrap_or_else(||spec.label().into()));
                }
                Item::Aggregate(a,n)=>{
                    let c=n.as_ref().map(|n|bind(n).map(|r|r.column)).transpose()?;
                    if c.is_none()&&*a!=Agg::Count{return Err(error("missing aggregate column"));}
                    if *a==Agg::Sum && c.is_some_and(|c|matches!(types[c],LogicalType::UHugeInt|LogicalType::Varchar|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::Interval|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz|LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_))){return Err(error("SUM not supported for this type"));}
                    let label=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
                    headings.push(alias.clone().unwrap_or_else(||format!("{label}({})",n.as_ref().map_or("*",|n|n.column.as_str()))));
                    output.push(Output::Agg(operations.len()));operations.push(Operation{kind:*a,column:c});
                }
                _=>return Err(error("scalar expressions on wide schemas not yet supported")),
            }
        }
        let order=bind_order(&s.order,&headings,|n|{
            let c=bind(n)?.column;
            if aggregated{
                let key=group.iter().position(|&i|i==c).ok_or_else(||error("ORDER BY column must appear in GROUP BY"))?;
                if let Some(i)=output.iter().position(|v|matches!(v,Output::Key(k) if *k==key)){return Ok(i);}
                let i=output.len();output.push(Output::Key(key));Ok(i)
            }else{
                if let Some(i)=projection.iter().position(|v|matches!(v,Projection::Column(i) if *i==c)){return Ok(i);}
                let i=projection.len();projection.push(Projection::Column(c));Ok(i)
            }
        })?;
        let table=&mut self.catalog.get_mut(&s.relations[0].table).expect("bound table").table;
        let program=filter.map(|p|FilterProgram::compile(table.column_count(),p)).transpose().map_err(QueryError::from)?;
        let mut rows=Vec::new();
        if aggregated{
            let key_fields=group_key_fields(types,&group);
            let mut groups=BTreeMap::<Vec<Option<i64>>,(Vec<Value>,Vec<Value>)>::new();
            let cap=self.limits.max_groups;
            if group.is_empty(){
                if cap==0{return Err(QueryError::GroupLimit.into());}
                groups.insert(Vec::new(),(Vec::new(),operations.iter().copied().map(initial).collect()));
            }
            table.visit_indexed(program.as_ref(),|_,block,selection|{
                for row in selection.rows(){
                    let key=group_key(block,&key_fields,row);
                    if !groups.contains_key(&key){
                        if groups.len()>=cap{return Err(QueryError::GroupLimit);}
                        groups.insert(key.clone(),(group.iter().map(|&c|read_value(block,types,&dictionary,c,row)).collect(),operations.iter().copied().map(initial).collect()));
                    }
                    let (_,state)=groups.get_mut(&key).expect("group");
                    for (dst,op) in state.iter_mut().zip(operations.iter().copied()){accumulate(dst,op,block,types,&dictionary,row)?;}
                }
                Ok(())
            })?;
            for (_, (keys,values)) in groups{
                rows.push(output.iter().map(|o|match o{Output::Key(i)=>keys[*i].clone(),Output::Agg(i)=>values[*i].clone()}).collect());
            }
        }else if order.is_empty(){
            let mut skip=s.offset;let cap=s.limit.unwrap_or(usize::MAX);let max=self.limits.max_result_rows;
            table.visit_indexed(program.as_ref(),|_,block,selection|{
                for row in selection.rows(){
                    if skip>0{skip-=1;continue;}
                    if rows.len()>=cap{break;}
                    if rows.len()>=max{return Err(QueryError::JoinOutputLimit);}
                    rows.push(projection.iter().map(|v|v.read(block,types,&dictionary,row)).collect());
                }
                Ok(())
            })?;
            return Ok(ResultSet::Rows{columns:headings,rows});
        }else{
            let bound=self.limits.max_table_rows;
            table.visit_indexed(program.as_ref(),|_,block,selection|{
                if selection.selected_count()>bound.saturating_sub(rows.len()){return Err(QueryError::JoinOutputLimit);}
                for row in selection.rows(){rows.push(projection.iter().map(|v|v.read(block,types,&dictionary,row)).collect());}
                Ok(())
            })?;
        }
        finish_rows(rows,headings,&order,s.offset,s.limit,self.limits.max_result_rows)
    }
}
