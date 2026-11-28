//! Wide typed output and aggregation over the existing Table visitor.
use super::*;
use super::mean::Mean;
use crate::predicate::FilterProgram;
use crate::query::{PreparedAggregate,Selection,aggregate_computed_block};

fn read_value(block:&PredicateBlock,types:&[LogicalType],dictionary:&Dictionary,c:usize,row:usize)->Value{
    read_value_at(block,types[c],dictionary,wide::start(types,c),row)
}
// Decode a logical field from an arbitrary projected native lane offset.
// Used by both the typed scan and the physical relational join.
pub(super) fn read_value_at(block:&PredicateBlock,t:LogicalType,dictionary:&Dictionary,lane:usize,row:usize)->Value{
    let Some(h)=block.column(lane).and_then(|c|c.get(row))else{return Value::Null;};
    if t==LogicalType::Varchar{return Value::Text(dictionary.get(h).expect("validated dictionary ID").clone());}
    if t==LogicalType::Boolean{return Value::Boolean(h!=0);}
    if t.is_float(){return Value::Float(crate::numeric::logical_key(t,h));}
    if let LogicalType::Decimal(ty)=t{
        let low=if t.is_wide(){block.column(lane+1).and_then(|c|c.get(row))}else{None};
        return Value::Decimal(crate::numeric::decimal_read(ty,h,low).expect("validated decimal coefficient"));
    }
    let value=if t.is_wide(){
        block.column(lane+1).and_then(|c|c.get(row)).and_then(|l|wide::combine(t,h,l))
    }else{Some(wide::Integer::Signed(t.decode(h)))};
    match value{
        None=>Value::Null,Some(wide::Integer::Signed(v))=>Value::Integer(v),
        Some(wide::Integer::Unsigned(v))=>Value::Unsigned(v),
    }
}
enum Projection{Column(usize),Expression(super::numeric_expr::Bound),Regex(usize,Option<std::sync::Arc<[i64]>>),Transform(usize,std::sync::Arc<[Value]>),Pattern(usize,Option<std::sync::Arc<[i64]>>,bool)}
impl Projection{
    fn compressed(&self,block:&PredicateBlock,types:&[LogicalType])->Option<Column>{
        match self{Self::Expression(e)=>e.compressed(block,types),_=>None}
    }
    fn read_prepared(&self,prepared:Option<&Column>,block:&PredicateBlock,types:&[LogicalType],dictionary:&Dictionary,row:usize)->Result<Value,QueryError>{
        if let (Self::Expression(e),Some(c))=(self,prepared){return e.read_compressed(c,row);}
        self.read(block,types,dictionary,row)
    }
    fn read(&self,block:&PredicateBlock,types:&[LogicalType],dictionary:&Dictionary,row:usize)->Result<Value,QueryError>{
        Ok(match self{
            Self::Expression(e)=>return e.eval(block,types,dictionary,row),
            Self::Column(c)=>read_value(block,types,dictionary,*c,row),
            Self::Regex(c,Some(ids))=>block.column(wide::start(types,*c)).and_then(|c|c.get(row))
                .map_or(Value::Null,|id|Value::Boolean(ids.binary_search(&id).is_ok())),
            Self::Regex(_,None)=>Value::Null,
            Self::Pattern(c,Some(ids),negated)=>block.column(wide::start(types,*c)).and_then(|c|c.get(row))
                .map_or(Value::Null,|id|Value::Boolean(ids.binary_search(&id).is_ok()!=*negated)),
            Self::Pattern(_,None,_)=>Value::Null,
            Self::Transform(c,values)=>block.column(wide::start(types,*c)).and_then(|c|c.get(row))
                .map_or(Value::Null,|id|values[id as usize].clone()),
        })
    }
}
#[derive(Clone,Copy)]
enum Output{Key(usize),Agg(usize)}
#[derive(Clone,Copy)]
struct Operation{kind:Agg,column:Option<usize>,expression:Option<usize>,ty:Option<LogicalType>}
enum State{Value(Value),Mean(Mean)}
impl State{
    fn new(op:Operation)->Self{
        if op.kind==Agg::Avg{Self::Mean(Mean::new(op.ty.expect("bound AVG type")).expect("admitted AVG"))}
        else{Self::Value(if op.kind==Agg::Count{Value::Count(0)}else{Value::Null})}
    }
    fn finish(self)->Result<Value,QueryError>{match self{Self::Value(v)=>Ok(v),Self::Mean(m)=>m.finish()}}
    fn add(&mut self,op:Operation,v:Value)->Result<(),QueryError>{
        match self{Self::Value(dst)=>accumulate(dst,op,v),Self::Mean(m)=>m.add(&v)}
    }
}
fn accumulate(dst:&mut Value,op:Operation,value:Value)->Result<(),QueryError>{
    if value==Value::Null{return Ok(());}
    if op.kind==Agg::Count{
        let Value::Count(n)=dst else{return Err(QueryError::InvalidBindings);};
        *n=n.checked_add(1).ok_or(QueryError::Overflow)?;return Ok(());
    }
    if op.kind==Agg::Sum{
        if let Value::Decimal(d)=&value{
            let ty=crate::numeric::DecimalType::new(38,d.ty().scale()).expect("valid scale");
            let prior=match dst{Value::Null=>0,Value::Decimal(v)=>v.coefficient(),_=>return Err(QueryError::InvalidBindings)};
            let sum=prior.checked_add(d.coefficient()).ok_or(QueryError::Overflow)?;
            *dst=Value::Decimal(crate::numeric::Decimal::from_scaled(ty,sum).map_err(|_|QueryError::Overflow)?);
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
    if *dst==Value::Null || compare_values(&value,dst,op.kind==Agg::Max,false)==Ordering::Less{*dst=value;}
    Ok(())
}
// Bind the original-coordinate aggregate plan once per query. All
// operations sharing a computed argument also share one native lane.
struct ComputedAggregate{
    plan:PreparedAggregate,
    sources:Vec<(bool,usize)>, // (computed expression, source index)
    result_types:Vec<Option<LogicalType>>,
}
impl ComputedAggregate{
    fn bind(operations:&[Operation],expressions:&[super::numeric_expr::Bound],types:&[LogicalType])
        ->Result<Option<Self>,QueryError>
    {
        if expressions.is_empty()&&!operations.iter().any(|o|o.kind==Agg::Avg){return Ok(None);}
        let mut sources=Vec::new();let mut slots=BTreeMap::new();
        let mut native=Vec::new();let mut result_types=Vec::new();
        for op in operations{
            let source=op.expression.map(|i|(true,i)).or_else(||op.column.map(|i|(false,i)));
            let Some((computed,index))=source else{
                if op.kind!=Agg::Count{return Ok(None);}
                native.push(Aggregate::CountRows);result_types.push(None);continue;
            };
            let ty=if computed{expressions[index].ty}else{types[index]};
            let result=if op.kind==Agg::Count{None}else if op.kind==Agg::Avg{
                // Native summaries only for unbiased signed coordinates.
                if !(ty.is_decimal()&&!ty.is_wide()||(ty.signed()||ty.unsigned())&&ty!=LogicalType::UBigInt){return Ok(None);}
                None
            }else{
                if let LogicalType::Decimal(d)=ty{
                    if d.physical_lanes()!=1{return Ok(None);}
                    Some(LogicalType::Decimal(if op.kind==Agg::Sum{crate::numeric::DecimalType::new(38,d.scale()).expect("valid scale")}else{d}))
                }else if (ty.signed()||ty.unsigned())&&ty!=LogicalType::UBigInt{
                    Some(ty)
                }else{return Ok(None);}
            };
            let slot=*slots.entry((computed,index)).or_insert_with(||{
                let i=sources.len();sources.push((computed,index));i
            });
            native.push(match op.kind{
                Agg::Count=>Aggregate::Count(slot),Agg::Sum=>Aggregate::Sum(slot),
                Agg::Min=>Aggregate::Min(slot),Agg::Max=>Aggregate::Max(slot),Agg::Avg=>Aggregate::Sum(slot),
            });
            if op.kind==Agg::Avg{native.push(Aggregate::Count(slot));}
            result_types.push(result);
        }
        let plan=PreparedAggregate::compile(sources.len(),None,&native)?;
        Ok(Some(Self{plan,sources,result_types}))
    }
    fn consume(&self,block:&PredicateBlock,selection:Selection<'_>,prepared:&[Option<Column>],
        types:&[LogicalType],operations:&[Operation],states:&mut [State])->Result<bool,QueryError>
    {
        let mut columns=Vec::with_capacity(self.sources.len());
        for &(computed,index) in &self.sources{
            let c=if computed{prepared[index].as_ref()}else{block.column(wide::start(types,index))};
            let Some(c)=c else{return Ok(false);};columns.push(c.clone());
        }
        // Every possible narrow-decimal prefix in this block must fit
        // DECIMAL(38,scale), not merely its final sum after cancellation.
        // This preserves the checked row-fold error semantics.
        let limit=10i128.pow(38)-1;
        let bound=(selection.selected_count() as i128)*(10i128.pow(18)-1);
        for ((op,state),ty) in operations.iter().zip(states.iter()).zip(&self.result_types){
            if op.kind==Agg::Sum{
                let prior=match state{State::Value(Value::Null)=>0,State::Value(Value::Decimal(d))=>d.coefficient(),State::Value(Value::Integer(n))=>*n,_=>return Ok(false)};
                let max=if ty.is_some_and(|t|t.is_decimal()){limit-bound}else{i128::MAX-(selection.selected_count() as i128)*(1i128<<63)};
                if prior.unsigned_abs()>(max as u128){return Ok(false);}
            }
        }
        let computed=PredicateBlock::from_columns(block.row_count(),columns,cache_limit()).map_err(QueryError::from)?;
        let mut summaries=aggregate_computed_block(&computed,selection,&self.plan)?.into_iter();
        for ((op,state),ty) in operations.iter().zip(states.iter_mut()).zip(&self.result_types){
            let summary=summaries.next().ok_or(QueryError::InvalidBindings)?;
            if op.kind==Agg::Avg{
                let (State::Mean(m),AggregateValue::Integer(n),Some(AggregateValue::Count(count)))=(state,summary,summaries.next())
                    else{return Err(QueryError::InvalidBindings);};
                m.add_summary(n,count)?;continue;
            }
            let State::Value(state)=state else{return Err(QueryError::InvalidBindings);};
            match summary{
                AggregateValue::Count(n)=>{
                    let Value::Count(total)=state else{return Err(QueryError::InvalidBindings);};
                    *total=total.checked_add(n).ok_or(QueryError::Overflow)?;
                }
                AggregateValue::Integer(None)=>{},
                AggregateValue::Integer(Some(n))=>{
                    let ty=ty.ok_or(QueryError::InvalidBindings)?;
                    let value=if let LogicalType::Decimal(ty)=ty{
                        Value::Decimal(crate::numeric::Decimal::from_scaled(ty,n).map_err(|_|QueryError::Overflow)?)
                    }else{Value::Integer(n)};
                    accumulate(state,*op,value)?;
                }
            }
        }
        Ok(true)
    }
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
        let mut expressions=Vec::new();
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
                    if *a==Agg::Sum && c.is_some_and(|c|matches!(types[c],LogicalType::UHugeInt|LogicalType::Varchar)){return Err(error("SUM not supported for this type"));}
                    let label=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
                    headings.push(alias.clone().unwrap_or_else(||format!("{label}({})",n.as_ref().map_or("*",|n|n.column.as_str()))));
                    let ty=c.map(|i|types[i]);
                    if *a==Agg::Avg{super::numeric_expr::aggregate_type(*a,ty.ok_or_else(||error("AVG requires an argument"))?)?;}
                    output.push(Output::Agg(operations.len()));operations.push(Operation{kind:*a,column:c,expression:None,ty});
                }
                Item::Expression(e)=>{
                    if aggregated{return Err(error("computed GROUP BY projection not yet supported"));}
                    let bound=super::numeric_expr::bind(e,types,bind)?;
                    headings.push(alias.clone().unwrap_or_else(||e.label()));
                    projection.push(Projection::Expression(bound));
                }
                Item::AggregateExpression(a,e)=>{
                    let bound=super::numeric_expr::bind(e,types,bind)?;
                    super::numeric_expr::aggregate_type(*a,bound.ty)?;
                    let label=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
                    headings.push(alias.clone().unwrap_or_else(||format!("{label}({})",e.label())));
                    output.push(Output::Agg(operations.len()));
                    // Repeated SUM/COUNT/MIN/MAX arguments share one
                    // bound expression and one evaluation per row.
                    let ty=bound.ty;
                    let slot=if let Some(i)=expressions.iter().position(|v|v==&bound){i}
                        else{let i=expressions.len();expressions.push(bound);i};
                    operations.push(Operation{kind:*a,column:None,expression:Some(slot),ty:Some(ty)});
                }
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
        // A narrow DECIMAL coefficient is already the native signed
        // coordinate. COUNT and exact SUM/MIN/MAX can use the existing
        // mask/affine/constant aggregate kernels without decoding rows.
        // Never send floating order keys or wide half-coordinates to SUM.
        let decimal_native=aggregated&&group.is_empty()&&expressions.is_empty()&&!operations.iter().any(|o|o.kind==Agg::Avg)
            &&operations.iter().any(|o|o.column.is_some_and(|c|types[c].is_decimal()))
            &&operations.iter().all(|o|o.kind==Agg::Count||o.column.is_some_and(|c|types[c].is_decimal()&&!types[c].is_wide()));
        if decimal_native{
            if self.limits.max_groups==0{return Err(QueryError::GroupLimit.into());}
            let native=operations.iter().map(|o|{
                let lane=o.column.map(|c|wide::start(types,c));
                match (o.kind,lane){
                    (Agg::Count,None)=>Aggregate::CountRows,
                    (Agg::Count,Some(c))=>Aggregate::Count(c),
                    (Agg::Sum,Some(c))=>Aggregate::Sum(c),
                    (Agg::Min,Some(c))=>Aggregate::Min(c),
                    (Agg::Max,Some(c))=>Aggregate::Max(c),
                    _=>unreachable!("bound decimal aggregate"),
                }
            }).collect::<Vec<_>>();
            let values=table.aggregate(filter,&native)?;
            let values=operations.iter().zip(values).map(|(op,value)|->Result<Value,QueryError>{
                match value{
                    AggregateValue::Count(n)=>Ok(Value::Count(n)),
                    AggregateValue::Integer(None)=>Ok(Value::Null),
                    AggregateValue::Integer(Some(n))=>{
                        let LogicalType::Decimal(mut ty)=types[op.column.ok_or(QueryError::InvalidBindings)?]else{return Err(QueryError::InvalidBindings);};
                        if op.kind==Agg::Sum{ty=crate::numeric::DecimalType::new(38,ty.scale()).expect("valid scale");}
                        crate::numeric::Decimal::from_scaled(ty,n).map(Value::Decimal).map_err(|_|QueryError::Overflow)
                    }
                }
            }).collect::<Result<Vec<_>,_>>()?;
            let row=output.iter().map(|o|match o{Output::Agg(i)=>values[*i].clone(),Output::Key(_)=>unreachable!("ungrouped")}).collect();
            return finish_rows(vec![row],headings,&order,s.offset,s.limit,self.limits.max_result_rows);
        }
        let program=filter.map(|p|FilterProgram::compile(table.column_count(),p)).transpose().map_err(QueryError::from)?;
        let mut rows=Vec::new();
        if aggregated{
            let mut lanes=Vec::new();
            for &c in &group{
                let start=wide::start(types,c);lanes.push(start);if types[c].is_wide(){lanes.push(start+1);}
            }
            let mut groups=BTreeMap::<Vec<Option<i64>>,(Vec<Value>,Vec<State>)>::new();
            let cap=self.limits.max_groups;
            if group.is_empty(){
                if cap==0{return Err(QueryError::GroupLimit.into());}
                groups.insert(Vec::new(),(Vec::new(),operations.iter().copied().map(State::new).collect()));
            }
            let mut observed=Vec::with_capacity(expressions.len());
            let computed_plan=ComputedAggregate::bind(&operations,&expressions,types)?;
            table.visit_indexed(program.as_ref(),|_,block,selection|{
                let prepared=expressions.iter().map(|e|e.compressed(block,types)).collect::<Vec<_>>();
                // A certified single grouping tuple is also reducible in
                // one observation. Mixed NULL/non-NULL keys are not uniform.
                if let Some(plan)=&computed_plan{
                    let uniform=lanes.iter().map(|&i|{
                        let c=block.column(i).expect("bound lane");
                        match c.range(){
                            None=>Some(None),
                            Some((a,b)) if a==b&&c.validity_words().is_none()=>Some(Some(a)),
                            _=>None,
                        }
                    }).collect::<Option<Vec<_>>>();
                    if let Some(key)=uniform{
                        if !groups.contains_key(&key){
                            if groups.len()>=cap{return Err(QueryError::GroupLimit);}
                            let row=selection.rows().next().expect("nonempty selection");
                            groups.insert(key.clone(),(group.iter().map(|&c|read_value(block,types,&dictionary,c,row)).collect(),operations.iter().copied().map(State::new).collect()));
                        }
                        let (_,state)=groups.get_mut(&key).expect("group");
                        if plan.consume(block,selection,&prepared,types,&operations,state)?{return Ok(());}
                    }
                }
                for row in selection.rows(){
                    let key=lanes.iter().map(|&c|block.column(c).expect("bound lane").get(row)).collect::<Vec<_>>();
                    if !groups.contains_key(&key){
                        if groups.len()>=cap{return Err(QueryError::GroupLimit);}
                        groups.insert(key.clone(),(group.iter().map(|&c|read_value(block,types,&dictionary,c,row)).collect(),operations.iter().copied().map(State::new).collect()));
                    }
                    let (_,state)=groups.get_mut(&key).expect("group");
                    observed.clear();
                    for (e,c) in expressions.iter().zip(&prepared){observed.push(if let Some(c)=c{e.read_compressed(c,row)?}else{e.eval(block,types,&dictionary,row)?});}
                    for (dst,op) in state.iter_mut().zip(operations.iter().copied()){
                        let value=if let Some(e)=op.expression{observed[e].clone()}
                            else{op.column.map_or(Value::Integer(1),|c|read_value(block,types,&dictionary,c,row))};
                        dst.add(op,value)?;
                    }
                }
                Ok(())
            })?;
            for (_, (keys,values)) in groups{
                let values=values.into_iter().map(State::finish).collect::<Result<Vec<_>,_>>()?;
                rows.push(output.iter().map(|o|match o{Output::Key(i)=>keys[*i].clone(),Output::Agg(i)=>values[*i].clone()}).collect());
            }
        }else if order.is_empty(){
            let mut skip=s.offset;let cap=s.limit.unwrap_or(usize::MAX);let max=self.limits.max_result_rows;
            table.visit_indexed(program.as_ref(),|_,block,selection|{
                if rows.len()>=cap{return Ok(());}
                let prepared=projection.iter().map(|p|p.compressed(block,types)).collect::<Vec<_>>();
                for row in selection.rows(){
                    if skip>0{skip-=1;continue;}
                    if rows.len()>=cap{break;}
                    if rows.len()>=max{return Err(QueryError::JoinOutputLimit);}
                    rows.push(projection.iter().zip(&prepared).map(|(v,c)|v.read_prepared(c.as_ref(),block,types,&dictionary,row)).collect::<Result<Vec<_>,_>>()?);
                }
                Ok(())
            })?;
            return Ok(ResultSet::Rows{columns:headings,rows});
        }else{
            let bound=self.limits.max_table_rows;
            table.visit_indexed(program.as_ref(),|_,block,selection|{
                if selection.selected_count()>bound.saturating_sub(rows.len()){return Err(QueryError::JoinOutputLimit);}
                let prepared=projection.iter().map(|p|p.compressed(block,types)).collect::<Vec<_>>();
                for row in selection.rows(){rows.push(projection.iter().zip(&prepared).map(|(v,c)|v.read_prepared(c.as_ref(),block,types,&dictionary,row)).collect::<Result<Vec<_>,_>>()?);}
                Ok(())
            })?;
        }
        finish_rows(rows,headings,&order,s.offset,s.limit,self.limits.max_result_rows)
    }
}
