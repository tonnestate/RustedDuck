//! SQL projections over the existing physical block join. Join keys
//! may have canonical dictionary coordinates; payloads are never recoded.
use super::*;
use crate::join::{PreparedJoin,JoinKind,JoinLimits};
use crate::optimizer::KeyRecodes;
use crate::sql::JoinType;
use crate::predicate::{Compare,FilterProgram,Truth};

fn shifted(p:&Predicate,delta:usize)->Predicate{
    match p{
        Predicate::Atom(Atom::Compare{column,op,value})=>Predicate::Atom(Atom::Compare{column:column+delta,op:*op,value:*value}),
        Predicate::Atom(Atom::IsNull{column})=>Predicate::Atom(Atom::IsNull{column:column+delta}),
        Predicate::Membership{column,values}=>Predicate::Membership{column:column+delta,values:values.clone()},
        Predicate::And(a,b)=>Predicate::And(Box::new(shifted(a,delta)),Box::new(shifted(b,delta))),
        Predicate::Or(a,b)=>Predicate::Or(Box::new(shifted(a,delta)),Box::new(shifted(b,delta))),
        Predicate::Not(a)=>Predicate::Not(Box::new(shifted(a,delta))),
    }
}
#[derive(Clone,Copy)]
struct Field{relation:usize,ty:LogicalType,lane:usize}
#[derive(Clone,Copy,PartialEq,Eq)]
enum JoinValueSource{Field(usize),Expression(usize)}

// The ordered visitors retain logical payloads rather than a physical
// joined block. Bind against the same schema as the hash visitor, and
// reconstruct only the referenced numeric coordinates when emitting a
// surviving tuple. Other lanes are never read by the expression program.
struct LogicalJoinExpressions{
    types:Vec<LogicalType>,
    refs:Vec<ColumnRef>,
    needed:std::cell::RefCell<BTreeSet<usize>>,
    slots:Vec<Option<(usize,usize)>>,
    expressions:Vec<typed_arithmetic::JoinExpression>,
    work:usize,
    dictionary:Dictionary,
}
impl LogicalJoinExpressions{
    fn new(domains:&[Vec<LogicalType>],visible:usize)->Self{
        let types=domains.iter().take(visible).flatten().copied().collect();
        let refs=domains.iter().take(visible).enumerate().flat_map(|(relation,d)|
            (0..d.len()).map(move |column|ColumnRef{relation,column})).collect();
        Self{types,refs,needed:std::cell::RefCell::new(BTreeSet::new()),slots:Vec::new(),
            expressions:Vec::new(),work:0,dictionary:Dictionary::default()}
    }
    fn bind(&mut self,e:&sql::Scalar,resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)
        ->Result<(usize,LogicalType),DatabaseError>{
        let b=typed_arithmetic::JoinExpression::bind(e,&self.types,&|n|{
            let c=resolve(n)?;
            let column=self.refs.iter().position(|v|*v==c).ok_or_else(||error("JOIN expression references a hidden input"))?;
            self.needed.borrow_mut().insert(column);
            Ok(ColumnRef{relation:0,column})
        })?;
        let i=self.expressions.len();let ty=b.ty();self.expressions.push(b);Ok((i,ty))
    }
    fn prepare(&mut self,mut slot:impl FnMut(ColumnRef)->usize)->Result<(),DatabaseError>{
        if self.expressions.is_empty(){return Ok(());}
        if wide::width(&self.types)>256||self.expressions.len()>256{
            return Err(error("ordered JOIN expression width limit"));
        }
        let needed=self.needed.get_mut();
        self.slots=self.refs.iter().enumerate().map(|(i,&c)|
            needed.contains(&i).then(||(c.relation,slot(c)))).collect();
        Ok(())
    }
    fn evaluate(&mut self,mut read:impl FnMut(usize,usize)->Value)->Result<Vec<Value>,QueryError>{
        if self.expressions.is_empty(){return Ok(Vec::new());}
        let mut lanes=Vec::with_capacity(wide::width(&self.types));
        for (&t,slot) in self.types.iter().zip(&self.slots){
            let v=slot.map_or(Value::Null,|(r,c)|read(r,c));
            let physical=match v{
                Value::Null=>vec![None;wide::width(&[t])],
                Value::Integer(n)=>wide::encode_value(t,Some(wide::Integer::Signed(n))).ok_or(QueryError::InvalidBindings)?,
                Value::Unsigned(n)=>wide::encode_value(t,Some(wide::Integer::Unsigned(n))).ok_or(QueryError::InvalidBindings)?,
                Value::Boolean(v)=>vec![Some(i64::from(u8::from(v)))],
                Value::Float(k)=>vec![Some(if t==LogicalType::Float{
                    crate::numeric::float_key(crate::numeric::double_from_key(k) as f32)
                }else{k})],
                Value::Decimal(d)=>{
                    let n=d.coefficient();
                    if t.is_wide(){
                        let (h,l)=wide::split(LogicalType::HugeInt,wide::Integer::Signed(n)).ok_or(QueryError::InvalidBindings)?;
                        vec![Some(h),Some(l)]
                    }else{vec![Some(i64::try_from(n).map_err(|_|QueryError::Overflow)?)]}
                }
                _=>return Err(QueryError::InvalidBindings),
            };
            lanes.extend(physical.into_iter().map(|v|Column::constant(v,1)));
        }
        let block=PredicateBlock::from_columns(1,lanes,cache_limit())?;
        let mut values=Vec::with_capacity(self.expressions.len());
        for b in &self.expressions{
            let out=PredicateBlock::from_columns(1,b.eval(&block,None,1,&mut self.work,&mut self.dictionary)?,cache_limit())?;
            values.push(super::wide_select::read_value_at(&out,b.ty(),&self.dictionary,0,0));
        }
        Ok(values)
    }
}

impl Database{
    pub(super) fn select_join_rows(&self,s:&Select,schemas:&[Vec<String>],domains:&[Vec<LogicalType>],
        dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        filters:&[Option<Predicate>],equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes)
        ->Result<ResultSet,DatabaseError>
    {
        self.select_join_rows_with_views(s,schemas,domains,dictionaries,bind,filters,equalities,recodes,None)
    }
    pub(super) fn select_join_rows_with_views(&self,s:&Select,schemas:&[Vec<String>],domains:&[Vec<LogicalType>],
        dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        filters:&[Option<Predicate>],equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes,
        mut views:Option<Vec<Table>>)->Result<ResultSet,DatabaseError>{
        if schemas.len()>2||equalities.is_empty(){return self.select_multiway_join_rows(s,schemas,domains,dictionaries,bind,filters,equalities,recodes,views);}
        if schemas.len()!=2{
            return Err(error("projected joins require two inputs"));
        }
        let kind=s.joins[0];let swapped=kind==JoinType::Right;
        let (l,r)=if swapped{(1,0)}else{(0,1)};
        let physical=match kind{
            JoinType::Inner=>JoinKind::Inner,JoinType::Left|JoinType::Right=>JoinKind::Left,
            JoinType::Full=>JoinKind::Full,JoinType::Semi=>JoinKind::Semi,JoinType::Anti=>JoinKind::Anti,
        };
        let count_only=s.groups.is_empty()&&s.items.len()==1&&matches!(s.items.first(),Some(Item::Aggregate(Agg::Count,None)));
        let aggregated=!count_only&&(!s.groups.is_empty()||s.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..))));
        let post_filter=kind.outer()&&filters.iter().any(Option::is_some);
        let mut keys=Vec::new();let mut left_maps=Vec::new();let mut right_maps=Vec::new();
        for &(a,b) in equalities{
            let (l,r)=if a.relation==0&&b.relation==1{(a,b)}
                else if b.relation==0&&a.relation==1{(b,a)}
                else{return Err(error("projected JOIN ON requires equality between the two inputs"));};
            let (l,r)=if swapped{(r,l)}else{(l,r)};
            keys.push((l.column,r.column));left_maps.push(recodes.get(&l).cloned());
            right_maps.push(recodes.get(&r).cloned());
        }
        let mut headings=Vec::new();let mut requested=Vec::new();
        let mut output_sources=Vec::<JoinValueSource>::new();
        let mut expressions=Vec::<typed_arithmetic::JoinExpression>::new();
        // Physical output order follows the join plan, including RIGHT
        // JOIN swapping. SEMI/ANTI never expose the other input.
        let mut expression_types=domains[l].clone();
        if !kind.existence(){expression_types.extend_from_slice(&domains[r]);}
        let expression_bind=|n:&Name|->Result<ColumnRef,DatabaseError>{
            let c=bind(n)?;
            Ok(ColumnRef{relation:0,column:c.column+if c.relation==r{domains[l].len()}else{0}})
        };
        let mut bind_expression=|e:&sql::Scalar|->Result<(usize,LogicalType),DatabaseError>{
            let b=typed_arithmetic::JoinExpression::bind(e,&expression_types,&expression_bind)?;
            let id=expressions.len();let ty=b.ty();expressions.push(b);Ok((id,ty))
        };
        let mut group_plan=None;
        let order=if aggregated{
            let (mut plan,names,keys)=JoinGroupPlan::bind_with_expressions(s,domains,bind,&mut |c|{
                if let Some(i)=requested.iter().position(|v|*v==c){i}else{let i=requested.len();requested.push(c);i}
            },&mut bind_expression,self.limits.max_groups)?;
            plan.budget(0)?;
            group_plan=Some(plan);headings=names;keys
        }else{
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{
                    for (r,columns) in schemas.iter().enumerate(){
                        if kind.existence()&&r!=0{continue;}
                        for (c,name) in columns.iter().enumerate(){
                            output_sources.push(JoinValueSource::Field(requested.len()));
                            requested.push(ColumnRef{relation:r,column:c});headings.push(name.clone());
                        }
                    }
                }
                Item::Column(n)=>{
                    output_sources.push(JoinValueSource::Field(requested.len()));
                    requested.push(bind(n)?);headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                }
                Item::Expression(e)=>{
                    let (id,_)=bind_expression(e)?;
                    output_sources.push(JoinValueSource::Expression(id));
                    headings.push(alias.clone().unwrap_or_else(||e.label()));
                }
                Item::Aggregate(Agg::Count,None) if count_only=>headings.push(alias.clone().unwrap_or_else(||"count(*)".into())),
                _=>return Err(error("projected joins currently support named columns, star and scalar COUNT(*)")),
            }
        }
        bind_order(&s.order,&headings,|n|{
            if count_only{return Err(error("ORDER BY must reference the aggregate output"));}
            let c=bind(n)?;
            if let Some(i)=requested.iter().position(|v|*v==c){
                if let Some(slot)=output_sources.iter().position(|v|*v==JoinValueSource::Field(i)){return Ok(slot);}
            }
            let field=requested.len();requested.push(c);
            let slot=output_sources.len();output_sources.push(JoinValueSource::Field(field));Ok(slot)
        })?};
        drop(bind_expression);
        let expr_types=expressions.iter().map(|b|b.ty()).collect::<Vec<_>>();
        let mut expr_dictionary=dictionaries[l].clone();
        let mut expr_work=0usize;
        if !expressions.is_empty()&&(wide::width(&expression_types)>256||wide::width(&expr_types)>256){
            return Err(error("computed JOIN output physical width limit"));
        }
        // Gather each physical payload lane only once, even if an output
        // is repeated under several aliases or needed as a hidden sort key.
        let mut projections=[Vec::new(),Vec::new()];
        let mut offsets=BTreeMap::<ColumnRef,usize>::new();
        for &c in &requested{
            if offsets.contains_key(&c){continue;}
            let out=&mut projections[c.relation];
            offsets.insert(c,out.len());
            let start=wide::start(&domains[c.relation],c.column);
            out.push(start);
            if domains[c.relation][c.column].is_wide(){out.push(start+1);}
        }
        // WHERE over an outer join must observe the NULL-extended
        // output, not filter away possible ON matches beforehand.
        // For this first version project all lanes only when required.
        if post_filter||!expressions.is_empty(){
            for side in 0..2{
                if kind.existence()&&side!=l{continue;}
                projections[side]=(0..wide::width(&domains[side])).collect();
            }
            for c in &requested{offsets.insert(*c,wide::start(&domains[c.relation],c.column));}
        }
        let fields:Vec<_>=requested.iter().map(|c|Field{relation:c.relation,ty:domains[c.relation][c.column],
            lane:offsets[c]+if c.relation==r{projections[l].len()}else{0}}).collect();
        let post=if post_filter{
            let mut combined=None;
            for side in [l,r]{
                if let Some(p)=&filters[side]{
                    let p=shifted(p,if side==r{projections[l].len()}else{0});
                    combined=Some(match combined{None=>p,Some(old)=>Predicate::And(Box::new(old),Box::new(p))});
                }
            }
            combined.as_ref().map(|p|FilterProgram::compile(projections[l].len()+projections[r].len(),p))
                .transpose().map_err(QueryError::from)?
        }else{None};
        // Ordered results must consider every match. Keep a bounded heap
        // for finite Top-K; otherwise retain a bounded complete result.
        let max=self.limits.max_result_rows;
        let k=s.limit.and_then(|n|s.offset.checked_add(n));
        let prefix=if !count_only&&!aggregated&&!post_filter&&order.is_empty()&&s.limit.is_some_and(|n|n<=max){k.map(|n|n as u128)}else{None};
        let work_limit=self.limits.max_factor_rows as u128;
        let output_limit=if count_only&&!post_filter{u128::MAX}
            else if aggregated||post_filter||!order.is_empty(){work_limit}
            else{prefix.unwrap_or_else(||(s.offset as u128).saturating_add(max as u128))};
        let width=|side:usize|views.as_ref().map_or_else(||wide::width(&domains[side]),|v|v[side].column_count());
        let plan=PreparedJoin::compile(physical,width(l),width(r),
            &keys,&projections[l],&projections[r],
            if post_filter{None}else{filters[l].as_ref()},if post_filter{None}else{filters[r].as_ref()},
            JoinLimits{max_build_rows:self.limits.max_table_rows,max_output_rows:output_limit})?
            .with_recodes(left_maps,right_maps)?;
        if s.limit==Some(0){return Ok(ResultSet::Rows{columns:headings,rows:Vec::new()});}
        let (mut left,mut right)=if let Some(mut tables)=views.take(){
            let right=tables.remove(1);let left=tables.remove(0);
            if swapped{(right,left)}else{(left,right)}
        }else{
            (self.catalog[&s.relations[l].table].table.query_view(cache_limit())?,
             self.catalog[&s.relations[r].table].table.query_view(cache_limit())?)
        };
        if count_only&&!post_filter{
            let count=plan.count(&mut left,&mut right)?;
            return finish_rows(vec![vec![Value::Count(count)]],headings,&order,s.offset,s.limit,max);
        }
        let mut count=0u128;
        let mut rows=Vec::new();let mut heap=BinaryHeap::<RankedRow<'_>>::new();
        let top_k=k.filter(|&k|!order.is_empty()&&k>0&&k<=self.limits.max_factor_rows);
        let mut skip=if order.is_empty(){s.offset}else{0};
        plan.execute_prefix(&mut left,&mut right,cache_limit(),prefix,|mut block|{
            let mask=post.as_ref().map(|p|p.evaluate(&mut block)).transpose()?;
            if count_only{
                count=count.checked_add(mask.as_ref().map_or(block.row_count(),|m|m.true_count()) as u128)
                    .ok_or(QueryError::Overflow)?;
                return Ok(());
            }
            // Evaluate only surviving rows, not discarded matches or
            // input tuples that never joined. Keep one block of results.
            let selected=mask.as_ref().map(|m|(0..block.row_count()).filter(|&i|m.at(i)==Some(Truth::True)).collect::<Vec<_>>());
            let n=selected.as_ref().map_or(block.row_count(),Vec::len);
            let computed=if expressions.is_empty()||n==0{None}else{
                let mut lanes=Vec::new();
                for b in &expressions{lanes.extend(b.eval(&block,selected.as_deref(),n,&mut expr_work,&mut expr_dictionary)?);}
                Some(PredicateBlock::from_columns(n,lanes,cache_limit())?)
            };
            for i in 0..n{
                let row=selected.as_ref().map_or(i,|v|v[i]);
                let value=|source:JoinValueSource|match source{
                    JoinValueSource::Field(i)=>{
                        let f=&fields[i];
                        super::wide_select::read_value_at(&block,f.ty,&dictionaries[f.relation],f.lane,row)
                    }
                    JoinValueSource::Expression(j)=>super::wide_select::read_value_at(
                        computed.as_ref().expect("bound expression output"),expr_types[j],&expr_dictionary,
                        wide::start(&expr_types,j),i),
                };
                if let Some(plan)=&mut group_plan{plan.fold(value)?;continue;}
                if skip>0{skip-=1;continue;}
                if order.is_empty()&&s.limit.is_some_and(|n|rows.len()>=n){break;}
                let values=output_sources.iter().map(|&f|value(f)).collect::<Vec<_>>();
                if let Some(k)=top_k{
                    let candidate=RankedRow{values,keys:&order};
                    if heap.len()<k{heap.push(candidate);}
                    else if heap.peek().is_some_and(|worst|candidate.cmp(worst)==Ordering::Less){
                        heap.pop();heap.push(candidate);
                    }
                }else{
                    if rows.len()>=max{return Err(QueryError::JoinOutputLimit);}
                    rows.push(values);
                }
            }
            Ok(())
        })?;
        if count_only{return finish_rows(vec![vec![Value::Count(count)]],headings,&order,s.offset,s.limit,max);}
        if let Some(plan)=group_plan{return finish_rows(plan.finish()?,headings,&order,s.offset,s.limit,max);}
        if order.is_empty(){return Ok(ResultSet::Rows{columns:headings,rows});}
        if top_k.is_some(){rows=heap.into_vec().into_iter().map(|r|r.values).collect();}
        finish_rows(rows,headings,&order,s.offset,s.limit,max)
    }
}


// Canonical DECIMAL key: remove powers of ten only, never scale
// upwards. This cannot overflow, including at the 38-digit boundary.
fn decimal_join_key(mut coefficient:i128,mut scale:u8)->(i128,u8){
    if coefficient==0{return (0,0);}
    while scale!=0&&coefficient%10==0{coefficient/=10;scale-=1;}
    (coefficient,scale)
}
fn exact_numeric(t:LogicalType)->bool{
    t.is_decimal()||t.signed()||t.unsigned()||matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt)
}
pub(super) fn numeric_key_family(a:LogicalType,b:LogicalType)->Option<bool>{
    // true = exact rational decimal/integer, false = binary floating point
    if exact_numeric(a)&&exact_numeric(b){Some(true)}
    else if a.is_float()&&b.is_float(){Some(false)}
    else{None}
}
fn numeric_codec_compatible(a:LogicalType,b:LogicalType)->bool{
    match (a,b){
        (LogicalType::Decimal(a),LogicalType::Decimal(b))=>a.scale()==b.scale()&&a.physical_lanes()==b.physical_lanes(),
        _ if a==b=>true,
        _ if exact_numeric(a)&&exact_numeric(b)&&!a.is_decimal()&&!b.is_decimal()=>
            !a.is_wide()&&!b.is_wide()&&a!=LogicalType::UBigInt&&b!=LogicalType::UBigInt,
        _=>false,
    }
}
// Sign/magnitude representation covers both i128::MIN and u128::MAX.
pub(super) type ExactJoinKey=(bool,u128,u8);
fn exact_signed_key(n:i128,scale:u8)->ExactJoinKey{
    let (n,s)=decimal_join_key(n,scale);
    (n<0,n.unsigned_abs(),s)
}
fn exact_unsigned_key(n:u128)->ExactJoinKey{(false,n,0)}
// Shared exact equality coordinate for joins and delimiter quotients.
// Never round an exact input to binary floating point.
pub(super) fn exact_join_key(value:&Value)->Result<ExactJoinKey,DatabaseError>{
    match value{
        Value::Decimal(d)=>Ok(exact_signed_key(d.coefficient(),d.ty().scale())),
        Value::Integer(n)=>Ok(exact_signed_key(*n,0)),
        Value::Unsigned(n)=>Ok(exact_unsigned_key(*n)),
        _=>Err(error("invalid normalized numeric key")),
    }
}
impl Database{
    // Hidden physical lanes are query-local; original payloads and
    // filter coordinates remain unchanged. Both the weighted count
    // optimizer and projected JOINs see the same equality encoding.
    pub(super) fn normalized_numeric_join_views(&self,s:&Select,domains:&[Vec<LogicalType>],
        dictionaries:&[Dictionary],equalities:&[(ColumnRef,ColumnRef)])
        ->Result<(Option<Vec<Table>>,BTreeMap<ColumnRef,usize>),DatabaseError>{
        let ty=|c:ColumnRef|domains[c.relation][c.column];
        let mut needed=false;
        for &(a,b) in equalities{
            let (a,b)=(ty(a),ty(b));
            if numeric_key_family(a,b).is_some(){
                needed|=!numeric_codec_compatible(a,b);
            }else if a.is_float()||b.is_float()||a.is_decimal()||b.is_decimal(){
                return Err(error("mixed numeric JOIN families require explicit common casts"));
            }
        }
        if !needed{return Ok((None,BTreeMap::new()));}
        let mut columns=vec![BTreeSet::<usize>::new();domains.len()];
        // Normalize all numeric equality endpoints in this query once
        // admitted, so chains share a single canonical coordinate.
        for &(a,b) in equalities{
            if numeric_key_family(ty(a),ty(b)).is_some(){
                columns[a.relation].insert(a.column);columns[b.relation].insert(b.column);
            }
        }
        let mut lanes=BTreeMap::new();
        let mut views=Vec::with_capacity(domains.len());
        let mut exact_ids=BTreeMap::<ExactJoinKey,i64>::new();
        let mut cells=0usize;
        for side in 0..domains.len(){
            let source=&self.catalog[&s.relations[side].table].table;
            let base_width=source.column_count();
            if columns[side].is_empty(){views.push(source.query_view(cache_limit())?);continue;}
            let width=base_width.checked_add(columns[side].len()).ok_or(QueryError::Overflow)?;
            if width>512{return Err(error("normalized JOIN physical width limit"));}
            // Charge the materialized overlay conservatively, including
            // original disk-backed payloads which may need to be loaded.
            projected_charge(&mut cells,source.logical_rows().checked_mul(width).ok_or(QueryError::Overflow)?,MAX_PROJECTED_JOIN_CELLS)?;
            for (i,&c) in columns[side].iter().enumerate(){lanes.insert(ColumnRef{relation:side,column:c},base_width+i);}
            let mut blocks=Vec::with_capacity(source.block_count());
            for id in 0..source.block_count(){
                let block=source.block_at(id)?;
                let mut physical=(0..base_width).map(|i|block.column(i).expect("bound column").clone()).collect::<Vec<_>>();
                for &c in &columns[side]{
                    let t=domains[side][c];let lane=wide::start(&domains[side],c);
                    let mut keys=Vec::with_capacity(block.row_count());
                    for row in 0..block.row_count(){
                        let value=super::wide_select::read_value_at(&block,t,&dictionaries[side],lane,row);
                        let key=match value{
                            Value::Null=>None,
                            Value::Float(k)=>Some(k), // already canonical binary64
                            exact=>{
                                let k=exact_join_key(&exact)?;
                                let next=i64::try_from(exact_ids.len()).map_err(|_|QueryError::Overflow)?;
                                Some(*exact_ids.entry(k).or_insert(next))
                            },
                        };
                        keys.push(key);
                    }
                    physical.push(crate::representation::choose(keys));
                }
                blocks.push(PredicateBlock::from_columns(block.row_count(),physical,cache_limit()).map_err(QueryError::from)?);
            }
            views.push(Table::new(width,blocks)?);
        }
        Ok((Some(views),lanes))
    }
}

// Projected inner joins over two or more relations. The factorized
// aggregation engine remains independent: only actual selected tuples
// are expanded here, with a bounded keyed frontier per input.
const MAX_PROJECTED_JOIN_CELLS:usize=8_388_608;
struct ProjectedInputRow{keys:Vec<i64>,values:Vec<Value>}
struct ProjectedInput{
    rows:Vec<ProjectedInputRow>,
    index:BTreeMap<Vec<i64>,Vec<usize>>,
    logical_index:std::collections::HashMap<Vec<OrderedEqualityKey>,Vec<usize>>,
    logical_edges:Vec<(usize,usize,usize)>,
    // (local key position, preceding relation, preceding key position)
    edges:Vec<(usize,usize,usize)>,
    // Logical comparisons use decoded values, never physical key IDs.
    // The operator is oriented as preceding value OP local value.
    ordered_edges:Vec<(usize,usize,usize,Compare)>,
}
fn projected_charge(work:&mut usize,n:usize,limit:usize)->Result<(),QueryError>{
    *work=work.checked_add(n).ok_or(QueryError::Overflow)?;
    if *work>limit{return Err(QueryError::InputFactorLimit);}
    Ok(())
}
impl Database{
    // An independent product has cardinality equal to the product
    // of its locally filtered input cardinalities. No pair allocation
    // or tuple enumeration is required, including for self products.
    pub(super) fn select_independent_count(&self,s:&Select,filters:&[Option<Predicate>])->Result<ResultSet,DatabaseError>{
        if s.joins.iter().any(|j|*j!=JoinType::Inner)||filters.len()!=s.relations.len(){
            return Err(error("invalid independent count plan"));
        }
        let mut counts=Vec::with_capacity(s.relations.len());
        for (relation,filter) in s.relations.iter().zip(filters){
            let mut table=self.catalog[&relation.table].table.query_view(cache_limit())?;
            let program=filter.as_ref().map(|p|FilterProgram::compile(table.column_count(),p)).transpose().map_err(QueryError::from)?;
            let mut count=0u128;
            table.visit_indexed(program.as_ref(),|_,_,selection|{
                count=count.checked_add(selection.selected_count() as u128).ok_or(QueryError::Overflow)?;
                Ok(())
            })?;
            counts.push(count);
            if count==0{break;}
        }
        let count=if counts.contains(&0){0}else{
            counts.into_iter().try_fold(1u128,|a,b|a.checked_mul(b).ok_or(QueryError::Overflow))?
        };
        let headings=vec![s.aliases[0].clone().unwrap_or_else(||"count(*)".into())];
        let keys=bind_order(&s.order,&headings,|_|Err(error("ORDER BY must reference the aggregate output")))?;
        finish_rows(vec![vec![Value::Count(count)]],headings,&keys,s.offset,s.limit,self.limits.max_result_rows)
    }
    fn select_multiway_join_rows(&self,s:&Select,schemas:&[Vec<String>],domains:&[Vec<LogicalType>],
        dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        filters:&[Option<Predicate>],equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes,
        views:Option<Vec<Table>>)
        ->Result<ResultSet,DatabaseError>{
        let n=schemas.len();
        if !(2..=16).contains(&n)||s.joins.len()!=n-1||
            s.joins.iter().any(|j|*j!=JoinType::Inner){
            return Err(error("multiway projected joins require two to sixteen INNER inputs"));
        }
        let comparison=!s.range_comparisons.is_empty()||
            (equalities.is_empty()&&!s.equalities.is_empty());
        if s.asof||!s.join_predicates.is_empty(){return Err(error("multiway ASOF or Boolean residual JOIN not yet supported"));}
        let count_only=s.groups.is_empty()&&s.items.len()==1&&matches!(s.items.first(),Some(Item::Aggregate(Agg::Count,None)));
        let aggregated=!count_only&&(!s.groups.is_empty()||s.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..))));
        let mut requested=Vec::new();let mut headings=Vec::new();
        let mut sources=Vec::<JoinValueSource>::new();
        let mut expressions=LogicalJoinExpressions::new(domains,n);
        let mut group_plan=None;
        let order=if aggregated{
            let (plan,names,keys)=JoinGroupPlan::bind_with_expressions(s,domains,bind,&mut |c|{
                if let Some(i)=requested.iter().position(|v|*v==c){i}else{let i=requested.len();requested.push(c);i}
            },&mut |e|expressions.bind(e,bind),self.limits.max_groups)?;
            group_plan=Some(plan);headings=names;keys
        }else{
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{
                    for (r,columns) in schemas.iter().enumerate(){
                        for (column,name) in columns.iter().enumerate(){
                            sources.push(JoinValueSource::Field(requested.len()));
                            requested.push(ColumnRef{relation:r,column});headings.push(name.clone());
                        }
                    }
                }
                Item::Column(name)=>{
                    sources.push(JoinValueSource::Field(requested.len()));
                    requested.push(bind(name)?);headings.push(alias.clone().unwrap_or_else(||name.column.clone()));
                }
                Item::Expression(e)=>{
                    let (i,_)=expressions.bind(e,bind)?;
                    sources.push(JoinValueSource::Expression(i));
                    headings.push(alias.clone().unwrap_or_else(||e.label()));
                }
                Item::Aggregate(Agg::Count,None) if count_only=>headings.push(alias.clone().unwrap_or_else(||"count(*)".into())),
                _=>return Err(error("multiway JOIN projection requires named columns, star or comparison COUNT(*)")),
            }
        }
        bind_order(&s.order,&headings,|name|{
            if count_only{return Err(error("ORDER BY must reference aggregate output"));}
            let c=bind(name)?;
            if let Some(i)=requested.iter().position(|v|*v==c){
                if let Some(j)=sources.iter().position(|v|*v==JoinValueSource::Field(i)){return Ok(j);}
            }
            let i=requested.len();requested.push(c);
            let j=sources.len();sources.push(JoinValueSource::Field(i));Ok(j)
        })?};
        if requested.len().max(sources.len())>256{return Err(error("multiway projection width limit"));}
        let mut payloads=vec![Vec::<usize>::new();n];
        let mut fields=Vec::new();
        for c in requested{
            let columns=&mut payloads[c.relation];
            let slot=if let Some(i)=columns.iter().position(|&i|i==c.column){i}
                else{let i=columns.len();columns.push(c.column);i};
            fields.push((c.relation,slot));
        }
        expressions.prepare(|c|{
            let cols=&mut payloads[c.relation];
            if let Some(i)=cols.iter().position(|&x|x==c.column){i}
            else{let i=cols.len();cols.push(c.column);i}
        })?;
        let mut ordered_edges=vec![Vec::<(usize,usize,usize,Compare)>::new();n];
        if comparison{
            if s.range_comparisons.len().saturating_add(s.equalities.len())>64{
                return Err(error("comparison JOIN condition limit"));
            }
            fn payload_slot(payloads:&mut [Vec<usize>],c:ColumnRef)->usize{
                let cols=&mut payloads[c.relation];
                if let Some(i)=cols.iter().position(|&i|i==c.column){i}else{let i=cols.len();cols.push(c.column);i}
            }
            for (a,op,b) in s.range_comparisons.iter().map(|(a,o,b)|(a,*o,b))
                .chain(s.equalities.iter().map(|(a,b)|(a,Compare::Eq,b))){
                let (mut a,mut b)=(bind(a)?,bind(b)?);let mut op=op;
                if a.relation==b.relation{return Err(error("comparison JOIN requires cross-input conditions"));}
                if a.relation>b.relation{std::mem::swap(&mut a,&mut b);op=reverse_comparison(op);}
                if !ordered_join_compatible(domains[a.relation][a.column],domains[b.relation][b.column]){
                    return Err(error("comparison JOIN requires compatible ordered scalar keys"));
                }
                let x=payload_slot(&mut payloads,a);let y=payload_slot(&mut payloads,b);
                ordered_edges[b.relation].push((y,a.relation,x,op));
            }
        }
        // Equality conjuncts define a composite logical partition.
        // Keep only genuine inequalities in the ordered range walker.
        let mut logical_edges=vec![Vec::<(usize,usize,usize)>::new();n];
        for side in 0..n{
            ordered_edges[side].retain(|&(slot,r,c,op)|{
                if op==Compare::Eq{logical_edges[side].push((slot,r,c));false}else{true}
            });
        }
        let mut key_lanes=vec![Vec::<usize>::new();n];
        let mut edges=vec![Vec::<(usize,usize,usize)>::new();n];
        // Deduplicate physical key lanes independently from projected
        // payloads. Recoding is used exclusively for equality coordinates.
        fn key_slot(lanes:&mut [Vec<usize>],c:ColumnRef)->usize{
            let l=&mut lanes[c.relation];
            if let Some(i)=l.iter().position(|&i|i==c.column){i}else{let i=l.len();l.push(c.column);i}
        }
        for &(mut a,mut b) in equalities{
            if a.relation>=n||b.relation>=n||a.relation==b.relation{return Err(error("invalid multiway equality edge"));}
            if a.relation>b.relation{std::mem::swap(&mut a,&mut b);}
            let x=key_slot(&mut key_lanes,a);let y=key_slot(&mut key_lanes,b);
            edges[b.relation].push((y,a.relation,x));
        }
        let mut inputs=Vec::<ProjectedInput>::with_capacity(n);
        let mut cells=0usize;
        let mut scanned=0usize;
        let mut views=views.map(|v|v.into_iter());
        for side in 0..n{
            let mut table=if let Some(v)=&mut views{v.next().ok_or(QueryError::InvalidBindings)?}
                else{self.catalog[&s.relations[side].table].table.query_view(cache_limit())?};
            let program=filters[side].as_ref().map(|p|FilterProgram::compile(table.column_count(),p))
                .transpose().map_err(QueryError::from)?;
            let lanes=&key_lanes[side];let payload=&payloads[side];
            let mut rows=Vec::new();let mut index=BTreeMap::<Vec<i64>,Vec<usize>>::new();
            let mut logical_index=std::collections::HashMap::<Vec<OrderedEqualityKey>,Vec<usize>>::new();
            table.visit_indexed(program.as_ref(),|_,block,selection|{
                for row in selection.rows(){
                    projected_charge(&mut scanned,1,self.limits.max_factor_rows)?;
                    let mut keys=Vec::with_capacity(lanes.len());
                    for &lane in lanes{
                        let Some(value)=block.column(lane).ok_or(QueryError::InvalidBindings)?.get(row)else{break;};
                        let value=if let Some(map)=recodes.get(&ColumnRef{relation:side,column:lane}){
                            usize::try_from(value).ok().and_then(|i|map.get(i)).copied().ok_or(QueryError::InvalidBindings)?
                        }else{value};
                        keys.push(value);
                    }
                    // Any NULL equality coordinate makes an INNER
                    // match impossible. Non-key NULLs remain payloads.
                    if keys.len()!=lanes.len(){continue;}
                    projected_charge(&mut cells,lanes.len().saturating_add(payload.len()).saturating_add(edges[side].len()).saturating_add(ordered_edges[side].len()).saturating_add(logical_edges[side].len().saturating_mul(4)).saturating_add(2),MAX_PROJECTED_JOIN_CELLS)?;
                    let values=payload.iter().map(|&c|super::wide_select::read_value_at(block,domains[side][c],&dictionaries[side],wide::start(&domains[side],c),row)).collect::<Vec<_>>();
                    if logical_edges[side].is_empty(){
                        let key=edges[side].iter().map(|&(i,_,_)|keys[i]).collect::<Vec<_>>();
                        index.entry(key).or_default().push(rows.len());
                    }else{
                        let mut key=Vec::with_capacity(logical_edges[side].len());
                        for &(i,_,_) in &logical_edges[side]{
                            if values[i]==Value::Null{break;}
                            key.push(OrderedEqualityKey::from_value(&values[i]));
                        }
                        if key.len()!=logical_edges[side].len(){continue;}
                        logical_index.entry(key).or_default().push(rows.len());
                    }
                    rows.push(ProjectedInputRow{keys,values});
                }
                Ok(())
            })?;
            if let Some(&(slot,_,_,_))=ordered_edges[side].first(){
                for bucket in index.values_mut().chain(logical_index.values_mut()){
                    bucket.retain(|&j|rows[j].values[slot]!=Value::Null);
                    bucket.sort_unstable_by(|&a,&b|compare_join_values(&rows[a].values[slot],&rows[b].values[slot]));
                }
            }
            inputs.push(ProjectedInput{rows,index,logical_index,logical_edges:std::mem::take(&mut logical_edges[side]),
                edges:std::mem::take(&mut edges[side]),ordered_edges:std::mem::take(&mut ordered_edges[side])});
        }
        if let Some(plan)=&mut group_plan{plan.budget(cells)?;}
        if s.limit==Some(0)||inputs.iter().any(|i|i.rows.is_empty()){
            if let Some(plan)=group_plan{return finish_rows(plan.finish()?,headings,&order,s.offset,s.limit,self.limits.max_result_rows);}
            if count_only{return finish_rows(vec![vec![Value::Count(0)]],headings,&order,s.offset,s.limit,self.limits.max_result_rows);}
            return Ok(ResultSet::Rows{columns:headings,rows:Vec::new()});
        }
        // Depth-first indexed traversal avoids storing the Cartesian
        // product or a potentially large intermediate prefix relation.
        // Every visited candidate consumes the existing factor budget.
        struct Walk<'a>{
            inputs:&'a [ProjectedInput],fields:&'a [(usize,usize)],order:&'a [SortKey],
            sources:&'a [JoinValueSource],expressions:LogicalJoinExpressions,
            chosen:Vec<usize>,rows:Vec<Vec<Value>>,heap:BinaryHeap<RankedRow<'a>>,
            work:usize,work_limit:usize,skip:usize,limit:Option<usize>,max:usize,top_k:Option<usize>,
            count_only:bool,count:u128,group_plan:Option<JoinGroupPlan>,
        }
        impl Walk<'_>{
            fn visit(&mut self,side:usize)->Result<bool,QueryError>{
                if side==self.inputs.len(){
                    if self.count_only{
                        self.count=self.count.checked_add(1).ok_or(QueryError::Overflow)?;
                        return Ok(false);
                    }
                    if self.group_plan.is_none()&&self.order.is_empty(){
                        if self.skip>0{self.skip-=1;return Ok(false);}
                        if self.limit.is_some_and(|n|self.rows.len()>=n){return Ok(true);}
                    }
                    let (inputs,fields,chosen)=(self.inputs,self.fields,&self.chosen);
                    let read=|r:usize,c:usize|inputs[r].rows[chosen[r]].values[c].clone();
                    let computed=self.expressions.evaluate(read)?;
                    let value=|source:JoinValueSource|match source{
                        JoinValueSource::Field(i)=>{let (r,c)=fields[i];read(r,c)}
                        JoinValueSource::Expression(i)=>computed[i].clone(),
                    };
                    if let Some(plan)=&mut self.group_plan{plan.fold(value)?;return Ok(false);}
                    let values=self.sources.iter().map(|&s|value(s)).collect::<Vec<_>>();
                    if let Some(k)=self.top_k{
                        let candidate=RankedRow{values,keys:self.order};
                        if self.heap.len()<k{self.heap.push(candidate);}
                        else if self.heap.peek().is_some_and(|worst|candidate.cmp(worst)==Ordering::Less){
                            self.heap.pop();self.heap.push(candidate);
                        }
                    }else{
                        if self.rows.len()>=self.max{return Err(QueryError::JoinOutputLimit);}
                        self.rows.push(values);
                    }
                    return Ok(self.order.is_empty()&&self.limit.is_some_and(|n|self.rows.len()>=n));
                }
                let key=self.inputs[side].edges.iter().map(|&(_,r,c)|self.inputs[r].rows[self.chosen[r]].keys[c]).collect::<Vec<_>>();
                projected_charge(&mut self.work,1,self.work_limit)?;
                let inputs=self.inputs;
                let input=&inputs[side];
                let bucket=if input.logical_edges.is_empty(){input.index.get(&key)}else{
                    let mut logical=Vec::with_capacity(input.logical_edges.len());
                    for &(_,r,c) in &input.logical_edges{
                        let v=&inputs[r].rows[self.chosen[r]].values[c];
                        if *v==Value::Null{return Ok(false);}
                        logical.push(OrderedEqualityKey::from_value(v));
                    }
                    input.logical_index.get(&logical)
                };
                let Some(bucket)=bucket else{return Ok(false);};
                let spans=if let Some(&(slot,r,c,op))=input.ordered_edges.first(){
                    let v=&self.inputs[r].rows[self.chosen[r]].values[c];
                    if *v==Value::Null{return Ok(false);}
                    let lo=bucket.partition_point(|&j|compare_join_values(&input.rows[j].values[slot],v)==Ordering::Less);
                    let hi=bucket.partition_point(|&j|compare_join_values(&input.rows[j].values[slot],v)!=Ordering::Greater);
                    comparison_spans(op,lo,hi,bucket.len())
                }else{[(0,bucket.len()),(0,0)]};
                // At the last input, an indexed interval with no residual
                // comparisons can be counted directly without tuple expansion.
                if self.count_only&&side+1==self.inputs.len()&&input.ordered_edges.len()<=1{
                    self.count=self.count.checked_add(spans.iter().map(|&(a,b)|(b-a) as u128).sum::<u128>()).ok_or(QueryError::Overflow)?;
                    return Ok(false);
                }
                for (a,b) in spans{
                    for j in a..b{
                        projected_charge(&mut self.work,input.ordered_edges.len().max(1),self.work_limit)?;
                        let row=bucket[j];
                        if !input.ordered_edges.iter().skip(1).all(|&(slot,r,c,op)|
                            ordered_test(&self.inputs[r].rows[self.chosen[r]].values[c],&input.rows[row].values[slot],op)){
                            continue;
                        }
                        self.chosen[side]=row;
                        if self.visit(side+1)?{return Ok(true);}
                    }
                }
                Ok(false)
            }
        }
        let max=self.limits.max_result_rows;
        let top_k=s.limit.and_then(|v|s.offset.checked_add(v)).filter(|&k|!order.is_empty()&&k>0&&k<=self.limits.max_factor_rows);
        // Charge actual retained output, rather than rejecting a wide
        // small result using the configured maximum as its row count.
        let cell_cap=MAX_PROJECTED_JOIN_CELLS.saturating_sub(cells)/sources.len().max(1);
        if !aggregated&&top_k.is_some_and(|k|k>cell_cap){return Err(QueryError::JoinOutputLimit.into());}
        let mut walk=Walk{inputs:&inputs,fields:&fields,order:&order,sources:&sources,expressions,chosen:vec![0;n],rows:Vec::new(),heap:BinaryHeap::new(),
            work:scanned,work_limit:self.limits.max_factor_rows,skip:if order.is_empty(){s.offset}else{0},limit:s.limit,max:max.min(cell_cap),top_k,count_only,count:0,group_plan};
        walk.visit(0)?;
        if count_only{return finish_rows(vec![vec![Value::Count(walk.count)]],headings,&order,s.offset,s.limit,max);}
        if let Some(plan)=walk.group_plan.take(){return finish_rows(plan.finish()?,headings,&order,s.offset,s.limit,max);}
        if order.is_empty(){return Ok(ResultSet::Rows{columns:headings,rows:walk.rows});}
        let rows=if top_k.is_some(){walk.heap.into_vec().into_iter().map(|r|r.values).collect()}else{walk.rows};
        finish_rows(rows,headings,&order,s.offset,s.limit,max)
    }
}
#[cfg(test)]
mod projected_multiway_tests{
    use super::*;
    #[test]
    fn inner_projection_preserves_duplicate_and_null_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x VARCHAR)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,j BIGINT)").unwrap();
        db.execute("CREATE TABLE c(j BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'a'),(1,'b'),(NULL,'c'),(2,'d')").unwrap();
        db.execute("INSERT INTO b VALUES (1,9),(1,9),(2,NULL),(NULL,9)").unwrap();
        db.execute("INSERT INTO c VALUES (9,7),(9,8),(NULL,0)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a.x,c.y FROM a JOIN b ON a.k=b.k JOIN c ON b.j=c.j WHERE c.y>7 ORDER BY a.x LIMIT 3 OFFSET 1").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("a".into()),Value::Integer(8)],vec![Value::Text("b".into()),Value::Integer(8)],vec![Value::Text("b".into()),Value::Integer(8)]]);
    }
}


#[cfg(test)]
mod independent_product_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn cross_products_and_mixed_equijoins(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT)").unwrap();
        db.execute("CREATE TABLE c(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(NULL),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(1),(3)").unwrap();
        db.execute("INSERT INTO c VALUES (1),(2)").unwrap();
        let i=Value::Integer;
        let result=rows(&mut db,"SELECT a.k,b.k FROM a CROSS JOIN b ORDER BY a.k,b.k LIMIT 4");
        assert_eq!(result,vec![vec![i(1),i(1)],vec![i(1),i(1)],vec![i(1),i(3)],vec![i(2),i(1)]]);
        assert_eq!(rows(&mut db,"SELECT a.k,c.k FROM a CROSS JOIN b JOIN c ON b.k=c.k WHERE a.k=2 ORDER BY c.k"),vec![vec![i(2),i(1)];2]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a,b,c"),vec![vec![Value::Count(18)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON TRUE WHERE a.k IS NULL"),vec![vec![Value::Count(3)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a CROSS JOIN b WHERE a.k=999"),vec![vec![Value::Count(0)]]);
    }
    #[test]
    fn count_only_independent_self_products_do_not_expand(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2),(3),(4),(5),(6),(7),(8),(9),(10)").unwrap();
        let sql="SELECT COUNT(*) FROM a AS a1 CROSS JOIN a AS a2 CROSS JOIN a AS a3 CROSS JOIN a AS a4 CROSS JOIN a AS a5 CROSS JOIN a AS a6 CROSS JOIN a AS a7 CROSS JOIN a AS a8";
        assert_eq!(rows(&mut db,sql),vec![vec![Value::Count(100_000_000)]]);
        assert_eq!(rows(&mut db,"SELECT a1.k,a2.k FROM a AS a1 CROSS JOIN a AS a2 LIMIT 1").len(),1);
    }
}


#[cfg(test)]
mod numeric_join_key_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn float_keys_preserve_signed_zero_duplicates_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k FLOAT)").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,k FLOAT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,-0.0),(2,1.5),(3,NULL),(4,1.5)").unwrap();
        db.execute("INSERT INTO b VALUES (10,0.0),(20,1.5),(21,1.5),(30,NULL)").unwrap();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"SELECT a.id,b.id FROM a JOIN b ON a.k=b.k ORDER BY a.id,b.id"),
            vec![vec![i(1),i(10)],vec![i(2),i(20)],vec![i(2),i(21)],vec![i(4),i(20)],vec![i(4),i(21)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.k=b.k"),vec![vec![Value::Count(5)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a LEFT JOIN b ON a.k=b.k WHERE b.id IS NULL"),vec![vec![Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT a.id FROM a ANTI JOIN b ON a.k=b.k"),vec![vec![i(3)]]);
        db.execute("CREATE TABLE d(k DOUBLE)").unwrap();
        assert!(rows(&mut db,"SELECT a.id FROM a JOIN d ON a.k=d.k").is_empty());
    }
    #[test]
    fn wide_decimal_keys_compare_all_coefficient_lanes(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k DECIMAL(38,2))").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,k DECIMAL(32,2))").unwrap();
        db.execute("INSERT INTO a VALUES (1,184467440737095516.16),(2,0.00),(3,-1.25),(4,NULL),(5,184467440737095516.17)").unwrap();
        db.execute("INSERT INTO b VALUES (10,184467440737095516.16),(20,0.00),(30,-1.25),(40,NULL)").unwrap();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"SELECT a.id,b.id FROM a JOIN b ON a.k=b.k ORDER BY a.id"),vec![vec![i(1),i(10)],vec![i(2),i(20)],vec![i(3),i(30)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a FULL JOIN b ON a.k=b.k"),vec![vec![Value::Count(6)]]);
        db.execute("CREATE TABLE out AS SELECT a.k AS ak,b.k AS bk FROM a JOIN b ON a.k=b.k").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Decimal(crate::numeric::DecimalType::new(38,2).unwrap()),LogicalType::Decimal(crate::numeric::DecimalType::new(32,2).unwrap())][..]));
        db.execute("CREATE TABLE c(k DECIMAL(38,3))").unwrap();
        assert!(rows(&mut db,"SELECT a.id FROM a JOIN c ON a.k=c.k").is_empty());
    }
    #[test]
    fn double_multiway_equalities_and_numeric_cross_counts(){
        let mut db=Database::default();
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t}(k DOUBLE)")).unwrap();
            db.execute(&format!("INSERT INTO {t} VALUES (1.25),(1.25),(2.5),(NULL)")).unwrap();
        }
        let result=rows(&mut db,"SELECT a.k FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k ORDER BY a.k");
        assert_eq!(result.len(),9);
        assert_eq!(result[0],vec![Value::float(1.25)]);
        assert_eq!(result[8],vec![Value::float(2.5)]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a CROSS JOIN b CROSS JOIN c"),vec![vec![Value::Count(64)]]);
    }
}


#[cfg(test)]
mod heterogeneous_numeric_join_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn decimal_normalization_never_requires_upscaling(){
        assert_eq!(decimal_join_key(1234500,4),(12345,2));
        assert_eq!(decimal_join_key(-1234500,4),(-12345,2));
        assert_eq!(decimal_join_key(0,38),(0,0));
        assert_eq!(decimal_join_key(i128::MAX,38),(i128::MAX,38));
    }
    #[test]
    fn heterogeneous_decimal_width_scale_and_multiplicity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k DECIMAL(18,2))").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,k DECIMAL(38,5))").unwrap();
        db.execute("CREATE TABLE c(id BIGINT,k DECIMAL(32,3))").unwrap();
        db.execute("INSERT INTO a VALUES (1,1.25),(2,-2.50),(3,NULL),(4,1.25),(5,0.00)").unwrap();
        db.execute("INSERT INTO b VALUES (10,1.25000),(11,1.25000),(20,-2.50000),(30,NULL),(40,0.00000),(50,1.25001)").unwrap();
        db.execute("INSERT INTO c VALUES (100,1.250),(200,-2.500),(300,0.000)").unwrap();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"SELECT a.id,b.id FROM a JOIN b ON a.k=b.k ORDER BY a.id,b.id"),
            vec![vec![i(1),i(10)],vec![i(1),i(11)],vec![i(2),i(20)],vec![i(4),i(10)],vec![i(4),i(11)],vec![i(5),i(40)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k"),vec![vec![Value::Count(6)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a FULL JOIN b ON a.k=b.k"),vec![vec![Value::Count(9)]]);
        assert_eq!(rows(&mut db,"SELECT b.id FROM a RIGHT JOIN b ON a.k=b.k WHERE a.id IS NULL ORDER BY b.id"),vec![vec![i(30)],vec![i(50)]]);
        assert_eq!(rows(&mut db,"SELECT a.id FROM a ANTI JOIN b ON a.k=b.k"),vec![vec![i(3)]]);
    }
    #[test]
    fn float_double_equality_uses_promoted_binary_value(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k FLOAT)").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,k DOUBLE)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1.5),(2,-0.0),(3,0.1),(4,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (10,1.5),(20,0.0),(30,0.1),(31,0.10000000149011612),(40,NULL)").unwrap();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"SELECT a.id,b.id FROM a JOIN b ON a.k=b.k ORDER BY a.id"),vec![vec![i(1),i(10)],vec![i(2),i(20)],vec![i(3),i(31)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.k=b.k"),vec![vec![Value::Count(3)]]);
        assert_eq!(rows(&mut db,"SELECT a.id FROM a SEMI JOIN b ON a.k=b.k ORDER BY a.id"),vec![vec![i(1)],vec![i(2)],vec![i(3)]]);
    }
}


#[cfg(test)]
mod exact_numeric_join_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn exact_key_sign_magnitude_boundaries(){
        assert_eq!(exact_signed_key(-1200,2),exact_signed_key(-12,0));
        assert_eq!(exact_signed_key(1200,2),exact_unsigned_key(12));
        assert_ne!(exact_signed_key(-1,0),exact_unsigned_key(u128::MAX));
        assert_eq!(exact_signed_key(i128::MIN,0),(true,1u128<<127,0));
        assert_eq!(exact_unsigned_key(u128::MAX),(false,u128::MAX,0));
    }
    #[test]
    fn integers_decimals_and_unsigned_keys_share_exact_coordinates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,k DECIMAL(38,3))").unwrap();
        db.execute("CREATE TABLE c(id BIGINT,k UBIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,-2),(2,0),(3,7),(4,NULL),(5,7)").unwrap();
        db.execute("INSERT INTO b VALUES (10,-2.000),(20,0.000),(30,7.000),(31,7.001),(40,NULL)").unwrap();
        db.execute("INSERT INTO c VALUES (100,0),(200,7),(300,18446744073709551615)").unwrap();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"SELECT a.id,b.id FROM a JOIN b ON a.k=b.k ORDER BY a.id,b.id"),
            vec![vec![i(1),i(10)],vec![i(2),i(20)],vec![i(3),i(30)],vec![i(5),i(30)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k"),vec![vec![Value::Count(3)]]);
        assert_eq!(rows(&mut db,"SELECT a.id,c.id FROM a JOIN c ON a.k=c.k ORDER BY a.id"),
            vec![vec![i(2),i(100)],vec![i(3),i(200)],vec![i(5),i(200)]]);
        assert_eq!(rows(&mut db,"SELECT a.id FROM a ANTI JOIN c ON a.k=c.k ORDER BY a.id"),vec![vec![i(1)],vec![i(4)]]);
    }
    #[test]
    fn wide_signed_unsigned_keys_do_not_wrap(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k HUGEINT)").unwrap();
        db.execute("CREATE TABLE b(k UHUGEINT)").unwrap();
        db.execute("INSERT INTO a VALUES (-1),(0),(170141183460469231731687303715884105727)").unwrap();
        db.execute("INSERT INTO b VALUES (340282366920938463463374607431768211455),(0),(170141183460469231731687303715884105727)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.k=b.k"),vec![vec![Value::Count(2)]]);
    }
}


// Logical ordered keys use the same comparator as ORDER BY, never
// compare raw dictionary IDs or differently scaled decimal coefficients.
// Fixed-width logical coordinates whose stored equality is exact.
// INTERVAL and TIME WITH TIME ZONE need separate normalization.
pub(super) fn fixed_logical_join_type(t:LogicalType)->bool{
    matches!(t,LogicalType::Uuid|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|
        LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz)
}
// All naive timestamp precisions share the Unix epoch; DATE denotes
// midnight. An i128 comparison coordinate covers the full finite
// range of each source, without forcing a representable NS result.
pub(super) fn naive_temporal_pair(a:LogicalType,b:LogicalType)->bool{
    let valid=|t:LogicalType|t==LogicalType::Date||t.timestamp_units().is_some();
    valid(a)&&valid(b)
}
fn temporal_join_key(v:&Value)->Option<i128>{
    let (n,scale)=match v{
        Value::Date(d)=>{
            if *d==i32::MIN{return Some(i128::MIN);}
            if *d==i32::MAX{return Some(i128::MAX);}
            return Some(i128::from(*d)*86_400_000_000_000);
        }
        Value::TimestampS(n)=>(*n,1_000_000_000i128),
        Value::TimestampMs(n)=>(*n,1_000_000),
        Value::Timestamp(n)=>(*n,1_000),
        Value::TimestampNs(n)=>(*n,1),
        _=>return None,
    };
    Some(if n==i64::MIN{i128::MIN}else if n==i64::MAX{i128::MAX}else{i128::from(n)*scale})
}
fn ordered_join_compatible(a:LogicalType,b:LogicalType)->bool{
    let integer=|t:LogicalType|t.signed()||t.unsigned()||matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt);
    (integer(a)&&integer(b))||(a.is_float()&&b.is_float())||(a.is_decimal()&&b.is_decimal())||
        (exact_numeric(a)&&exact_numeric(b)&&typed_arithmetic::math_common_domain(&[a,b]).is_ok())||
        naive_temporal_pair(a,b)||
        (a==b&&(matches!(a,LogicalType::Varchar|LogicalType::Boolean)||fixed_logical_join_type(a)||a==LogicalType::Interval))
}
// Compare sign, integer part and aligned fractional remainder.
// Multiplying the *whole* coefficient by a scale factor may overflow
// u128. Each scaled remainder, however, is strictly below 10^38.
pub(super) fn compare_exact_join_keys(a:ExactJoinKey,b:ExactJoinKey)->Ordering{
    let (an,av,as_)=a;let (bn,bv,bs)=b;
    if an!=bn{return if an{Ordering::Less}else{Ordering::Greater};}
    let ad=10u128.pow(u32::from(as_));let bd=10u128.pow(u32::from(bs));
    let whole=(av/ad).cmp(&(bv/bd));
    let cmp=if whole!=Ordering::Equal{whole}else{
        let scale=as_.max(bs);
        let x=(av%ad)*10u128.pow(u32::from(scale-as_));
        let y=(bv%bd)*10u128.pow(u32::from(scale-bs));
        x.cmp(&y)
    };
    if an{cmp.reverse()}else{cmp}
}
pub(super) fn compare_join_values(a:&Value,b:&Value)->Ordering{
    if let (Ok(x),Ok(y))=(exact_join_key(a),exact_join_key(b)){
        compare_exact_join_keys(x,y)
    }else if let (Some(x),Some(y))=(temporal_join_key(a),temporal_join_key(b)){
        x.cmp(&y)
    }else{compare_values(a,b,false,false)}
}
fn reverse_comparison(op:Compare)->Compare{
    match op{Compare::Lt=>Compare::Gt,Compare::Le=>Compare::Ge,Compare::Gt=>Compare::Lt,Compare::Ge=>Compare::Le,x=>x}
}
fn ordered_test(a:&Value,b:&Value,op:Compare)->bool{
    if matches!(a,Value::Null)||matches!(b,Value::Null){return false;}
    let c=compare_join_values(a,b);
    match op{Compare::Eq=>c==Ordering::Equal,Compare::Ne=>c!=Ordering::Equal,Compare::Lt=>c==Ordering::Less,
        Compare::Le=>c!=Ordering::Greater,Compare::Gt=>c==Ordering::Greater,Compare::Ge=>c!=Ordering::Less}
}
fn comparison_spans(op:Compare,lo:usize,hi:usize,n:usize)->[(usize,usize);2]{
    match op{Compare::Eq=>[(lo,hi),(0,0)],Compare::Ne=>[(0,lo),(hi,n)],Compare::Lt=>[(hi,n),(0,0)],
        Compare::Le=>[(lo,n),(0,0)],Compare::Gt=>[(0,lo),(0,0)],Compare::Ge=>[(0,hi),(0,0)]}
}
// Group state is shared by hash joins and both range walkers.
// Existing typed aggregation implements SQL NULLs, decimal SUM and AVG.
// No joined intermediate table is constructed.
#[derive(Clone,Copy)]
enum JoinGroupOutput{Key(usize),Agg(usize)}
struct JoinGroupPlan{
    keys:Vec<usize>,
    ops:Vec<(typed_arithmetic::AggregateBound,Option<JoinValueSource>,bool)>,
    output:Vec<JoinGroupOutput>,
    states:std::collections::HashMap<super::set_ops::SetRowKey,JoinGroupState>,
    max_groups:usize,
    cells:usize,
    cell_limit:usize,
}
struct JoinGroupState{
    accumulators:Vec<typed_arithmetic::AggregateState>,
    supports:Vec<Option<std::collections::HashSet<typed_arithmetic::AggregateDistinctKey>>>,
}
impl JoinGroupPlan{
    fn bind_with_expressions(s:&Select,domains:&[Vec<LogicalType>],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        field:&mut impl FnMut(ColumnRef)->usize,
        expression:&mut impl FnMut(&sql::Scalar)->Result<(usize,LogicalType),DatabaseError>,max_groups:usize)
        ->Result<(Self,Vec<String>,Vec<SortKey>),DatabaseError>{
        let group=s.groups.iter().map(resolve).collect::<Result<Vec<_>,_>>()?;
        let keys=group.iter().map(|&c|field(c)).collect::<Vec<_>>();
        let mut ops=Vec::new();let mut output=Vec::new();let mut headings=Vec::new();
        for (i,(item,alias)) in s.items.iter().zip(&s.aliases).enumerate(){
            match item{
                Item::Column(n)=>{
                    let c=resolve(n)?;
                    let key=group.iter().position(|v|*v==c).ok_or_else(||error("column must appear in GROUP BY"))?;
                    output.push(JoinGroupOutput::Key(key));
                    headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                }
                Item::Aggregate(a,n)=>{
                    let c=n.as_ref().map(resolve).transpose()?;
                    let distinct=s.distinct_args.get(i).copied().unwrap_or(false);
                    if let Some(c)=c{
                        let ty=domains[c.relation][c.column];
                        typed_arithmetic::aggregate_type(*a,ty)?;
                        if distinct&&!(ty.signed()||ty.unsigned()||ty.is_float()||ty.is_decimal()||
                            matches!(ty,LogicalType::HugeInt|LogicalType::UHugeInt|LogicalType::Boolean|LogicalType::Interval)||fixed_logical_join_type(ty)){
                            return Err(error("JOIN DISTINCT aggregate requires a canonical fixed-size input"));
                        }
                    }else if *a!=Agg::Count||distinct{return Err(error("missing aggregate argument"));}
                    let label=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
                    headings.push(alias.clone().unwrap_or_else(||format!("{label}({}{})",if distinct{"DISTINCT "}else{""},n.as_ref().map_or("*",|n|n.column.as_str()))));
                    output.push(JoinGroupOutput::Agg(ops.len()));
                    ops.push((typed_arithmetic::AggregateBound::value_only(*a),c.map(&mut *field).map(JoinValueSource::Field),distinct&&!matches!(a,Agg::Min|Agg::Max)));
                }
                Item::AggregateExpression(a,e)=>{
                    let (id,ty)=expression(e)?;
                    typed_arithmetic::aggregate_type(*a,ty)?;
                    let distinct=s.distinct_args.get(i).copied().unwrap_or(false);
                    let label=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
                    headings.push(alias.clone().unwrap_or_else(||format!("{label}({}{})",if distinct{"DISTINCT "}else{""},e.label())));
                    output.push(JoinGroupOutput::Agg(ops.len()));
                    ops.push((typed_arithmetic::AggregateBound::value_only(*a),Some(JoinValueSource::Expression(id)),distinct&&!matches!(a,Agg::Min|Agg::Max)));
                }
                _=>return Err(error("JOIN aggregate requires grouping columns or supported aggregates")),
            }
        }
        let order=bind_order(&s.order,&headings,|n|{
            let c=resolve(n)?;
            let key=group.iter().position(|v|*v==c).ok_or_else(||error("ORDER BY column must appear in GROUP BY"))?;
            if let Some(i)=output.iter().position(|o|matches!(o,JoinGroupOutput::Key(k) if *k==key)){return Ok(i);}
            let i=output.len();output.push(JoinGroupOutput::Key(key));Ok(i)
        })?;
        let mut plan=Self{keys,ops,output,states:std::collections::HashMap::new(),max_groups,cells:0,cell_limit:MAX_PROJECTED_JOIN_CELLS};
        if plan.keys.is_empty(){plan.insert_empty(Vec::new())?;}
        Ok((plan,headings,order))
    }
    fn insert_empty(&mut self,key:Vec<Value>)->Result<(),QueryError>{
        if self.states.len()>=self.max_groups{return Err(QueryError::GroupLimit);}
        let width=self.keys.len().saturating_add(self.ops.len().saturating_mul(8)).saturating_add(self.output.len()).saturating_add(2);
        self.cells=self.cells.checked_add(width).ok_or(QueryError::Overflow)?;
        if self.cells>self.cell_limit{return Err(QueryError::GroupLimit);}
        self.states.insert(super::set_ops::SetRowKey(key),JoinGroupState{
            accumulators:self.ops.iter().map(|(op,_,_)|op.initial()).collect(),
            supports:self.ops.iter().map(|(_,_,d)|d.then(std::collections::HashSet::new)).collect(),
        });
        Ok(())
    }
    fn budget(&mut self,cells:usize)->Result<(),QueryError>{
        self.cell_limit=MAX_PROJECTED_JOIN_CELLS.saturating_sub(cells);
        if self.cells>self.cell_limit{return Err(QueryError::GroupLimit);}
        Ok(())
    }
    fn fold(&mut self,mut value:impl FnMut(JoinValueSource)->Value)->Result<(),QueryError>{
        let key=super::set_ops::SetRowKey(self.keys.iter().map(|&i|value(JoinValueSource::Field(i))).collect());
        if !self.states.contains_key(&key){self.insert_empty(key.0.clone())?;}
        let state=self.states.get_mut(&key).expect("bound group");
        for ((dst,support),(op,c,_)) in state.accumulators.iter_mut().zip(&mut state.supports).zip(&self.ops){
            let v=c.map_or(Value::Integer(1),&mut value);
            if let Some(seen)=support{
                if v==Value::Null{continue;}
                let key=typed_arithmetic::AggregateDistinctKey::from_value(&v);
                if seen.contains(&key){continue;}
                self.cells=self.cells.checked_add(8).ok_or(QueryError::Overflow)?;
                if self.cells>self.cell_limit{return Err(QueryError::GroupLimit);}
                seen.insert(key);
            }
            op.fold(dst,v)?;
        }
        Ok(())
    }
    fn finish(self)->Result<Vec<Vec<Value>>,QueryError>{
        let mut rows=Vec::with_capacity(self.states.len());
        for (key,state) in self.states{
            let values=self.ops.iter().zip(state.accumulators).map(|((op,_,_),v)|op.finish(v)).collect::<Result<Vec<_>,_>>()?;
            rows.push(self.output.iter().map(|o|match o{
                JoinGroupOutput::Key(i)=>key.0[*i].clone(),JoinGroupOutput::Agg(i)=>values[*i].clone()
            }).collect());
        }
        Ok(rows)
    }
}
struct OrderedJoinRow{values:Vec<Value>,pass:bool}
#[derive(Clone,Copy)]
struct OrderedJoinCondition{left:usize,right:usize,op:Compare}
#[derive(Clone,PartialEq,Eq,Hash)]
pub(super) enum OrderedEqualityKey{Exact(ExactJoinKey),Interval(i128),Temporal(i128),Logical(Value)}
impl OrderedEqualityKey{
    pub(super) fn from_value(v:&Value)->Self{
        if let Value::Interval(i)=v{return Self::Interval(super::set_ops::interval_key(i));}
        if let Some(t)=temporal_join_key(v){return Self::Temporal(t);}
        match exact_join_key(v){Ok(k)=>Self::Exact(k),Err(_)=>Self::Logical(v.clone())}
    }
}
fn ordered_partition_key(row:&OrderedJoinRow,conditions:&[OrderedJoinCondition],right:bool)
    ->Option<Vec<OrderedEqualityKey>>{
    conditions.iter().filter(|c|c.op==Compare::Eq).map(|c|{
        let v=&row.values[if right{c.right}else{c.left}];
        if *v==Value::Null{return None;}
        Some(OrderedEqualityKey::from_value(v))
    }).collect()
}
// Interpret the Boolean structure over logical values. Named
// comparisons need no reconstructed scalar block or shared dictionary.
// Only genuinely computed arithmetic leaves use the typed evaluator.
enum OnOperand{Field(usize,usize),Constant(Value)}
impl OnOperand{
    fn read<'a>(&'a self,a:&'a OrderedJoinRow,b:&'a OrderedJoinRow)->&'a Value{
        match self{
            Self::Field(side,slot)=>&(if *side==0{a}else{b}).values[*slot],
            Self::Constant(v)=>v,
        }
    }
}
enum OnTree{
    Constant(Option<bool>),
    Boolean(OnOperand),
    Compare(OnOperand,Compare,OnOperand),
    Distinct(OnOperand,OnOperand,bool),
    IsNull(OnOperand,bool),
    Not(Box<OnTree>),
    Logic(bool,Box<OnTree>,Box<OnTree>),
    Computed(usize),
}
impl OnTree{
    fn operand(e:&sql::Scalar,domains:&[Vec<LogicalType>],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,field:&mut impl FnMut(ColumnRef)->usize)
        ->Result<Option<(OnOperand,Option<LogicalType>)>,DatabaseError>{
        Ok(match e{
            sql::Scalar::Column(n)=>{
                let c=resolve(n)?;
                Some((OnOperand::Field(c.relation,field(c)),Some(domains[c.relation][c.column])))
            }
            sql::Scalar::TextLiteral(v)=>Some((OnOperand::Constant(Value::Text(v.as_str().into())),Some(LogicalType::Varchar))),
            sql::Scalar::Boolean(v)=>Some((OnOperand::Constant(Value::Boolean(*v)),Some(LogicalType::Boolean))),
            sql::Scalar::Literal(None)=>Some((OnOperand::Constant(Value::Null),None)),
            sql::Scalar::Cast(..)=>typed_arithmetic::constant_join_operand(e)?.map(|(v,t)|(OnOperand::Constant(v),Some(t))),
            _=>None,
        })
    }
    fn operands(args:&[sql::Scalar],domains:&[Vec<LogicalType>],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,field:&mut impl FnMut(ColumnRef)->usize)
        ->Result<Option<(OnOperand,OnOperand)>,DatabaseError>{
        let [a,b]=args else{return Err(error("invalid JOIN comparison arity"));};
        let Some((a,at))=Self::operand(a,domains,resolve,field)?else{return Ok(None);};
        let Some((b,bt))=Self::operand(b,domains,resolve,field)?else{return Ok(None);};
        let compatible=match (at,bt){
            (Some(a),Some(b))=>ordered_join_compatible(a,b),
            _=>true,
        };
        // Unsupported implicit conversions remain delegated to the
        // typed binder, which either binds a numeric common type or
        // returns an ordinary error.
        Ok(compatible.then_some((a,b)))
    }
    fn bind(e:&sql::Scalar,domains:&[Vec<LogicalType>],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,field:&mut impl FnMut(ColumnRef)->usize,
        computed:&mut LogicalJoinExpressions)->Result<Self,DatabaseError>{
        use sql::Scalar as S;
        match e{
            S::Boolean(v)=>return Ok(Self::Constant(Some(*v))),
            S::Literal(None)=>return Ok(Self::Constant(None)),
            S::Column(_)=>{
                let (v,t)=Self::operand(e,domains,resolve,field)?.expect("bound column");
                if t!=Some(LogicalType::Boolean){return Err(error("JOIN ON requires BOOLEAN"));}
                return Ok(Self::Boolean(v));
            }
            S::Not(a)=>return Ok(Self::Not(Box::new(Self::bind(a,domains,resolve,field,computed)?))),
            S::Logic(and,a,b)=>return Ok(Self::Logic(*and,
                Box::new(Self::bind(a,domains,resolve,field,computed)?),
                Box::new(Self::bind(b,domains,resolve,field,computed)?))),
            S::ListCall(crate::list::Function::Comparison(op),args)=>{
                if let Some((a,b))=Self::operands(args,domains,resolve,field)?{
                    return Ok(Self::Compare(a,*op,b));
                }
            }
            S::BinaryCall(crate::blob::Function::DistinctFrom(not),args)=>{
                if let Some((a,b))=Self::operands(args,domains,resolve,field)?{
                    return Ok(Self::Distinct(a,b,*not));
                }
            }
            S::ListCall(crate::list::Function::IsNull(not),args)=>{
                let [a]=args.as_slice()else{return Err(error("invalid IS NULL arity"));};
                if let Some((a,_))=Self::operand(a,domains,resolve,field)?{
                    return Ok(Self::IsNull(a,*not));
                }
            }
            _=>{},
        }
        let (i,t)=computed.bind(e,resolve)?;
        if t!=LogicalType::Boolean{return Err(error("JOIN ON requires a Boolean expression"));}
        Ok(Self::Computed(i))
    }
    // OR of cross-input equality leaves admits a union of hash
    // postings. No distributive expansion of arbitrary Boolean trees.
    fn disjunctive_keys(&self,out:&mut Vec<DisjunctiveKey>)->bool{
        let (l,r,null_safe)=match self{
            Self::Logic(false,a,b)=>return a.disjunctive_keys(out)&&b.disjunctive_keys(out),
            Self::Compare(l,Compare::Eq,r)=>(l,r,false),
            Self::Distinct(l,r,true)=>(l,r,true),
            _=>return false,
        };
        let (left,right)=match (l,r){
            (OnOperand::Field(0,l),OnOperand::Field(1,r))|
            (OnOperand::Field(1,r),OnOperand::Field(0,l))=>(*l,*r),
            _=>return false,
        };
        let key=DisjunctiveKey{left,right,null_safe};
        if !out.contains(&key){out.push(key);}
        true
    }
    fn nodes(&self)->usize{
        match self{
            Self::Not(a)=>1+a.nodes(),
            Self::Logic(_,a,b)=>1+a.nodes()+b.nodes(),
            _=>1,
        }
    }
    fn evaluate(&self,a:&OrderedJoinRow,b:&OrderedJoinRow,computed:&[Value])->Option<bool>{
        let truth=|v:&Value|if let Value::Boolean(v)=v{Some(*v)}else{None};
        match self{
            Self::Constant(v)=>*v,
            Self::Boolean(v)=>truth(v.read(a,b)),
            Self::Compare(l,op,r)=>{
                let (l,r)=(l.read(a,b),r.read(a,b));
                if *l==Value::Null||*r==Value::Null{None}else{Some(ordered_test(l,r,*op))}
            }
            Self::Distinct(l,r,not)=>{
                let (l,r)=(l.read(a,b),r.read(a,b));
                let same=if *l==Value::Null||*r==Value::Null{l==r}else{ordered_test(l,r,Compare::Eq)};
                Some(same==*not)
            }
            Self::IsNull(v,not)=>Some((v.read(a,b)==&Value::Null)!=*not),
            Self::Not(v)=>v.evaluate(a,b,computed).map(|v|!v),
            Self::Logic(and,l,r)=>{
                let l=l.evaluate(a,b,computed);
                // Strong Kleene logic: FALSE absorbs AND, TRUE absorbs OR.
                if l==Some(!*and){return l;}
                let r=r.evaluate(a,b,computed);
                if r==Some(!*and){r}else if l==Some(*and)&&r==Some(*and){Some(*and)}else{None}
            }
            Self::Computed(i)=>truth(&computed[*i]),
        }
    }
}
#[derive(Clone,Copy,PartialEq,Eq)]
struct DisjunctiveKey{left:usize,right:usize,null_safe:bool}
impl DisjunctiveKey{
    fn key(&self,v:&Value)->Option<OrderedEqualityKey>{
        if *v==Value::Null&&!self.null_safe{return None;}
        Some(OrderedEqualityKey::from_value(v))
    }
}
// For exactly two equality disjuncts, COUNT can contract their
// union using three multiplicity dictionaries (A, B and A AND B).
// Coverage still refers to ON, independently of WHERE.
fn count_two_disjuncts(kind:JoinType,left:&[OrderedJoinRow],right:&[OrderedJoinRow],
    keys:[DisjunctiveKey;2],null_pass:[bool;2],mut cells:usize,
    work:&mut usize,work_limit:usize)->Result<u128,QueryError>{
    type Counts<K>=std::collections::HashMap<K,EqualityCountClass>;
    fn observe<K:Eq+std::hash::Hash>(map:&mut Counts<K>,key:K,pass:bool,cells:&mut usize,width:usize)->Result<(),QueryError>{
        if !map.contains_key(&key){projected_charge(cells,width,MAX_PROJECTED_JOIN_CELLS)?;}
        let s=map.entry(key).or_default();
        s.total=s.total.checked_add(1).ok_or(QueryError::Overflow)?;
        s.passing=s.passing.checked_add(usize::from(pass)).ok_or(QueryError::Overflow)?;
        Ok(())
    }
    let mut first=Counts::<OrderedEqualityKey>::new();
    let mut second=Counts::<OrderedEqualityKey>::new();
    let mut both=Counts::<(OrderedEqualityKey,OrderedEqualityKey)>::new();
    for b in right{
        projected_charge(work,3,work_limit)?;
        let a=keys[0].key(&b.values[keys[0].right]);
        let z=keys[1].key(&b.values[keys[1].right]);
        if let Some(k)=&a{observe(&mut first,k.clone(),b.pass,&mut cells,8)?;}
        if let Some(k)=&z{observe(&mut second,k.clone(),b.pass,&mut cells,8)?;}
        if let (Some(a),Some(z))=(a,z){observe(&mut both,(a,z),b.pass,&mut cells,12)?;}
    }
    let mut count=0u128;
    for a in left{
        projected_charge(work,3,work_limit)?;
        let x=keys[0].key(&a.values[keys[0].left]);
        let y=keys[1].key(&a.values[keys[1].left]);
        let p=x.as_ref().and_then(|k|first.get_mut(k)).map_or((0,0),|s|{s.covered=true;(s.total,s.passing)});
        let q=y.as_ref().and_then(|k|second.get_mut(k)).map_or((0,0),|s|{s.covered=true;(s.total,s.passing)});
        let r=match (x,y){
            (Some(x),Some(y))=>both.get(&(x,y)).map_or((0,0),|s|(s.total,s.passing)),
            _=>(0,0),
        };
        let union=|a:usize,b:usize,c:usize|a.checked_add(b).and_then(|n|n.checked_sub(c)).ok_or(QueryError::Overflow);
        let matched=union(p.0,q.0,r.0)?!=0;
        if a.pass&&!kind.existence(){
            count=count.checked_add(union(p.1,q.1,r.1)? as u128).ok_or(QueryError::Overflow)?;
        }
        let keep=a.pass&&match kind{
            JoinType::Semi=>matched,JoinType::Anti=>!matched,
            JoinType::Left|JoinType::Full=>!matched&&null_pass[1],_=>false,
        };
        if keep{count=count.checked_add(1).ok_or(QueryError::Overflow)?;}
    }
    if matches!(kind,JoinType::Right|JoinType::Full)&&null_pass[0]{
        for b in right.iter().filter(|b|b.pass){
            projected_charge(work,2,work_limit)?;
            let p=keys[0].key(&b.values[keys[0].right]).and_then(|k|first.get(&k)).is_some_and(|s|s.covered);
            let q=keys[1].key(&b.values[keys[1].right]).and_then(|k|second.get(&k)).is_some_and(|s|s.covered);
            if !p&&!q{count=count.checked_add(1).ok_or(QueryError::Overflow)?;}
        }
    }
    Ok(count)
}
struct DisjunctiveIndex{
    key:DisjunctiveKey,
    postings:std::collections::HashMap<OrderedEqualityKey,Vec<usize>>,
}
struct DisjunctiveCandidates{
    indexes:Vec<DisjunctiveIndex>,
    marks:Vec<usize>,
    generation:usize,
    candidates:Vec<usize>,
}
impl DisjunctiveCandidates{
    fn build(keys:Vec<DisjunctiveKey>,right:&[OrderedJoinRow],cells:&mut usize,
        work:&mut usize,work_limit:usize)->Result<Self,QueryError>{
        projected_charge(cells,right.len().saturating_mul(2),MAX_PROJECTED_JOIN_CELLS)?;
        let mut indexes=Vec::with_capacity(keys.len());
        for key in keys{
            let mut postings=std::collections::HashMap::<OrderedEqualityKey,Vec<usize>>::new();
            for (j,b) in right.iter().enumerate(){
                projected_charge(work,1,work_limit)?;
                if let Some(k)=key.key(&b.values[key.right]){
                    projected_charge(cells,1,MAX_PROJECTED_JOIN_CELLS)?;
                    if !postings.contains_key(&k){projected_charge(cells,6,MAX_PROJECTED_JOIN_CELLS)?;}
                    postings.entry(k).or_default().push(j);
                }
            }
            indexes.push(DisjunctiveIndex{key,postings});
        }
        Ok(Self{indexes,marks:vec![0;right.len()],generation:0,candidates:Vec::new()})
    }
    fn probe(&mut self,a:&OrderedJoinRow,work:&mut usize,work_limit:usize)->Result<&[usize],QueryError>{
        self.generation=self.generation.checked_add(1).ok_or(QueryError::Overflow)?;
        self.candidates.clear();
        for index in &self.indexes{
            projected_charge(work,1,work_limit)?;
            let Some(rows)=index.key.key(&a.values[index.key.left]).and_then(|k|index.postings.get(&k))else{continue;};
            projected_charge(work,rows.len(),work_limit)?;
            for &j in rows{
                if self.marks[j]!=self.generation{
                    self.marks[j]=self.generation;self.candidates.push(j);
                }
            }
        }
        // A right row present in several disjuncts is emitted once.
        // Duplicate physical rows still occupy distinct row positions.
        Ok(&self.candidates)
    }
}
// NULL-safe equality uses a real NULL key, distinct from every
// numeric or dictionary value. Ordinary equality still rejects NULL.
fn partition_with_nulls(row:&OrderedJoinRow,ordinary:&[OrderedJoinCondition],
    null_safe:&[OrderedJoinCondition],right:bool)->Option<Vec<OrderedEqualityKey>>{
    let mut keys=ordered_partition_key(row,ordinary,right)?;
    keys.extend(null_safe.iter().map(|c|{
        let v=&row.values[if right{c.right}else{c.left}];
        OrderedEqualityKey::from_value(v)
    }));
    Some(keys)
}
// Equality classes need only total and passing multiplicities for
// COUNT. A single observed ON match covers an entire right class,
// regardless of whether that particular left row passes WHERE.
#[derive(Default)]
struct EqualityCountClass{total:usize,passing:usize,covered:bool}
fn count_equality_partitions(kind:JoinType,left:&[OrderedJoinRow],right:&[OrderedJoinRow],
    ordinary:&[OrderedJoinCondition],null_safe:&[OrderedJoinCondition],
    null_pass:[bool;2],mut cells:usize)->Result<u128,QueryError>{
    let mut classes=std::collections::HashMap::<Vec<OrderedEqualityKey>,EqualityCountClass>::new();
    let mut right_passing=0usize;
    for b in right{
        right_passing=right_passing.checked_add(usize::from(b.pass)).ok_or(QueryError::Overflow)?;
        if let Some(key)=partition_with_nulls(b,ordinary,null_safe,true){
            if !classes.contains_key(&key){
                projected_charge(&mut cells,key.len().saturating_mul(4).saturating_add(6),MAX_PROJECTED_JOIN_CELLS)?;
            }
            let state=classes.entry(key).or_default();
            state.total=state.total.checked_add(1).ok_or(QueryError::Overflow)?;
            state.passing=state.passing.checked_add(usize::from(b.pass)).ok_or(QueryError::Overflow)?;
        }
    }
    let mut count=0u128;
    let mut covered_passing=0usize;
    for a in left{
        let mut matched=false;
        if let Some(state)=partition_with_nulls(a,ordinary,null_safe,false).and_then(|k|classes.get_mut(&k)){
            matched=state.total!=0;
            if matched&&!state.covered{
                state.covered=true;
                covered_passing=covered_passing.checked_add(state.passing).ok_or(QueryError::Overflow)?;
            }
            if a.pass&&!kind.existence(){
                count=count.checked_add(state.passing as u128).ok_or(QueryError::Overflow)?;
            }
        }
        let keep=a.pass&&match kind{
            JoinType::Semi=>matched,JoinType::Anti=>!matched,
            JoinType::Left|JoinType::Full=>!matched&&null_pass[1],_=>false,
        };
        if keep{count=count.checked_add(1).ok_or(QueryError::Overflow)?;}
    }
    if matches!(kind,JoinType::Right|JoinType::Full)&&null_pass[0]{
        count=count.checked_add(right_passing.checked_sub(covered_passing).ok_or(QueryError::InvalidBindings)? as u128)
            .ok_or(QueryError::Overflow)?;
    }
    Ok(count)
}
// All inequalities on the same ordered right coordinate can be
// intersected before visiting any tuple. NE may split a candidate
// interval; every extra predicate adds at most one disjoint interval.
fn ordered_count_spans(a:&OrderedJoinRow,right:&[OrderedJoinRow],bucket:&[usize],
    driver:OrderedJoinCondition,residual:&[OrderedJoinCondition])->Vec<(usize,usize)>{
    let spans_for=|c:OrderedJoinCondition|{
        let v=&a.values[c.left];
        if *v==Value::Null{return [(0,0);2];}
        let lo=bucket.partition_point(|&j|compare_join_values(&right[j].values[c.right],v)==Ordering::Less);
        let hi=bucket.partition_point(|&j|compare_join_values(&right[j].values[c.right],v)!=Ordering::Greater);
        comparison_spans(c.op,lo,hi,bucket.len())
    };
    let mut spans=spans_for(driver).into_iter().filter(|(l,r)|l<r).collect::<Vec<_>>();
    for &c in residual.iter().filter(|c|c.op!=Compare::Eq){
        debug_assert_eq!(c.right,driver.right);
        if spans.is_empty(){break;}
        let next=spans_for(c);
        spans=spans.into_iter().flat_map(|(l,r)|next.into_iter().filter_map(move |(a,b)|{
            let lo=l.max(a);let hi=r.min(b);(lo<hi).then_some((lo,hi))
        })).collect();
    }
    spans
}
// A single inequality only needs prefix/suffix coverage. Intersected
// bounds may produce interior spans; a signed endpoint difference
// array records their union without visiting their member rows.
// ON coverage is independent of post-join WHERE validity.
struct CountPartition{
    rows:Vec<usize>,
    pass_prefix:Vec<usize>,
    covered_prefix:usize,
    covered_suffix:usize,
    coverage:Vec<i64>,
}
impl CountPartition{
    fn passing(&self,start:usize,end:usize)->usize{
        if self.pass_prefix.is_empty(){end-start}
        else{self.pass_prefix[end]-self.pass_prefix[start]}
    }
    fn cover(&mut self,start:usize,end:usize)->Result<(),QueryError>{
        if start==end{return Ok(());}
        if !self.coverage.is_empty(){
            self.coverage[start]=self.coverage[start].checked_add(1).ok_or(QueryError::Overflow)?;
            self.coverage[end]=self.coverage[end].checked_sub(1).ok_or(QueryError::Overflow)?;
        }else if start==0{self.covered_prefix=self.covered_prefix.max(end);}
        else{
            debug_assert_eq!(end,self.rows.len());
            self.covered_suffix=self.covered_suffix.min(start);
        }
        Ok(())
    }
    fn covered_passing(&self)->Result<usize,QueryError>{
        if !self.coverage.is_empty(){
            let mut active=0i64;let mut count=0usize;
            for (i,&change) in self.coverage.iter().enumerate(){
                active=active.checked_add(change).ok_or(QueryError::Overflow)?;
                if active<0{return Err(QueryError::InvalidBindings);}
                if active>0&&i<self.rows.len(){
                    count=count.checked_add(self.passing(i,i+1)).ok_or(QueryError::Overflow)?;
                }
            }
            if active!=0{return Err(QueryError::InvalidBindings);}
            return Ok(count);
        }
        let prefix=self.covered_prefix;
        let suffix=self.covered_suffix.max(prefix);
        Ok(self.passing(0,prefix)+self.passing(suffix,self.rows.len()))
    }
}
fn count_ordered_partitions(
    kind:JoinType,left:&[OrderedJoinRow],right:&[OrderedJoinRow],
    driver:OrderedJoinCondition,equalities:&[OrderedJoinCondition],null_safe:&[OrderedJoinCondition],
    index:std::collections::HashMap<Vec<OrderedEqualityKey>,Vec<usize>>,
    null_pass:[bool;2],mut cells:usize,
)->Result<u128,QueryError>{
    debug_assert_ne!(driver.op,Compare::Eq);
    let preserve_right=matches!(kind,JoinType::Right|JoinType::Full);
    let preserve_left=matches!(kind,JoinType::Left|JoinType::Full);
    let multiple=equalities.iter().any(|c|c.op!=Compare::Eq);
    // INNER/SEMI/ANTI scans have already applied WHERE. Keep their
    // existing compact sorted buckets rather than allocating coverage.
    if !kind.outer(){
        let mut count=0u128;
        for a in left{
            let hits=if !a.pass{0}else if let Some(bucket)=partition_with_nulls(a,equalities,null_safe,false).and_then(|k|index.get(&k)){
                ordered_count_spans(a,right,bucket,driver,equalities).iter().map(|(l,r)|r-l).sum::<usize>()
            }else{0};
            let add=if !a.pass{0}else{match kind{
                JoinType::Inner=>hits,
                JoinType::Semi=>usize::from(hits!=0),
                JoinType::Anti=>usize::from(hits==0),
                _=>unreachable!("non-outer range count"),
            }};
            count=count.checked_add(add as u128).ok_or(QueryError::Overflow)?;
        }
        return Ok(count);
    }
    let mut partitions=std::collections::HashMap::with_capacity(index.len());
    for (key,rows) in index{
        projected_charge(&mut cells,6,MAX_PROJECTED_JOIN_CELLS)?;
        let mut pass_prefix=Vec::new();
        if !kind.existence()&&rows.iter().any(|&j|!right[j].pass){
            projected_charge(&mut cells,rows.len().saturating_add(1),MAX_PROJECTED_JOIN_CELLS)?;
            pass_prefix.reserve(rows.len().saturating_add(1));pass_prefix.push(0usize);
            for &j in &rows{pass_prefix.push(pass_prefix.last().copied().unwrap()+usize::from(right[j].pass));}
        }
        let covered_suffix=rows.len();
        let coverage=if preserve_right&&multiple{
            let width=rows.len().checked_add(1).ok_or(QueryError::Overflow)?;
            projected_charge(&mut cells,width,MAX_PROJECTED_JOIN_CELLS)?;
            vec![0i64;width]
        }else{Vec::new()};
        partitions.insert(key,CountPartition{rows,pass_prefix,covered_prefix:0,covered_suffix,coverage});
    }
    let mut count=0u128;
    for a in left{
        let v=&a.values[driver.left];
        let mut matched=false;
        if *v!=Value::Null{
            if let Some(part)=partition_with_nulls(a,equalities,null_safe,false).and_then(|k|partitions.get_mut(&k)){
                let spans=ordered_count_spans(a,right,&part.rows,driver,equalities);
                for (start,end) in spans{
                    matched=true;
                    if preserve_right{part.cover(start,end)?;}
                    if !kind.existence()&&a.pass{
                        count=count.checked_add(part.passing(start,end) as u128).ok_or(QueryError::Overflow)?;
                    }
                }
            }
        }
        let emit_left=match kind{
            JoinType::Semi=>matched&&a.pass,
            JoinType::Anti=>!matched&&a.pass,
            _=>preserve_left&&!matched&&a.pass&&null_pass[1],
        };
        if emit_left{count=count.checked_add(1).ok_or(QueryError::Overflow)?;}
    }
    if preserve_right&&null_pass[0]{
        let passing=right.iter().filter(|r|r.pass).count();
        let covered=partitions.values().try_fold(0usize,|n,p|n.checked_add(p.covered_passing()?).ok_or(QueryError::Overflow))?;
        let unmatched=passing.checked_sub(covered).ok_or(QueryError::InvalidBindings)?;
        count=count.checked_add(unmatched as u128).ok_or(QueryError::Overflow)?;
    }
    Ok(count)
}
impl Database{
    #[inline(never)]
    pub(super) fn select_comparison_join(&self,s:&Select,schemas:&[Vec<String>],domains:&[Vec<LogicalType>],
        dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        output_bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,filters:&[Option<Predicate>])->Result<ResultSet,DatabaseError>{
        if schemas.len()>2{
            // The common bounded traversal handles INNER chains. Logical
            // equality conditions are bound there alongside range predicates.
            return self.select_multiway_join_rows(s,schemas,domains,dictionaries,bind,filters,&[],&KeyRecodes::default(),None);
        }
        if schemas.len()!=2||s.joins.len()!=1{
            return Err(error("comparison JOIN requires two inputs"));
        }
        let kind=s.joins[0];
        let count_only=s.groups.is_empty()&&s.items.len()==1&&matches!(s.items.first(),Some(Item::Aggregate(Agg::Count,None)));
        let aggregated=!count_only&&(!s.groups.is_empty()||s.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..))));
        let mut columns=[Vec::<usize>::new(),Vec::<usize>::new()];
        fn slot(columns:&mut [Vec<usize>;2],c:ColumnRef)->usize{
            let v=&mut columns[c.relation];
            if let Some(i)=v.iter().position(|&x|x==c.column){i}else{let i=v.len();v.push(c.column);i}
        }
        let mut conditions=Vec::new();
        // Keep a range predicate first so binary search restricts the
        // candidate set before evaluating any residual conjunction.
        for (a,op,b) in s.range_comparisons.iter().map(|(a,o,b)|(a,*o,b))
            .chain(s.equalities.iter().map(|(a,b)|(a,Compare::Eq,b))){
            let (mut a,mut b)=(bind(a)?,bind(b)?);let mut op=op;
            if a.relation==b.relation{return Err(error("comparison JOIN requires cross-input conditions"));}
            if a.relation==1{std::mem::swap(&mut a,&mut b);op=reverse_comparison(op);}
            if !ordered_join_compatible(domains[0][a.column],domains[1][b.column]){
                return Err(error("comparison JOIN requires compatible ordered scalar keys"));
            }
            conditions.push(OrderedJoinCondition{left:slot(&mut columns,a),right:slot(&mut columns,b),op});
        }
        if conditions.len()>64{return Err(error("comparison JOIN condition limit"));}
        let driving=conditions.first().copied().filter(|c|c.op!=Compare::Eq);
        let equalities=if driving.is_some(){&conditions[1..]}else{&conditions[..]};
        let mut null_safe=Vec::new();
        let mut on=LogicalJoinExpressions::new(domains,2);
        let mut on_trees=Vec::new();
        for (stage,predicate) in &s.join_predicates{
            if *stage!=1{return Err(error("invalid binary JOIN predicate stage"));}
            // The common NULL-safe named equality is a hash partition,
            // not a pairwise residual. Logical VARCHAR and UUID keys
            // retain their actual values rather than physical codes.
            if let sql::Scalar::BinaryCall(crate::blob::Function::DistinctFrom(true),args)=predicate{
                if let [sql::Scalar::Column(a),sql::Scalar::Column(b)]=args.as_slice(){
                    let (mut a,mut b)=(bind(a)?,bind(b)?);
                    if a.relation!=b.relation{
                        if a.relation==1{std::mem::swap(&mut a,&mut b);}
                        if !ordered_join_compatible(domains[0][a.column],domains[1][b.column]){
                            return Err(error("NULL-safe JOIN requires compatible logical keys"));
                        }
                        null_safe.push(OrderedJoinCondition{left:slot(&mut columns,a),right:slot(&mut columns,b),op:Compare::Eq});
                        continue;
                    }
                }
            }
            on_trees.push(OnTree::bind(predicate,domains,bind,&mut |c|slot(&mut columns,c),&mut on)?);
        }
        if s.asof{
            if s.range_comparisons.len()!=1||
                !driving.is_some_and(|c|matches!(c.op,Compare::Lt|Compare::Le|Compare::Gt|Compare::Ge))||
                !on_trees.is_empty()||equalities.iter().any(|c|c.op!=Compare::Eq){
                return Err(error("ASOF requires exactly one ordered inequality and optional equality or NULL-safe equality keys"));
            }
        }
        let on_cost=on_trees.iter().map(OnTree::nodes).sum::<usize>();
        on.prepare(|c|slot(&mut columns,c))?;
        let mut headings=Vec::new();let mut fields=Vec::<(usize,usize)>::new();let mut refs=Vec::new();
        let mut sources=Vec::<JoinValueSource>::new();
        let mut expressions=LogicalJoinExpressions::new(domains,if kind.existence(){1}else{2});
        let mut group_plan=None;
        let order=if aggregated{
            let (plan,names,keys)=JoinGroupPlan::bind_with_expressions(s,domains,output_bind,&mut |c|{
                let pair=(c.relation,slot(&mut columns,c));
                if let Some(i)=fields.iter().position(|v|*v==pair){i}else{let i=fields.len();fields.push(pair);i}
            },&mut |e|expressions.bind(e,output_bind),self.limits.max_groups)?;
            group_plan=Some(plan);headings=names;keys
        }else{
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{
                    for (side,names) in schemas.iter().enumerate(){
                        if kind.existence()&&side!=0{continue;}
                        for (column,name) in names.iter().enumerate(){
                            let c=ColumnRef{relation:side,column};
                            sources.push(JoinValueSource::Field(fields.len()));
                            refs.push(c);fields.push((side,slot(&mut columns,c)));headings.push(name.clone());
                        }
                    }
                }
                Item::Column(name)=>{
                    let c=output_bind(name)?;
                    sources.push(JoinValueSource::Field(fields.len()));
                    refs.push(c);fields.push((c.relation,slot(&mut columns,c)));
                    headings.push(alias.clone().unwrap_or_else(||name.column.clone()));
                }
                Item::Expression(e)=>{
                    let (i,_)=expressions.bind(e,output_bind)?;
                    sources.push(JoinValueSource::Expression(i));
                    headings.push(alias.clone().unwrap_or_else(||e.label()));
                }
                Item::Aggregate(Agg::Count,None) if count_only=>headings.push(alias.clone().unwrap_or_else(||"count(*)".into())),
                _=>return Err(error("comparison JOIN supports named columns, star and COUNT(*)")),
            }
        }
        bind_order(&s.order,&headings,|n|{
            if count_only{return Err(error("ORDER BY must reference aggregate output"));}
            let c=output_bind(n)?;
            if let Some(i)=refs.iter().position(|x|*x==c){
                if let Some(j)=sources.iter().position(|v|*v==JoinValueSource::Field(i)){return Ok(j);}
            }
            let i=refs.len();refs.push(c);fields.push((c.relation,slot(&mut columns,c)));
            let j=sources.len();sources.push(JoinValueSource::Field(i));Ok(j)
        })?};
        expressions.prepare(|c|slot(&mut columns,c))?;
        if fields.len().max(sources.len())>256{return Err(error("comparison JOIN projection width limit"));}
        if s.limit==Some(0){return Ok(ResultSet::Rows{columns:headings,rows:Vec::new()});}
        let mut inputs=[Vec::<OrderedJoinRow>::new(),Vec::<OrderedJoinRow>::new()];
        let mut null_pass=[true;2];let mut cells=0usize;let mut work=0usize;
        for side in 0..2{
            let mut table=self.catalog[&s.relations[side].table].table.query_view(cache_limit())?;
            let program=filters[side].as_ref().map(|p|FilterProgram::compile(table.column_count(),p)).transpose().map_err(QueryError::from)?;
            if kind.outer()||s.asof{
                if let Some(p)=&program{
                    let mut block=PredicateBlock::new(1,vec![vec![None];table.column_count()],cache_limit()).map_err(QueryError::from)?;
                    null_pass[side]=p.evaluate(&mut block).map_err(QueryError::from)?.at(0)==Some(Truth::True);
                }
            }
            table.visit_indexed(if kind.outer()||s.asof{None}else{program.as_ref()},|_,block,selection|{
                let mask=if kind.outer()||s.asof{
                    if let Some(p)=&program{
                        let lanes=(0..block.column_count()).map(|i|block.column(i).expect("bound column").clone()).collect();
                        let mut copy=PredicateBlock::from_columns(block.row_count(),lanes,cache_limit())?;
                        Some(p.evaluate(&mut copy)?)
                    }else{None}
                }else{None};
                for row in selection.rows(){
                    projected_charge(&mut work,1,self.limits.max_factor_rows)?;
                    projected_charge(&mut cells,columns[side].len().saturating_add(2),MAX_PROJECTED_JOIN_CELLS)?;
                    let values=columns[side].iter().map(|&c|super::wide_select::read_value_at(block,domains[side][c],
                        &dictionaries[side],wide::start(&domains[side],c),row)).collect();
                    inputs[side].push(OrderedJoinRow{values,pass:mask.as_ref().is_none_or(|m|m.at(row)==Some(Truth::True))});
                }
                Ok(())
            })?;
        }
        let [left,right]=inputs;
        if count_only&&driving.is_none()&&on_trees.is_empty(){
            let count=count_equality_partitions(kind,&left,&right,equalities,&null_safe,null_pass,cells)?;
            return finish_rows(vec![vec![Value::Count(count)]],headings,&order,s.offset,s.limit,self.limits.max_result_rows);
        }
        // The range driver stays first. All remaining equality edges
        // define a canonical quotient of the right-hand observations.
        // NULL equality coordinates cannot enter any matching partition.
        let key_width=equalities.iter().filter(|c|c.op==Compare::Eq).count()+null_safe.len();
        // Keep the existing range/partition driver when available.
        // Otherwise one necessary OR conjunct can restrict candidates.
        let disjunctive_keys=if driving.is_none()&&key_width==0{
            on_trees.iter().find_map(|tree|{
                let mut keys=Vec::new();
                (tree.disjunctive_keys(&mut keys)&&keys.len()>=2&&keys.len()<=8).then_some(keys)
            })
        }else{None};
        if count_only&&on_trees.len()==1{
            if let Some([a,b])=disjunctive_keys.as_deref(){
                let count=count_two_disjuncts(kind,&left,&right,[*a,*b],null_pass,cells,&mut work,self.limits.max_factor_rows)?;
                return finish_rows(vec![vec![Value::Count(count)]],headings,&order,s.offset,s.limit,self.limits.max_result_rows);
            }
        }
        let mut disjunction=disjunctive_keys.map(|keys|
            DisjunctiveCandidates::build(keys,&right,&mut cells,&mut work,self.limits.max_factor_rows)).transpose()?;
        let mut index=std::collections::HashMap::<Vec<OrderedEqualityKey>,Vec<usize>>::new();
        if disjunction.is_none(){
        for (j,b) in right.iter().enumerate(){
            if driving.is_some_and(|c|b.values[c.right]==Value::Null){continue;}
            if let Some(key)=partition_with_nulls(b,equalities,&null_safe,true){
                projected_charge(&mut cells,1,MAX_PROJECTED_JOIN_CELLS)?;
                if !index.contains_key(&key){
                    projected_charge(&mut cells,key_width.saturating_mul(4).saturating_add(4),MAX_PROJECTED_JOIN_CELLS)?;
                }
                index.entry(key).or_default().push(j);
            }
        }
        }
        if let Some(driver)=driving{
            for bucket in index.values_mut(){
                bucket.sort_unstable_by(|&a,&b|compare_join_values(&right[a].values[driver.right],&right[b].values[driver.right]));
            }
            if !s.asof&&count_only&&on_trees.is_empty()&&equalities.iter().all(|c|c.op==Compare::Eq||c.right==driver.right){
                let count=count_ordered_partitions(kind,&left,&right,driver,equalities,&null_safe,index,null_pass,cells)?;
                return finish_rows(vec![vec![Value::Count(count)]],headings,&order,s.offset,s.limit,self.limits.max_result_rows);
            }
        }
        if let Some(plan)=&mut group_plan{plan.budget(cells)?;}
        let bucket_for=|a:&OrderedJoinRow|->&[usize]{
            partition_with_nulls(a,equalities,&null_safe,false).and_then(|k|index.get(&k)).map_or(&[],Vec::as_slice)
        };
        let mut matched_right=if matches!(kind,JoinType::Right|JoinType::Full){vec![false;right.len()]}else{Vec::new()};
        let mut count=0u128;let mut rows=Vec::new();let mut heap=BinaryHeap::<RankedRow<'_>>::new();
        let max=self.limits.max_result_rows;
        let cap=MAX_PROJECTED_JOIN_CELLS.saturating_sub(cells)/sources.len().max(1);
        let top_k=s.limit.and_then(|n|s.offset.checked_add(n)).filter(|&n|!order.is_empty()&&n>0&&n<=self.limits.max_factor_rows);
        if !count_only&&!aggregated&&top_k.is_some_and(|n|n>cap){return Err(QueryError::JoinOutputLimit.into());}
        let mut skip=if order.is_empty(){s.offset}else{0};
        let mut emit=|a:Option<&OrderedJoinRow>,b:Option<&OrderedJoinRow>|->Result<bool,QueryError>{
            if !a.map_or(null_pass[0],|r|r.pass)||!b.map_or(null_pass[1],|r|r.pass){return Ok(false);}
            if count_only{count=count.checked_add(1).ok_or(QueryError::Overflow)?;return Ok(false);}
            if group_plan.is_none()&&skip>0{skip-=1;return Ok(false);}
            let read=|side:usize,slot:usize|(if side==0{a}else{b}).map_or(Value::Null,|r|r.values[slot].clone());
            let computed=expressions.evaluate(read)?;
            let value=|source:JoinValueSource|match source{
                JoinValueSource::Field(i)=>{let (side,slot)=fields[i];read(side,slot)}
                JoinValueSource::Expression(i)=>computed[i].clone(),
            };
            if let Some(plan)=&mut group_plan{plan.fold(value)?;return Ok(false);}
            let values=sources.iter().map(|&s|value(s)).collect();
            if let Some(k)=top_k{
                let candidate=RankedRow{values,keys:&order};
                if heap.len()<k{heap.push(candidate);}
                else if heap.peek().is_some_and(|worst|candidate.cmp(worst)==Ordering::Less){heap.pop();heap.push(candidate);}
            }else{
                if rows.len()>=max.min(cap){return Err(QueryError::JoinOutputLimit);}
                rows.push(values);
            }
            Ok(order.is_empty()&&s.limit.is_some_and(|n|rows.len()>=n))
        };
        let mut done=false;
        'left:for a in &left{
            let bucket=if let Some(d)=&mut disjunction{
                d.probe(a,&mut work,self.limits.max_factor_rows)?
            }else{bucket_for(a)};
            let spans=if let Some(driver)=driving{
                let key=&a.values[driver.left];
                if *key==Value::Null{[(0,0);2]}else{
                    let lo=bucket.partition_point(|&j|compare_join_values(&right[j].values[driver.right],key)==Ordering::Less);
                    let hi=bucket.partition_point(|&j|compare_join_values(&right[j].values[driver.right],key)!=Ordering::Greater);
                    if s.asof{
                        // Nearest predecessor/successor. A duplicate
                        // order coordinate may supply any tied row.
                        let best=match driver.op{
                            Compare::Gt=>lo.checked_sub(1),
                            Compare::Ge=>hi.checked_sub(1),
                            Compare::Lt=>(hi<bucket.len()).then_some(hi),
                            Compare::Le=>(lo<bucket.len()).then_some(lo),
                            _=>unreachable!("bound ASOF direction"),
                        };
                        best.map_or([(0,0);2],|i|[(i,i+1),(0,0)])
                    }else{comparison_spans(driver.op,lo,hi,bucket.len())}
                }
            }else{[(0,bucket.len()),(0,0)]};
            let mut matched=false;
            'candidates:for (start,end) in spans{
                for &j in &bucket[start..end]{
                    projected_charge(&mut work,conditions.len().saturating_add(null_safe.len()).saturating_sub(key_width).saturating_add(on_cost).max(1),self.limits.max_factor_rows)?;
                    let b=&right[j];
                    if !equalities.iter().filter(|c|c.op!=Compare::Eq).all(|c|ordered_test(&a.values[c.left],&b.values[c.right],c.op)){continue;}
                    let computed=on.evaluate(|side,slot|if side==0{a.values[slot].clone()}else{b.values[slot].clone()})?;
                    if !on_trees.iter().all(|p|p.evaluate(a,b,&computed)==Some(true)){continue;}
                    matched=true;
                    if kind.existence(){break 'candidates;}
                    if !matched_right.is_empty(){matched_right[j]=true;}
                    if emit(Some(a),Some(b))?{done=true;break 'left;}
                }
            }
            let retain=match kind{
                JoinType::Semi=>matched,JoinType::Anti=>!matched,
                JoinType::Left|JoinType::Full=>!matched,_=>false,
            };
            if retain&&emit(Some(a),None)?{done=true;break;}
        }
        if !done&&matches!(kind,JoinType::Right|JoinType::Full){
            for (j,b) in right.iter().enumerate(){
                if !matched_right[j]&&emit(None,Some(b))?{break;}
            }
        }
        drop(emit);
        if count_only{return finish_rows(vec![vec![Value::Count(count)]],headings,&order,s.offset,s.limit,max);}
        if let Some(plan)=group_plan{return finish_rows(plan.finish()?,headings,&order,s.offset,s.limit,max);}
        if top_k.is_some(){rows=heap.into_vec().into_iter().map(|r|r.values).collect();}
        finish_rows(rows,headings,&order,if order.is_empty(){0}else{s.offset},s.limit,max)
    }
}

#[cfg(test)]
mod comparison_join_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn comparison_counts_and_null_extension(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2),(NULL),(4)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(2),(3),(NULL)").unwrap();
        for (op,count) in [("<",4),("<=",6),(">",3),(">=",5),("<>",7)]{
            assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) FROM a JOIN b ON a.k{op}b.k")),vec![vec![Value::Count(count)]]);
        }
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"SELECT a.k,b.k FROM a LEFT JOIN b ON a.k<b.k ORDER BY a.k,b.k"),
            vec![vec![i(1),i(2)],vec![i(1),i(2)],vec![i(1),i(3)],vec![i(2),i(3)],vec![i(4),Value::Null],vec![Value::Null,Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a FULL JOIN b ON a.k<b.k WHERE b.k IS NULL"),vec![vec![Value::Count(3)]]);
        assert_eq!(rows(&mut db,"SELECT a.k FROM a ANTI JOIN b ON a.k<b.k ORDER BY a.k"),vec![vec![i(4)],vec![Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT a.k FROM a SEMI JOIN b ON a.k<b.k ORDER BY a.k"),vec![vec![i(1)],vec![i(2)]]);
    }
    #[test]
    fn residual_equality_and_reverse_comparison(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(g BIGINT,k DECIMAL(18,2))").unwrap();
        db.execute("CREATE TABLE b(g BIGINT,k DECIMAL(38,3))").unwrap();
        db.execute("INSERT INTO a VALUES (1,1.00),(2,1.00),(1,3.00)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2.000),(2,0.500),(2,4.000)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON b.k>a.k AND a.g=b.g"),vec![vec![Value::Count(2)]]);
        assert_eq!(rows(&mut db,"SELECT a.g FROM a JOIN b ON b.k>a.k AND a.g=b.g ORDER BY a.g LIMIT 1 OFFSET 1"),vec![vec![Value::Integer(2)]]);
    }
}


#[cfg(test)]
mod multiway_comparison_join_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn mixed_range_chain_counts_and_projection(){
        let mut db=Database::default();
        for t in ["a","b","c"]{db.execute(&format!("CREATE TABLE {t}(k BIGINT,g BIGINT)")).unwrap();}
        db.execute("INSERT INTO a VALUES (1,1),(2,2),(NULL,1)").unwrap();
        db.execute("INSERT INTO b VALUES (2,1),(3,1),(3,2),(NULL,2)").unwrap();
        db.execute("INSERT INTO c VALUES (3,1),(4,1),(4,2),(NULL,1)").unwrap();
        let sql="FROM a JOIN b ON a.k<b.k AND a.g=b.g JOIN c ON b.k<c.k AND a.g=c.g";
        let i=Value::Integer;
        assert_eq!(rows(&mut db,&format!("SELECT a.k,b.k,c.k {sql} ORDER BY a.k,b.k,c.k")),
            vec![vec![i(1),i(2),i(3)],vec![i(1),i(2),i(4)],vec![i(1),i(3),i(4)],vec![i(2),i(3),i(4)]]);
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) {sql}")),vec![vec![Value::Count(4)]]);
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) {sql} WHERE c.k>100")),vec![vec![Value::Count(0)]]);
        assert_eq!(rows(&mut db,&format!("SELECT a.k,b.k,c.k {sql} ORDER BY a.k,b.k,c.k LIMIT 1 OFFSET 2")),vec![vec![i(1),i(3),i(4)]]);
    }
    #[test]
    fn reversed_and_disjoint_range_count_with_duplicates(){
        let mut db=Database::default();
        for t in ["a","b","c"]{db.execute(&format!("CREATE TABLE {t}(k BIGINT)")).unwrap();}
        db.execute("INSERT INTO a VALUES (1),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(2),(3)").unwrap();
        db.execute("INSERT INTO c VALUES (1),(2),(4),(NULL)").unwrap();
        let sql="SELECT COUNT(*) FROM a JOIN b ON b.k>a.k JOIN c ON c.k<>b.k";
        assert_eq!(rows(&mut db,sql),vec![vec![Value::Count(7)]]);
        assert!(rows(&mut db,&format!("{sql} LIMIT 1 OFFSET 1")).is_empty());
    }
}


#[cfg(test)]
mod grouped_comparison_join_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn grouped_outer_range_aggregates_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(3),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (2,10),(3,20),(3,NULL)").unwrap();
        let i=Value::Integer;let c=Value::Count;
        assert_eq!(rows(&mut db,"SELECT a.k,COUNT(*),COUNT(b.v),SUM(b.v),MIN(b.v),MAX(b.v),AVG(b.v) FROM a LEFT JOIN b ON a.k<b.k GROUP BY a.k ORDER BY a.k"),
            vec![vec![i(1),c(3),c(2),i(30),i(10),i(20),Value::float(15.0)],
                vec![i(3),c(1),c(0),Value::Null,Value::Null,Value::Null,Value::Null],
                vec![Value::Null,c(1),c(0),Value::Null,Value::Null,Value::Null,Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(b.v),SUM(b.v),AVG(b.v) FROM a JOIN b ON a.k<b.k WHERE a.k>99"),
            vec![vec![c(0),Value::Null,Value::Null]]);
    }
    #[test]
    fn grouped_multiway_range_aggregates_apply_limit_after_grouping(){
        let mut db=Database::default();
        for t in ["a","b","c"]{db.execute(&format!("CREATE TABLE {t}(k BIGINT)")).unwrap();}
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(3)").unwrap();
        db.execute("INSERT INTO c VALUES (3),(4)").unwrap();
        let i=Value::Integer;
        let from="FROM a JOIN b ON a.k<b.k JOIN c ON b.k<c.k";
        assert_eq!(rows(&mut db,&format!("SELECT a.k,COUNT(*),SUM(c.k),AVG(c.k) {from} GROUP BY a.k ORDER BY a.k LIMIT 1 OFFSET 1")),
            vec![vec![i(2),Value::Count(1),i(4),Value::float(4.0)]]);
        assert_eq!(rows(&mut db,&format!("SELECT SUM(c.k),COUNT(c.k) {from} WHERE c.k>100")),
            vec![vec![Value::Null,Value::Count(0)]]);
    }
    #[test]
    fn decimal_range_group_sum_and_average(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v DECIMAL(18,2))").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (2,1.25),(3,2.75)").unwrap();
        let out=rows(&mut db,"SELECT a.k,SUM(b.v),AVG(b.v) FROM a JOIN b ON a.k<b.k GROUP BY a.k ORDER BY a.k");
        let sum=|n|Value::Decimal(crate::numeric::Decimal::from_scaled(crate::numeric::DecimalType::new(38,2).unwrap(),n).unwrap());
        assert_eq!(out,vec![vec![Value::Integer(1),sum(400),Value::float(2.0)],vec![Value::Integer(2),sum(275),Value::float(2.75)]]);
    }
}


#[cfg(test)]
mod exact_range_join_port_tests{
    use super::*;
    #[test]
    fn exact_order_does_not_scale_whole_128_bit_coefficients(){
        assert_eq!(compare_exact_join_keys((false,u128::MAX,0),(false,1,38)),Ordering::Greater);
        assert_eq!(compare_exact_join_keys((true,1234,2),(true,1235,2)),Ordering::Greater);
        assert_eq!(compare_exact_join_keys((false,100,2),(false,1,0)),Ordering::Equal);
        assert_eq!(compare_exact_join_keys((false,900719925474099300,2),(false,9007199254740992,0)),Ordering::Greater);
        assert_eq!(compare_exact_join_keys((false,1,38),(false,1,37)),Ordering::Less);
    }
    #[test]
    fn decimal_integer_range_join_exact_above_binary64_boundary(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k DECIMAL(20,2),v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (9007199254740992),(9007199254740993),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (9007199254740992.99,7),(9007199254740993.00,9),(9007199254740993.01,11),(NULL,13)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a.k,SUM(b.v) FROM a JOIN b ON a.k<b.k GROUP BY a.k ORDER BY a.k").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(9007199254740992),Value::Integer(27)],vec![Value::Integer(9007199254740993),Value::Integer(11)]]);
    }
}


#[cfg(test)]
mod ordered_computed_output_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn range_projection_outer_null_and_hidden_order(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,10),(3,30),(4,40)").unwrap();
        db.execute("INSERT INTO b VALUES (2,7),(3,8)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows(&mut db,"SELECT a.x+b.y AS s,a.k FROM a LEFT JOIN b ON a.k<b.k ORDER BY a.k,b.k NULLS LAST"),
            vec![vec![i(17),i(1)],vec![i(18),i(1)],vec![z.clone(),i(3)],vec![z,i(4)]]);
    }
    #[test]
    fn range_computed_aggregate_distinct_and_offset(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,10),(3,30),(4,40)").unwrap();
        db.execute("INSERT INTO b VALUES (2,7),(3,7),(3,NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*),COUNT(DISTINCT a.x+b.y),SUM(DISTINCT a.x+b.y) FROM a JOIN b ON a.k<b.k"),
            vec![vec![Value::Count(3),Value::Count(1),Value::Integer(17)]]);
        assert_eq!(rows(&mut db,"SELECT a.k,SUM(a.x+b.y) AS s FROM a LEFT JOIN b ON a.k<b.k GROUP BY a.k ORDER BY a.k LIMIT 1 OFFSET 1"),
            vec![vec![Value::Integer(3),Value::Null]]);
    }
    #[test]
    fn typed_range_expression_uses_exact_decimal_coordinates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x DECIMAL(20,2))").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y DECIMAL(20,2))").unwrap();
        db.execute("INSERT INTO a VALUES (1,9007199254740993.00)").unwrap();
        db.execute("INSERT INTO b VALUES (2,0.01)").unwrap();
        let result=rows(&mut db,"SELECT a.x+b.y AS s FROM a JOIN b ON a.k<b.k");
        let expected=rows(&mut db,"SELECT CAST(9007199254740993.01 AS DECIMAL(21,2)) AS s");
        assert_eq!(result,expected);
    }
}


#[cfg(test)]
mod multiway_computed_output_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn three_inputs_computed_projection_and_hidden_sort_key(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("CREATE TABLE c(k BIGINT,z BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,10),(2,20)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2),(2,3)").unwrap();
        db.execute("INSERT INTO c VALUES (1,7),(1,8),(2,9)").unwrap();
        let sql="SELECT a.x+b.y+c.z AS s FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k ORDER BY c.z DESC LIMIT 2";
        assert_eq!(rows(&mut db,sql),vec![vec![Value::Integer(32)],vec![Value::Integer(20)]]);
    }
    #[test]
    fn multiway_distinct_and_range_expression(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("CREATE TABLE c(k BIGINT,z BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,10),(1,10)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2)").unwrap();
        db.execute("INSERT INTO c VALUES (2,7),(3,7),(3,NULL)").unwrap();
        let sql="SELECT COUNT(*),SUM(DISTINCT a.x+b.y+c.z),AVG(a.x+b.y+c.z) FROM a JOIN b ON a.k=b.k JOIN c ON b.k<c.k";
        assert_eq!(rows(&mut db,sql),vec![vec![Value::Count(6),Value::Integer(19),Value::float(19.0)]]);
    }
}


#[cfg(test)]
mod partitioned_range_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn equality_partition_count_contracts_whole_range_intervals(){
        let mut limits=Limits::default();limits.max_factor_rows=250;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a(g BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(g BIGINT,x BIGINT)").unwrap();
        let values=(0..20).flat_map(|g|(0..5).map(move |x|format!("({g},{x})"))).collect::<Vec<_>>().join(",");
        db.execute(&format!("INSERT INTO a VALUES {values}")).unwrap();
        db.execute(&format!("INSERT INTO b VALUES {values}")).unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.g=b.g AND a.x<b.x"),
            vec![vec![Value::Count(200)]]);
    }
    #[test]
    fn mixed_exact_and_text_partitions_preserve_full_join_null_extension(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(g BIGINT,t VARCHAR,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(g DECIMAL(20,2),t VARCHAR,x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (9007199254740993,'a',1),(9007199254740992,'a',1),(NULL,'a',1)").unwrap();
        db.execute("INSERT INTO b VALUES (9007199254740993.00,'b',2),(9007199254740993.00,'a',2),(NULL,'a',2)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.g=b.g AND a.t=b.t AND a.x<b.x"),
            vec![vec![Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a FULL JOIN b ON a.g=b.g AND a.t=b.t AND a.x<b.x"),
            vec![vec![Value::Count(5)]]);
    }
}


#[cfg(test)]
mod contracted_outer_range_count_tests{
    use super::*;
    #[test]
    fn coverage_and_filtered_counts_agree_with_pair_reference(){
        // Duplicate values, NULL range coordinates and NULL partition keys.
        let make=|mask:usize|[
            (Value::Integer(1),Value::Integer(0)),
            (Value::Integer(1),Value::Integer(2)),
            (Value::Integer(1),Value::Integer(2)),
            (Value::Integer(2),Value::Integer(1)),
            (Value::Null,Value::Integer(1)),
            (Value::Integer(1),Value::Null),
        ].into_iter().enumerate().map(|(i,(k,x))|OrderedJoinRow{values:vec![k,x],pass:mask&(1<<i)!=0}).collect::<Vec<_>>();
        let eq=[OrderedJoinCondition{left:0,right:0,op:Compare::Eq}];
        for op in [Compare::Lt,Compare::Le,Compare::Gt,Compare::Ge,Compare::Ne]{
            let driver=OrderedJoinCondition{left:1,right:1,op};
            for kind in [JoinType::Inner,JoinType::Left,JoinType::Right,JoinType::Full,JoinType::Semi,JoinType::Anti]{
                for lm in 0..64{
                    for rm in [0,1,7,21,42,63]{
                        let mut l=make(lm);let mut r=make(rm);
                        // Non-outer visitors prefilter input rows.
                        if !kind.outer(){l.retain(|a|a.pass);r.retain(|a|a.pass);}
                        for null_pass in [[true,true],[false,true],[true,false],[false,false]]{
                            let mut index=std::collections::HashMap::<Vec<OrderedEqualityKey>,Vec<usize>>::new();
                            for (j,b) in r.iter().enumerate(){
                                if b.values[1]!=Value::Null{
                                    if let Some(k)=ordered_partition_key(b,&eq,true){index.entry(k).or_default().push(j);}
                                }
                            }
                            for bucket in index.values_mut(){
                                bucket.sort_unstable_by(|&a,&b|compare_join_values(&r[a].values[1],&r[b].values[1]));
                            }
                            let mut expected=0u128;let mut right_matched=vec![false;r.len()];
                            for a in &l{
                                let mut matched=false;
                                for (j,b) in r.iter().enumerate(){
                                    if ordered_test(&a.values[0],&b.values[0],Compare::Eq)&&ordered_test(&a.values[1],&b.values[1],op){
                                        matched=true;right_matched[j]=true;
                                        if !kind.existence()&&a.pass&&b.pass{expected+=1;}
                                    }
                                }
                                if a.pass&&match kind{
                                    JoinType::Semi=>matched,JoinType::Anti=>!matched,
                                    JoinType::Left|JoinType::Full=>!matched&&null_pass[1],_=>false,
                                }{expected+=1;}
                            }
                            if matches!(kind,JoinType::Right|JoinType::Full)&&null_pass[0]{
                                expected+=r.iter().zip(right_matched).filter(|(b,m)|b.pass&&!*m).count() as u128;
                            }
                            assert_eq!(count_ordered_partitions(kind,&l,&r,driver,&eq,&[],index,null_pass,0).unwrap(),expected);
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn outer_interval_count_avoids_expanding_matches_under_factor_limit(){
        let mut limits=Limits::default();limits.max_factor_rows=250;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT)").unwrap();
        let values=(0..100).map(|x|format!("({x})")).collect::<Vec<_>>().join(",");
        db.execute(&format!("INSERT INTO a VALUES {values}")).unwrap();
        db.execute(&format!("INSERT INTO b VALUES {values}")).unwrap();
        for (kind,expected) in [("LEFT",4951),("RIGHT",4951),("FULL",4952),("SEMI",99),("ANTI",1)]{
            let sql=format!("SELECT COUNT(*) FROM a {kind} JOIN b ON a.x<b.x");
            let ResultSet::Rows{rows,..}=db.execute(&sql).unwrap()else{panic!("rows");};
            assert_eq!(rows,vec![vec![Value::Count(expected)]]);
        }
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM a FULL JOIN b ON a.x<b.x WHERE b.x IS NULL").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(1)]]);
    }
}


#[cfg(test)]
mod intersected_ordered_count_port_tests{
    use super::*;
    fn count(db:&mut Database,sql:&str)->u128{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        let Value::Count(n)=rows[0][0]else{panic!("count");};n
    }
    #[test]
    fn intersected_bounds_and_holes_do_not_expand_range_pairs(){
        let mut limits=Limits::default();limits.max_factor_rows=250;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a(lo BIGINT,hi BIGINT,skip BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT)").unwrap();
        db.execute(&format!("INSERT INTO a VALUES {}",vec!["(10,90,50)";100].join(","))).unwrap();
        db.execute(&format!("INSERT INTO b VALUES {}",(0..100).map(|x|format!("({x})")).collect::<Vec<_>>().join(","))).unwrap();
        let pred="a.lo<=b.x AND a.hi>=b.x AND a.skip<>b.x";
        for (kind,expected) in [("INNER",8000),("LEFT",8000),("RIGHT",8020),("FULL",8020),("SEMI",100),("ANTI",0)]{
            assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a {kind} JOIN b ON {pred}")),expected);
        }
        assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred} WHERE b.x<20")),1010);
        assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred} WHERE a.lo IS NULL")),20);
    }
    #[test]
    fn overlapping_disjoint_and_empty_intervals_preserve_full_join_bags(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(lo BIGINT,hi BIGINT,skip BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,4,2),(3,6,5),(9,2,1),(NULL,6,1)").unwrap();
        db.execute("INSERT INTO b VALUES (0),(1),(2),(3),(3),(4),(5),(6),(7),(NULL)").unwrap();
        // Compare the optimized count against the existing projected
        // join visitor; the latter also exposes all duplicated matches.
        let pred="a.lo<=b.x AND a.hi>=b.x AND a.skip<>b.x";
        for suffix in [""," WHERE b.x IS NULL"," WHERE a.lo IS NULL"," WHERE b.x>=3"]{
            let sql=format!("SELECT a.lo,b.x FROM a FULL JOIN b ON {pred}{suffix}");
            let ResultSet::Rows{rows,..}=db.execute(&sql).unwrap()else{panic!("rows");};
            assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred}{suffix}")),rows.len() as u128);
        }
    }
}


#[cfg(test)]
mod temporal_join_coordinate_tests{
    use super::*;
    #[test]
    fn exact_cross_resolution_comparison_and_key_identity(){
        let a=Value::TimestampS(-1);let b=Value::TimestampMs(-1000);
        assert_eq!(compare_join_values(&a,&b),Ordering::Equal);
        assert!(OrderedEqualityKey::from_value(&a)==OrderedEqualityKey::from_value(&b));
        assert_eq!(compare_join_values(&Value::TimestampS(i64::MAX-1),&Value::TimestampNs(i64::MAX-1)),Ordering::Greater);
        assert_eq!(compare_join_values(&Value::Date(-1),&Value::TimestampS(-86400)),Ordering::Equal);
        assert!(OrderedEqualityKey::from_value(&Value::Date(i32::MIN))==OrderedEqualityKey::from_value(&Value::TimestampNs(i64::MIN)));
        assert!(OrderedEqualityKey::from_value(&Value::Date(i32::MAX))==OrderedEqualityKey::from_value(&Value::TimestampMs(i64::MAX)));
        assert!(!ordered_join_compatible(LogicalType::TimestampTz,LogicalType::Timestamp));
    }
}
