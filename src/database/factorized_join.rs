//! Factorized aggregate contraction for two-input pure equality joins.
//! A profile is a join key, local group coordinates, multiplicity and
//! sufficient aggregate statistics. No joined row pairs are generated.
use super::*;
use crate::optimizer::KeyRecodes;
use crate::predicate::{FilterProgram,Truth};
use crate::sql::{JoinType,Scalar};
use crate::expression::Arithmetic;
use crate::query::{PreparedAggregate,Selection};
use std::sync::Arc;
use crate::statistics::{PairMoments,Statistic};
mod symbolic;
mod count_tensor;
mod observation_tensor;
use symbolic::{MomentSpec,MomentState,SymbolicOp};

type JoinKey=Option<Vec<i64>>; // None: SQL equality cannot match.
type GroupKey=Vec<Option<i64>>;
#[derive(Clone,Copy)]
struct LocalOp{output:Option<usize>,kind:Agg,column:usize}
#[derive(Clone,Copy)]
enum Output{Group(usize),Agg(usize),Avg{sum:usize,count:usize},Stat(Statistic,usize)}
struct Profile{n:u128,groups:Vec<Value>,stats:Vec<Value>,moments:Vec<MomentState>,pairs:Vec<PairMoments>}
type Bucket=BTreeMap<GroupKey,Profile>;
type Profiles=BTreeMap<JoinKey,Bucket>;
struct Side{
    profiles:Profiles,
    // Only needed if outer preservation depends on an input whose
    // WHERE filter removes rows. This is the UNFILTERED key support.
    original:Option<BTreeSet<Vec<i64>>>,
}
impl Side{
    fn contains(&self,k:&JoinKey)->bool{
        let Some(k)=k else{return false;};
        match &self.original{
            Some(s)=>s.contains(k),
            None=>self.profiles.contains_key(&Some(k.clone())),
        }
    }
}
fn checked_add(a:u128,b:u128)->Result<u128,QueryError>{a.checked_add(b).ok_or(QueryError::Overflow)}
fn product(a:u128,b:u128)->Result<u128,QueryError>{a.checked_mul(b).ok_or(QueryError::Overflow)}
fn initial(kind:Agg)->Value{if kind==Agg::Count{Value::Count(0)}else{Value::Null}}
// Finalize only after every matching profile pair has contributed.
// Never average profile averages: weights and NULL counts differ.
fn finish_avg(sum:&Value,count:&Value)->Result<Value,QueryError>{
    let Value::Count(n)=count else{return Err(QueryError::InvalidBindings);};
    if *n==0{return Ok(Value::Null);}
    let Value::Integer(s)=sum else{return Err(QueryError::InvalidBindings);};
    crate::numeric::wide_count_mean(*s,*n).map(Value::float).ok_or(QueryError::Overflow)
}
fn add_count(dst:&mut Value,n:u128)->Result<(),QueryError>{
    let Value::Count(old)=dst else{return Err(QueryError::InvalidBindings);};
    *old=checked_add(*old,n)?;Ok(())
}
fn weighted(dst:&mut Value,kind:Agg,v:&Value,n:u128)->Result<(),QueryError>{
    if n==0||*v==Value::Null{return Ok(());}
    match kind{
        Agg::Avg=>Err(QueryError::InvalidBindings),
        Agg::Count=>{
            let Value::Count(c)=v else{return Err(QueryError::InvalidBindings);};
            add_count(dst,product(*c,n)?)
        }
        Agg::Sum=>{
            let Value::Integer(v)=v else{return Err(QueryError::InvalidBindings);};
            let n=i128::try_from(n).map_err(|_|QueryError::Overflow)?;
            let delta=v.checked_mul(n).ok_or(QueryError::Overflow)?;
            let prev=match dst{Value::Null=>0,Value::Integer(v)=>*v,_=>return Err(QueryError::InvalidBindings)};
            *dst=Value::Integer(prev.checked_add(delta).ok_or(QueryError::Overflow)?);Ok(())
        }
        Agg::Min|Agg::Max=>{
            if *dst==Value::Null||compare_values(v,dst,kind==Agg::Max,false)==Ordering::Less{*dst=v.clone();}
            Ok(())
        }
    }
}
fn add_local(dst:&mut Value,op:LocalOp,value:Value,n:u128)->Result<(),QueryError>{
    if value==Value::Null{return Ok(());}
    match op.kind{
        Agg::Count=>add_count(dst,n),
        Agg::Sum=>{
            let v=match value{Value::Integer(v)=>v,Value::Boolean(v)=>i128::from(u8::from(v)),
                _=>return Err(QueryError::InvalidBindings)};
            weighted(dst,Agg::Sum,&Value::Integer(v),n)
        }
        _=>weighted(dst,op.kind,&value,n),
    }
}
fn key(block:&PredicateBlock,row:usize,keys:&[(usize,Option<Arc<[i64]>>)])
    ->Result<JoinKey,QueryError>
{
    let mut out=Vec::with_capacity(keys.len());
    for (c,map) in keys{
        let Some(v)=block.column(*c).expect("bound join lane").get(row)else{return Ok(None);};
        let v=if let Some(map)=map{
            usize::try_from(v).ok().and_then(|i|map.get(i)).copied().ok_or(QueryError::InvalidBindings)?
        }else{v};
        out.push(v);
    }
    Ok(Some(out))
}
fn uniform(block:&PredicateBlock,lanes:&[usize])->bool{
    lanes.iter().all(|&c|{
        let c=block.column(c).expect("bound observed lane");
        match c.range(){None=>true,Some((a,b))=>a==b&&c.validity_words().is_none()}
    })
}
fn read(block:&PredicateBlock,types:&[LogicalType],dict:&Dictionary,c:usize,row:usize)->Value{
    super::wide_select::read_value_at(block,types[c],dict,wide::start(types,c),row)
}
fn observed_lanes(types:&[LogicalType],columns:impl Iterator<Item=usize>)->Vec<usize>{
    let mut lanes=Vec::new();
    for c in columns{
        let start=wide::start(types,c);lanes.push(start);
        if types[c].is_wide(){lanes.push(start+1);}
    }
    lanes.sort_unstable();lanes.dedup();lanes
}
// Bind the native aggregate DAG once per relation. COUNT only needs a
// validity lane, even for wide/text values. Signed coordinates preserve
// numeric extrema; UBIGINT SUM needs its exact bias correction. Wide
// extrema and lexical text extrema retain the logical-value fallback.
struct BlockOp{slot:usize,kind:Agg,ty:LogicalType,index:usize,count:Option<usize>}
struct BlockStats{plan:PreparedAggregate,fast:Vec<BlockOp>,slow:Vec<(usize,LocalOp)>,slow_lanes:Vec<usize>}
impl BlockStats{
    fn compile(types:&[LogicalType],ops:&[LocalOp])->Result<Self,QueryError>{
        let mut native=Vec::new();let mut fast=Vec::new();let mut slow=Vec::new();
        for (slot,&op) in ops.iter().enumerate(){
            let ty=types[op.column];let c=wide::start(types,op.column);
            let aggregate=match op.kind{
                Agg::Count=>Aggregate::Count(c),
                Agg::Sum if !ty.is_wide()&&ty!=LogicalType::Varchar=>Aggregate::Sum(c),
                Agg::Min if !ty.is_wide()&&ty!=LogicalType::Varchar=>Aggregate::Min(c),
                Agg::Max if !ty.is_wide()&&ty!=LogicalType::Varchar=>Aggregate::Max(c),
                _=>{slow.push((slot,op));continue;}
            };
            let index=native.len();native.push(aggregate);
            let count=if op.kind==Agg::Sum&&ty==LogicalType::UBigInt{
                let count=native.len();native.push(Aggregate::Count(c));Some(count)
            }else{None};
            fast.push(BlockOp{slot,kind:op.kind,ty,index,count});
        }
        let slow_lanes=observed_lanes(types,slow.iter().map(|(_,op)|op.column));
        Ok(Self{plan:PreparedAggregate::compile(wide::width(types),None,&native)?,fast,slow,slow_lanes})
    }
    fn accumulate(&self,state:&mut Profile,block:&PredicateBlock,selection:Selection<'_>,
        types:&[LogicalType],dict:&Dictionary)->Result<(),QueryError>
    {
        let n=selection.selected_count() as u128;
        state.n=checked_add(state.n,n)?;
        if !self.fast.is_empty(){
            let values=self.plan.selected_block(block,selection)?;
            for op in &self.fast{
                let value=match values[op.index]{
                    AggregateValue::Count(n)=>Value::Count(n),
                    AggregateValue::Integer(None)=>Value::Null,
                    AggregateValue::Integer(Some(mut v))=>{
                        if let Some(count)=op.count{
                            let AggregateValue::Count(n)=values[count]else{return Err(QueryError::InvalidBindings);};
                            let bias=i128::try_from(n).ok().and_then(|n|n.checked_mul(crate::types::UNSIGNED_BIAS))
                                .ok_or(QueryError::Overflow)?;
                            v=v.checked_add(bias).ok_or(QueryError::Overflow)?;
                        }else if op.ty==LogicalType::UBigInt{
                            v=v.checked_add(crate::types::UNSIGNED_BIAS).ok_or(QueryError::Overflow)?;
                        }
                        if op.ty==LogicalType::Boolean&&matches!(op.kind,Agg::Min|Agg::Max){Value::Boolean(v!=0)}
                        else{Value::Integer(v)}
                    }
                };
                weighted(&mut state.stats[op.slot],op.kind,&value,1)?;
            }
        }
        // Only unsupported logical extrema need value decoding. Keep the
        // old uniform-value shortcut for those, too.
        if !self.slow.is_empty(){
            let once=uniform(block,&self.slow_lanes);
            for row in selection.rows(){
                for &(slot,op) in &self.slow{
                    add_local(&mut state.stats[slot],op,read(block,types,dict,op.column,row),if once{n}else{1})?;
                }
                if once{break;}
            }
        }
        Ok(())
    }
}
fn collect(table:&mut Table,types:&[LogicalType],dict:&Dictionary,filter:Option<&Predicate>,
    keys:&[(usize,Option<Arc<[i64]>>)],groups:&[usize],ops:&[LocalOp],moments:&[MomentSpec],preserve_support:bool,
    limit:usize,pairs:&[(usize,usize)])->Result<Side,QueryError>
{
    let program=filter.map(|p|FilterProgram::compile(table.column_count(),p)).transpose()?;
    let mut original=None;
    if preserve_support&&filter.is_some(){
        let mut support=BTreeSet::new();
        let lanes:Vec<_>=keys.iter().map(|(c,_)|*c).collect();
        table.visit_indexed(None,|_,block,selection|{
            let mut rows=selection.rows();
            let once=uniform(block,&lanes);
            while let Some(row)=rows.next(){
                if let Some(k)=key(block,row,keys)?{
                    if !support.contains(&k)&&support.len()>=limit{return Err(QueryError::InputFactorLimit);}
                    support.insert(k);
                }
                if once{break;}
            }
            Ok(())
        })?;
        original=Some(support);
    }
    let group_lanes:Vec<_>=groups.iter().flat_map(|&c|{
        let start=wide::start(types,c);
        [Some(start),types[c].is_wide().then_some(start+1)].into_iter().flatten()
    }).collect();
    // Profile identity depends only on join and grouping coordinates,
    // never on the aggregate measure values.
    let mut lanes=group_lanes.clone();
    lanes.extend(keys.iter().map(|(c,_)|*c));lanes.sort_unstable();lanes.dedup();
    let stats=BlockStats::compile(types,ops)?;
    let mut profiles=Profiles::new();let mut size=0usize;
    let mut moment_scratch=Vec::new();
    table.visit_indexed(program.as_ref(),|_,block,selection|{
        let once=uniform(block,&lanes);let mut rows=selection.rows();
        while let Some(row)=rows.next(){
            let k=key(block,row,keys)?;
            let g:GroupKey=group_lanes.iter().map(|&c|block.column(c).expect("bound group").get(row)).collect();
            let bucket=profiles.entry(k).or_default();
            if !bucket.contains_key(&g){
                if size>=limit{return Err(QueryError::InputFactorLimit);}
                size+=1;
                symbolic::validate_slots(moments,size)?;
                if size.saturating_mul(pairs.len()).saturating_mul(8)>8_388_608{return Err(QueryError::InputFactorLimit);}
                bucket.insert(g.clone(),Profile{n:0,groups:groups.iter().map(|&c|read(block,types,dict,c,row)).collect(),
                    stats:ops.iter().map(|op|initial(op.kind)).collect(),
                    moments:moments.iter().map(MomentSpec::initial).collect(),pairs:vec![PairMoments::default();pairs.len()]});
            }
            let state=bucket.get_mut(&g).expect("profile");
            if once{
                stats.accumulate(state,block,selection,types,dict)?;
                symbolic::add_selection(moments,&mut state.moments,block,selection,&mut moment_scratch)?;
                for (p,&(x,y)) in state.pairs.iter_mut().zip(pairs){super::statistical_aggregate::accumulate_pair(p,block,selection,x,y)?;}
                break;
            }
            // Distinct grouping keys within the block still take the
            // exact per-row profile path.
            state.n=checked_add(state.n,1)?;
            for (&op,dst) in ops.iter().zip(&mut state.stats){
                add_local(dst,op,read(block,types,dict,op.column,row),1)?;
            }
            for (spec,m) in moments.iter().zip(&mut state.moments){spec.add(m,block,row,1,&mut moment_scratch)?;}
            for (p,&(x,y)) in state.pairs.iter_mut().zip(pairs){
                if let (Some(x),Some(y))=(block.column(x).and_then(|c|c.get(row)),block.column(y).and_then(|c|c.get(row))){p.add_affine(x,0,y,0,1,1).ok_or(QueryError::Overflow)?;}
            }
        }
        Ok(())
    })?;
    Ok(Side{profiles,original})
}
// A local WHERE predicate is evaluated on the absent side of an outer
// row as an all-NULL tuple. Only TRUE passes; UNKNOWN does not.
fn null_pass(width:usize,p:Option<&Predicate>)->Result<bool,QueryError>{
    let Some(p)=p else{return Ok(true);};
    let plan=FilterProgram::compile(width,p)?;
    let mut block=PredicateBlock::from_columns(1,(0..width).map(|_|Column::constant(None,1)).collect(),cache_limit())?;
    Ok(plan.evaluate(&mut block)?.at(0)==Some(Truth::True))
}
// Hidden sufficient statistics share the ordinary compressed profile
// collector. Reuse an existing statistic when the column and kind agree.
#[derive(Clone,Copy)]
struct Operand{side:usize,count:usize,min:usize,max:usize,sum:Option<usize>}
fn statistic(ops:&mut Vec<LocalOp>,kind:Agg,column:usize)->usize{
    if let Some(i)=ops.iter().position(|o|o.kind==kind&&o.column==column){return i;}
    let i=ops.len();ops.push(LocalOp{output:None,kind,column});i
}
impl Operand{
    fn bind(c:ColumnRef,ops:&mut [Vec<LocalOp>;2],sum:bool)->Self{
        let o=&mut ops[c.relation];
        Self{side:c.relation,count:statistic(o,Agg::Count,c.column),
            min:statistic(o,Agg::Min,c.column),max:statistic(o,Agg::Max,c.column),
            sum:sum.then(||statistic(o,Agg::Sum,c.column))}
    }
    fn count(self,p:&Profile)->Result<u128,QueryError>{
        match p.stats[self.count]{Value::Count(n)=>Ok(n),_=>Err(QueryError::InvalidBindings)}
    }
    fn integer(self,p:&Profile,index:usize)->Result<i128,QueryError>{
        match p.stats[index]{Value::Integer(v)=>Ok(v),_=>Err(QueryError::InvalidBindings)}
    }
}
struct CrossOp{output:usize,kind:Agg,arithmetic:Arithmetic,target:LogicalType,lhs:Operand,rhs:Operand}
fn arithmetic(op:Arithmetic,a:i128,b:i128)->Result<i128,QueryError>{
    match op{Arithmetic::Add=>a.checked_add(b),Arithmetic::Subtract=>a.checked_sub(b),
        Arithmetic::Multiply=>a.checked_mul(b)}.ok_or(QueryError::Overflow)
}
impl CrossOp{
    fn bind(output:usize,kind:Agg,e:&Scalar,types:&[Vec<LogicalType>],
        bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,ops:&mut [Vec<LocalOp>;2])
        ->Result<Self,DatabaseError>
    {
        let Scalar::Binary(arithmetic,a,b)=e else{return Err(error("factorized expression requires binary arithmetic"));};
        let (Scalar::Column(a),Scalar::Column(b))=(a.as_ref(),b.as_ref()) else{
            return Err(error("factorized expression requires two named columns"));
        };
        let a=bind(a)?;let b=bind(b)?;
        if a.relation==b.relation{return Err(error("factorized expression requires columns from opposite join inputs"));}
        let ta=types[a.relation][a.column];let tb=types[b.relation][b.column];
        // First exact subset: signed integral operands and their existing
        // scalar common type. No implicit mixed-domain or wide coercion.
        if !ta.signed()||!tb.signed(){return Err(error("factorized expression currently requires signed integer columns"));}
        let target=ta.common(tb).ok_or_else(||error("unsupported factorized arithmetic types"))?;
        let lhs=Operand::bind(a,ops,kind==Agg::Sum);
        let rhs=Operand::bind(b,ops,kind==Agg::Sum);
        Ok(Self{output,kind,arithmetic:*arithmetic,target,lhs,rhs})
    }
    fn merge(&self,dst:&mut Value,sides:[Option<&Profile>;2])->Result<(),QueryError>{
        // All supported arithmetic is strict in both operands. Absent
        // outer side and all-NULL local measures yield no valid pairs.
        let (Some(a),Some(b))=(sides[self.lhs.side],sides[self.rhs.side])else{return Ok(());};
        let na=self.lhs.count(a)?;let nb=self.rhs.count(b)?;
        if na==0||nb==0{return Ok(());}
        let amin=self.lhs.integer(a,self.lhs.min)?;
        let amax=self.lhs.integer(a,self.lhs.max)?;
        let bmin=self.rhs.integer(b,self.rhs.min)?;
        let bmax=self.rhs.integer(b,self.rhs.max)?;
        // Every corner is an actual pair because profiles form a full
        // Cartesian product. For +,-,* these corners attain the extrema.
        // Validate the scalar result type BEFORE cancellation or SUM.
        let mut lo=i128::MAX;let mut hi=i128::MIN;
        for x in [amin,amax]{for y in [bmin,bmax]{
            let z=arithmetic(self.arithmetic,x,y)?;lo=lo.min(z);hi=hi.max(z);
        }}
        let (min,max)=self.target.logical_bounds().ok_or(QueryError::InvalidBindings)?;
        if lo<min||hi>max{return Err(QueryError::Overflow);}
        match self.kind{
            Agg::Avg=>Err(QueryError::InvalidBindings),
            Agg::Count=>add_count(dst,product(na,nb)?),
            Agg::Min=>weighted(dst,Agg::Min,&Value::Integer(lo),1),
            Agg::Max=>weighted(dst,Agg::Max,&Value::Integer(hi),1),
            Agg::Sum=>{
                let sa=self.lhs.integer(a,self.lhs.sum.ok_or(QueryError::InvalidBindings)?)?;
                let sb=self.rhs.integer(b,self.rhs.sum.ok_or(QueryError::InvalidBindings)?)?;
                let total=if self.arithmetic==Arithmetic::Multiply{
                    arithmetic(Arithmetic::Multiply,sa,sb)?
                }else{
                    let na=i128::try_from(na).map_err(|_|QueryError::Overflow)?;
                    let nb=i128::try_from(nb).map_err(|_|QueryError::Overflow)?;
                    let a=arithmetic(Arithmetic::Multiply,sa,nb)?;
                    let b=arithmetic(Arithmetic::Multiply,sb,na)?;
                    arithmetic(self.arithmetic,a,b)?
                };
                weighted(dst,Agg::Sum,&Value::Integer(total),1)
            }
        }
    }
}

#[derive(Clone,Copy,PartialEq,Eq)]
enum PairOp{Local{side:usize,slot:usize},Cross{x_side:usize,x_slot:usize,y_slot:usize}}
impl PairOp{
    fn merge(self,dst:&mut PairMoments,sides:[Option<&Profile>;2])->Result<(),QueryError>{
        let p=match self{
            Self::Local{side,slot}=>{
                let Some(p)=sides[side]else{return Ok(());};
                p.pairs[slot].repeated(sides[1-side].map_or(1,|p|p.n))
            }
            Self::Cross{x_side,x_slot,y_slot}=>{
                let (Some(x),Some(y))=(sides[x_side],sides[1-x_side])else{return Ok(());};
                PairMoments::cartesian(x.pairs[x_slot],y.pairs[y_slot])
            }
        }.ok_or(QueryError::Overflow)?;
        dst.merge(p).ok_or(QueryError::Overflow)
    }
}
fn intern_pair(pairs:&mut Vec<(usize,usize)>,pair:(usize,usize))->usize{
    if let Some(i)=pairs.iter().position(|&p|p==pair){i}else{let i=pairs.len();pairs.push(pair);i}
}
struct ResultGroup{keys:Vec<Value>,stats:Vec<Value>,pairs:Vec<PairMoments>}
struct Contraction<'a>{
    groups:[&'a [usize];2],
    group_lanes:[usize;2],
    ops:[&'a [LocalOp];2],
    kinds:&'a [Agg],
    count_star:&'a [usize],
    cross:&'a [CrossOp],
    symbolic:&'a [SymbolicOp],
    pair_ops:&'a [PairOp],
    result:BTreeMap<GroupKey,ResultGroup>,
    max_groups:usize,
    remaining:usize,
}
impl Contraction<'_>{
    fn emit(&mut self,left:Option<(&GroupKey,&Profile)>,right:Option<(&GroupKey,&Profile)>)
        ->Result<(),QueryError>
    {
        self.remaining=self.remaining.checked_sub(1).ok_or(QueryError::InputFactorLimit)?;
        let sides=[left,right];
        let mut key=Vec::with_capacity(self.group_lanes.iter().sum());
        for (i,p) in sides.iter().enumerate(){
            if let Some((g,_))=p{key.extend_from_slice(g);}
            else{key.extend(std::iter::repeat(None).take(self.group_lanes[i]));}
        }
        if !self.result.contains_key(&key){
            if self.result.len()>=self.max_groups{return Err(QueryError::GroupLimit);}
            let mut keys=Vec::new();
            for (i,p) in sides.iter().enumerate(){
                if let Some((_,p))=p{keys.extend(p.groups.iter().cloned());}
                else{keys.extend(std::iter::repeat(Value::Null).take(self.groups[i].len()));}
            }
            self.result.insert(key.clone(),ResultGroup{keys,stats:self.kinds.iter().copied().map(initial).collect(),pairs:vec![PairMoments::default();self.pair_ops.len()]});
        }
        let dst=self.result.get_mut(&key).expect("group");
        // Missing side represents one NULL-extended tuple, not zero
        // rows. Its COUNT(column) stays 0; other aggregates stay NULL.
        let n=[left.map_or(1,|(_,p)|p.n),right.map_or(1,|(_,p)|p.n)];
        let total=product(n[0],n[1])?;
        for &i in self.count_star{add_count(&mut dst.stats[i],total)?;}
        for side in 0..2{
            if let Some((_,p))=sides[side]{
                for (op,v) in self.ops[side].iter().zip(&p.stats){
                    if let Some(i)=op.output{weighted(&mut dst.stats[i],op.kind,v,n[1-side])?;}
                }
            }
        }
        for op in self.cross{
            op.merge(&mut dst.stats[op.output],sides.map(|s|s.map(|(_,p)|p)))?;
        }
        for op in self.symbolic{
            op.merge(&mut dst.stats[op.output],sides.map(|s|s.map(|(_,p)|p)))?;
        }
        for (op,state) in self.pair_ops.iter().zip(&mut dst.pairs){op.merge(state,sides.map(|s|s.map(|(_,p)|p)))?;}
        Ok(())
    }
}
impl Database{
    pub(super) fn select_factorized_join(&self,s:&Select,domains:&[Vec<LogicalType>],
        dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        filters:&[Option<Predicate>],equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes)
        ->Result<ResultSet,DatabaseError>
    {
        if domains.len()>2{
            return symbolic::multiway::select(self,s,domains,dictionaries,bind,filters,equalities,recodes);
        }
        if domains.len()!=2{return Err(error("factorized aggregate joins currently require two inputs"));}
        let kind=s.joins[0];
        let mut keys:[Vec<(usize,Option<Arc<[i64]>>) >;2]=[Vec::new(),Vec::new()];
        for &(a,b) in equalities{
            let (a,b)=if a.relation==0&&b.relation==1{(a,b)}else if a.relation==1&&b.relation==0{(b,a)}
                else{return Err(error("aggregate JOIN ON requires equality between the inputs"));};
            keys[0].push((a.column,recodes.get(&a).cloned()));keys[1].push((b.column,recodes.get(&b).cloned()));
        }
        if keys[0].is_empty(){return Err(error("missing join key"));}
        let mut groups=[Vec::new(),Vec::new()];
        for name in &s.groups{
            let c=bind(name)?;
            if !groups[c.relation].contains(&c.column){groups[c.relation].push(c.column);}
        }
        let group_pos=|c:ColumnRef|->Result<usize,DatabaseError>{
            groups[c.relation].iter().position(|&i|i==c.column)
                .map(|i|i+if c.relation==1{groups[0].len()}else{0})
                .ok_or_else(||error("column must appear in GROUP BY"))
        };
        let mut ops=[Vec::new(),Vec::new()];let mut kinds=Vec::new();
        let mut count_star=Vec::new();let mut cross=Vec::new();
        let mut symbolic=Vec::new();let mut moments=[Vec::new(),Vec::new()];let mut output=Vec::new();let mut headings=Vec::new();
        let mut pairs=[Vec::new(),Vec::new()];let mut pair_ops=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Column(n)=>{
                    output.push(Output::Group(group_pos(bind(n)?)?));
                    headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                }
                Item::Expression(Scalar::ListCall(crate::list::Function::Statistical(stat),args))=>{
                    if args.len()!=stat.arity(){return Err(error("invalid statistical arity"));}
                    let bind_measure=|e:&Scalar|->Result<ColumnRef,DatabaseError>{
                        let Scalar::Column(n)=e else{return Err(error("statistics requires named columns"));};
                        let c=bind(n)?;
                        if !super::statistical_aggregate::measure(domains[c.relation][c.column]){return Err(error("statistics requires signed integer columns"));}
                        Ok(ColumnRef{relation:c.relation,column:wide::start(&domains[c.relation],c.column)})
                    };
                    let y=bind_measure(&args[0])?;
                    let x=if args.len()==2{bind_measure(&args[1])?}else{y};
                    let op=if x.relation==y.relation{
                        let side=x.relation;
                        PairOp::Local{side,slot:intern_pair(&mut pairs[side],(x.column,y.column))}
                    }else{
                        let x_slot=intern_pair(&mut pairs[x.relation],(x.column,x.column));
                        let y_slot=intern_pair(&mut pairs[y.relation],(y.column,y.column));
                        PairOp::Cross{x_side:x.relation,x_slot,y_slot}
                    };
                    let slot=if let Some(i)=pair_ops.iter().position(|&v|v==op){i}else{let i=pair_ops.len();pair_ops.push(op);i};
                    output.push(Output::Stat(*stat,slot));
                    headings.push(alias.clone().unwrap_or_else(||format!("{}({})",stat.name(),args.iter().map(Scalar::label).collect::<Vec<_>>().join(","))));
                }
                Item::Aggregate(Agg::Avg,Some(n))=>{
                    let c=bind(n)?;let ty=domains[c.relation][c.column];
                    if ty.is_wide()||ty.is_float()||ty.is_decimal()||matches!(ty,LogicalType::Varchar|LogicalType::Boolean){
                        return Err(error("factorized AVG requires a non-wide integer measure"));
                    }
                    let sum=kinds.len();kinds.push(Agg::Sum);
                    let count=kinds.len();kinds.push(Agg::Count);
                    ops[c.relation].push(LocalOp{output:Some(sum),kind:Agg::Sum,column:c.column});
                    ops[c.relation].push(LocalOp{output:Some(count),kind:Agg::Count,column:c.column});
                    output.push(Output::Avg{sum,count});
                    headings.push(alias.clone().unwrap_or_else(||format!("avg({})",n.column)));
                }
                Item::Aggregate(Agg::Avg,None)=>return Err(error("AVG requires an argument")),
                Item::AggregateExpression(Agg::Avg,e)=>{
                    if kind.existence(){return Err(error("cross-input expressions are not exposed by SEMI/ANTI JOIN"));}
                    let sum=kinds.len();kinds.push(Agg::Sum);
                    let count=kinds.len();kinds.push(Agg::Count);
                    // Reuse existing scalar range certificates, local
                    // sufficient statistics and strict NULL support.
                    for (index,a) in [(sum,Agg::Sum),(count,Agg::Count)]{
                        if matches!(e,Scalar::Binary(_,x,y) if matches!(x.as_ref(),Scalar::Column(_))&&matches!(y.as_ref(),Scalar::Column(_))){
                            cross.push(CrossOp::bind(index,a,e,domains,bind,&mut ops)?);
                        }else{
                            symbolic.push(SymbolicOp::bind(index,a,e,domains,bind,&mut ops,&mut moments)?);
                        }
                    }
                    output.push(Output::Avg{sum,count});
                    headings.push(alias.clone().unwrap_or_else(||format!("avg({})",e.label())));
                }
                Item::Aggregate(a,n)=>{
                    let index=kinds.len();kinds.push(*a);output.push(Output::Agg(index));
                    let name=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
                    headings.push(alias.clone().unwrap_or_else(||format!("{name}({})",n.as_ref().map_or("*",|n|n.column.as_str()))));
                    if let Some(n)=n{
                        let c=bind(n)?;let ty=domains[c.relation][c.column];
                        // Do not reorder 128-bit sums that could overflow
                        // intermediate i128 states even when the final sum fits.
                        if *a==Agg::Sum&&(ty.is_wide()||ty==LogicalType::Varchar){
                            return Err(error("factorized SUM requires a supported non-wide numeric or BOOLEAN column"));
                        }
                        ops[c.relation].push(LocalOp{output:Some(index),kind:*a,column:c.column});
                    }else if *a==Agg::Count{count_star.push(index);}
                    else{return Err(error("missing aggregate column"));}
                }
                Item::AggregateExpression(a,e)=>{
                    if kind.existence(){return Err(error("cross-input expressions are not exposed by SEMI/ANTI JOIN"));}
                    let index=kinds.len();
                    if matches!(e,Scalar::Binary(_,x,y) if matches!(x.as_ref(),Scalar::Column(_))&&matches!(y.as_ref(),Scalar::Column(_))){
                        cross.push(CrossOp::bind(index,*a,e,domains,bind,&mut ops)?);
                    }else{
                        symbolic.push(SymbolicOp::bind(index,*a,e,domains,bind,&mut ops,&mut moments)?);
                    }
                    kinds.push(*a);output.push(Output::Agg(index));
                    let name=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
                    headings.push(alias.clone().unwrap_or_else(||format!("{name}({})",e.label())));
                }
                _=>return Err(error("factorized joins require named grouping columns and supported aggregate arguments")),
            }
        }
        let order=bind_order(&s.order,&headings,|n|{
            let g=group_pos(bind(n)?)?;
            if let Some(i)=output.iter().position(|x|matches!(x,Output::Group(i) if *i==g)){return Ok(i);}
            let i=output.len();output.push(Output::Group(g));Ok(i)
        })?;
        let limit=self.limits.max_factor_rows;
        let preserve_left=matches!(kind,JoinType::Left|JoinType::Full);
        let preserve_right=matches!(kind,JoinType::Right|JoinType::Full);
        let pass_left=if preserve_right{null_pass(wide::width(&domains[0]),filters[0].as_ref())?}else{false};
        let pass_right=if preserve_left{null_pass(wide::width(&domains[1]),filters[1].as_ref())?}else{false};
        let mut left=self.catalog[&s.relations[0].table].table.query_view(cache_limit())?;
        let mut right=self.catalog[&s.relations[1].table].table.query_view(cache_limit())?;
        let a=collect(&mut left,&domains[0],&dictionaries[0],filters[0].as_ref(),&keys[0],&groups[0],&ops[0],&moments[0],preserve_right,limit,&pairs[0])?;
        let b=collect(&mut right,&domains[1],&dictionaries[1],filters[1].as_ref(),&keys[1],&groups[1],&ops[1],&moments[1],preserve_left,limit,&pairs[1])?;
        let group_lanes=[0,1].map(|i|groups[i].iter().map(|&c|if domains[i][c].is_wide(){2}else{1}).sum());
        let mut contraction=Contraction{groups:[&groups[0],&groups[1]],group_lanes,ops:[&ops[0],&ops[1]],
            kinds:&kinds,count_star:&count_star,cross:&cross,symbolic:&symbolic,pair_ops:&pair_ops,result:BTreeMap::new(),max_groups:if pair_ops.is_empty(){self.limits.max_groups}else{self.limits.max_groups.min(8_388_608/pair_ops.len().saturating_mul(8).max(1))},remaining:limit};
        if groups.iter().all(Vec::is_empty){
            if contraction.max_groups==0{return Err(QueryError::GroupLimit.into());}
            contraction.result.insert(Vec::new(),ResultGroup{keys:Vec::new(),stats:kinds.iter().copied().map(initial).collect(),pairs:vec![PairMoments::default();pair_ops.len()]});
        }
        // Exact polynomial observation admission: both grouped sides,
        // one equality coordinate, no outer extension or statistical
        // channels. The original profile executor remains authoritative
        // whenever certification or the optional cost budget fails.
        let compressed=if kind==JoinType::Inner&&keys.iter().all(|k|k.len()==1)&&
            groups.iter().all(|g|!g.is_empty())&&!kinds.is_empty()&&symbolic.is_empty()&&pair_ops.is_empty(){
            if count_star.len()==kinds.len()&&ops.iter().all(Vec::is_empty)&&cross.is_empty(){
                count_tensor::try_contract(&a,&b,kinds.len(),contraction.max_groups,limit)
            }else{
                observation_tensor::try_contract(&a,&b,&kinds,&count_star,[&ops[0],&ops[1]],&cross,contraction.max_groups,limit)
            }
        }else{None};
        if let Some(result)=compressed{
            contraction.result=result;
        }else{
        for (k,ga) in &a.profiles{
            let matched=b.contains(k);
            if kind.existence(){
                if matched==(kind==JoinType::Semi){
                    for l in ga{contraction.emit(Some(l),None)?;}
                }
                continue;
            }
            if k.is_some(){
                if let Some(gb)=b.profiles.get(k){
                    for l in ga{for r in gb{contraction.emit(Some(l),Some(r))?;}}
                }
            }
            if preserve_left&&pass_right&&!matched{
                for l in ga{contraction.emit(Some(l),None)?;}
            }
        }
        if preserve_right&&pass_left{
            for (k,gb) in &b.profiles{
                if !a.contains(k){for r in gb{contraction.emit(None,Some(r))?;}}
            }
        }
        }
        let rows=contraction.result.into_values().map(|g|output.iter().map(|o|match o{
            Output::Group(i)=>Ok(g.keys[*i].clone()),Output::Agg(i)=>Ok(g.stats[*i].clone()),
            Output::Avg{sum,count}=>finish_avg(&g.stats[*sum],&g.stats[*count]),
            Output::Stat(kind,i)=>{let p=&g.pairs[*i];Ok(if *kind==Statistic::Count{Value::Count(p.count)}else{p.value(*kind).map_or(Value::Null,Value::float)})},
        }).collect::<Result<Vec<_>,QueryError>>()).collect::<Result<Vec<_>,QueryError>>()?;
        finish_rows(rows,headings,&order,s.offset,s.limit,self.limits.max_result_rows)
    }
}

#[cfg(test)]
mod statistical_join_tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{let ResultSet::Rows{rows,..}=r else{panic!("rows")};rows}
    #[test]
    fn cross_profile_covariance_and_local_multiplicity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1),(1,3),(2,10),(3,7),(1,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2),(1,4),(2,20),(1,NULL)").unwrap();
        let r=rows(db.execute("SELECT count(*),regr_count(b.y,a.x),var_pop(a.x),covar_pop(b.y,a.x),regr_slope(b.y,a.x) FROM a JOIN b ON a.k=b.k").unwrap());
        assert_eq!(r[0][0],Value::Count(10));assert_eq!(r[0][1],Value::Count(5));
        let x=[1.0,1.0,3.0,3.0,10.0];let y=[2.0,4.0,2.0,4.0,20.0];
        let mx=x.iter().sum::<f64>()/5.0;let my=y.iter().sum::<f64>()/5.0;
        let c=x.iter().zip(y).map(|(x,y)|(x-mx)*(y-my)).sum::<f64>();
        let v=x.iter().map(|x|(x-mx)*(x-mx)).sum::<f64>();
        assert!((r[0][3].as_float().unwrap()-c/5.0).abs()<1e-12);
        assert!((r[0][4].as_float().unwrap()-c/v).abs()<1e-12);
        let r=rows(db.execute("SELECT a.k,count(*),regr_count(b.y,a.x),var_pop(a.x),var_pop(b.y) FROM a LEFT JOIN b ON a.k=b.k GROUP BY a.k ORDER BY a.k").unwrap());
        assert_eq!(r[0][1],Value::Count(9));assert_eq!(r[0][2],Value::Count(4));
        assert_eq!(r[2],vec![Value::Integer(3),Value::Count(1),Value::Count(0),Value::float(0.0),Value::Null]);
    }
    #[test]
    fn filtered_outer_join_does_not_invent_unmatched_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,10),(2,20)").unwrap();
        db.execute("INSERT INTO b VALUES (1,5)").unwrap();
        let r=rows(db.execute("SELECT count(*),regr_count(b.y,a.x),var_pop(a.x) FROM a LEFT JOIN b ON a.k=b.k WHERE b.y IS NULL").unwrap());
        assert_eq!(r,vec![vec![Value::Count(1),Value::Count(0),Value::float(0.0)]]);
    }
}
