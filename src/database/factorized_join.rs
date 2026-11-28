//! Factorized aggregate contraction for two-input pure equality joins.
//! A profile is a join key, local group coordinates, multiplicity and
//! sufficient aggregate statistics. No joined row pairs are generated.
use super::*;
use super::mean::Mean;
use crate::optimizer::KeyRecodes;
use crate::predicate::{FilterProgram,Truth};
use crate::sql::{JoinType,Scalar};
use crate::expression::Arithmetic;
use crate::query::{PreparedAggregate,Selection};
use std::sync::Arc;
mod symbolic;
use symbolic::{MomentSpec,MomentState,SymbolicOp};

type JoinKey=Option<Vec<i64>>; // None: SQL equality cannot match.
type GroupKey=Vec<Option<i64>>;
#[derive(Clone,Copy)]
struct LocalOp{output:Option<usize>,kind:Agg,column:usize}
#[derive(Clone,Copy)]
enum Output{Group(usize),Agg(usize)}
struct Profile{n:u128,groups:Vec<Value>,stats:Vec<Value>,moments:Vec<MomentState>,means:Vec<Option<Mean>>}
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
fn add_count(dst:&mut Value,n:u128)->Result<(),QueryError>{
    let Value::Count(old)=dst else{return Err(QueryError::InvalidBindings);};
    *old=checked_add(*old,n)?;Ok(())
}
fn weighted(dst:&mut Value,kind:Agg,v:&Value,n:u128)->Result<(),QueryError>{
    if n==0||*v==Value::Null{return Ok(());}
    match kind{
        Agg::Avg=>Err(QueryError::InvalidBindings), // AVG joins not admitted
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
                Agg::Avg if !ty.is_wide()&&!ty.is_float()=>Aggregate::Sum(c),
                Agg::Sum if !ty.is_wide()&&ty!=LogicalType::Varchar=>Aggregate::Sum(c),
                Agg::Min if !ty.is_wide()&&ty!=LogicalType::Varchar=>Aggregate::Min(c),
                Agg::Max if !ty.is_wide()&&ty!=LogicalType::Varchar=>Aggregate::Max(c),
                _=>{slow.push((slot,op));continue;}
            };
            let index=native.len();native.push(aggregate);
            let count=if op.kind==Agg::Avg||(op.kind==Agg::Sum&&ty==LogicalType::UBigInt){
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
                if op.kind==Agg::Avg{
                    let AggregateValue::Integer(mut sum)=values[op.index]else{return Err(QueryError::InvalidBindings);};
                    let AggregateValue::Count(n)=values[op.count.expect("AVG count")]else{return Err(QueryError::InvalidBindings);};
                    if op.ty==LogicalType::UBigInt{
                        if let Some(v)=sum{
                            let bias=i128::try_from(n).ok().and_then(|n|n.checked_mul(crate::types::UNSIGNED_BIAS)).ok_or(QueryError::Overflow)?;
                            sum=Some(v.checked_add(bias).ok_or(QueryError::Overflow)?);
                        }
                    }
                    state.means[op.slot].as_mut().ok_or(QueryError::InvalidBindings)?.add_summary(sum,n)?;
                    continue;
                }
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
                        else if let LogicalType::Decimal(d)=op.ty{
                            if !matches!(op.kind,Agg::Min|Agg::Max){return Err(QueryError::InvalidBindings);}
                            Value::Decimal(crate::numeric::Decimal::from_scaled(d,v).map_err(|_|QueryError::Overflow)?)
                        }else{Value::Integer(v)}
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
                    let v=read(block,types,dict,op.column,row);
                    let weight=if once{n}else{1};
                    if let Some(m)=state.means.get_mut(slot).and_then(Option::as_mut){m.add_weighted(&v,weight)?;}
                    else{add_local(&mut state.stats[slot],op,v,weight)?;}
                }
                if once{break;}
            }
        }
        Ok(())
    }
}
fn collect(table:&mut Table,types:&[LogicalType],dict:&Dictionary,filter:Option<&Predicate>,
    keys:&[(usize,Option<Arc<[i64]>>)],groups:&[usize],ops:&[LocalOp],moments:&[MomentSpec],preserve_support:bool,
    limit:usize)->Result<Side,QueryError>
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
                bucket.insert(g.clone(),Profile{n:0,groups:groups.iter().map(|&c|read(block,types,dict,c,row)).collect(),
                    stats:ops.iter().map(|op|initial(op.kind)).collect(),
                    moments:moments.iter().map(MomentSpec::initial).collect(),
                    means:if ops.iter().any(|op|op.kind==Agg::Avg){
                        ops.iter().map(|op|if op.kind==Agg::Avg{Mean::new(types[op.column]).map(Some)}else{Ok(None)}).collect::<Result<Vec<_>,_>>()?
                    }else{Vec::new()}});
            }
            let state=bucket.get_mut(&g).expect("profile");
            if once{
                stats.accumulate(state,block,selection,types,dict)?;
                symbolic::add_selection(moments,&mut state.moments,block,selection,&mut moment_scratch)?;
                break;
            }
            // Distinct grouping keys within the block still take the
            // exact per-row profile path.
            state.n=checked_add(state.n,1)?;
            for (slot,(&op,dst)) in ops.iter().zip(&mut state.stats).enumerate(){
                let v=read(block,types,dict,op.column,row);
                if let Some(m)=state.means.get_mut(slot).and_then(Option::as_mut){m.add(&v)?;}
                else{add_local(dst,op,v,1)?;}
            }
            for (spec,m) in moments.iter().zip(&mut state.moments){spec.add(m,block,row,1,&mut moment_scratch)?;}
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

// A strict binary expression on opposite join inputs. The valid pairs
// are the Cartesian product of the two non-NULL local supports.
struct CrossMean{output:usize,op:Arithmetic,target:LogicalType,lhs:Operand,rhs:Operand,lmean:usize,rmean:usize}
pub(super) fn cross_mean_type(e:&Scalar,ty:&impl Fn(&Name)->Result<LogicalType,DatabaseError>)->Result<LogicalType,DatabaseError>{
    let Scalar::Binary(op,a,b)=e else{return Err(error("cross AVG requires binary arithmetic"));};
    let (Scalar::Column(a),Scalar::Column(b))=(a.as_ref(),b.as_ref())else{return Err(error("cross AVG requires two named columns"));};
    let (a,b)=(ty(a)?,ty(b)?);
    if a.signed()&&b.signed(){return a.common(b).ok_or_else(||error("unsupported integer common type"));}
    if let (LogicalType::Decimal(a),LogicalType::Decimal(b))=(a,b){
        if a.physical_lanes()!=1||b.physical_lanes()!=1{return Err(error("cross AVG currently requires narrow DECIMAL inputs"));}
        let (w,s)=match op{
            Arithmetic::Add|Arithmetic::Subtract=>{let s=a.scale().max(b.scale());((a.width()-a.scale()).max(b.width()-b.scale())+s+1,s)},
            Arithmetic::Multiply=>(a.width()+b.width(),a.scale()+b.scale()),
        };
        return crate::numeric::DecimalType::new(w,s).map(LogicalType::Decimal).map_err(|_|error("cross AVG decimal precision exceeds 38"));
    }
    Err(error("cross AVG supports two signed integer or two narrow DECIMAL operands"))
}
impl CrossMean{
    fn bind(output:usize,e:&Scalar,types:&[Vec<LogicalType>],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        ops:&mut [Vec<LocalOp>;2])->Result<Self,DatabaseError>{
        let target=cross_mean_type(e,&|n|{let c=bind(n)?;Ok(types[c.relation][c.column])})?;
        let Scalar::Binary(op,a,b)=e else{unreachable!()};
        let (Scalar::Column(a),Scalar::Column(b))=(a.as_ref(),b.as_ref())else{unreachable!()};
        let (a,b)=(bind(a)?,bind(b)?);
        if a.relation==b.relation{return Err(error("cross AVG requires opposite inputs"));}
        let lhs=Operand::bind(a,ops,false);let rhs=Operand::bind(b,ops,false);
        let lmean=statistic(&mut ops[a.relation],Agg::Avg,a.column);
        let rmean=statistic(&mut ops[b.relation],Agg::Avg,b.column);
        Ok(Self{output,op:*op,target,lhs,rhs,lmean,rmean})
    }
    fn merge(&self,dst:&mut Mean,sides:[Option<&Profile>;2])->Result<(),QueryError>{
        let (Some(a),Some(b))=(sides[self.lhs.side],sides[self.rhs.side])else{return Ok(());};
        if self.lhs.count(a)?==0||self.rhs.count(b)?==0{return Ok(());}
        // Exact corner certification: overflow in any actual pair must
        // not be hidden by cancellation in the aggregate contraction.
        for x in [&a.stats[self.lhs.min],&a.stats[self.lhs.max]]{
            for y in [&b.stats[self.rhs.min],&b.stats[self.rhs.max]]{
                match (self.target,x,y){
                    (LogicalType::Decimal(d),Value::Decimal(x),Value::Decimal(y))=>{
                        x.arithmetic(*y,self.op,d).map_err(|_|QueryError::Overflow)?;
                    }
                    (t,Value::Integer(x),Value::Integer(y))=>{
                        let v=arithmetic(self.op,*x,*y)?;
                        let (lo,hi)=t.logical_bounds().ok_or(QueryError::InvalidBindings)?;
                        if v<lo||v>hi{return Err(QueryError::Overflow);}
                    }
                    _=>return Err(QueryError::InvalidBindings),
                }
            }
        }
        let x=a.means.get(self.lmean).and_then(|v|*v).ok_or(QueryError::InvalidBindings)?;
        let y=b.means.get(self.rmean).and_then(|v|*v).ok_or(QueryError::InvalidBindings)?;
        dst.merge_cross(x,y,self.op)
    }
}
struct ResultGroup{keys:Vec<Value>,stats:Vec<Value>,means:Vec<Option<Mean>>}
struct Contraction<'a>{
    groups:[&'a [usize];2],
    group_lanes:[usize;2],
    ops:[&'a [LocalOp];2],
    kinds:&'a [Agg],
    mean_types:&'a [Option<LogicalType>],
    count_star:&'a [usize],
    cross:&'a [CrossOp],
    cross_means:&'a [CrossMean],
    symbolic:&'a [SymbolicOp],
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
            self.result.insert(key.clone(),ResultGroup{keys,stats:self.kinds.iter().copied().map(initial).collect(),means:if self.mean_types.iter().any(Option::is_some){self.mean_types.iter().map(|t|t.map(Mean::new).transpose()).collect::<Result<Vec<_>,_>>()?}else{Vec::new()}});
        }
        let dst=self.result.get_mut(&key).expect("group");
        // Missing side represents one NULL-extended tuple, not zero
        // rows. Its COUNT(column) stays 0; other aggregates stay NULL.
        let n=[left.map_or(1,|(_,p)|p.n),right.map_or(1,|(_,p)|p.n)];
        let total=product(n[0],n[1])?;
        for &i in self.count_star{add_count(&mut dst.stats[i],total)?;}
        for side in 0..2{
            if let Some((_,p))=sides[side]{
                for (slot,(op,v)) in self.ops[side].iter().zip(&p.stats).enumerate(){
                    if let Some(i)=op.output{
                        if op.kind==Agg::Avg{
                            let m=p.means.get(slot).and_then(|m|*m).ok_or(QueryError::InvalidBindings)?;
                            dst.means[i].as_mut().ok_or(QueryError::InvalidBindings)?.merge_weighted(m,n[1-side])?;
                        }else{weighted(&mut dst.stats[i],op.kind,v,n[1-side])?;}
                    }
                }
            }
        }
        for op in self.cross_means{
            op.merge(dst.means[op.output].as_mut().ok_or(QueryError::InvalidBindings)?,sides.map(|s|s.map(|(_,p)|p)))?;
        }
        for op in self.cross{
            op.merge(&mut dst.stats[op.output],sides.map(|s|s.map(|(_,p)|p)))?;
        }
        for op in self.symbolic{
            op.merge(&mut dst.stats[op.output],sides.map(|s|s.map(|(_,p)|p)))?;
        }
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
        let mut ops=[Vec::new(),Vec::new()];let mut kinds=Vec::new();let mut mean_types=Vec::new();
        let mut count_star=Vec::new();let mut cross=Vec::new();let mut cross_means=Vec::new();
        let mut symbolic=Vec::new();let mut moments=[Vec::new(),Vec::new()];let mut output=Vec::new();let mut headings=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Column(n)=>{
                    output.push(Output::Group(group_pos(bind(n)?)?));
                    headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                }
                Item::Aggregate(a,n)=>{
                    let mean_type=if *a==Agg::Avg{
                        let c=bind(n.as_ref().ok_or_else(||error("AVG requires column"))?)?;
                        let ty=domains[c.relation][c.column];
                        if !Mean::supports(ty){return Err(error("unsupported AVG domain"));}
                        Some(ty)
                    }else{None};
                    mean_types.push(mean_type);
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
                    let mean_type=if *a==Agg::Avg{
                        let op=CrossMean::bind(index,e,domains,bind,&mut ops)?;
                        let target=op.target;cross_means.push(op);Some(target)
                    }else{None};
                    if *a==Agg::Avg{
                        // Already bound above; no legacy symbolic reduction.
                    }else if matches!(e,Scalar::Binary(_,x,y) if matches!(x.as_ref(),Scalar::Column(_))&&matches!(y.as_ref(),Scalar::Column(_))){
                        cross.push(CrossOp::bind(index,*a,e,domains,bind,&mut ops)?);
                    }else{
                        symbolic.push(SymbolicOp::bind(index,*a,e,domains,bind,&mut ops,&mut moments)?);
                    }
                    kinds.push(*a);mean_types.push(mean_type);output.push(Output::Agg(index));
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
        let a=collect(&mut left,&domains[0],&dictionaries[0],filters[0].as_ref(),&keys[0],&groups[0],&ops[0],&moments[0],preserve_right,limit)?;
        let b=collect(&mut right,&domains[1],&dictionaries[1],filters[1].as_ref(),&keys[1],&groups[1],&ops[1],&moments[1],preserve_left,limit)?;
        let group_lanes=[0,1].map(|i|groups[i].iter().map(|&c|if domains[i][c].is_wide(){2}else{1}).sum());
        let mut contraction=Contraction{groups:[&groups[0],&groups[1]],group_lanes,ops:[&ops[0],&ops[1]],
            kinds:&kinds,mean_types:&mean_types,count_star:&count_star,cross:&cross,cross_means:&cross_means,symbolic:&symbolic,result:BTreeMap::new(),max_groups:self.limits.max_groups,remaining:limit};
        if groups.iter().all(Vec::is_empty){
            if self.limits.max_groups==0{return Err(QueryError::GroupLimit.into());}
            contraction.result.insert(Vec::new(),ResultGroup{keys:Vec::new(),stats:kinds.iter().copied().map(initial).collect(),means:if mean_types.iter().any(Option::is_some){mean_types.iter().map(|t|t.map(Mean::new).transpose()).collect::<Result<Vec<_>,_>>()?}else{Vec::new()}});
        }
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
        let rows=contraction.result.into_values().map(|mut g|{
            for (v,m) in g.stats.iter_mut().zip(g.means){if let Some(m)=m{*v=m.finish()?;}}
            Ok(output.iter().map(|o|match o{
                Output::Group(i)=>g.keys[*i].clone(),Output::Agg(i)=>g.stats[*i].clone(),
            }).collect())
        }).collect::<Result<Vec<_>,QueryError>>()?;
        finish_rows(rows,headings,&order,s.offset,s.limit,self.limits.max_result_rows)
    }
}
