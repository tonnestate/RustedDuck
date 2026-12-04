//! Dynamic rank-separator contraction with reusable affine interface geometry.
//! Unlike the fixed u128 path, neither the ambient nor active rank has a
//! hard 128-coordinate cap. All scalar arithmetic remains checked u128.
use super::{Gf2Error,scale,state_count};
use super::dynamic::{self,BitVector,DynamicBasis,DynamicWeight};
use super::ir::LocalFactor;
use super::recursive::{RecursiveBudget,RecursiveOptions,RecursiveContraction,
    RecursiveTelemetry,PlannedContraction};
use std::collections::BTreeMap;

use super::parallel::{self,ParallelBudget,ParallelStats,Job};
use std::sync::{Arc,Mutex,atomic::{AtomicUsize,Ordering}};

/// Parallelism at one coupled separator frontier, with serial subtrees.
/// execution.states caps frontier assignments, scratch_words caps the
/// shared worker memo-key payload (not stack or elimination allocations).
/// Recursion and planning allowances are shared across all chunks.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct SeparatorParallelOptions{
    pub execution:ParallelBudget,
    pub minimum_factors:usize,
    pub minimum_interface_states:usize,
    pub max_chunks:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct SeparatorParallelStats{
    pub scheduling:ParallelStats,
    /// Shared cache payload retained until the frontier is complete.
    pub worker_memo_words:usize,
    pub worker_memo_entries:usize,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ParallelSeparatorContraction{
    pub contraction:PlannedContraction,
    pub parallel:SeparatorParallelStats,
}

struct SharedMemo{
    values:BTreeMap<Key,u128>,
    words:usize,
    max_words:usize,
    max_entries:usize,
}

struct SharedAllowance{
    nodes:AtomicUsize,
    interfaces:AtomicUsize,
    extra:AtomicUsize,
    memo:Mutex<SharedMemo>,
}
impl SharedAllowance{
    fn new(nodes:usize,interfaces:usize,extra:usize,words:usize,entries:usize)->Self{
        Self{nodes:AtomicUsize::new(nodes),interfaces:AtomicUsize::new(interfaces),
            extra:AtomicUsize::new(extra),memo:Mutex::new(SharedMemo{values:BTreeMap::new(),
                words:0,max_words:words,max_entries:entries})}
    }
    fn take(counter:&AtomicUsize,n:usize)->bool{
        counter.fetch_update(Ordering::Relaxed,Ordering::Relaxed,|v|v.checked_sub(n)).is_ok()
    }
}

type Key=(usize,Vec<LocalFactor>);

struct Work{
    budget:RecursiveBudget,
    options:RecursiveOptions,
    nodes:usize,
    states:usize,
    max_rank:usize,
    telemetry:RecursiveTelemetry,
    memo:BTreeMap<Key,u128>,
    shared:Option<Arc<SharedAllowance>>,
    parallel:Option<SeparatorParallelOptions>,
    require_parallel:bool,
    parallel_stats:SeparatorParallelStats,
}
impl Work{
    fn node(&mut self)->Result<(),Gf2Error>{
        if self.nodes>=self.budget.nodes{return Err(Gf2Error::StateBudget);}
        if let Some(shared)=&self.shared{
            if !SharedAllowance::take(&shared.nodes,1){return Err(Gf2Error::StateBudget);}
        }
        self.nodes+=1;Ok(())
    }
    fn interface(&mut self,rank:usize)->Result<usize,Gf2Error>{
        let n=state_count(rank,self.budget.interfaces-self.states)?;
        if let Some(shared)=&self.shared{
            if !SharedAllowance::take(&shared.interfaces,n){return Err(Gf2Error::StateBudget);}
        }
        self.states+=n;self.max_rank=self.max_rank.max(rank);Ok(n)
    }
    fn extra(&mut self)->bool{
        if self.telemetry.extra_checks>=self.options.extra_cut_checks{return false;}
        if let Some(shared)=&self.shared{
            if !SharedAllowance::take(&shared.extra,1){return false;}
        }
        self.telemetry.extra_checks+=1;true
    }
    fn memo_key(&self,rank:usize,factors:&[LocalFactor])->Option<(Key,usize)>{
        if self.options.memo_entries==0||self.options.memo_words==0{return None;}
        let words=factors.iter().try_fold(1usize,|s,f|{
            let rows=f.forms().iter().try_fold(0usize,|n,v|n.checked_add(v.words().len()+1))?;
            s.checked_add(rows)?.checked_add(f.weights().len().checked_mul(2)?)?.checked_add(2)
        })?;
        if words>self.options.memo_words{return None;}
        let mut canonical=factors.to_vec();canonical.sort();
        Some(((rank,canonical),words))
    }
    fn lookup(&self,key:&Key)->Option<u128>{
        if let Some(shared)=&self.shared{
            shared.memo.lock().unwrap_or_else(|e|e.into_inner()).values.get(key).copied()
        }else{self.memo.get(key).copied()}
    }
    fn remember(&mut self,key:Key,words:usize,value:u128){
        if let Some(shared)=&self.shared{
            let mut memo=shared.memo.lock().unwrap_or_else(|e|e.into_inner());
            if memo.values.contains_key(&key)||memo.values.len()>=memo.max_entries{return;}
            let Some(total)=memo.words.checked_add(words) else{return;};
            if total>memo.max_words{return;}
            memo.values.insert(key,value);memo.words=total;
            return;
        }
        if self.memo.len()>=self.options.memo_entries||self.memo.contains_key(&key){return;}
        let Some(total)=self.telemetry.memo_words.checked_add(words) else{return;};
        if total>self.options.memo_words{return;}
        self.memo.insert(key,value);
        self.telemetry.memo_words=total;self.telemetry.memo_entries=self.memo.len();
    }
}

fn basis_for(width:usize,factors:&[LocalFactor],ids:&[usize])->Result<DynamicBasis,Gf2Error>{
    let mut basis=DynamicBasis::new(width);
    for &i in ids{for f in factors[i].forms(){basis.insert(f.clone())?;}}
    Ok(basis)
}

fn quotient(width:usize,factors:&[LocalFactor])->Result<(usize,Vec<LocalFactor>),Gf2Error>{
    let ids:Vec<_>=(0..factors.len()).collect();
    let basis=basis_for(width,factors,&ids)?;
    let rank=basis.rank();
    let out=factors.iter().map(|f|{
        let forms=f.forms().iter().map(|row|
            basis.coordinates(row.clone())?.ok_or(Gf2Error::NonIntegral))
            .collect::<Result<Vec<_>,_>>()?;
        LocalFactor::new(rank,&forms,f.weights())
    }).collect::<Result<Vec<_>,_>>()?;
    Ok((rank,out))
}

struct Cut{
    left:Vec<usize>,right:Vec<usize>,
    l:DynamicBasis,r:DynamicBasis,shared:Vec<BitVector>,
    score:(usize,usize,usize),extra:bool,
}
fn cut(width:usize,factors:&[LocalFactor],order:&[usize],at:usize,extra:bool,
    work:&mut Work)->Result<Cut,Gf2Error>
{
    work.telemetry.candidate_cuts=work.telemetry.candidate_cuts.saturating_add(1);
    let left=order[..at].to_vec();let right=order[at..].to_vec();
    let l=basis_for(width,factors,&left)?;let r=basis_for(width,factors,&right)?;
    let lv:Vec<_>=l.vectors().cloned().collect();let rv:Vec<_>=r.vectors().cloned().collect();
    let shared:Vec<_>=dynamic::intersection_basis(width,&lv,&rv)?.vectors().cloned().collect();
    let s=shared.len();
    let score=(s,(l.rank()-s).max(r.rank()-s),left.len().max(right.len()));
    Ok(Cut{left,right,l,r,shared,score,extra})
}
fn consider(width:usize,factors:&[LocalFactor],order:&[usize],at:usize,best:&mut Cut,
    work:&mut Work)->Result<(),Gf2Error>
{
    if work.extra(){
        let next=cut(width,factors,order,at,true,work)?;
        if next.score<best.score{*best=next;}
    }
    Ok(())
}
fn choose(width:usize,factors:&[LocalFactor],work:&mut Work)->Result<Cut,Gf2Error>{
    let n=factors.len();let order:Vec<_>=(0..n).collect();
    let mut best=cut(width,factors,&order,n/2,false,work)?;
    for at in [(n/4).max(1),(n-n/4).min(n-1)]{
        if at==n/2{continue;}
        let next=cut(width,factors,&order,at,false,work)?;
        if next.score<best.score{best=next;}
    }
    let mut ordered=order.clone();
    ordered.sort_by_key(|&i|factors[i].forms().iter().filter_map(BitVector::highest).max());
    if ordered!=order{
        for at in [(n/4).max(1),n/2,(n-n/4).min(n-1)]{
            consider(width,factors,&ordered,at,&mut best,work)?;
        }
    }
    let at=best.left.len();let mut trial=best.left.clone();trial.extend_from_slice(&best.right);
    for a in 0..at.min(8){for b in at..(at+8).min(n){
        if work.telemetry.extra_checks>=work.options.extra_cut_checks{break;}
        trial.swap(a,b);consider(width,factors,&trial,at,&mut best,work)?;trial.swap(a,b);
    }}
    if best.extra{work.telemetry.improved_cuts=work.telemetry.improved_cuts.saturating_add(1);}
    Ok(best)
}

/// One interface substitution certificate. Each original port equals
/// a free linear form XOR the parity of the indicated interface bits.
/// Construct once per side, then condition only the small weight tables.
struct PortTable{
    free:Vec<BitVector>,
    offsets:Vec<usize>,
    weights:Vec<u128>,
}
struct Side{
    width:usize,
    tables:Vec<PortTable>,
}
impl Side{
    fn prepare(factors:&[LocalFactor],ids:&[usize],basis:&DynamicBasis,
        shared:&[BitVector])->Result<Self,Gf2Error>
    {
        if shared.len()>=usize::BITS as usize{return Err(Gf2Error::StateBudget);}
        let mut pivots=BTreeMap::<usize,(BitVector,usize)>::new();
        for (i,f) in shared.iter().enumerate(){
            let mut row=basis.coordinates(f.clone())?.ok_or(Gf2Error::NonIntegral)?;
            let mut rhs=1usize<<i;
            loop{
                let p=row.highest().ok_or(Gf2Error::NonIntegral)?;
                if let Some((old,r))=pivots.get(&p){row.xor_assign(old)?;rhs^=*r;}
                else{pivots.insert(p,(row,rhs));break;}
            }
        }
        let free:Vec<_>=(0..basis.rank()).filter(|p|!pivots.contains_key(p)).collect();
        let width=free.len();
        let mut tables=Vec::new();
        for &i in ids{
            let f=&factors[i];let mut forms=Vec::new();let mut offsets=Vec::new();
            for row in f.forms(){
                let mut row=basis.coordinates(row.clone())?.ok_or(Gf2Error::NonIntegral)?;
                let mut rhs=0usize;
                for (&p,(old,r)) in pivots.iter().rev(){
                    if row.get(p)==Some(true){row.xor_assign(old)?;rhs^=*r;}
                }
                let indices:Vec<_>=free.iter().enumerate().filter_map(|(j,&p)|
                    (row.get(p)==Some(true)).then_some(j)).collect();
                forms.push(BitVector::from_indices(width,&indices)?);offsets.push(rhs);
            }
            tables.push(PortTable{free:forms,offsets,weights:f.weights().to_vec()});
        }
        Ok(Self{width,tables})
    }

    fn condition(&self,assignment:usize)->Result<Vec<LocalFactor>,Gf2Error>{
        self.tables.iter().map(|t|{
            let shift=t.offsets.iter().enumerate().fold(0usize,|s,(i,&r)|
                s|((((r&assignment).count_ones()&1) as usize)<<i));
            let weights:Vec<_>=(0..t.weights.len()).map(|i|t.weights[i^shift]).collect();
            LocalFactor::new(self.width,&t.free,&weights)
        }).collect()
    }
}

/// A worker returns only its exact subtotal and counters. Workers share
/// one bounded memo map; the scheduler results retain no cache keys.
struct ChunkResult{
    value:u128,
    nodes:usize,
    interfaces:usize,
    max_rank:usize,
    telemetry:RecursiveTelemetry,
}

fn parallel_frontier(left:&Side,right:&Side,states:usize,factors:usize,
    work:&mut Work,policy:SeparatorParallelOptions)->Result<Option<u128>,Gf2Error>
{
    if policy.execution.workers<2||factors<policy.minimum_factors
        ||states<policy.minimum_interface_states.max(2)||states>policy.execution.states{
        return Ok(None);
    }
    let chunks=states.min(policy.max_chunks).min(policy.execution.workers.min(64).saturating_mul(4));
    if chunks<2{return Ok(None);}
    let remaining=RecursiveBudget{
        nodes:work.budget.nodes-work.nodes,
        interfaces:work.budget.interfaces-work.states,
    };
    let extra=work.options.extra_cut_checks-work.telemetry.extra_checks;
    // A single shared cache eliminates per-chunk duplicated keys and
    // permits cross-worker reuse. No lock is held during recursion.
    // The parent cache remains live; subtract its exact retained payload.
    let words=(work.options.memo_words-work.telemetry.memo_words)
        .min(policy.execution.scratch_words);
    let entries=work.options.memo_entries-work.telemetry.memo_entries;
    let shared=Arc::new(SharedAllowance::new(remaining.nodes,remaining.interfaces,extra,words,entries));
    let options=RecursiveOptions{extra_cut_checks:extra,memo_entries:entries,memo_words:words};
    // Quotient/remainder partition avoids multiplication overflow for
    // large admitted interfaces. All assignments appear exactly once.
    let base=states/chunks;
    let rem=states%chunks;
    let mut ranges=Vec::with_capacity(chunks);
    let mut cursor=0usize;
    let mut jobs=Vec::with_capacity(chunks);
    for i in 0..chunks{
        let n=base+usize::from(i<rem);
        let end=cursor.checked_add(n).ok_or(Gf2Error::Overflow)?;
        ranges.push(cursor..end);cursor=end;
        // Memo storage is reserved globally, not separately per job.
        jobs.push(Job{states:n,scratch_words:0,
            estimated_cost:(n as u128).saturating_mul(factors as u128)});
    }
    if cursor!=states{return Err(Gf2Error::NonIntegral);}
    let (results,scheduling)=parallel::execute(&jobs,policy.execution,|i|{
        let mut local=Work{budget:remaining,options,nodes:0,states:0,max_rank:0,
            telemetry:RecursiveTelemetry::default(),memo:BTreeMap::new(),
            shared:Some(Arc::clone(&shared)),parallel:None,require_parallel:false,
            parallel_stats:SeparatorParallelStats::default()};
        let mut subtotal=0u128;
        for z in ranges[i].clone(){
            let a=eval(left.width,left.condition(z)?,&mut local,1)?;
            if a==0{continue;}
            let b=eval(right.width,right.condition(z)?,&mut local,1)?;
            subtotal=subtotal.checked_add(a.checked_mul(b).ok_or(Gf2Error::Overflow)?)
                .ok_or(Gf2Error::Overflow)?;
        }
        Ok(ChunkResult{value:subtotal,nodes:local.nodes,interfaces:local.states,
            max_rank:local.max_rank,telemetry:local.telemetry})
    })?;
    let mut total=0u128;
    let mut stats=SeparatorParallelStats{scheduling,..Default::default()};
    for result in results{
        total=total.checked_add(result.value).ok_or(Gf2Error::Overflow)?;
        work.nodes=work.nodes.checked_add(result.nodes).ok_or(Gf2Error::Overflow)?;
        work.states=work.states.checked_add(result.interfaces).ok_or(Gf2Error::Overflow)?;
        work.max_rank=work.max_rank.max(result.max_rank);
        let t=result.telemetry;
        work.telemetry.candidate_cuts=work.telemetry.candidate_cuts.saturating_add(t.candidate_cuts);
        work.telemetry.extra_checks=work.telemetry.extra_checks.checked_add(t.extra_checks)
            .ok_or(Gf2Error::Overflow)?;
        work.telemetry.improved_cuts=work.telemetry.improved_cuts.saturating_add(t.improved_cuts);
        work.telemetry.independent_splits=work.telemetry.independent_splits.saturating_add(t.independent_splits);
        work.telemetry.memo_hits=work.telemetry.memo_hits.saturating_add(t.memo_hits);
    }
    {
        let memo=shared.memo.lock().unwrap_or_else(|e|e.into_inner());
        stats.worker_memo_words=memo.words;
        stats.worker_memo_entries=memo.values.len();
    }
    if work.nodes>work.budget.nodes||work.states>work.budget.interfaces
        ||work.telemetry.extra_checks>work.options.extra_cut_checks
        ||stats.worker_memo_words>policy.execution.scratch_words{
        return Err(Gf2Error::NonIntegral);
    }
    work.parallel_stats=stats;
    Ok(Some(total))
}

fn active(width:usize,factors:&[LocalFactor],work:&mut Work,depth:usize)->Result<u128,Gf2Error>{
    if depth==0&&work.require_parallel&&factors.len()<2{return Err(Gf2Error::StateBudget);}
    if factors.is_empty(){return scale(1,width);}
    if factors.len()==1{
        let f=&factors[0];
        let value=f.weights().iter().try_fold(0u128,|a,&b|a.checked_add(b).ok_or(Gf2Error::Overflow))?;
        return scale(value,width-f.forms().len());
    }
    let blocks:Vec<_>=factors.iter().map(|f|DynamicWeight{forms:f.forms(),weights:f.weights()}).collect();
    let groups=dynamic::independent_blocks(width,&blocks)?;
    if groups.len()>1{
        if depth==0&&work.require_parallel{return Err(Gf2Error::StateBudget);}
        work.telemetry.independent_splits=work.telemetry.independent_splits.saturating_add(1);
        work.interface(0)?;
        let mut values=Vec::new();let mut rank=0usize;
        for g in groups{
            rank=rank.checked_add(g.rank).ok_or(Gf2Error::Overflow)?;
            let local:Vec<_>=g.factors.iter().map(|&i|factors[i].clone()).collect();
            let (r,local)=quotient(width,&local)?;
            if r!=g.rank{return Err(Gf2Error::NonIntegral);}
            let value=eval(r,local,work,depth+1)?;
            if value==0{return Ok(0);}
            values.push(value);
        }
        if rank!=width{return Err(Gf2Error::NonIntegral);}
        return values.into_iter().try_fold(1u128,|a,b|a.checked_mul(b).ok_or(Gf2Error::Overflow));
    }
    let cut=choose(width,factors,work)?;
    if cut.l.rank()+cut.r.rank()-cut.shared.len()!=width{return Err(Gf2Error::NonIntegral);}
    let states=work.interface(cut.shared.len())?;
    let left=Side::prepare(factors,&cut.left,&cut.l,&cut.shared)?;
    let right=Side::prepare(factors,&cut.right,&cut.r,&cut.shared)?;
    if depth==0 {
        if let Some(policy)=work.parallel{
            if let Some(value)=parallel_frontier(&left,&right,states,factors.len(),work,policy)?{
                return Ok(value);
            }
        }
        if work.require_parallel{return Err(Gf2Error::StateBudget);}
    }
    let mut value=0u128;
    for z in 0..states{
        let a=eval(left.width,left.condition(z)?,work,depth+1)?;
        if a==0{continue;}
        let b=eval(right.width,right.condition(z)?,work,depth+1)?;
        value=value.checked_add(a.checked_mul(b).ok_or(Gf2Error::Overflow)?).ok_or(Gf2Error::Overflow)?;
    }
    Ok(value)
}

fn eval(width:usize,factors:Vec<LocalFactor>,work:&mut Work,depth:usize)->Result<u128,Gf2Error>{
    // Bound stack use as well as total recursive visits.
    if depth>256{return Err(Gf2Error::StateBudget);}
    work.node()?;
    if factors.iter().any(|f|f.weights().iter().all(|&x|x==0)){return Ok(0);}
    let mut constant=1u128;let mut nonconstant=Vec::new();
    for f in factors{
        if f.forms().is_empty(){constant=constant.checked_mul(f.weights()[0]).ok_or(Gf2Error::Overflow)?;}
        else{nonconstant.push(f);}
    }
    let (rank,factors)=quotient(width,&nonconstant)?;
    let key=work.memo_key(rank,&factors);
    let hit=key.as_ref().and_then(|(k,_)|work.lookup(k));
    let value=if let Some(value)=hit{
        work.telemetry.memo_hits=work.telemetry.memo_hits.saturating_add(1);value
    }else{
        let value=active(rank,&factors,work,depth)?;
        if let Some((k,words))=key{work.remember(k,words,value);}
        value
    };
    scale(value.checked_mul(constant).ok_or(Gf2Error::Overflow)?,width-rank)
}

/// Exact dynamic separator contraction. Limits bound recursive visits,
/// interface states, extra cut checks and retained cache words; elimination
/// work and temporary allocations remain separate polynomial overhead.
pub fn contract_planned(width:usize,blocks:&[DynamicWeight<'_>],budget:RecursiveBudget,
    options:RecursiveOptions)->Result<PlannedContraction,Gf2Error>
{
    let factors=blocks.iter().map(|b|LocalFactor::new(width,b.forms,b.weights))
        .collect::<Result<Vec<_>,_>>()?;
    let mut work=Work{budget,options,nodes:0,states:0,max_rank:0,
        telemetry:RecursiveTelemetry::default(),memo:BTreeMap::new(),shared:None,
        parallel:None,require_parallel:false,parallel_stats:SeparatorParallelStats::default()};
    let value=eval(width,factors,&mut work,0)?;
    Ok(PlannedContraction{result:RecursiveContraction{value,nodes:work.nodes,
        interface_states:work.states,maximum_interface_rank:work.max_rank},telemetry:work.telemetry})
}

pub fn contract(width:usize,blocks:&[DynamicWeight<'_>],budget:RecursiveBudget)
    ->Result<RecursiveContraction,Gf2Error>
{
    let options=RecursiveOptions{extra_cut_checks:budget.nodes.saturating_mul(16).min(65536),
        memo_entries:budget.nodes.min(1024),memo_words:65536};
    Ok(contract_planned(width,blocks,budget,options)?.result)
}

/// Explicit parallel root-frontier evaluation. A single shared atomic
/// allowance admits recursive work; memo keys share a single bounded store.
/// Ineligible frontiers retain serial execution with the same budgets.
pub fn contract_parallel_planned(width:usize,blocks:&[DynamicWeight<'_>],
    budget:RecursiveBudget,options:RecursiveOptions,policy:SeparatorParallelOptions)
    ->Result<ParallelSeparatorContraction,Gf2Error>
{
    let factors=blocks.iter().map(|b|LocalFactor::new(width,b.forms,b.weights))
        .collect::<Result<Vec<_>,_>>()?;
    let mut work=Work{budget,options,nodes:0,states:0,max_rank:0,
        telemetry:RecursiveTelemetry::default(),memo:BTreeMap::new(),shared:None,
        parallel:Some(policy),require_parallel:false,parallel_stats:SeparatorParallelStats::default()};
    let value=eval(width,factors,&mut work,0)?;
    Ok(ParallelSeparatorContraction{
        contraction:PlannedContraction{result:RecursiveContraction{value,nodes:work.nodes,
            interface_states:work.states,maximum_interface_rank:work.max_rank},
            telemetry:work.telemetry},
        parallel:work.parallel_stats,
    })
}

/// An optional coupled parallel route. Reject ineligible frontiers
/// before evaluating their serial subtrees; exact budget failures decline
/// to the caller's independent serial allowance. Invariant errors remain
/// errors. The minimum-factor threshold also avoids unnecessary planning.
pub fn try_parallel_separator(width:usize,blocks:&[DynamicWeight<'_>],
    budget:RecursiveBudget,options:RecursiveOptions,policy:SeparatorParallelOptions)
    ->Result<Option<ParallelSeparatorContraction>,Gf2Error>
{
    if policy.execution.workers<2||policy.max_chunks<2
        ||blocks.len()<policy.minimum_factors.max(2){return Ok(None);}
    let factors=blocks.iter().map(|b|LocalFactor::new(width,b.forms,b.weights))
        .collect::<Result<Vec<_>,_>>()?;
    let mut work=Work{budget,options,nodes:0,states:0,max_rank:0,
        telemetry:RecursiveTelemetry::default(),memo:BTreeMap::new(),shared:None,
        parallel:Some(policy),require_parallel:true,parallel_stats:SeparatorParallelStats::default()};
    let value=match eval(width,factors,&mut work,0){
        Ok(value)=>value,
        Err(Gf2Error::StateBudget|Gf2Error::Overflow)=>return Ok(None),
        Err(e)=>return Err(e),
    };
    if work.parallel_stats.scheduling.jobs==0{return Ok(None);}
    Ok(Some(ParallelSeparatorContraction{
        contraction:PlannedContraction{result:RecursiveContraction{value,nodes:work.nodes,
            interface_states:work.states,maximum_interface_rank:work.max_rank},
            telemetry:work.telemetry},
        parallel:work.parallel_stats,
    }))
}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(w:usize,i:&[usize])->BitVector{BitVector::from_indices(w,i).unwrap()}
    fn budget()->RecursiveBudget{RecursiveBudget{nodes:20000,interfaces:20000}}
    #[test]
    fn dynamic_affine_interface_matches_all_small_weighted_maps(){
        for a in 0..8u64{for b in 0..8u64{for c in 0..8u64{
            let f=[BitVector::from_words(3,vec![a]).unwrap(),BitVector::from_words(3,vec![b]).unwrap()];
            let g=[f[1].clone(),BitVector::from_words(3,vec![c]).unwrap()];
            let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,5]},DynamicWeight{forms:&g,weights:&[2,0,1,4]}];
            assert_eq!(contract(3,&blocks,budget()).unwrap().value,dynamic::contract(3,&blocks,32).unwrap().value);
        }}}
    }
    #[test]
    fn independent_dynamic_dimensions_do_not_require_global_enumeration(){
        let forms:Vec<_>=(0..192).map(|i|[v(192,&[i])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,0]}).collect();
        let result=contract_planned(192,&blocks,budget(),
            RecursiveOptions{extra_cut_checks:0,memo_entries:32,memo_words:1024}).unwrap();
        assert_eq!(result.result.value,1);
        assert_eq!(result.telemetry.memo_hits,191);
        assert_eq!(result.result.maximum_interface_rank,0);
    }
    #[test]
    fn connected_chain_above_128_active_dimensions(){
        let n=130usize;
        let forms:Vec<_>=(0..n-1).map(|i|[v(n,&[i]),v(n,&[i+1])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let expected=(0..n).fold((1u128,1u128),|(a,b)|(a+b,a)).0;
        let result=contract(n,&blocks,budget()).unwrap();
        assert_eq!(result.value,expected);
        assert!(result.maximum_interface_rank<=1);
    }
    #[test]
    fn dynamic_separator_budget_is_not_a_false_zero(){
        let f=[v(3,&[0]),v(3,&[1])];let g=[v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,1,1,0]},DynamicWeight{forms:&g,weights:&[1,1,1,0]}];
        assert_eq!(contract(3,&blocks,RecursiveBudget{nodes:1,interfaces:2}),Err(Gf2Error::StateBudget));
    }

    fn parallel_options()->RecursiveOptions{
        RecursiveOptions{extra_cut_checks:4096,memo_entries:128,memo_words:8192}
    }
    fn policy()->SeparatorParallelOptions{
        SeparatorParallelOptions{execution:ParallelBudget{workers:4,states:64,scratch_words:4096},
            minimum_factors:2,minimum_interface_states:2,max_chunks:8}
    }

    #[test]
    fn coupled_frontier_parallel_matches_direct_on_small_maps(){
        for a in 1..8u64{for b in 1..8u64{
            let f=[v(3,&[0]),v(3,&[1])];
            let g=[BitVector::from_words(3,vec![a]).unwrap(),BitVector::from_words(3,vec![b]).unwrap()];
            let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,5]},DynamicWeight{forms:&g,weights:&[2,0,1,4]}];
            let r=contract_parallel_planned(3,&blocks,budget(),parallel_options(),policy()).unwrap();
            assert_eq!(r.contraction.result.value,dynamic::contract(3,&blocks,32).unwrap().value);
            assert!(r.parallel.scheduling.peak_scratch_words<=policy().execution.scratch_words);
        }}
    }

    #[test]
    fn parallel_frontier_respects_total_not_per_worker_recursion_budget(){
        let f=[v(3,&[0]),v(3,&[1])];let g=[v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,5]},DynamicWeight{forms:&g,weights:&[1,2,3,5]}];
        let r=contract_parallel_planned(3,&blocks,budget(),parallel_options(),policy()).unwrap();
        assert_eq!(r.parallel.scheduling.jobs,2);
        assert_eq!(r.parallel.scheduling.states,2);
        assert_eq!(r.contraction.result.nodes,5);
        assert_eq!(contract_parallel_planned(3,&blocks,RecursiveBudget{nodes:4,interfaces:64},
            parallel_options(),policy()),Err(Gf2Error::StateBudget));
        let serial=contract_parallel_planned(3,&blocks,budget(),parallel_options(),
            SeparatorParallelOptions{minimum_factors:100,..policy()}).unwrap();
        assert_eq!(serial.parallel.scheduling.jobs,0);
        assert_eq!(serial.contraction.result.value,r.contraction.result.value);
    }

    #[test]
    fn parallel_recursive_interface_allowance_is_shared(){
        let forms:Vec<_>=(0..7).map(|i|[v(8,&[i]),v(8,&[i+1])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,2,3,5]}).collect();
        let options=RecursiveOptions{extra_cut_checks:0,memo_entries:0,memo_words:0};
        let r=contract_parallel_planned(8,&blocks,budget(),options,policy()).unwrap();
        assert!(r.contraction.result.interface_states>2);
        assert_eq!(contract_parallel_planned(8,&blocks,
            RecursiveBudget{nodes:20000,interfaces:2},options,policy()),Err(Gf2Error::StateBudget));
        assert_eq!(r.contraction.result.value,dynamic::contract(8,&blocks,256).unwrap().value);
    }

    #[test]
    fn frontier_shares_one_exact_cache_under_global_payload_limit(){
        let f=[v(3,&[0]),v(3,&[1])];
        let g=[v(3,&[2]),v(3,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,5]},
            DynamicWeight{forms:&g,weights:&[3,5,1,2]}];
        let opts=RecursiveOptions{extra_cut_checks:0,memo_entries:2,memo_words:64};
        let p=SeparatorParallelOptions{execution:ParallelBudget{scratch_words:32,..policy().execution},..policy()};
        let result=contract_parallel_planned(3,&blocks,budget(),opts,p).unwrap();
        assert_eq!(result.contraction.result.value,48);
        assert!(result.parallel.worker_memo_entries<=2);
        assert!(result.parallel.worker_memo_words<=32);
        assert_eq!(result.parallel.scheduling.jobs,2);
        let no_cache=contract_parallel_planned(3,&blocks,budget(),
            RecursiveOptions{memo_entries:0,memo_words:0,..opts},p).unwrap();
        assert_eq!(result.contraction.result.value,no_cache.contraction.result.value);
        assert_eq!(no_cache.parallel.worker_memo_entries,0);
    }

    #[test]
    fn optional_parallel_route_declines_without_serial_subtree_execution(){
        let a=[v(3,&[0])];let b=[v(3,&[1])];
        let independent=[DynamicWeight{forms:&a,weights:&[1,2]},
            DynamicWeight{forms:&b,weights:&[1,3]}];
        assert_eq!(try_parallel_separator(3,&independent,budget(),parallel_options(),policy()),Ok(None));
        let f=[v(3,&[0]),v(3,&[1])];let g=[v(3,&[1]),v(3,&[2])];
        let coupled=[DynamicWeight{forms:&f,weights:&[1,2,3,5]},DynamicWeight{forms:&g,weights:&[1,2,3,5]}];
        assert!(try_parallel_separator(3,&coupled,budget(),parallel_options(),policy()).unwrap().is_some());
        assert_eq!(try_parallel_separator(3,&coupled,RecursiveBudget{nodes:1,interfaces:64},
            parallel_options(),policy()),Ok(None));
    }
}
