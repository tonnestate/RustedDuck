//! Dynamic rank-separator contraction with reusable affine interface geometry.
//! Unlike the fixed u128 path, neither the ambient nor active rank has a
//! hard 128-coordinate cap. All scalar arithmetic remains checked u128.
use super::{Gf2Error,scale,state_count};
use super::dynamic::{self,BitVector,DynamicBasis,DynamicWeight};
use super::ir::LocalFactor;
use super::recursive::{RecursiveBudget,RecursiveOptions,RecursiveContraction,
    RecursiveTelemetry,PlannedContraction};
use std::collections::{BTreeMap,BTreeSet};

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


/// Exact weighted transfer contraction, extending the cycle transfer
/// identity in PNP-001 T272, section 3, to bounded-width binary factor
/// graphs admitting local elimination. Linear independence of
/// all distinct nonzero GF(2) forms is certified before interpreting
/// their values as independent binary coordinates.
///
/// Work counts packed-row scans/xors, local table entries and bounded
/// transfer steps. Ordered-map comparisons, allocation overhead and
/// graph storage are not a physical CPU/RAM bound.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct PairwiseTransferBudget{
    pub max_forms:usize,
    pub max_factors:usize,
    pub work:usize,
    pub interface_states:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct PairwiseTransferStats{
    pub rank:usize,
    pub eliminated:usize,
    pub maximum_interface_rank:usize,
    pub interface_states:usize,
    /// Newly inserted generated message scopes of arity at least two.
    pub fill_edges:usize,
    /// Pointwise fusions of repeated scopes of arity at least two.
    pub fused_edges:usize,
    pub work:usize,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct PairwiseTransferContraction{
    pub value:u128,
    pub stats:PairwiseTransferStats,
}

// Every coefficient is nonnegative. Values above the representable
// range can be classified exactly without arbitrary precision:
// (above + x) is above, (above * positive) is above, and
// (above * zero) is zero. This also preserves a zero contraction
// when a different component or an unused table cell is enormous.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
enum TransferNatural{Exact(u128),Above}
impl TransferNatural{
    const ZERO:Self=Self::Exact(0);
    const ONE:Self=Self::Exact(1);
    fn add(self,rhs:Self)->Self{
        match (self,rhs){
            (Self::Exact(a),Self::Exact(b))=>a.checked_add(b).map_or(Self::Above,Self::Exact),
            _=>Self::Above,
        }
    }
    fn mul(self,rhs:Self)->Self{
        match (self,rhs){
            (Self::Exact(0),_)|(_,Self::Exact(0))=>Self::ZERO,
            (Self::Exact(a),Self::Exact(b))=>a.checked_mul(b).map_or(Self::Above,Self::Exact),
            _=>Self::Above,
        }
    }
    fn value(self)->Result<u128,Gf2Error>{
        match self{Self::Exact(v)=>Ok(v),Self::Above=>Err(Gf2Error::Overflow)}
    }
}

/// Statistics of exact local numeric reductions, including reductions
/// after message creation and pointwise fusion.
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct TransferReductionStats{
    pub removed_coordinates:usize,
    pub separable_splits:usize,
    pub collapsed_constants:usize,
    pub inspected_tables:usize,
}

/// Remaining logical resources of a single scoped phase batch.
/// All worker charges are admitted atomically; unused allowances
/// are available to every worker, not partitioned by job count.
struct PhaseBatchLedger{
    work:AtomicUsize,
    states:AtomicUsize,
}
impl PhaseBatchLedger{
    fn take(counter:&AtomicUsize,n:usize)->Result<(),Gf2Error>{
        counter.fetch_update(Ordering::Relaxed,Ordering::Relaxed,|v|v.checked_sub(n))
            .map(|_|()).map_err(|_|Gf2Error::StateBudget)
    }
    fn reserve_up_to(counter:&AtomicUsize,limit:usize)->usize{
        let previous=counter.fetch_update(Ordering::Relaxed,Ordering::Relaxed,
            |v|Some(v-v.min(limit))).unwrap_or_else(|v|v);
        previous.min(limit)
    }
}
struct TransferMeter{
    batch:Option<Arc<PhaseBatchLedger>>,
    budget:PairwiseTransferBudget,
    stats:PairwiseTransferStats,
    reduction:Option<TransferReductionStats>,
    symmetry:Option<AffineTransferSearch>,
    global:Option<GlobalTransferSearch>,
}
impl TransferMeter{
    fn work(&mut self,n:usize)->Result<(),Gf2Error>{
        self.stats.work=self.stats.work.checked_add(n).ok_or(Gf2Error::StateBudget)?;
        if self.stats.work>self.budget.work{return Err(Gf2Error::StateBudget);}
        if let Some(batch)=&self.batch{PhaseBatchLedger::take(&batch.work,n)?;}
        Ok(())
    }
    fn phase_states(&self,n:usize)->Result<(),Gf2Error>{
        if let Some(batch)=&self.batch{PhaseBatchLedger::take(&batch.states,n)?;}
        Ok(())
    }
    fn remaining_phase_states(&self,local:usize)->usize{
        self.batch.as_ref().map_or(local,|b|local.min(b.states.load(Ordering::Relaxed)))
    }
    fn remaining_phase_work(&self)->usize{
        let local=self.budget.work.saturating_sub(self.stats.work);
        self.batch.as_ref().map_or(local,|b|local.min(b.work.load(Ordering::Relaxed)))
    }
    // Detached search trials reserve their complete bounded allowance
    // before running, then refund the unused part. They must not
    // independently charge the shared ledger a second time.
    fn reserve_phase_trial(&self,allowance:usize)->usize{
        self.batch.as_ref().map_or(allowance,|b|
            PhaseBatchLedger::reserve_up_to(&b.work,allowance))
    }
    fn settle_phase_trial(&mut self,allowance:usize,charged:usize)->Result<(),Gf2Error>{
        if charged>allowance{return Err(Gf2Error::NonIntegral);}
        if let Some(batch)=&self.batch{
            batch.work.fetch_add(allowance-charged,Ordering::Relaxed);
            self.stats.work=self.stats.work.checked_add(charged).ok_or(Gf2Error::StateBudget)?;
            if self.stats.work>self.budget.work{return Err(Gf2Error::StateBudget);}
            Ok(())
        }else{self.work(charged)}
    }
    fn interface(&mut self,degree:usize)->Result<(),Gf2Error>{
        let states=1usize<<degree;
        self.stats.interface_states=self.stats.interface_states.checked_add(states)
            .ok_or(Gf2Error::StateBudget)?;
        if self.stats.interface_states>self.budget.interface_states{
            return Err(Gf2Error::StateBudget);
        }
        self.stats.maximum_interface_rank=self.stats.maximum_interface_rank.max(degree);
        self.work(16+8*states)
    }
}

/// A distinct set of linear forms of rank k maps onto all 2^k bit
/// patterns, each with multiplicity 2^(width-k). The certificate is
/// ordinary exact echelon elimination, with packed scans charged
/// before each pivot lookup or XOR.
fn independent_transfer_forms(width:usize,forms:&[&BitVector],m:&mut TransferMeter)
    ->Result<bool,Gf2Error>
{
    let words=(width/64+usize::from(width%64!=0)).max(1);
    let mut pivots=BTreeMap::<usize,BitVector>::new();
    for &form in forms{
        m.work(words)?;
        let mut row=(*form).clone();
        loop{
            m.work(words)?;
            let Some(p)=row.highest()else{return Ok(false);};
            if let Some(old)=pivots.get(&p){
                m.work(words)?;
                row.xor_assign(old)?;
            }else{
                pivots.insert(p,row);
                break;
            }
        }
    }
    Ok(pivots.len()==forms.len())
}

// Every scope is sorted and unique. Its bit positions are the
// order of that scope, including for newly generated messages.
type TransferScope=Vec<usize>;

/// Exact gcd normalization of two rows. All nonzero rows of a
/// nonnegative integer rank-one matrix have the same primitive
/// integer direction. The row gcds are therefore the unary weights,
/// with no fractional coefficients or unchecked cross-products.
fn transfer_gcd(mut a:u128,mut b:u128,m:&mut TransferMeter)->Result<u128,Gf2Error>{
    while b!=0{
        m.work(1)?;
        (a,b)=(b,a%b);
    }
    Ok(a)
}

type TransferFactor=(TransferScope,Vec<TransferNatural>);

/// Return only strictly smaller scopes. Equality of Above entries
/// certifies equality in the exact overflow-class semiring, not
/// equality of their unknown integer magnitudes. That semiring
/// preserves all representable final answers and overflow status.
/// Multiplicative splitting requires exact integer entries.
fn reduce_transfer_factor(scope:&TransferScope,table:&[TransferNatural],m:&mut TransferMeter)
    ->Result<Option<Vec<TransferFactor>>,Gf2Error>
{
    if scope.is_empty(){return Ok(None);}
    if let Some(stats)=&mut m.reduction{stats.inspected_tables+=1;}
    for bit in 0..scope.len(){
        m.work(table.len())?;
        let half=1usize<<bit;
        let mut rest=scope.clone();
        let variable=rest.remove(bit);
        let row:Vec<_>=(0..table.len()).filter(|&i|i&half==0)
            .map(|i|(table[i],table[i|half])).collect();
        if row.iter().all(|(a,b)|a==b){
            if let Some(stats)=&mut m.reduction{
                stats.removed_coordinates+=1;
                if rest.is_empty(){stats.collapsed_constants+=1;}
            }
            return Ok(Some(vec![(rest,row.iter().map(|(a,_)|*a).collect())]));
        }
        if rest.is_empty()||row.iter().any(|(a,b)|
            matches!(a,TransferNatural::Above)||matches!(b,TransferNatural::Above)){
            continue;
        }
        let mut gcd=[0u128;2];
        for &(a,b) in &row{
            gcd[0]=transfer_gcd(gcd[0],a.value()?,m)?;
            gcd[1]=transfer_gcd(gcd[1],b.value()?,m)?;
        }
        // The zero-zero case was handled by the invariance check.
        let reference=usize::from(gcd[0]==0);
        if gcd[reference]==0{return Err(Gf2Error::NonIntegral);}
        let mut primitive=Vec::with_capacity(row.len());
        let mut separable=true;
        for &(a,b) in &row{
            let values=[a.value()?,b.value()?];
            m.work(3)?;
            let normalized=values[reference]/gcd[reference];
            for i in 0..2{
                if gcd[i]!=0&&values[i]/gcd[i]!=normalized{
                    separable=false;break;
                }
            }
            if !separable{break;}
            primitive.push(TransferNatural::Exact(normalized));
        }
        if separable{
            if let Some(stats)=&mut m.reduction{stats.separable_splits+=1;}
            return Ok(Some(vec![
                (vec![variable],gcd.into_iter().map(TransferNatural::Exact).collect()),
                (rest,primitive),
            ]));
        }
    }
    Ok(None)
}

/// Bounds for optional value-dependent, invertible GF(2) shears.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct AffineTransferOptions{
    pub trials:usize,
    pub rewrites:usize,
    /// Total charged search work across the entire contraction.
    pub work:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct AffineTransferStats{
    pub attempted_trials:usize,
    pub accepted_rewrites:usize,
    pub transformed_factors:usize,
    pub removed_incidences:usize,
    pub planning_work:usize,
}

struct AffineTransferSearch{
    options:AffineTransferOptions,
    stats:AffineTransferStats,
}

struct AffineRewrite{
    old:Vec<TransferScope>,
    new:Vec<TransferFactor>,
    removed:usize,
}

/// Drop invariant coordinate axes from a small table by projection,
/// not summation. The independent variables remain live globally.
/// Tables have at most four input axes here (sixteen entries).
fn strip_shear_axes(mut scope:TransferScope,mut table:Vec<TransferNatural>,m:&mut TransferMeter)
    ->Result<TransferFactor,Gf2Error>
{
    let mut bit=0;
    while bit<scope.len(){
        let mask=1usize<<bit;
        m.work(table.len())?;
        if (0..table.len()).all(|i|table[i]==table[i^mask]){
            scope.remove(bit);
            table=table.into_iter().enumerate()
                .filter_map(|(i,w)|(i&mask==0).then_some(w)).collect();
        }else{bit+=1;}
    }
    Ok((scope,table))
}

/// Invertible shear in the current free coordinate system:
/// old x_p=y_p, old x_i=y_i XOR y_p for i in direction except p.
/// Toggling new y_p translates old x by the selected direction.
/// Every affected factor is pulled back exactly, including factors
/// other than the one in which the translation was discovered.
/// Equality of Above values is valid in the overflow-class semiring.
fn shear_transfer_factor(scope:&TransferScope,table:&[TransferNatural],pivot:usize,
    toggled:&[usize],m:&mut TransferMeter)->Result<TransferFactor,Gf2Error>
{
    if !scope.iter().any(|v|toggled.binary_search(v).is_ok()){
        return Err(Gf2Error::NonIntegral);
    }
    let mut expanded=scope.clone();
    if let Err(i)=expanded.binary_search(&pivot){expanded.insert(i,pivot);}
    if expanded.len()>4{return Err(Gf2Error::NonIntegral);}
    let pivot_bit=expanded.binary_search(&pivot).map_err(|_|Gf2Error::NonIntegral)?;
    let positions=scope.iter().map(|v|{
        Ok((expanded.binary_search(v).map_err(|_|Gf2Error::NonIntegral)?,
            toggled.binary_search(v).is_ok()))
    }).collect::<Result<Vec<_>,Gf2Error>>()?;
    let states=1usize<<expanded.len();
    m.work(states*(positions.len()+1))?;
    let mut transformed=Vec::with_capacity(states);
    for y in 0..states{
        let yp=(y>>pivot_bit)&1;
        let mut x=0usize;
        for (i,&(p,flip)) in positions.iter().enumerate(){
            let bit=((y>>p)&1)^(if flip{yp}else{0});
            x|=bit<<i;
        }
        transformed.push(table[x]);
    }
    strip_shear_axes(expanded,transformed,m)
}

/// Bounds for discovery of the common factorwise translation
/// stabilizer. Checks may occur initially and after a generated
/// multi-coordinate message. Search is charged across the contraction.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct GlobalTransferOptions{
    pub checks:usize,
    pub work:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct GlobalTransferStats{
    pub checks:usize,
    pub quotients:usize,
    pub removed_dimensions:usize,
    pub transformed_factors:usize,
    pub planning_work:usize,
}

struct GlobalTransferSearch{
    options:GlobalTransferOptions,
    stats:GlobalTransferStats,
    product:Option<ProductSymmetrySearch>,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ProductSymmetryOptions{
    /// Distinct small union scopes examined across the contraction.
    pub trials:usize,
    pub rewrites:usize,
    pub work:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ProductSymmetryStats{
    pub attempted_groups:usize,
    pub accepted_groups:usize,
    pub consumed_factors:usize,
    /// Sum of LOCAL rank gains; not the global nullity.
    pub local_rank_gain:usize,
    pub planning_work:usize,
    /// Largest union examined, including rejected groups.
    pub maximum_group_width:usize,
    pub wide_groups:usize,
    pub split_products:usize,
}

struct ProductSymmetrySearch{
    options:ProductSymmetryOptions,
    stats:ProductSymmetryStats,
    max_group_width:usize,
}

struct ProductRewrite{
    old:Vec<TransferScope>,
    new:Vec<TransferFactor>,
    gain:usize,
    width:usize,
}

const MAX_PRODUCT_GROUP_WIDTH:usize=6;

/// Compute a basis of the annihilator of the translation stabilizer
/// of one table. Live factors have arity at most three; temporary
/// product groups may have up to six. For every admitted
/// character mask c and every stabilizer t, c dot t = 0.
/// The span is built exactly by enumeration in the small local space.
/// Finally verify that the table is constant on every resulting fibre.
/// Equality is equality in the overflow-class semiring.
fn transfer_characters(table:&[TransferNatural],m:&mut TransferMeter)
    ->Result<(Vec<usize>,Vec<TransferNatural>),Gf2Error>
{
    if table.is_empty()||!table.len().is_power_of_two()
        ||table.len()>1usize<<MAX_PRODUCT_GROUP_WIDTH{
        return Err(Gf2Error::NonIntegral);
    }
    let mut stabilizer=Vec::new();
    for t in 0..table.len(){
        m.work(table.len())?;
        if (0..table.len()).all(|x|table[x]==table[x^t]){stabilizer.push(t);}
    }
    let mut masks=Vec::new();
    let mut span=vec![0usize];
    for c in 1..table.len(){
        m.work(stabilizer.len()+span.len())?;
        if span.contains(&c)||stabilizer.iter().any(|&t|(c&t).count_ones()&1!=0){
            continue;
        }
        let additions:Vec<_>=span.iter().map(|&x|x^c).collect();
        span.extend(additions);
        masks.push(c);
    }
    if span.len()*stabilizer.len()!=table.len(){return Err(Gf2Error::NonIntegral);}
    let mut values=vec![None;1usize<<masks.len()];
    for (x,&value) in table.iter().enumerate(){
        m.work(1+masks.len())?;
        let key=masks.iter().enumerate().fold(0usize,|key,(i,&c)|
            key|((((x&c).count_ones()&1) as usize)<<i));
        match values[key]{
            Some(old) if old!=value=>return Err(Gf2Error::NonIntegral),
            Some(_)=>{},
            None=>values[key]=Some(value),
        }
    }
    let values=values.into_iter().collect::<Option<Vec<_>>>().ok_or(Gf2Error::NonIntegral)?;
    Ok((masks,values))
}

/// Substitute sparse basis expressions into a small overflow-class
/// table. No table larger than eight entries is materialized.
fn quotient_transfer_table(local:&[usize],table:&[TransferNatural],expressions:&[Vec<usize>],
    m:&mut TransferMeter)->Result<Option<TransferFactor>,Gf2Error>
{
    let mut scope=Vec::<usize>::new();
    for &id in local{
        let row=expressions.get(id).ok_or(Gf2Error::NonIntegral)?;
        m.work(row.len())?;
        for &v in row{
            if let Err(p)=scope.binary_search(&v){
                if scope.len()==3{return Ok(None);}
                scope.insert(p,v);
            }
        }
    }
    let mut masks=Vec::with_capacity(local.len());
    for &id in local{
        let row=&expressions[id];
        m.work(row.len())?;
        let mut mask=0usize;
        for v in row{
            let bit=scope.binary_search(v).map_err(|_|Gf2Error::NonIntegral)?;
            mask|=1usize<<bit;
        }
        masks.push(mask);
    }
    let states=1usize<<scope.len();
    m.work(states*(masks.len()+1))?;
    let weights=(0..states).map(|x|{
        let index=masks.iter().enumerate().fold(0usize,|key,(i,&mask)|
            key|((((x&mask).count_ones()&1) as usize)<<i));
        table[index]
    }).collect();
    Ok(Some((scope,weights)))
}

/// Split a wide product into ordinary live factors only if an exact
/// integer outer-product certificate exists. For a partition A|B,
/// every row has its gcd as scalar and a common primitive direction.
/// This avoids overflow-prone cross-products and handles zero rows.
/// Above entries are not used in integer division certificates.
fn split_product_partition(scope:&TransferScope,table:&[TransferNatural],mask:usize,
    m:&mut TransferMeter)->Result<Option<(TransferFactor,TransferFactor)>,Gf2Error>
{
    let left:Vec<_>=(0..scope.len()).filter(|&i|mask>>i&1!=0).collect();
    let right:Vec<_>=(0..scope.len()).filter(|&i|mask>>i&1==0).collect();
    if left.is_empty()||right.is_empty(){return Err(Gf2Error::NonIntegral);}
    let mut rows=Vec::<Vec<u128>>::with_capacity(1usize<<left.len());
    let mut gcds=Vec::with_capacity(rows.capacity());
    let expand=|bits:usize,positions:&[usize]|positions.iter().enumerate()
        .fold(0usize,|x,(i,&p)|x|(((bits>>i)&1)<<p));
    for a in 0..1usize<<left.len(){
        let mut row=Vec::with_capacity(1usize<<right.len());
        let mut gcd=0u128;
        for b in 0..1usize<<right.len(){
            m.work(1+scope.len())?;
            let value=table[expand(a,&left)|expand(b,&right)];
            let TransferNatural::Exact(value)=value else{return Ok(None);};
            gcd=transfer_gcd(gcd,value,m)?;
            row.push(value);
        }
        gcds.push(gcd);
        rows.push(row);
    }
    let Some(reference)=gcds.iter().position(|&g|g!=0)else{
        // A zero table would already have lost every axis.
        return Err(Gf2Error::NonIntegral);
    };
    m.work(rows[reference].len())?;
    let primitive:Vec<_>=rows[reference].iter().map(|&v|v/gcds[reference]).collect();
    for (row,&gcd) in rows.iter().zip(&gcds){
        if gcd==0{continue;}
        for (&value,&expected) in row.iter().zip(&primitive){
            m.work(1)?;
            if value/gcd!=expected{return Ok(None);}
        }
    }
    let a=(left.iter().map(|&i|scope[i]).collect(),
        gcds.into_iter().map(TransferNatural::Exact).collect());
    let b=(right.iter().map(|&i|scope[i]).collect(),
        primitive.into_iter().map(TransferNatural::Exact).collect());
    Ok(Some((a,b)))
}

/// Factorize a temporary table recursively, with strictly shrinking
/// scopes. Keep only a complete certificate whose every output scope
/// fits the original three-coordinate storage contract. The first
/// exact partition with a complete admissible decomposition wins.
fn fit_product_factors(scope:TransferScope,table:Vec<TransferNatural>,m:&mut TransferMeter)
    ->Result<Option<Vec<TransferFactor>>,Gf2Error>
{
    let (scope,table)=strip_shear_axes(scope,table,m)?;
    if scope.len()<=3{return Ok(Some(vec![(scope,table)]));}
    if scope.len()>MAX_PRODUCT_GROUP_WIDTH{return Err(Gf2Error::NonIntegral);}
    let full=(1usize<<scope.len())-1;
    // Include bit zero in the first part to avoid testing both
    // orientations. Neither part can equal the complete scope.
    for mask in 1..full{
        m.work(1)?;
        if mask&1==0{continue;}
        let Some((a,b))=split_product_partition(&scope,&table,mask,m)?
            else{continue;};
        let Some(mut left)=fit_product_factors(a.0,a.1,m)?else{continue;};
        let Some(right)=fit_product_factors(b.0,b.1,m)?else{continue;};
        left.extend(right);
        return Ok(Some(left));
    }
    Ok(None)
}

fn transfer_free_multiplier(dimensions:usize)->TransferNatural{
    if dimensions>=128{TransferNatural::Above}
    else{TransferNatural::Exact(1u128<<dimensions)}
}

struct TransferGraph{
    incident:Vec<BTreeSet<TransferScope>>,
    // Counts of live factors containing each pair of coordinates.
    // Updating these counts avoids rescanning a high-degree hub
    // every time one of its leaf factors is eliminated.
    neighbors:Vec<BTreeMap<usize,usize>>,
    factors:BTreeMap<TransferScope,Vec<TransferNatural>>,
    scalar:TransferNatural,
}
impl TransferGraph{
    fn new(rank:usize)->Self{
        Self{incident:vec![BTreeSet::new();rank],neighbors:vec![BTreeMap::new();rank],
            factors:BTreeMap::new(),scalar:TransferNatural::ONE}
    }
    fn insert(&mut self,scope:TransferScope,table:Vec<TransferNatural>,
        m:&mut TransferMeter)->Result<bool,Gf2Error>
    {
        if m.reduction.is_none(){return self.insert_raw(scope,table,m);}
        // Process a bounded local rewrite stack. Fusions retain the
        // current scope; every split strictly decreases child arity.
        // No reduction introduces a coordinate outside the original
        // scope, so the existing local ready-queue repair is valid.
        let mut pending=vec![(scope,table)];
        let mut inserted=false;
        while let Some((scope,mut table))=pending.pop(){
            if scope.len()>3||scope.windows(2).any(|p|p[0]>=p[1])
                ||table.len()!=1usize<<scope.len()
                ||scope.iter().any(|&i|i>=self.incident.len()){
                return Err(Gf2Error::NonIntegral);
            }
            if self.factors.contains_key(&scope){
                let previous=self.remove(&scope,m)?;
                m.work(table.len())?;
                for (a,b) in table.iter_mut().zip(previous){*a=a.mul(b);}
                if scope.len()>=2{m.stats.fused_edges+=1;}
            }
            if let Some(parts)=reduce_transfer_factor(&scope,&table,m)?{
                pending.extend(parts);
            }else{
                let multi=scope.len()>=2;
                if self.insert_raw(scope,table,m)?&&multi{inserted=true;}
            }
        }
        Ok(inserted)
    }

    fn insert_raw(&mut self,scope:TransferScope,table:Vec<TransferNatural>,
        m:&mut TransferMeter)->Result<bool,Gf2Error>
    {
        if scope.len()>3||scope.windows(2).any(|p|p[0]>=p[1])
            ||table.len()!=1usize<<scope.len()
            ||scope.iter().any(|&i|i>=self.incident.len()){
            return Err(Gf2Error::NonIntegral);
        }
        m.work(table.len()+scope.len()*(scope.len()+1))?;
        if scope.is_empty(){
            self.scalar=self.scalar.mul(table[0]);return Ok(false);
        }
        if let Some(old)=self.factors.get_mut(&scope){
            for (x,y) in old.iter_mut().zip(table){*x=x.mul(y);}
            if scope.len()>=2{m.stats.fused_edges+=1;}
            return Ok(false);
        }
        for &i in &scope{
            if !self.incident[i].insert(scope.clone()){return Err(Gf2Error::NonIntegral);}
            for &j in &scope{
                if i==j{continue;}
                let count=self.neighbors[i].entry(j).or_default();
                *count=count.checked_add(1).ok_or(Gf2Error::StateBudget)?;
            }
        }
        self.factors.insert(scope,table);
        Ok(true)
    }
    fn remove(&mut self,scope:&TransferScope,m:&mut TransferMeter)
        ->Result<Vec<TransferNatural>,Gf2Error>
    {
        m.work(scope.len()*(scope.len()+1))?;
        let table=self.factors.remove(scope).ok_or(Gf2Error::NonIntegral)?;
        for &i in scope{
            if !self.incident[i].remove(scope){return Err(Gf2Error::NonIntegral);}
            for &j in scope{
                if i==j{continue;}
                let count=self.neighbors[i].get_mut(&j).ok_or(Gf2Error::NonIntegral)?;
                *count=count.checked_sub(1).ok_or(Gf2Error::NonIntegral)?;
                if *count==0{self.neighbors[i].remove(&j);}
            }
        }
        Ok(table)
    }

    /// Eliminate exactly one certified bounded bucket. The joint bag
    /// order is [x, sorted boundary]; the boundary assignment indexes
    /// the output table directly. Local factors are projected into
    /// this bag rather than constructing its materialized join.
    fn eliminate_one(&mut self,x:usize,boundary:&[usize],m:&mut TransferMeter)
        ->Result<Vec<TransferNatural>,Gf2Error>
    {
        let states=1usize<<boundary.len();
        let scopes:Vec<_>=self.incident[x].iter().cloned().collect();
        let mut bucket=Vec::with_capacity(scopes.len());
        for scope in scopes{
            let table=self.remove(&scope,m)?;
            let mut positions=Vec::with_capacity(scope.len());
            for v in scope{
                let p=if v==x{0}else{
                    boundary.binary_search(&v).map_err(|_|Gf2Error::NonIntegral)?+1
                };
                positions.push(p);
            }
            // Charge local projection and multiplication for every
            // joint assignment, even if a zero later short-circuits it.
            m.work(2*states*(positions.len()+1))?;
            bucket.push((positions,table));
        }
        let mut out=vec![TransferNatural::ZERO;states];
        for (z,value) in out.iter_mut().enumerate(){
            for bit in 0..2{
                let joint=2*z+bit;
                let mut product=TransferNatural::ONE;
                for (positions,table) in &bucket{
                    let index=positions.iter().enumerate().fold(0usize,|index,(i,&p)|
                        index|(((joint>>p)&1)<<i));
                    product=product.mul(table[index]);
                    if product==TransferNatural::ZERO{break;}
                }
                *value=value.add(product);
            }
        }
        Ok(out)
    }
    /// Scan only factors in the live graph. A candidate is detached
    /// until all affected scopes have passed their exact pullback and
    /// the total incidence count strictly decreases. This objective
    /// guarantees termination of accepted rewrites even without a
    /// search limit. It does not certify globally optimal treewidth.
    fn find_affine_rewrite(&self,search:&mut AffineTransferSearch,m:&mut TransferMeter)
        ->Result<Option<AffineRewrite>,Gf2Error>
    {
        for (scope,table) in &self.factors{
            m.work(1)?;
            if scope.len()<2{continue;}
            for direction in 1usize..table.len(){
                if direction.count_ones()<2{continue;}
                m.work(table.len())?;
                if !(0..table.len()).all(|x|table[x]==table[x^direction]){continue;}
                let support:Vec<_>=scope.iter().enumerate().filter_map(|(i,&v)|
                    (direction>>i&1!=0).then_some(v)).collect();
                for &pivot in &support{
                    if search.stats.attempted_trials>=search.options.trials{return Ok(None);}
                    search.stats.attempted_trials+=1;
                    let toggled:Vec<_>=support.iter().copied().filter(|&v|v!=pivot).collect();
                    let mut affected=BTreeSet::<TransferScope>::new();
                    for &v in &toggled{
                        for incident in &self.incident[v]{
                            m.work(1+incident.len())?;
                            affected.insert(incident.clone());
                        }
                    }
                    let mut before=0usize;
                    let mut after=0usize;
                    let mut rewritten=Vec::with_capacity(affected.len());
                    let mut fits=true;
                    for old in &affected{
                        let source=self.factors.get(old).ok_or(Gf2Error::NonIntegral)?;
                        let new=shear_transfer_factor(old,source,pivot,&toggled,m)?;
                        if new.0.len()>3{fits=false;break;}
                        before=before.checked_add(old.len()).ok_or(Gf2Error::StateBudget)?;
                        after=after.checked_add(new.0.len()).ok_or(Gf2Error::StateBudget)?;
                        rewritten.push(new);
                    }
                    if fits&&after<before{
                        return Ok(Some(AffineRewrite{old:affected.into_iter().collect(),
                            new:rewritten,removed:before-after}));
                    }
                }
            }
        }
        Ok(None)
    }

    fn try_affine_rewrite(&mut self,m:&mut TransferMeter)->Result<bool,Gf2Error>{
        let Some(mut search)=m.symmetry.take()else{return Ok(false);};
        let allowance=search.options.work.saturating_sub(search.stats.planning_work)
            .min(m.budget.work.saturating_sub(m.stats.work)/3);
        if allowance==0||search.stats.accepted_rewrites>=search.options.rewrites
            ||search.stats.attempted_trials>=search.options.trials{
            m.symmetry=Some(search);return Ok(false);
        }
        let mut trial=TransferMeter{batch:None,
            budget:PairwiseTransferBudget{work:allowance,..m.budget},
            stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None,
        };
        let candidate=self.find_affine_rewrite(&mut search,&mut trial);
        let charged=trial.stats.work.min(allowance);
        search.stats.planning_work=search.stats.planning_work.checked_add(charged)
            .ok_or(Gf2Error::StateBudget)?;
        m.work(charged)?;
        let candidate=match candidate{
            Ok(candidate)=>candidate,
            Err(Gf2Error::StateBudget)=>None,
            Err(e)=>return Err(e),
        };
        let accepted=if let Some(candidate)=candidate{
            // The complete coordinate change is validated before any
            // graph mutation. Any subsequent budget failure abandons
            // the entire local contraction without publishing a value.
            for old in &candidate.old{self.remove(old,m)?;}
            for (scope,table) in candidate.new{self.insert(scope,table,m)?;}
            search.stats.accepted_rewrites+=1;
            search.stats.transformed_factors=search.stats.transformed_factors
                .checked_add(candidate.old.len()).ok_or(Gf2Error::StateBudget)?;
            search.stats.removed_incidences=search.stats.removed_incidences
                .checked_add(candidate.removed).ok_or(Gf2Error::StateBudget)?;
            true
        }else{false};
        m.symmetry=Some(search);
        Ok(accepted)
    }

    /// Evaluate the product of every live factor whose scope is a
    /// subset of this small union. A triangle therefore admits all
    /// three edges at once, not just a pair. The joint input character
    /// rank is computed in the union coordinates, and the product's
    /// character rank is determined by its verified translation
    /// stabilizer. Strict rank gain proves a new joint symmetry.
    fn product_group(&self,scope:&TransferScope,m:&mut TransferMeter)
        ->Result<Option<ProductRewrite>,Gf2Error>
    {
        if scope.is_empty()||scope.len()>MAX_PRODUCT_GROUP_WIDTH{
            return Err(Gf2Error::NonIntegral);
        }
        let states=1usize<<scope.len();
        m.work(states)?;
        let mut keys=Vec::new();
        let mut product=vec![TransferNatural::ONE;states];
        let mut span=vec![0usize];
        for subset in 1..states{
            m.work(1)?;
            // No live factor can have more than three coordinates.
            if subset.count_ones()>3{continue;}
            m.work(scope.len())?;
            let key:Vec<_>=scope.iter().enumerate().filter_map(|(i,&v)|
                (subset>>i&1!=0).then_some(v)).collect();
            let Some(table)=self.factors.get(&key)else{continue;};
            let positions:Vec<_>=(0..scope.len()).filter(|&i|subset>>i&1!=0).collect();
            let (masks,_)=transfer_characters(table,m)?;
            for mask in masks{
                m.work(positions.len()+span.len())?;
                let lifted=positions.iter().enumerate().fold(0usize,|x,(i,&p)|
                    x|(((mask>>i)&1)<<p));
                if !span.contains(&lifted){
                    let additional:Vec<_>=span.iter().map(|&x|x^lifted).collect();
                    span.extend(additional);
                }
            }
            m.work(states*(positions.len()+1))?;
            for (x,value) in product.iter_mut().enumerate(){
                let index=positions.iter().enumerate().fold(0usize,|a,(i,&p)|
                    a|(((x>>p)&1)<<i));
                *value=value.mul(table[index]);
            }
            keys.push(key);
        }
        if keys.len()<2{return Ok(None);}
        let (characters,_)=transfer_characters(&product,m)?;
        let before=span.len().trailing_zeros() as usize;
        let after=characters.len();
        if after>before{return Err(Gf2Error::NonIntegral);}
        if after==before{return Ok(None);}
        let Some(new)=fit_product_factors(scope.clone(),product,m)?else{return Ok(None);};
        // Non-axis translations in admitted small factors can be
        // removed by the global character quotient. Do not create
        // primal edges that were absent before the rewrite.
        for (reduced,_) in &new{
            for (i,&a) in reduced.iter().enumerate(){
                for &b in &reduced[i+1..]{
                    m.work(1)?;
                    if !self.neighbors[a].contains_key(&b){return Ok(None);}
                }
            }
        }
        Ok(Some(ProductRewrite{old:keys,new,gain:before-after,width:scope.len()}))
    }

    /// Explore connected unions. Strictly increasing union size
    /// bounds recursion depth by six. Seen unions and the trial
    /// allowance are shared by all seeds in this search. An extension
    /// can introduce a third or later factor, allowing cycles longer
    /// than a triangle to be examined as one exact local product.
    fn visit_product_union(&self,union:TransferScope,search:&mut ProductSymmetrySearch,
        seen:&mut BTreeSet<TransferScope>,m:&mut TransferMeter)
        ->Result<Option<ProductRewrite>,Gf2Error>
    {
        if union.len()>search.max_group_width||seen.contains(&union)
            ||search.stats.attempted_groups>=search.options.trials{
            return Ok(None);
        }
        m.work(1+union.len())?;
        seen.insert(union.clone());
        search.stats.attempted_groups+=1;
        search.stats.maximum_group_width=search.stats.maximum_group_width.max(union.len());
        if let Some(rewrite)=self.product_group(&union,m)?{return Ok(Some(rewrite));}
        if union.len()>=search.max_group_width{return Ok(None);}
        for &v in &union{
            for incident in &self.incident[v]{
                if search.stats.attempted_groups>=search.options.trials{return Ok(None);}
                m.work(1+union.len()+incident.len())?;
                let mut next=union.clone();
                for &x in incident{
                    if let Err(p)=next.binary_search(&x){next.insert(p,x);}
                }
                if next.len()>union.len()&&next.len()<=search.max_group_width{
                    if let Some(r)=self.visit_product_union(next,search,seen,m)?{
                        return Ok(Some(r));
                    }
                }
            }
        }
        Ok(None)
    }

    fn find_product_rewrite(&self,search:&mut ProductSymmetrySearch,m:&mut TransferMeter)
        ->Result<Option<ProductRewrite>,Gf2Error>
    {
        // Keep the original cheap small-union pass first. Wider
        // searches run only if no smaller group was accepted.
        let mut seen=BTreeSet::<TransferScope>::new();
        for left in self.factors.keys(){
            m.work(1)?;
            for &v in left{
                for right in &self.incident[v]{
                    m.work(1+left.len()+right.len())?;
                    if right<=left{continue;}
                    let mut union=left.clone();
                    for &x in right{
                        if let Err(p)=union.binary_search(&x){union.insert(p,x);}
                    }
                    if union.len()>3||seen.contains(&union){continue;}
                    if search.stats.attempted_groups>=search.options.trials{return Ok(None);}
                    m.work(union.len())?;
                    seen.insert(union.clone());
                    search.stats.attempted_groups+=1;
                    search.stats.maximum_group_width=search.stats.maximum_group_width.max(union.len());
                    if let Some(rewrite)=self.product_group(&union,m)?{return Ok(Some(rewrite));}
                }
            }
        }
        if search.max_group_width<=3{return Ok(None);}
        // Small unions have already been evaluated. Walk from each
        // connected seed, including previously seen small unions,
        // but never repeat their product evaluations. The expanded
        // set tracks discovery separately from the first-pass set.
        let mut expanded=BTreeSet::<TransferScope>::new();
        for left in self.factors.keys(){
            m.work(1)?;
            for &v in left{
                for right in &self.incident[v]{
                    if search.stats.attempted_groups>=search.options.trials{return Ok(None);}
                    m.work(1+left.len()+right.len())?;
                    if right<=left{continue;}
                    let mut union=left.clone();
                    for &x in right{
                        if let Err(p)=union.binary_search(&x){union.insert(p,x);}
                    }
                    if union.len()>search.max_group_width||!expanded.insert(union.clone()){
                        continue;
                    }
                    if union.len()>3{
                        if let Some(r)=self.visit_product_union(union,search,&mut seen,m)?{
                            return Ok(Some(r));
                        }
                    }else{
                        // Extend a small seed by at least one new
                        // coordinate. Any extension from a union of
                        // size two that still has size three is an
                        // already-tested small seed; its own turn
                        // will extend it in this pass.
                        for &u in &union{
                            for incident in &self.incident[u]{
                                if search.stats.attempted_groups>=search.options.trials{return Ok(None);}
                                m.work(1+union.len()+incident.len())?;
                                let mut next=union.clone();
                                for &x in incident{
                                    if let Err(p)=next.binary_search(&x){next.insert(p,x);}
                                }
                                if next.len()>3&&next.len()<=search.max_group_width{
                                    if let Some(r)=self.visit_product_union(next,search,&mut seen,m)?{
                                        return Ok(Some(r));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn product_enabled(m:&TransferMeter)->bool{
        m.global.as_ref().is_some_and(|g|g.product.is_some())
    }

    fn try_product_rewrite(&mut self,m:&mut TransferMeter)->Result<bool,Gf2Error>{
        let Some(mut global)=m.global.take()else{return Ok(false);};
        let Some(mut search)=global.product.take()else{
            m.global=Some(global);return Ok(false);
        };
        let allowance=search.options.work.saturating_sub(search.stats.planning_work)
            .min(m.budget.work.saturating_sub(m.stats.work)/3);
        if allowance==0||search.stats.accepted_groups>=search.options.rewrites
            ||search.stats.attempted_groups>=search.options.trials{
            global.product=Some(search);m.global=Some(global);return Ok(false);
        }
        let mut trial=TransferMeter{batch:None,
            budget:PairwiseTransferBudget{work:allowance,..m.budget},
            stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None,
        };
        let candidate=self.find_product_rewrite(&mut search,&mut trial);
        let charged=trial.stats.work.min(allowance);
        search.stats.planning_work=search.stats.planning_work.checked_add(charged)
            .ok_or(Gf2Error::StateBudget)?;
        m.work(charged)?;
        let accepted=match candidate{
            Ok(Some(rewrite))=>{
                for scope in &rewrite.old{self.remove(scope,m)?;}
                if rewrite.width>3{search.stats.wide_groups+=1;}
                if rewrite.new.len()>1{search.stats.split_products+=1;}
                for (scope,table) in rewrite.new{self.insert(scope,table,m)?;}
                search.stats.accepted_groups+=1;
                search.stats.consumed_factors=search.stats.consumed_factors
                    .checked_add(rewrite.old.len()).ok_or(Gf2Error::StateBudget)?;
                search.stats.local_rank_gain=search.stats.local_rank_gain
                    .checked_add(rewrite.gain).ok_or(Gf2Error::StateBudget)?;
                true
            }
            Ok(None)|Err(Gf2Error::StateBudget)=>false,
            Err(e)=>return Err(e),
        };
        global.product=Some(search);
        m.global=Some(global);
        Ok(accepted)
    }

    /// For local factor f_i on scope S_i, let C_i be the lifted
    /// annihilator of its translation stabilizer. The common
    /// factorwise stabilizer is (span_i C_i)^perp. If r is the rank
    /// of that span on the d live independent coordinates, every
    /// assignment of r basis-form values has exactly 2^(d-r)
    /// preimages. Pull back every table and apply this multiplicity
    /// once. This need not find extra symmetries of the product that
    /// do not preserve its factors individually.
    fn global_quotient(&self,live:usize,m:&mut TransferMeter)
        ->Result<Option<(Self,usize)>,Gf2Error>
    {
        let width=self.incident.len();
        let words=(width/64+usize::from(width%64!=0)).max(1);
        let mut ids=BTreeMap::<BitVector,usize>::new();
        let mut forms=Vec::<BitVector>::new();
        let mut frequencies=Vec::<usize>::new();
        let mut factors=Vec::<(Vec<usize>,Vec<TransferNatural>)>::new();
        m.work(self.factors.len())?;
        for (scope,table) in &self.factors{
            let (masks,values)=transfer_characters(table,m)?;
            let mut local=Vec::with_capacity(masks.len());
            for mask in masks{
                m.work(words+scope.len())?;
                let coordinates:Vec<_>=scope.iter().enumerate().filter_map(|(i,&v)|
                    (mask>>i&1!=0).then_some(v)).collect();
                let form=BitVector::from_indices(width,&coordinates)?;
                let id=if let Some(&id)=ids.get(&form){id}else{
                    if forms.len()>=m.budget.max_forms{return Ok(None);}
                    m.work(words)?;
                    let id=forms.len();
                    forms.push(form.clone());
                    ids.insert(form,id);frequencies.push(0);id
                };
                frequencies[id]=frequencies[id].checked_add(1).ok_or(Gf2Error::StateBudget)?;
                local.push(id);
            }
            factors.push((local,values));
        }
        let refs:Vec<_>=forms.iter().collect();
        let (rank,expressions)=sparse_transfer_basis(width,&refs,&frequencies,m)?;
        if rank>live{return Err(Gf2Error::NonIntegral);}
        if rank==live{return Ok(None);}
        let free=live-rank;
        m.work(rank)?;
        let mut graph=Self::new(rank);
        graph.scalar=self.scalar.mul(transfer_free_multiplier(free));
        for (local,table) in factors{
            let Some((scope,weights))=quotient_transfer_table(&local,&table,&expressions,m)?
                else{return Ok(None);};
            graph.insert_raw(scope,weights,m)?;
        }
        Ok(Some((graph,free)))
    }

    fn try_global_quotient(&mut self,live:usize,m:&mut TransferMeter)->Result<bool,Gf2Error>{
        let Some(mut search)=m.global.take()else{return Ok(false);};
        let allowance=search.options.work.saturating_sub(search.stats.planning_work)
            .min(m.budget.work.saturating_sub(m.stats.work)/2);
        if allowance==0||search.stats.checks>=search.options.checks||live==0{
            m.global=Some(search);return Ok(false);
        }
        search.stats.checks+=1;
        let mut trial=TransferMeter{batch:None,
            budget:PairwiseTransferBudget{work:allowance,..m.budget},
            stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None,
        };
        let candidate=self.global_quotient(live,&mut trial);
        let charged=trial.stats.work.min(allowance);
        search.stats.planning_work=search.stats.planning_work.checked_add(charged)
            .ok_or(Gf2Error::StateBudget)?;
        m.work(charged)?;
        let accepted=match candidate{
            Ok(Some((graph,free)))=>{
                search.stats.quotients+=1;
                search.stats.removed_dimensions=search.stats.removed_dimensions.checked_add(free)
                    .ok_or(Gf2Error::StateBudget)?;
                search.stats.transformed_factors=search.stats.transformed_factors
                    .checked_add(self.factors.len()).ok_or(Gf2Error::StateBudget)?;
                m.stats.eliminated=m.stats.eliminated.checked_add(free).ok_or(Gf2Error::StateBudget)?;
                *self=graph;
                true
            }
            Ok(None)|Err(Gf2Error::StateBudget)=>false,
            Err(e)=>return Err(e),
        };
        m.global=Some(search);
        Ok(accepted)
    }

    fn eliminate(mut self,max_degree:usize,m:&mut TransferMeter)->Result<Option<u128>,Gf2Error>{
        let original_rank=self.incident.len();
        let mut rank=original_rank;
        let mut ready=BTreeSet::<(usize,usize)>::new();
        for (i,n) in self.neighbors.iter().enumerate(){
            if n.len()<=max_degree{ready.insert((n.len(),i));}
        }
        // Rebuild the ready queue only after an admitted coordinate
        // change. Elimination itself keeps its local repair.
        let track_eliminated=m.symmetry.is_some()||Self::product_enabled(m);
        let mut eliminated=if track_eliminated{vec![false;rank]}else{Vec::new()};
        let mut inspect_symmetry=m.symmetry.is_some();
        let mut inspect_global=m.global.is_some();
        let mut inspect_product=Self::product_enabled(m);
        loop{
            if inspect_product{
                inspect_product=false;
                if self.try_product_rewrite(m)?{
                    m.work(rank)?;
                    ready.clear();
                    for (i,n) in self.neighbors.iter().enumerate(){
                        if !eliminated[i]&&n.len()<=max_degree{ready.insert((n.len(),i));}
                    }
                    inspect_product=true;
                    inspect_global=m.global.is_some();
                    inspect_symmetry=m.symmetry.is_some();
                    continue;
                }
            }
            if inspect_global{
                inspect_global=false;
                let live=original_rank.checked_sub(m.stats.eliminated).ok_or(Gf2Error::NonIntegral)?;
                if self.try_global_quotient(live,m)?{
                    rank=self.incident.len();
                    m.work(rank)?;
                    ready.clear();
                    for (i,n) in self.neighbors.iter().enumerate(){
                        if n.len()<=max_degree{ready.insert((n.len(),i));}
                    }
                    if track_eliminated{eliminated=vec![false;rank];}
                    inspect_symmetry=m.symmetry.is_some();
                    inspect_product=Self::product_enabled(m);
                    continue;
                }
            }
            if inspect_symmetry&&self.try_affine_rewrite(m)?{
                m.work(rank)?;
                ready.clear();
                for (i,n) in self.neighbors.iter().enumerate(){
                    if !eliminated[i]&&n.len()<=max_degree{ready.insert((n.len(),i));}
                }
                // A successful rewrite may expose another symmetry.
                continue;
            }
            inspect_symmetry=false;
            let Some((degree,x))=ready.pop_first()else{break;};
            if self.neighbors[x].len()!=degree{return Err(Gf2Error::NonIntegral);}
            m.interface(degree)?;
            let boundary:Vec<_>=self.neighbors[x].keys().copied().collect();
            for &n in &boundary{ready.remove(&(self.neighbors[n].len(),n));}
            let table=self.eliminate_one(x,&boundary,m)?;
            if !self.incident[x].is_empty()||!self.neighbors[x].is_empty(){
                return Err(Gf2Error::NonIntegral);
            }
            // Only boundary vertices can have changed adjacency.
            // A new multi-coordinate message may introduce fill.
            let multi=boundary.len()>=2;
            if self.insert(boundary.clone(),table,m)?&&multi{m.stats.fill_edges+=1;}
            for n in boundary{
                if self.neighbors[n].len()<=max_degree{ready.insert((self.neighbors[n].len(),n));}
            }
            m.stats.eliminated+=1;
            if !eliminated.is_empty(){
                eliminated[x]=true;
                // New multi-axis messages can acquire translations
                // that were absent in every input factor.
                inspect_symmetry=degree>=2;
            }
            inspect_global=m.global.is_some()&&(degree>=2||(Self::product_enabled(m)&&degree>=1));
            inspect_product=Self::product_enabled(m)&&degree>=1;
        }
        if m.stats.eliminated!=original_rank{return Ok(None);}
        if !self.factors.is_empty(){return Err(Gf2Error::NonIntegral);}
        Ok(Some(self.scalar.value()?))
    }
}

/// Sum out a variable with at most two neighbors using the exact
/// local identity
/// H(a,b) = sum_{x=0,1} u(x) F(x,a) G(x,b).
/// A degree-one elimination sends a unary message; a degree-zero
/// elimination contributes a scalar. Parallel factors on an edge
/// multiply pointwise. Cycles reduce to a two-bit boundary, without
/// constructing a global truth table or a Fourier spectrum.
///
/// Returns None on unsupported local arity, dependent distinct forms
/// or an irreducible high-degree core. Shape errors, budget exhaustion
/// and a certified unrepresentable result are distinguished.
pub fn contract_pairwise(width:usize,blocks:&[DynamicWeight<'_>],budget:PairwiseTransferBudget)
    ->Result<Option<PairwiseTransferContraction>,Gf2Error>
{
    contract_transfer_impl(width,blocks,2,2,budget)
}

/// General binary hypergraph transfer with a certified elimination
/// order of interface rank at most three. The local input factors may
/// contain three distinct independent linear forms. Each eliminated
/// coordinate yields a message on at most eight boundary assignments;
/// at most sixteen joint assignments are evaluated per bucket.
/// Greedy minimum-degree failure is a decline, not a proof that no
/// admissible elimination order exists.
pub fn contract_bounded_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    max_interface_rank:usize,budget:PairwiseTransferBudget)
    ->Result<Option<PairwiseTransferContraction>,Gf2Error>
{
    if max_interface_rank>3{return Err(Gf2Error::InvalidShape);}
    contract_transfer_impl(width,blocks,3,max_interface_rank,budget)
}

fn contract_transfer_impl(width:usize,blocks:&[DynamicWeight<'_>],max_arity:usize,
    max_interface_rank:usize,budget:PairwiseTransferBudget)
    ->Result<Option<PairwiseTransferContraction>,Gf2Error>
{
    if blocks.len()>budget.max_factors{return Err(Gf2Error::StateBudget);}
    for b in blocks{
        if !(1..=3).contains(&b.forms.len())||b.weights.len()!=1usize<<b.forms.len()
            ||b.forms.iter().any(|f|f.width()!=width){
            return Err(Gf2Error::InvalidShape);
        }
    }
    let mut m=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
    let words=(width/64+usize::from(width%64!=0)).max(1);
    let mut ids=BTreeMap::<&BitVector,usize>::new();
    let mut forms=Vec::<&BitVector>::new();
    let mut tables=Vec::<(Vec<usize>,Vec<TransferNatural>)>::with_capacity(blocks.len());
    for block in blocks{
        let mut local=Vec::with_capacity(block.forms.len());
        let mut scope=Vec::with_capacity(max_arity);
        for form in block.forms{
            m.work(words)?;
            if form.is_zero(){local.push(None);continue;}
            let id=if let Some(&id)=ids.get(&form){id}else{
                if forms.len()>=budget.max_forms{return Err(Gf2Error::StateBudget);}
                let id=forms.len();
                forms.push(form);ids.insert(form,id);id
            };
            local.push(Some(id));
            if !scope.contains(&id){scope.push(id);}
        }
        if scope.len()>max_arity{return Ok(None);}
        scope.sort_unstable();
        let mut weights=Vec::with_capacity(1usize<<scope.len());
        for assignment in 0..1usize<<scope.len(){
            m.work(1+local.len())?;
            let mut index=0usize;
            for (bit,id) in local.iter().enumerate(){
                if let Some(id)=id{
                    let j=scope.binary_search(id).map_err(|_|Gf2Error::NonIntegral)?;
                    index|=((assignment>>j)&1)<<bit;
                }
            }
            weights.push(TransferNatural::Exact(block.weights[index]));
        }
        tables.push((scope,weights));
    }
    if forms.len()>width||!independent_transfer_forms(width,&forms,&mut m)?{
        return Ok(None);
    }
    let rank=forms.len();
    m.stats.rank=rank;
    m.work(rank)?;
    let mut graph=TransferGraph::new(rank);
    for (scope,weights) in tables{graph.insert(scope,weights,&mut m)?;}
    let Some(value)=graph.eliminate(max_interface_rank,&mut m)?else{return Ok(None);};
    let value=scale(value,width-rank)?;
    Ok(Some(PairwiseTransferContraction{value,stats:m.stats}))
}


/// A bounded change of linear coordinates followed by the same
/// low-width transfer kernel. Independent original forms are favored
/// by occurrence frequency, so commonly shared ports remain single
/// coordinates whenever possible. This is a deterministic heuristic,
/// not an optimal-basis or optimal-width claim.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct BasisTransferContraction{
    pub contraction:PairwiseTransferContraction,
    pub distinct_forms:usize,
    pub dependent_forms:usize,
    pub maximum_local_scope:usize,
}

// Both coordinate lists are sorted, duplicate-free basis indices.
// Symmetric difference is their exact sum over GF(2).
fn xor_transfer_coordinates(left:&mut Vec<usize>,right:&[usize],m:&mut TransferMeter)
    ->Result<(),Gf2Error>
{
    let capacity=left.len().checked_add(right.len()).ok_or(Gf2Error::StateBudget)?;
    m.work(capacity)?;
    let mut out=Vec::with_capacity(capacity);
    let (mut i,mut j)=(0,0);
    while i<left.len()&&j<right.len(){
        match left[i].cmp(&right[j]){
            std::cmp::Ordering::Less=>{out.push(left[i]);i+=1;}
            std::cmp::Ordering::Greater=>{out.push(right[j]);j+=1;}
            std::cmp::Ordering::Equal=>{i+=1;j+=1;}
        }
    }
    out.extend_from_slice(&left[i..]);
    out.extend_from_slice(&right[j..]);
    *left=out;
    Ok(())
}

/// Each pivot carries an exact expression in selected original
/// independent forms, not merely in its reduced echelon rows.
/// Invariant during reduction:
/// original = remaining_row XOR sum(selected_basis[coordinates]).
/// On independence, append the original to the basis; its reduced
/// pivot is represented by the previous coordinates plus that new
/// basis index. On dependence the remaining row is zero.
/// Consequently every output expression is certified by elimination.
fn sparse_transfer_basis(width:usize,forms:&[&BitVector],frequency:&[usize],
    m:&mut TransferMeter)->Result<(usize,Vec<Vec<usize>>),Gf2Error>
{
    if forms.len()!=frequency.len(){return Err(Gf2Error::NonIntegral);}
    let words=(width/64+usize::from(width%64!=0)).max(1);
    // Charge an explicit sorting-work proxy before ordering candidates.
    let log=usize::BITS as usize-(forms.len().max(1)).leading_zeros() as usize;
    m.work(forms.len().checked_mul(log+1).ok_or(Gf2Error::StateBudget)?)?;
    let mut order:Vec<_>=(0..forms.len()).collect();
    order.sort_unstable_by_key(|&i|(std::cmp::Reverse(frequency[i]),i));
    let mut pivots=BTreeMap::<usize,(BitVector,Vec<usize>)>::new();
    let mut expressions=vec![Vec::<usize>::new();forms.len()];
    let mut rank=0usize;
    for id in order{
        m.work(words)?;
        let mut row=(*forms[id]).clone();
        let mut coordinates=Vec::new();
        loop{
            m.work(words)?;
            let Some(p)=row.highest()else{
                expressions[id]=coordinates;
                break;
            };
            if let Some((old,witness))=pivots.get(&p){
                m.work(words)?;
                row.xor_assign(old)?;
                xor_transfer_coordinates(&mut coordinates,witness,m)?;
            }else{
                if rank>=width{return Err(Gf2Error::NonIntegral);}
                m.work(1)?;
                coordinates.push(rank);
                pivots.insert(p,(row,coordinates));
                expressions[id]=vec![rank];
                rank+=1;
                break;
            }
        }
    }
    if pivots.len()!=rank{return Err(Gf2Error::NonIntegral);}
    Ok((rank,expressions))
}

/// Pull a local factor back through the certified linear coordinate
/// map. Bit j of the original table index is the parity of the
/// selected basis coordinates in expression j. A factor whose union
/// exceeds three basis coordinates is not materialized by this route.
fn pullback_transfer_table(block:&DynamicWeight<'_>,local:&[Option<usize>],
    expressions:&[Vec<usize>],m:&mut TransferMeter)
    ->Result<Option<(TransferScope,Vec<TransferNatural>)>,Gf2Error>
{
    let mut scope=Vec::<usize>::new();
    for &id in local.iter().flatten(){
        let expression=expressions.get(id).ok_or(Gf2Error::NonIntegral)?;
        m.work(expression.len())?;
        for &v in expression{
            match scope.binary_search(&v){
                Ok(_)=>{},
                Err(p)=>{
                    if scope.len()==3{return Ok(None);}
                    scope.insert(p,v);
                }
            }
        }
    }
    let mut masks=Vec::with_capacity(local.len());
    for id in local{
        let mut mask=0usize;
        if let Some(id)=id{
            let expression=&expressions[*id];
            m.work(expression.len())?;
            for v in expression{
                let p=scope.binary_search(v).map_err(|_|Gf2Error::NonIntegral)?;
                mask|=1usize<<p;
            }
        }
        masks.push(mask);
    }
    let states=1usize<<scope.len();
    m.work(states.checked_mul(1+masks.len()).ok_or(Gf2Error::StateBudget)?)?;
    let table=(0..states).map(|assignment|{
        let index=masks.iter().enumerate().fold(0usize,|index,(i,&mask)|
            index|((((assignment&mask).count_ones()&1) as usize)<<i));
        TransferNatural::Exact(block.weights[index])
    }).collect();
    Ok(Some((scope,table)))
}

/// Unlike contract_bounded_transfer, this route accepts linearly
/// dependent distinct forms. If the selected independent basis has
/// rank r, the original linear map onto its basis values has exactly
/// 2^(width-r) preimages per assignment. Every factor is pulled back
/// pointwise; the free-coordinate multiplicity is applied once.
///
/// None means the chosen basis or greedy order exceeded the local
/// width, not that all possible bases fail. The same work allowance
/// covers basis selection, witness construction, table pullback and
/// transfer execution. max_forms bounds distinct nonzero input forms,
/// not just the final rank. No exponential global table is allocated.
pub fn contract_basis_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    max_interface_rank:usize,budget:PairwiseTransferBudget)
    ->Result<Option<BasisTransferContraction>,Gf2Error>
{
    if max_interface_rank>3{return Err(Gf2Error::InvalidShape);}
    let mut m=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
    let basis=prepare_transfer_basis(width,blocks,&mut m)?;
    execute_transfer_basis(width,blocks,max_interface_rank,&basis,&mut m)
}

struct TransferBasis{
    rank:usize,
    expressions:Vec<Vec<usize>>,
    locals:Vec<Vec<Option<usize>>>,
}

fn prepare_transfer_basis(width:usize,blocks:&[DynamicWeight<'_>],m:&mut TransferMeter)
    ->Result<TransferBasis,Gf2Error>
{
    let budget=m.budget;
    if blocks.len()>budget.max_factors{return Err(Gf2Error::StateBudget);}
    for b in blocks{
        if !(1..=3).contains(&b.forms.len())||b.weights.len()!=1usize<<b.forms.len()
            ||b.forms.iter().any(|f|f.width()!=width){
            return Err(Gf2Error::InvalidShape);
        }
    }
    let words=(width/64+usize::from(width%64!=0)).max(1);
    let mut ids=BTreeMap::<&BitVector,usize>::new();
    let mut forms=Vec::<&BitVector>::new();
    let mut frequency=Vec::<usize>::new();
    let mut locals=Vec::with_capacity(blocks.len());
    for block in blocks{
        let mut local=Vec::with_capacity(block.forms.len());
        for form in block.forms{
            m.work(words)?;
            if form.is_zero(){local.push(None);continue;}
            let id=if let Some(&id)=ids.get(&form){id}else{
                if forms.len()>=budget.max_forms{return Err(Gf2Error::StateBudget);}
                let id=forms.len();
                forms.push(form);ids.insert(form,id);frequency.push(0);id
            };
            frequency[id]=frequency[id].checked_add(1).ok_or(Gf2Error::StateBudget)?;
            local.push(Some(id));
        }
        locals.push(local);
    }
    let (rank,expressions)=sparse_transfer_basis(width,&forms,&frequency,m)?;
    Ok(TransferBasis{rank,expressions,locals})
}

fn execute_transfer_basis(width:usize,blocks:&[DynamicWeight<'_>],max_interface_rank:usize,
    basis:&TransferBasis,m:&mut TransferMeter)->Result<Option<BasisTransferContraction>,Gf2Error>
{
    let rank=basis.rank;
    if rank>width{return Err(Gf2Error::NonIntegral);}
    m.stats.rank=rank;
    m.work(rank)?;
    let mut graph=TransferGraph::new(rank);
    let mut maximum_local_scope=0;
    for (block,local) in blocks.iter().zip(&basis.locals){
        let Some((scope,table))=pullback_transfer_table(block,local,&basis.expressions,m)?
            else{return Ok(None);};
        maximum_local_scope=maximum_local_scope.max(scope.len());
        graph.insert(scope,table,m)?;
    }
    let Some(value)=graph.eliminate(max_interface_rank,m)?else{return Ok(None);};
    let value=scale(value,width-rank)?;
    Ok(Some(BasisTransferContraction{
        contraction:PairwiseTransferContraction{value,stats:m.stats},
        distinct_forms:basis.expressions.len(),dependent_forms:basis.expressions.len()-rank,maximum_local_scope,
    }))
}


/// Bounded local search over bases consisting of original nonzero
/// forms. One trial is one invertible basis exchange and structural
/// elimination simulation. Planning work shares the caller's total
/// work allowance, with at most half the remaining work reserved for
/// optional search after exact initial basis construction.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct BasisSearchOptions{
    pub rounds:usize,
    pub trials:usize,
    pub work:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct BasisSearchStats{
    pub attempted_trials:usize,
    pub completed_trials:usize,
    pub exchanges:usize,
    pub planning_work:usize,
    /// None denotes an unscored or structurally unadmitted basis.
    pub initial_width:Option<usize>,
    pub final_width:Option<usize>,
    pub initial_interface_states:Option<usize>,
    pub final_interface_states:Option<usize>,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct OptimizedBasisTransferContraction{
    pub result:BasisTransferContraction,
    pub search:BasisSearchStats,
}

/// Lexicographic structural objective. First remove local scopes
/// that cannot be represented, then minimize the remaining core
/// of the exact greedy elimination. Only then compare the largest
/// boundary, cumulative boundary states, and local table payload.
/// These are structural operation proxies, not measured durations.
#[derive(Clone,Copy,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct BasisScore{
    oversized_scopes:usize,
    excess_scope:usize,
    residual:usize,
    width:usize,
    states:usize,
    table_cells:usize,
    coordinate_words:usize,
}
impl BasisScore{
    fn admitted_width(self)->Option<usize>{
        (self.oversized_scopes==0&&self.residual==0).then_some(self.width)
    }
    fn admitted_states(self)->Option<usize>{
        self.admitted_width().map(|_|self.states)
    }
}

fn basis_structure(rank:usize,locals:&[Vec<Option<usize>>],
    expressions:&[Vec<usize>],max_width:usize,m:&mut TransferMeter)
    ->Result<BasisScore,Gf2Error>
{
    let mut score=BasisScore{oversized_scopes:0,excess_scope:0,residual:rank,
        width:0,states:0,table_cells:0,coordinate_words:0};
    // Keep only small local scopes for graph simulation. Wide
    // scopes are measured but never expanded into truth tables or
    // into a potentially quadratic clique of adjacency entries.
    m.work(locals.len())?;
    let mut scopes=Vec::with_capacity(locals.len());
    for local in locals{
        let mut scope=BTreeSet::new();
        for id in local.iter().flatten(){
            let row=expressions.get(*id).ok_or(Gf2Error::NonIntegral)?;
            m.work(row.len())?;
            score.coordinate_words=score.coordinate_words.checked_add(row.len())
                .ok_or(Gf2Error::StateBudget)?;
            for &i in row{
                if i>=rank{return Err(Gf2Error::NonIntegral);}
                scope.insert(i);
            }
        }
        let n=scope.len();
        if n>3{
            score.oversized_scopes+=1;
            score.excess_scope=score.excess_scope.checked_add(n-3)
                .ok_or(Gf2Error::StateBudget)?;
            score.width=score.width.max(n);
        }else{
            score.table_cells=score.table_cells.checked_add(1usize<<n)
                .ok_or(Gf2Error::StateBudget)?;
            scopes.push(scope.into_iter().collect::<Vec<_>>());
        }
    }
    if score.oversized_scopes!=0{return Ok(score);}
    m.work(rank)?;
    let mut neighbors=vec![BTreeSet::<usize>::new();rank];
    for scope in scopes{
        m.work(scope.len().checked_mul(scope.len()).ok_or(Gf2Error::StateBudget)?)?;
        for &i in &scope{
            for &j in &scope{if i!=j{neighbors[i].insert(j);}}
        }
    }
    let mut ready=BTreeSet::<(usize,usize)>::new();
    for (i,n) in neighbors.iter().enumerate(){
        if n.len()<=max_width{ready.insert((n.len(),i));}
    }
    while let Some((degree,x))=ready.pop_first(){
        if neighbors[x].len()!=degree{return Err(Gf2Error::NonIntegral);}
        // This is the same minimum-degree, then coordinate-ID
        // tie break used by TransferGraph::eliminate. The scope
        // graph alone is sufficient to simulate its fill edges.
        m.work(1+degree*(degree+3))?;
        let boundary:Vec<_>=neighbors[x].iter().copied().collect();
        for &i in &boundary{
            ready.remove(&(neighbors[i].len(),i));
            if !neighbors[i].remove(&x){return Err(Gf2Error::NonIntegral);}
        }
        neighbors[x].clear();
        for &i in &boundary{
            for &j in &boundary{if i!=j{neighbors[i].insert(j);}}
        }
        for &i in &boundary{
            if neighbors[i].len()<=max_width{ready.insert((neighbors[i].len(),i));}
        }
        score.residual=score.residual.checked_sub(1).ok_or(Gf2Error::NonIntegral)?;
        score.width=score.width.max(degree);
        score.states=score.states.checked_add(1usize<<degree)
            .ok_or(Gf2Error::StateBudget)?;
    }
    Ok(score)
}

/// Let the selected form have expression S with j in S. Replacing
/// old basis element b_j with sum_{k in S} b_k is an invertible
/// column-coordinate substitution:
/// old z_j = new z_j XOR sum_{k in S except j} new z_k.
/// Every expression containing j therefore receives the same
/// symmetric difference with S except j. Expressions not containing
/// j stay unchanged. No Gaussian elimination is repeated per trial.
fn exchange_transfer_basis(expressions:&[Vec<usize>],form:usize,j:usize,
    m:&mut TransferMeter)->Result<Vec<Vec<usize>>,Gf2Error>
{
    let selected=expressions.get(form).ok_or(Gf2Error::NonIntegral)?;
    if selected.len()<2||selected.binary_search(&j).is_err(){
        return Err(Gf2Error::NonIntegral);
    }
    m.work(selected.len())?;
    let delta:Vec<_>=selected.iter().copied().filter(|&i|i!=j).collect();
    m.work(expressions.len())?;
    let mut candidate=Vec::with_capacity(expressions.len());
    for row in expressions{
        m.work(row.len())?;
        let mut next=row.clone();
        if row.binary_search(&j).is_ok(){
            xor_transfer_coordinates(&mut next,&delta,m)?;
        }
        if next.is_empty(){return Err(Gf2Error::NonIntegral);}
        candidate.push(next);
    }
    if candidate[form].as_slice()!=[j]{return Err(Gf2Error::NonIntegral);}
    Ok(candidate)
}

fn search_transfer_basis(basis:&mut TransferBasis,max_width:usize,options:BasisSearchOptions,
    m:&mut TransferMeter)->Result<BasisSearchStats,Gf2Error>
{
    let mut stats=BasisSearchStats::default();
    let allowance=options.work.min(m.budget.work.saturating_sub(m.stats.work)/2);
    if options.rounds==0||options.trials==0||allowance==0
        ||basis.rank==basis.expressions.len(){return Ok(stats);}
    // Keep the search transactional. Each candidate is detached,
    // and a budget failure cannot modify the last accepted basis.
    let mut trial_meter=TransferMeter{batch:None,budget:PairwiseTransferBudget{work:allowance,..m.budget},
        stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
    let mut score=match basis_structure(basis.rank,&basis.locals,&basis.expressions,max_width,&mut trial_meter){
        Ok(score)=>score,
        Err(Gf2Error::StateBudget)=>{
            stats.planning_work=trial_meter.stats.work.min(allowance);
            m.work(stats.planning_work)?;
            return Ok(stats);
        }
        Err(e)=>return Err(e),
    };
    stats.initial_width=score.admitted_width();
    stats.initial_interface_states=score.admitted_states();
    for _ in 0..options.rounds{
        let mut best:Option<(BasisScore,Vec<Vec<usize>>)>=None;
        let mut stop=false;
        'candidates: for (id,row) in basis.expressions.iter().enumerate(){
            if trial_meter.work(1).is_err(){stop=true;break;}
            if row.len()<2{continue;}
            for &j in row{
                if stats.attempted_trials>=options.trials{stop=true;break 'candidates;}
                stats.attempted_trials+=1;
                let candidate=(||{
                    let transformed=exchange_transfer_basis(&basis.expressions,id,j,&mut trial_meter)?;
                    let estimate=basis_structure(basis.rank,&basis.locals,&transformed,max_width,&mut trial_meter)?;
                    Ok::<_,Gf2Error>((estimate,transformed))
                })();
                match candidate{
                    Ok((estimate,transformed))=>{
                        stats.completed_trials+=1;
                        if estimate<score&&best.as_ref().map_or(true,|(old,_)|estimate<*old){
                            best=Some((estimate,transformed));
                        }
                    }
                    Err(Gf2Error::StateBudget)=>{stop=true;break 'candidates;}
                    Err(e)=>return Err(e),
                }
            }
        }
        let Some((improved,expressions))=best else{break;};
        basis.expressions=expressions;
        score=improved;
        stats.exchanges+=1;
        if stop||stats.attempted_trials>=options.trials{break;}
    }
    stats.final_width=score.admitted_width();
    stats.final_interface_states=score.admitted_states();
    stats.planning_work=trial_meter.stats.work.min(allowance);
    m.work(stats.planning_work)?;
    Ok(stats)
}

/// Improve the exact initial basis by a bounded exchange search, then
/// evaluate through the existing transfer kernel. An improving score
/// never substitutes for the actual shape and arithmetic checks.
/// Failure to find a suitable basis is not a complexity lower bound.
/// Search is optional; the ordinary basis API does not pay its cost.
pub fn contract_optimized_basis_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    max_interface_rank:usize,budget:PairwiseTransferBudget,options:BasisSearchOptions)
    ->Result<Option<OptimizedBasisTransferContraction>,Gf2Error>
{
    if max_interface_rank>3{return Err(Gf2Error::InvalidShape);}
    let mut meter=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
    let mut basis=prepare_transfer_basis(width,blocks,&mut meter)?;
    let search=search_transfer_basis(&mut basis,max_interface_rank,options,&mut meter)?;
    let result=execute_transfer_basis(width,blocks,max_interface_rank,&basis,&mut meter)?;
    Ok(result.map(|result|OptimizedBasisTransferContraction{result,search}))
}

/// Value-dependent local transfer reductions. The structural basis
/// is still certified exactly, but the live graph can become narrower
/// than its initial incidence pattern. The original structural APIs
/// and their operation-count telemetry remain unchanged.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ReducedBasisTransferContraction{
    pub result:BasisTransferContraction,
    pub reduction:TransferReductionStats,
}

/// Normalize every input factor, every fused factor and every newly
/// contracted message before inserting it into the live hypergraph.
/// A removed coordinate remains an independent summation variable:
/// if it has no other factors, its later empty bucket contributes 2.
/// Thus support reduction never loses free-variable multiplicity.
pub fn contract_reduced_basis_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    max_interface_rank:usize,budget:PairwiseTransferBudget)
    ->Result<Option<ReducedBasisTransferContraction>,Gf2Error>
{
    if max_interface_rank>3{return Err(Gf2Error::InvalidShape);}
    let mut meter=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
        reduction:Some(TransferReductionStats::default()),symmetry:None,global:None};
    let basis=prepare_transfer_basis(width,blocks,&mut meter)?;
    let result=execute_transfer_basis(width,blocks,max_interface_rank,&basis,&mut meter)?;
    let reduction=meter.reduction.ok_or(Gf2Error::NonIntegral)?;
    Ok(result.map(|result|ReducedBasisTransferContraction{result,reduction}))
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct AffineTransferContraction{
    pub result:BasisTransferContraction,
    pub reduction:TransferReductionStats,
    pub symmetry:AffineTransferStats,
}

/// Exact transfer evaluation with live affine coordinate changes.
/// A symmetry of one factor alone is never used to delete a global
/// variable. All other affected factors are transformed as well.
/// Independent coordinate multiplicity remains unchanged because
/// every admitted shear is bijective on the remaining assignments.
///
/// Local search is heuristic, globally bounded, and may decline.
/// A successful result is still an exact checked natural count.
pub fn contract_affine_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    max_interface_rank:usize,budget:PairwiseTransferBudget,options:AffineTransferOptions)
    ->Result<Option<AffineTransferContraction>,Gf2Error>
{
    if max_interface_rank>3{return Err(Gf2Error::InvalidShape);}
    let mut meter=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
        reduction:Some(TransferReductionStats::default()),
        symmetry:Some(AffineTransferSearch{options,stats:AffineTransferStats::default()}),global:None};
    let basis=prepare_transfer_basis(width,blocks,&mut meter)?;
    let result=execute_transfer_basis(width,blocks,max_interface_rank,&basis,&mut meter)?;
    let reduction=meter.reduction.ok_or(Gf2Error::NonIntegral)?;
    let symmetry=meter.symmetry.ok_or(Gf2Error::NonIntegral)?.stats;
    Ok(result.map(|result|AffineTransferContraction{result,reduction,symmetry}))
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct GlobalSymmetryTransferContraction{
    pub result:BasisTransferContraction,
    pub reduction:TransferReductionStats,
    pub global:GlobalTransferStats,
}

/// Contract the exact quotient of the common factorwise translation
/// stabilizer. Recompute it after multi-axis messages, within the
/// shared search allowance. The original rank and eliminated count
/// include analytically removed free dimensions; interface_states
/// counts only actually evaluated local boundaries. No factor of
/// two is charged for a removed dimension a second time.
pub fn contract_global_symmetry_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    max_interface_rank:usize,budget:PairwiseTransferBudget,options:GlobalTransferOptions)
    ->Result<Option<GlobalSymmetryTransferContraction>,Gf2Error>
{
    if max_interface_rank>3{return Err(Gf2Error::InvalidShape);}
    let mut meter=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
        reduction:Some(TransferReductionStats::default()),symmetry:None,
        global:Some(GlobalTransferSearch{options,stats:GlobalTransferStats::default(),product:None})};
    let basis=prepare_transfer_basis(width,blocks,&mut meter)?;
    let result=execute_transfer_basis(width,blocks,max_interface_rank,&basis,&mut meter)?;
    let reduction=meter.reduction.ok_or(Gf2Error::NonIntegral)?;
    let global=meter.global.ok_or(Gf2Error::NonIntegral)?.stats;
    Ok(result.map(|result|GlobalSymmetryTransferContraction{result,reduction,global}))
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ProductSymmetryTransferContraction{
    pub result:GlobalSymmetryTransferContraction,
    pub product:ProductSymmetryStats,
}

/// Expose symmetries of bounded products, then reuse the existing
/// exact global quotient and local transfer executor. Each accepted
/// rewrite replaces a set of factors by their pointwise product,
/// possibly normalized into smaller factors. Local rank gains are
/// sufficient evidence for the rewrite, not a certificate that the
/// complete graph has the same number of additional free dimensions.
/// The global quotient computes the actual free multiplicity.
pub fn contract_product_symmetry_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    max_interface_rank:usize,budget:PairwiseTransferBudget,global:GlobalTransferOptions,
    product:ProductSymmetryOptions)->Result<Option<ProductSymmetryTransferContraction>,Gf2Error>
{
    contract_wide_product_symmetry_transfer(width,blocks,max_interface_rank,budget,global,product,3)
}

/// Bounded connected products on up to six independent coordinates.
/// All temporary products have at most 64 entries. A product can
/// enter the live graph only after exact axis reduction or integer
/// outer-product factorization into scopes of at most three.
/// The same global quotient accounts for free dimensions once.
/// The search is incomplete; None is not a lower bound.
pub fn contract_wide_product_symmetry_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    max_interface_rank:usize,budget:PairwiseTransferBudget,global:GlobalTransferOptions,
    product:ProductSymmetryOptions,max_group_width:usize)
    ->Result<Option<ProductSymmetryTransferContraction>,Gf2Error>
{
    if max_interface_rank>3||!(3..=MAX_PRODUCT_GROUP_WIDTH).contains(&max_group_width){
        return Err(Gf2Error::InvalidShape);
    }
    let mut meter=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
        reduction:Some(TransferReductionStats::default()),symmetry:None,
        global:Some(GlobalTransferSearch{options:global,stats:GlobalTransferStats::default(),
            product:Some(ProductSymmetrySearch{options:product,stats:ProductSymmetryStats::default(),
                max_group_width})})};
    let basis=prepare_transfer_basis(width,blocks,&mut meter)?;
    let result=execute_transfer_basis(width,blocks,max_interface_rank,&basis,&mut meter)?;
    let reduction=meter.reduction.ok_or(Gf2Error::NonIntegral)?;
    let search=meter.global.ok_or(Gf2Error::NonIntegral)?;
    let product=search.product.ok_or(Gf2Error::NonIntegral)?.stats;
    Ok(result.map(|result|ProductSymmetryTransferContraction{
        result:GlobalSymmetryTransferContraction{result,reduction,global:search.stats},product,
    }))
}


/// Exact affine constraints derived from the nonzero support of
/// weighted binary factors. This is symbolic compensation, not
/// enumeration of products on a global variable group.
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct SymbolicAffineStats{
    pub equations:usize,
    pub constraint_rank:usize,
    pub constant_factors:usize,
    pub residual_factors:usize,
    pub residual_rank:usize,
    pub interface_states:usize,
    pub maximum_interface_rank:usize,
    pub work:usize,
    pub contradiction:bool,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct SymbolicAffineContraction{
    pub value:u128,
    pub stats:SymbolicAffineStats,
}

struct TransferSupport{
    equations:Vec<(usize,bool)>,
    // Only present if the complete affine hull has a single
    // nonzero weight. Otherwise retain the original factor.
    constant:Option<u128>,
}

/// The support S is contained in a+span(S-a). Each independent
/// character orthogonal to span(S-a) yields a necessary equation.
/// Equal cardinalities certify that S is the entire affine hull.
/// In that case a constant weight on S may be extracted. Merely
/// knowing the affine hull never justifies removing a nonaffine
/// support or a varying weight table.
fn affine_transfer_support(weights:&[u128],m:&mut TransferMeter)
    ->Result<Option<TransferSupport>,Gf2Error>
{
    m.work(weights.len())?;
    let points:Vec<_>=weights.iter().enumerate().filter_map(|(i,&w)|(w!=0).then_some(i)).collect();
    let Some(&anchor)=points.first()else{return Ok(None);};
    let mut span=vec![0usize];
    let mut equations=Vec::new();
    for mask in 1..weights.len(){
        m.work(span.len()+points.len())?;
        if span.contains(&mask)||points.iter().any(|&p|((p^anchor)&mask).count_ones()&1!=0){
            continue;
        }
        let additions:Vec<_>=span.iter().map(|&x|x^mask).collect();
        span.extend(additions);
        equations.push((mask,(anchor&mask).count_ones()&1!=0));
    }
    let full=weights.len()/span.len();
    if points.len()>full{return Err(Gf2Error::NonIntegral);}
    m.work(points.len())?;
    let constant=(points.len()==full&&points.iter().all(|&p|weights[p]==weights[anchor]))
        .then_some(weights[anchor]);
    Ok(Some(TransferSupport{equations,constant}))
}

/// Echelon rows with an explicit affine right-hand side. Every
/// insertion is an exact equivalence-preserving row operation.
/// A zero left side with RHS one proves an empty common support.
struct TransferConstraints{
    width:usize,
    pivots:BTreeMap<usize,(BitVector,bool)>,
}
impl TransferConstraints{
    fn new(width:usize)->Self{Self{width,pivots:BTreeMap::new()}}
    fn rank(&self)->usize{self.pivots.len()}
    fn words(&self)->usize{(self.width/64+usize::from(self.width%64!=0)).max(1)}

    fn insert(&mut self,mut row:BitVector,mut rhs:bool,m:&mut TransferMeter)
        ->Result<bool,Gf2Error>
    {
        if row.width()!=self.width{return Err(Gf2Error::NonIntegral);}
        let words=self.words();
        loop{
            m.work(words)?;
            let Some(p)=row.highest()else{return Ok(!rhs);};
            if let Some((old,b))=self.pivots.get(&p){
                m.work(words)?;
                row.xor_assign(old)?;
                rhs^=*b;
            }else{
                self.pivots.insert(p,(row,rhs));
                return Ok(true);
            }
        }
    }

    /// On the common affine solution space, the supplied form is
    /// exactly offset XOR remainder. Iterate all pivots in descending
    /// order: a higher free coordinate must not stop reduction of
    /// lower pivot coordinates. The remainder contains only free
    /// coordinates, whose joint assignment is unrestricted.
    fn restrict(&self,form:&BitVector,m:&mut TransferMeter)
        ->Result<(BitVector,bool),Gf2Error>
    {
        let words=self.words();
        m.work(words)?;
        let mut row=form.clone();
        let mut offset=false;
        for (&p,(old,rhs)) in self.pivots.iter().rev(){
            m.work(1)?;
            if row.get(p)==Some(true){
                m.work(words)?;
                row.xor_assign(old)?;
                offset^=*rhs;
            }
        }
        Ok((row,offset))
    }
}

/// Derive and solve all necessary affine support constraints directly
/// in the original coordinate space, before choosing a transfer basis.
/// This can solve arbitrary-length affine cycles with no product table,
/// even if their distinct input forms are linearly dependent.
///
/// For a consistent system of rank c, free coordinates have dimension
/// width-c. Restrict every residual factor using the echelon RHS;
/// preserve all nonconstant weights and nonaffine support conditions.
/// The existing transfer executor applies its free multiplicity on
/// that reduced dimension, not the original ambient bit-vector width.
///
/// The admitted result is exact. A decline means that the residual
/// factor representation exceeds the bounded transfer route; it is
/// not a statement about the general counting problem. The work
/// budget includes support discovery, elimination and residual transfer.
pub fn contract_symbolic_affine_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    max_interface_rank:usize,budget:PairwiseTransferBudget)
    ->Result<Option<SymbolicAffineContraction>,Gf2Error>
{
    if max_interface_rank>3{return Err(Gf2Error::InvalidShape);}
    if blocks.len()>budget.max_factors{return Err(Gf2Error::StateBudget);}
    for b in blocks{
        if !(1..=3).contains(&b.forms.len())||b.weights.len()!=1usize<<b.forms.len()
            ||b.forms.iter().any(|f|f.width()!=width){
            return Err(Gf2Error::InvalidShape);
        }
    }
    let mut m=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
        reduction:Some(TransferReductionStats::default()),symmetry:None,global:None};
    let mut stats=SymbolicAffineStats::default();
    let mut constraints=TransferConstraints::new(width);
    let words=constraints.words();
    let mut distinct=BTreeSet::<&BitVector>::new();
    // Bound the original distinct-form payload, including constraints
    // that will disappear before the residual basis is built.
    for block in blocks{
        for form in block.forms{
            m.work(words)?;
            if !form.is_zero(){
                distinct.insert(form);
                if distinct.len()>budget.max_forms{return Err(Gf2Error::StateBudget);}
            }
        }
    }
    let mut scalar=TransferNatural::ONE;
    let mut residual=Vec::new();
    for (i,block) in blocks.iter().enumerate(){
        let Some(support)=affine_transfer_support(block.weights,&mut m)?else{
            stats.contradiction=true;
            stats.constraint_rank=constraints.rank();
            stats.work=m.stats.work;
            return Ok(Some(SymbolicAffineContraction{value:0,stats}));
        };
        for (mask,rhs) in support.equations{
            m.work(words)?;
            let mut row=BitVector::zero(width);
            for (j,form) in block.forms.iter().enumerate(){
                if mask>>j&1!=0{
                    m.work(words)?;
                    row.xor_assign(form)?;
                }
            }
            stats.equations=stats.equations.checked_add(1).ok_or(Gf2Error::StateBudget)?;
            if !constraints.insert(row,rhs,&mut m)?{
                stats.contradiction=true;
                stats.constraint_rank=constraints.rank();
                stats.work=m.stats.work;
                return Ok(Some(SymbolicAffineContraction{value:0,stats}));
            }
        }
        if let Some(weight)=support.constant{
            scalar=scalar.mul(TransferNatural::Exact(weight));
            stats.constant_factors+=1;
        }else{residual.push(i);}
    }
    stats.constraint_rank=constraints.rank();
    stats.residual_factors=residual.len();
    // No proven reduction: avoid duplicating the ordinary transfer
    // route when every table has full affine hull and varying weights.
    if stats.constraint_rank==0&&stats.constant_factors==0{return Ok(None);}
    let free=width.checked_sub(stats.constraint_rank).ok_or(Gf2Error::NonIntegral)?;
    let mut forms=Vec::with_capacity(residual.len());
    let mut weights=Vec::with_capacity(residual.len());
    // Cache the exact restriction for repeated original linear forms.
    // These are still ambient-width rows, but all pivot coordinates
    // are zero. No map of all ambient coordinates is required.
    let mut restricted=BTreeMap::<&BitVector,(BitVector,bool)>::new();
    for i in residual{
        let block=&blocks[i];
        let mut local=Vec::with_capacity(block.forms.len());
        let mut offset=0usize;
        for (j,form) in block.forms.iter().enumerate(){
            m.work(words)?;
            if !restricted.contains_key(&form){
                let result=constraints.restrict(form,&mut m)?;
                restricted.insert(form,result);
            }
            let (row,b)=restricted.get(&form).ok_or(Gf2Error::NonIntegral)?;
            m.work(words)?;
            local.push(row.clone());
            offset|=usize::from(*b)<<j;
        }
        m.work(block.weights.len())?;
        weights.push((0..block.weights.len()).map(|x|block.weights[x^offset]).collect::<Vec<_>>());
        forms.push(local);
    }
    let value=if forms.is_empty(){
        scalar.mul(transfer_free_multiplier(free)).value()?
    }else{
        let blocks:Vec<_>=forms.iter().zip(&weights).map(|(f,w)|
            DynamicWeight{forms:f,weights:w}).collect();
        let basis=prepare_transfer_basis(width,&blocks,&mut m)?;
        if basis.rank>free{return Err(Gf2Error::NonIntegral);}
        stats.residual_rank=basis.rank;
        // The basis is built in original packed coordinates, but its
        // values range freely on the affine solution space. The
        // executor's width parameter is the dimension for summation.
        let Some(result)=execute_transfer_basis(free,&blocks,max_interface_rank,&basis,&mut m)?
            else{return Ok(None);};
        stats.interface_states=result.contraction.stats.interface_states;
        stats.maximum_interface_rank=result.contraction.stats.maximum_interface_rank;
        scalar.mul(TransferNatural::Exact(result.contraction.value)).value()?
    };
    stats.work=m.stats.work;
    Ok(Some(SymbolicAffineContraction{value,stats}))
}


/// Sparse Boolean polynomial equations, with x_i^2=x_i. The order
/// places quadratic terms before linear terms in descending pivot
/// elimination, exposing affine consequences of nonlinear equations.
#[derive(Clone,Copy,Debug,Eq,PartialEq,Ord,PartialOrd)]
enum PhaseTerm{Constant,Linear(usize),Pair(usize,usize),Triple(usize,usize,usize)}
type SparsePhase=BTreeSet<PhaseTerm>;

fn phase_toggle(poly:&mut SparsePhase,term:PhaseTerm,m:&mut TransferMeter)
    ->Result<(),Gf2Error>
{
    m.work(1)?;
    if !poly.remove(&term){poly.insert(term);}
    Ok(())
}

fn phase_product_term(a:usize,b:usize)->PhaseTerm{
    if a==b{PhaseTerm::Linear(a)}else{PhaseTerm::Pair(a.min(b),a.max(b))}
}

fn phase_triple_term(a:usize,b:usize,c:usize)->PhaseTerm{
    let mut x=[a,b,c];
    x.sort_unstable();
    if x[0]==x[1]||x[1]==x[2]{phase_product_term(x[0],x[2])}
    else{PhaseTerm::Triple(x[0],x[1],x[2])}
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct SymbolicQuadraticStats{
    pub coordinate_rank:usize,
    pub quadratic_equations:usize,
    pub cubic_equations:usize,
    pub private_eliminations:usize,
    pub private_chain_passes:usize,
    pub maximum_private_chain:usize,
    pub private_incidence_visits:usize,
    /// Shared nonlinear definitions solved by a bijective substitution.
    pub nonlinear_eliminations:usize,
    pub nonlinear_trials:usize,
    pub nonlinear_work:usize,
    pub branch_nonlinear_eliminations:usize,
    pub feedback_checks:usize,
    pub feedback_branches:usize,
    pub feedback_work:usize,
    /// Exact decomposition of the residual equation hypergraph.
    pub component_splits:usize,
    pub component_evaluations:usize,
    pub maximum_component_rank:usize,
    pub component_memo_hits:usize,
    pub component_memo_entries:usize,
    pub component_memo_terms:usize,
    /// Exact active counts reused from earlier successful queries.
    pub historical_memo_hits:usize,
    pub separator_trials:usize,
    pub separator_splits:usize,
    pub separator_states:usize,
    pub maximum_separator_rank:usize,
    pub separator_local_evaluations:usize,
    pub separator_local_reuses:usize,
    pub separator_work:usize,
    /// Route selection is based on logical operation proxies.
    pub cost_decisions:usize,
    /// Decisions for which every competing route had measurements.
    pub calibrated_decisions:usize,
    /// Re-certified structural plans from earlier successful queries.
    pub strategy_hits:usize,
    pub strategy_rejections:usize,
    pub strategy_candidates:usize,
    pub direct_contractions:usize,
    /// Subset of branch_states; not an additional state charge.
    pub direct_states:usize,
    pub direct_work:usize,
    pub gauss_contractions:usize,
    pub selected_separator_cost:usize,
    /// Opt-in, scoped parallel execution telemetry.
    pub parallel_batches:usize,
    pub parallel_jobs:usize,
    pub parallel_workers:usize,
    pub parallel_reserved_states:usize,
    pub parallel_peak_scratch_words:usize,
    pub parallel_shared_memo_hits:usize,
    pub parallel_coalesced_jobs:usize,
    pub parallel_consumed_states:usize,
    pub monomial_pin_rows:usize,
    pub unsupported_factors:usize,
    pub affine_eliminations:usize,
    pub polynomial_xors:usize,
    pub residual_phase_rank:usize,
    pub residual_coordinates:usize,
    pub gauss_sums:usize,
    pub branch_states:usize,
    pub work:usize,
    pub contradiction:bool,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct SymbolicQuadraticContraction{
    pub value:u128,
    pub stats:SymbolicQuadraticStats,
}

/// A factor's actual reachable local table is reconstructed on at
/// most three independent forms. Dependent original ports and zero
/// forms are accounted for before computing the Boolean ANF. A
/// genuine cubic forbidden indicator is accepted only in cubic mode.
/// Varying positive weights can supply necessary support
/// equations, but prevent counting by these equations alone.
fn sparse_support_phase(block:&DynamicWeight<'_>,local:&[Option<usize>],
    expressions:&[Vec<usize>],max_degree:usize,m:&mut TransferMeter)
    ->Result<Option<(SparsePhase,Option<u128>)>,Gf2Error>
{
    let mut span=vec![Vec::<usize>::new()];
    let mut independent=Vec::<Vec<usize>>::new();
    let mut ports=Vec::<usize>::new();
    for id in local{
        let Some(id)=id else{ports.push(0);continue;};
        let row=expressions.get(*id).ok_or(Gf2Error::NonIntegral)?;
        m.work(span.len().checked_mul(row.len()+1).ok_or(Gf2Error::StateBudget)?)?;
        if let Some(i)=span.iter().position(|v|v==row){ports.push(i);continue;}
        let bit=span.len();
        let mut next=Vec::with_capacity(bit);
        for old in &span{
            let mut r=old.clone();
            m.work(r.len())?;
            xor_transfer_coordinates(&mut r,row,m)?;
            next.push(r);
        }
        m.work(row.len())?;
        independent.push(row.clone());
        span.extend(next);
        ports.push(bit);
    }
    if span.len()>8{return Err(Gf2Error::NonIntegral);}
    m.work(span.len()*(1+ports.len()))?;
    let weights:Vec<_>=(0..span.len()).map(|x|{
        let index=ports.iter().enumerate().fold(0usize,|index,(i,&mask)|
            index|((((mask&x).count_ones()&1) as usize)<<i));
        block.weights[index]
    }).collect();
    let positive=weights.iter().copied().find(|&w|w!=0).unwrap_or(1);
    let scalar=weights.iter().all(|&w|w==0||w==positive).then_some(positive);
    let mut anf:Vec<_>=weights.iter().map(|&w|w==0).collect();
    for bit in 0..independent.len(){
        m.work(anf.len())?;
        for i in 0..anf.len(){
            if i>>bit&1!=0{
                let prior=anf[i^(1usize<<bit)];
                anf[i]^=prior;
            }
        }
    }
    if anf.iter().enumerate().any(|(i,&active)|active&&i.count_ones() as usize>max_degree){
        return Ok(None);
    }
    let mut phase=SparsePhase::new();
    for (mask,active) in anf.into_iter().enumerate(){
        if !active{continue;}
        let bits:Vec<_>=(0..independent.len()).filter(|&i|mask>>i&1!=0).collect();
        match bits.as_slice(){
            []=>phase_toggle(&mut phase,PhaseTerm::Constant,m)?,
            &[a]=>for &x in &independent[a]{phase_toggle(&mut phase,PhaseTerm::Linear(x),m)?;},
            &[a,b]=>for &x in &independent[a]{
                for &y in &independent[b]{phase_toggle(&mut phase,phase_product_term(x,y),m)?;}
            }
            &[a,b,c]=>for &x in &independent[a]{
                for &y in &independent[b]{
                    for &z in &independent[c]{phase_toggle(&mut phase,phase_triple_term(x,y,z),m)?;}
                }
            }
            _=>return Err(Gf2Error::NonIntegral),
        }
    }
    Ok(Some((phase,scalar)))
}

/// Exact row elimination in the vector space of squarefree degree
/// at most three Boolean polynomials. A constant row 1 is a certificate
/// of inconsistency, even if other factors have unsupported degree
/// or varying weights.
fn sparse_phase_echelon(rows:Vec<SparsePhase>,stats:&mut SymbolicQuadraticStats,
    m:&mut TransferMeter)->Result<Option<BTreeMap<PhaseTerm,SparsePhase>>,Gf2Error>
{
    let mut basis=BTreeMap::<PhaseTerm,SparsePhase>::new();
    for mut row in rows{
        loop{
            m.work(1)?;
            let Some(&pivot)=row.last()else{break;};
            if pivot==PhaseTerm::Constant{return Ok(None);}
            if let Some(old)=basis.get(&pivot){
                for &term in old{phase_toggle(&mut row,term,m)?;}
                stats.polynomial_xors=stats.polynomial_xors.checked_add(1)
                    .ok_or(Gf2Error::StateBudget)?;
            }else{
                basis.insert(pivot,row);break;
            }
        }
    }
    Ok(Some(basis))
}

/// Solve one affine equation x_p=b XOR sum x_i and substitute it
/// into a remaining polynomial. This is a bijection from assignments
/// of the remaining free variables to assignments satisfying the
/// removed equation. Products are reduced using x_i^2=x_i.
fn substitute_phase_pivot(row:SparsePhase,pivot:usize,rhs:&[PhaseTerm],
    m:&mut TransferMeter)->Result<SparsePhase,Gf2Error>
{
    let mut out=SparsePhase::new();
    for term in row{
        match term{
            PhaseTerm::Linear(x) if x==pivot=>{
                for &t in rhs{phase_toggle(&mut out,t,m)?;}
            }
            PhaseTerm::Pair(a,b) if a==pivot||b==pivot=>{
                let other=if a==pivot{b}else{a};
                for &t in rhs{
                    let t=match t{
                        PhaseTerm::Constant=>PhaseTerm::Linear(other),
                        PhaseTerm::Linear(x)=>phase_product_term(x,other),
                        _=>return Err(Gf2Error::NonIntegral),
                    };
                    phase_toggle(&mut out,t,m)?;
                }
            }
            PhaseTerm::Triple(a,b,c) if a==pivot||b==pivot||c==pivot=>{
                let others:Vec<_>=[a,b,c].into_iter().filter(|&v|v!=pivot).collect();
                for &t in rhs{
                    let t=match t{
                        PhaseTerm::Constant=>phase_product_term(others[0],others[1]),
                        PhaseTerm::Linear(x)=>phase_triple_term(x,others[0],others[1]),
                        _=>return Err(Gf2Error::NonIntegral),
                    };
                    phase_toggle(&mut out,t,m)?;
                }
            }
            t=>phase_toggle(&mut out,t,m)?,
        }
    }
    Ok(out)
}

/// A private linear port x in a single equation x+P(other)=0
/// has one extension for every assignment of the other variables.
/// Maintain exact monomial incidence counts and linear owners.
/// Removing a definition may make its dependencies private in turn.
/// This peels acyclic definition chains without composing polynomials
/// or rescanning the entire system after each removed equation.
///
/// Count monomial occurrences, not only distinct rows: a variable
/// with a nonlinear occurrence in its own defining equation is NOT
/// an admissible pivot. A variable with no remaining occurrences
/// becomes free, rather than counting as an eliminated dimension.
/// Cycles and external consumers therefore survive unless some
/// actual one-extension pivot becomes available.
#[derive(Default)]
struct PhaseIncidence{
    occurrences:usize,
    linear_owners:BTreeSet<PhaseTerm>,
}
impl PhaseIncidence{
    fn private_owner(&self)->Option<PhaseTerm>{
        if self.occurrences==1&&self.linear_owners.len()==1{
            self.linear_owners.first().copied()
        }else{None}
    }
}

fn visit_phase_variables(t:PhaseTerm,mut visit:impl FnMut(usize,bool)->Result<(),Gf2Error>)
    ->Result<(),Gf2Error>
{
    match t{
        PhaseTerm::Constant=>{},
        PhaseTerm::Linear(a)=>visit(a,true)?,
        PhaseTerm::Pair(a,b)=>{visit(a,false)?;visit(b,false)?;}
        PhaseTerm::Triple(a,b,c)=>{visit(a,false)?;visit(b,false)?;visit(c,false)?;}
    }
    Ok(())
}

#[derive(Default)]
struct PrivateChainReport{
    removed:usize,
    visits:usize,
    maximum_chain:usize,
}

fn peel_private_phase_chains(basis:&mut BTreeMap<PhaseTerm,SparsePhase>,
    m:&mut TransferMeter)->Result<PrivateChainReport,Gf2Error>
{
    let mut index=BTreeMap::<usize,PhaseIncidence>::new();
    let mut report=PrivateChainReport::default();
    for (&key,row) in basis.iter(){
        m.work(1)?;
        for &term in row{
            m.work(1)?;
            visit_phase_variables(term,|v,linear|{
                m.work(1)?;
                report.visits=report.visits.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                let entry=index.entry(v).or_default();
                entry.occurrences=entry.occurrences.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                if linear&&!entry.linear_owners.insert(key){
                    return Err(Gf2Error::NonIntegral);
                }
                Ok(())
            })?;
        }
    }
    // Entries include a dependency depth. Multiple consumers can
    // release the same upstream definition; retain the maximum
    // depth of those releases. Ordering is deterministic by variable.
    let mut ready=BTreeMap::<usize,(PhaseTerm,usize)>::new();
    let mut depths=BTreeMap::<usize,usize>::new();
    m.work(index.len())?;
    for (&v,entry) in &index{
        if let Some(key)=entry.private_owner(){ready.insert(v,(key,1));}
    }
    while let Some((v,(key,depth)))=ready.pop_first(){
        m.work(1)?;
        // Another private port may already have removed this row.
        // Stale queue entries do not remove another dimension.
        if index.get(&v).and_then(PhaseIncidence::private_owner)!=Some(key){continue;}
        let row=basis.remove(&key).ok_or(Gf2Error::NonIntegral)?;
        if !row.contains(&PhaseTerm::Linear(v)){return Err(Gf2Error::NonIntegral);}
        report.removed=report.removed.checked_add(1).ok_or(Gf2Error::StateBudget)?;
        report.maximum_chain=report.maximum_chain.max(depth);
        let mut touched=BTreeSet::<usize>::new();
        for term in row{
            m.work(1)?;
            visit_phase_variables(term,|x,linear|{
                m.work(1)?;
                report.visits=report.visits.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                let entry=index.get_mut(&x).ok_or(Gf2Error::NonIntegral)?;
                entry.occurrences=entry.occurrences.checked_sub(1).ok_or(Gf2Error::NonIntegral)?;
                if linear&&!entry.linear_owners.remove(&key){
                    return Err(Gf2Error::NonIntegral);
                }
                touched.insert(x);
                Ok(())
            })?;
        }
        let next_depth=depth.checked_add(1).ok_or(Gf2Error::StateBudget)?;
        for x in touched{
            m.work(1)?;
            ready.remove(&x);
            let entry=index.get(&x).ok_or(Gf2Error::NonIntegral)?;
            if entry.occurrences==0{
                index.remove(&x);
                depths.remove(&x);
                continue;
            }
            let d=depths.entry(x).or_insert(1);
            *d=(*d).max(next_depth);
            if let Some(owner)=entry.private_owner(){ready.insert(x,(owner,*d));}
        }
    }
    Ok(report)
}

/// Exact nonlinear substitutions over the Boolean polynomial ring.
/// Temporary monomials can have degree up to five. They are retained
/// until all XOR cancellation is complete; only the final nonzero
/// monomials are subject to the live degree-three limit.
fn phase_variables(t:PhaseTerm)->Vec<usize>{
    match t{
        PhaseTerm::Constant=>Vec::new(),
        PhaseTerm::Linear(a)=>vec![a],
        PhaseTerm::Pair(a,b)=>vec![a,b],
        PhaseTerm::Triple(a,b,c)=>vec![a,b,c],
    }
}

fn phase_has_variable(t:PhaseTerm,v:usize)->bool{
    match t{
        PhaseTerm::Constant=>false,
        PhaseTerm::Linear(a)=>a==v,
        PhaseTerm::Pair(a,b)=>a==v||b==v,
        PhaseTerm::Triple(a,b,c)=>a==v||b==v||c==v,
    }
}

fn phase_term_cost(t:PhaseTerm)->usize{
    match t{
        PhaseTerm::Constant=>1,
        PhaseTerm::Linear(_)=>2,
        PhaseTerm::Pair(..)=>3,
        PhaseTerm::Triple(..)=>4,
    }
}

/// Weighted monomial count: a structural size proxy, not a time
/// estimate. Higher-degree terms cost more than linear terms.
fn phase_row_cost(row:&SparsePhase,m:&mut TransferMeter)->Result<usize,Gf2Error>{
    m.work(row.len())?;
    row.iter().try_fold(0usize,|n,&t|n.checked_add(phase_term_cost(t))
        .ok_or(Gf2Error::StateBudget))
}

fn toggle_expanded_phase(out:&mut BTreeSet<Vec<usize>>,term:Vec<usize>,
    m:&mut TransferMeter)->Result<(),Gf2Error>
{
    m.work(1+term.len())?;
    if !out.remove(&term){out.insert(term);}
    Ok(())
}

fn substitute_shared_phase(row:&SparsePhase,pivot:usize,rhs:&SparsePhase,
    m:&mut TransferMeter)->Result<Option<SparsePhase>,Gf2Error>
{
    // Reject a cyclic definition before forming any product.
    for &term in rhs{
        m.work(1)?;
        if phase_has_variable(term,pivot){return Err(Gf2Error::NonIntegral);}
    }
    let mut expanded=BTreeSet::<Vec<usize>>::new();
    for &term in row{
        m.work(1)?;
        let mut vars=phase_variables(term);
        if let Ok(p)=vars.binary_search(&pivot){
            vars.remove(p);
            for &r in rhs{
                m.work(1+vars.len())?;
                let mut product=vars.clone();
                product.extend(phase_variables(r));
                // Boolean squarefree normalization x_i^2=x_i.
                product.sort_unstable();
                product.dedup();
                toggle_expanded_phase(&mut expanded,product,m)?;
            }
        }else{toggle_expanded_phase(&mut expanded,vars,m)?;}
    }
    let mut result=SparsePhase::new();
    for vars in expanded{
        m.work(1+vars.len())?;
        let t=match vars.as_slice(){
            []=>PhaseTerm::Constant,
            &[a]=>PhaseTerm::Linear(a),
            &[a,b]=>PhaseTerm::Pair(a,b),
            &[a,b,c]=>PhaseTerm::Triple(a,b,c),
            _=>return Ok(None),
        };
        result.insert(t);
    }
    Ok(Some(result))
}

const MAX_SHARED_PHASE_TRIALS:usize=64;

struct SharedPhaseRewrite{
    rows:Vec<SparsePhase>,
}

/// Try a linear occurrence in a nonlinear equation as a definition.
/// It is essential that the pivot occur nowhere else in that same
/// equation. Substitution then gives a one-to-one extension of the
/// remaining solutions. Other equations may contain the pivot in
/// arbitrary supported monomials, and each is rewritten exactly.
fn find_shared_phase_rewrite(basis:&BTreeMap<PhaseTerm,SparsePhase>,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter)
    ->Result<Option<SharedPhaseRewrite>,Gf2Error>
{
    let mut before=0usize;
    for row in basis.values(){
        before=before.checked_add(phase_row_cost(row,m)?).ok_or(Gf2Error::StateBudget)?;
    }
    for (&key,row) in basis{
        for &term in row{
            m.work(1)?;
            let PhaseTerm::Linear(pivot)=term else{continue;};
            m.work(row.len())?;
            if row.iter().any(|&t|t!=term&&phase_has_variable(t,pivot)){continue;}
            if stats.nonlinear_trials>=MAX_SHARED_PHASE_TRIALS{return Ok(None);}
            stats.nonlinear_trials+=1;
            m.work(row.len())?;
            let mut rhs=row.clone();
            if !rhs.remove(&term){return Err(Gf2Error::NonIntegral);}
            let mut next=Vec::with_capacity(basis.len().saturating_sub(1));
            let mut after=0usize;
            let mut admissible=true;
            for (&other,source) in basis{
                m.work(1)?;
                if other==key{continue;}
                let Some(rewritten)=substitute_shared_phase(source,pivot,&rhs,m)?
                    else{admissible=false;break;};
                after=after.checked_add(phase_row_cost(&rewritten,m)?)
                    .ok_or(Gf2Error::StateBudget)?;
                if after>=before{admissible=false;break;}
                if !rewritten.is_empty(){next.push(rewritten);}
            }
            if admissible&&after<before{return Ok(Some(SharedPhaseRewrite{rows:next}));}
        }
    }
    Ok(None)
}

/// Optional search cannot consume more than one quarter of the
/// remaining logical work allowance per fixed-point iteration.
/// Candidates are detached, and a declined or interrupted search
/// leaves the echelon system unchanged.
fn try_shared_phase_rewrite(basis:&BTreeMap<PhaseTerm,SparsePhase>,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter)
    ->Result<Option<SharedPhaseRewrite>,Gf2Error>
{
    if stats.nonlinear_trials>=MAX_SHARED_PHASE_TRIALS{return Ok(None);}
    let allowance=m.budget.work.saturating_sub(m.stats.work)/4;
    let allowance=m.reserve_phase_trial(allowance);
    if allowance==0{return Ok(None);}
    let mut trial=TransferMeter{batch:None,
        budget:PairwiseTransferBudget{work:allowance,..m.budget},
        stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None,
    };
    let candidate=find_shared_phase_rewrite(basis,stats,&mut trial);
    let charged=trial.stats.work.min(allowance);
    stats.nonlinear_work=stats.nonlinear_work.checked_add(charged).ok_or(Gf2Error::StateBudget)?;
    m.settle_phase_trial(allowance,charged)?;
    match candidate{
        Ok(result)=>Ok(result),
        Err(Gf2Error::StateBudget)=>Ok(None),
        Err(e)=>Err(e),
    }
}

fn phase_removed_dimensions(stats:&SymbolicQuadraticStats)->Result<usize,Gf2Error>{
    stats.affine_eliminations.checked_add(stats.private_eliminations)
        .and_then(|n|n.checked_add(stats.nonlinear_eliminations))
        .ok_or(Gf2Error::StateBudget)
}


/// Select at most one explicit definition x=P from each row, and
/// at most one definition per output. A selected definition contains
/// x only as its isolated linear term. Edges connect its output to
/// other selected outputs used in its right-hand side. This graph
/// is only a branching heuristic: no equation is dropped on account
/// of the selected graph, even if it is cyclic or has unmatched rows.
///
/// Peel sinks using reverse edges. Every remaining vertex has a
/// dependency on another remaining vertex. Following one such edge
/// per step must repeat a vertex; the repeated vertex lies on an
/// actual directed cycle of the selected definitions. A cut need
/// not be a minimum feedback vertex set.
fn feedback_phase_pivot<'a>(rows:impl IntoIterator<Item=&'a SparsePhase>,
    m:&mut TransferMeter)->Result<Option<usize>,Gf2Error>
{
    let mut definitions=BTreeMap::<usize,BTreeSet<usize>>::new();
    for row in rows{
        m.work(1)?;
        let mut nonlinear=BTreeSet::<usize>::new();
        let mut all=BTreeSet::<usize>::new();
        for &term in row{
            m.work(1)?;
            visit_phase_variables(term,|v,linear|{
                m.work(1)?;
                all.insert(v);
                if !linear{nonlinear.insert(v);}
                Ok(())
            })?;
        }
        let mut output=None;
        for &term in row{
            m.work(1)?;
            if let PhaseTerm::Linear(v)=term{
                if !nonlinear.contains(&v)&&!definitions.contains_key(&v){
                    output=Some(v);break;
                }
            }
        }
        if let Some(v)=output{
            all.remove(&v);
            definitions.insert(v,all);
        }
    }
    let mut parents=BTreeMap::<usize,Vec<usize>>::new();
    let mut degree=BTreeMap::<usize,usize>::new();
    let mut ready=BTreeSet::<usize>::new();
    for (&v,deps) in &definitions{
        m.work(1)?;
        let mut n=0usize;
        for &x in deps{
            m.work(1)?;
            if definitions.contains_key(&x){
                n=n.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                parents.entry(x).or_default().push(v);
            }
        }
        degree.insert(v,n);
        if n==0{ready.insert(v);}
    }
    while let Some(v)=ready.pop_first(){
        m.work(1)?;
        if degree.remove(&v)!=Some(0){return Err(Gf2Error::NonIntegral);}
        if let Some(list)=parents.remove(&v){
            for p in list{
                m.work(1)?;
                let n=degree.get_mut(&p).ok_or(Gf2Error::NonIntegral)?;
                *n=n.checked_sub(1).ok_or(Gf2Error::NonIntegral)?;
                if *n==0{ready.insert(p);}
            }
        }
    }
    let Some((&start,_))=degree.first_key_value()else{return Ok(None);};
    let mut seen=BTreeSet::<usize>::new();
    let mut current=start;
    loop{
        m.work(1)?;
        if !seen.insert(current){return Ok(Some(current));}
        let mut next=None;
        for &v in definitions.get(&current).ok_or(Gf2Error::NonIntegral)?{
            m.work(1)?;
            if degree.contains_key(&v){next=Some(v);break;}
        }
        current=next.ok_or(Gf2Error::NonIntegral)?;
    }
}

/// Discovery is optional and charged even on decline. In particular
/// a wide acyclic graph must not exhaust the residual solver's
/// entire allowance just to establish that no selected cycle exists.
fn try_feedback_phase_pivot<'a>(rows:impl IntoIterator<Item=&'a SparsePhase>,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter)->Result<Option<usize>,Gf2Error>
{
    let allowance=(m.budget.work.saturating_sub(m.stats.work)/8).min(65_536);
    let allowance=m.reserve_phase_trial(allowance);
    if allowance==0{return Ok(None);}
    stats.feedback_checks=stats.feedback_checks.checked_add(1).ok_or(Gf2Error::StateBudget)?;
    let mut trial=TransferMeter{batch:None,
        budget:PairwiseTransferBudget{work:allowance,..m.budget},
        stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None,
    };
    let result=feedback_phase_pivot(rows,&mut trial);
    let charged=trial.stats.work.min(allowance);
    stats.feedback_work=stats.feedback_work.checked_add(charged).ok_or(Gf2Error::StateBudget)?;
    m.settle_phase_trial(allowance,charged)?;
    match result{
        Ok(pivot)=>Ok(pivot),
        Err(Gf2Error::StateBudget)=>Ok(None),
        Err(e)=>Err(e),
    }
}

/// The Boolean equation 1+prod(x_i)=0 is equivalent to x_i=1
/// for every participating coordinate. No branching or division
/// is needed. This is especially useful on the true side of a
/// feedback cut through a cycle of conditional definitions.
fn unit_monomial_phase(basis:&BTreeMap<PhaseTerm,SparsePhase>,m:&mut TransferMeter)
    ->Result<Option<(PhaseTerm,Vec<SparsePhase>)>,Gf2Error>
{
    for (&key,row) in basis{
        m.work(1)?;
        if row.len()!=2||!row.contains(&PhaseTerm::Constant){continue;}
        let vars=match key{
            PhaseTerm::Pair(a,b)=>vec![a,b],
            PhaseTerm::Triple(a,b,c)=>vec![a,b,c],
            _=>continue,
        };
        if !row.contains(&key){return Err(Gf2Error::NonIntegral);}
        m.work(vars.len())?;
        let pins=vars.into_iter().map(|v|
            [PhaseTerm::Constant,PhaseTerm::Linear(v)].into_iter().collect()).collect();
        return Ok(Some((key,pins)));
    }
    Ok(None)
}

fn sparse_phase_fixed_point(mut rows:Vec<SparsePhase>,stats:&mut SymbolicQuadraticStats,
    private:bool,m:&mut TransferMeter)->Result<Option<Vec<SparsePhase>>,Gf2Error>
{
    loop{
        let Some(mut basis)=sparse_phase_echelon(rows,stats,m)?else{return Ok(None);};
        // Every affine consequence is represented by a linear pivot
        // because higher-degree pivots are ordered above degree one.
        let pivot=basis.keys().find_map(|p|match p{
            PhaseTerm::Linear(x)=>Some(*x),_=>None,
        });
        let Some(pivot)=pivot else{
            if private{
                if let Some((key,mut pins))=unit_monomial_phase(&basis,m)?{
                    basis.remove(&key).ok_or(Gf2Error::NonIntegral)?;
                    stats.monomial_pin_rows=stats.monomial_pin_rows.checked_add(1)
                        .ok_or(Gf2Error::StateBudget)?;
                    pins.extend(basis.into_values());
                    rows=pins;
                    continue;
                }
                let peeled=peel_private_phase_chains(&mut basis,m)?;
                stats.private_incidence_visits=stats.private_incidence_visits
                    .checked_add(peeled.visits).ok_or(Gf2Error::StateBudget)?;
                if peeled.removed!=0{
                    stats.private_chain_passes=stats.private_chain_passes.checked_add(1)
                        .ok_or(Gf2Error::StateBudget)?;
                    stats.maximum_private_chain=stats.maximum_private_chain.max(peeled.maximum_chain);
                    stats.private_eliminations=stats.private_eliminations.checked_add(peeled.removed)
                        .ok_or(Gf2Error::StateBudget)?;
                    if phase_removed_dimensions(stats)?>stats.coordinate_rank{
                        return Err(Gf2Error::NonIntegral);
                    }
                }
                // A subset of echelon rows remains echelon. No
                // coefficient elimination is needed merely because
                // private definition rows were removed.
                if basis.is_empty(){return Ok(Some(Vec::new()));}
                // On larger cyclic definition systems retain the
                // original sparse equations for a feedback cut,
                // rather than growing their degrees by composition.
                // This is a strategy choice only: all rows survive.
                if basis.len()>=4&&try_feedback_phase_pivot(basis.values(),stats,m)?.is_some(){
                    return Ok(Some(basis.into_values().collect()));
                }
                if let Some(rewrite)=try_shared_phase_rewrite(&basis,stats,m)?{
                    stats.nonlinear_eliminations=stats.nonlinear_eliminations.checked_add(1)
                        .ok_or(Gf2Error::StateBudget)?;
                    if phase_removed_dimensions(stats)?>stats.coordinate_rank{
                        return Err(Gf2Error::NonIntegral);
                    }
                    rows=rewrite.rows;
                    continue;
                }
            }
            return Ok(Some(basis.into_values().collect()));
        };
        let mut equation=basis.remove(&PhaseTerm::Linear(pivot)).ok_or(Gf2Error::NonIntegral)?;
        if !equation.remove(&PhaseTerm::Linear(pivot)){return Err(Gf2Error::NonIntegral);}
        let rhs:Vec<_>=equation.into_iter().collect();
        m.work(rhs.len()+1)?;
        rows=Vec::with_capacity(basis.len());
        for row in basis.into_values(){rows.push(substitute_phase_pivot(row,pivot,&rhs,m)?);}
        stats.affine_eliminations=stats.affine_eliminations.checked_add(1)
            .ok_or(Gf2Error::StateBudget)?;
        if phase_removed_dimensions(stats)?>stats.coordinate_rank{return Err(Gf2Error::NonIntegral);}
    }
}

fn quadratic_zero(mut stats:SymbolicQuadraticStats,m:&TransferMeter)->SymbolicQuadraticContraction{
    stats.contradiction=true;
    stats.work=m.stats.work;
    SymbolicQuadraticContraction{value:0,stats}
}

/// Symbolic compensation of nonlinearly coupled support conditions.
/// Eliminate polynomial coefficient dependencies, substitute implied
/// affine equations to a fixed point, then reuse the existing exact
/// quadratic Gauss-sum kernel on the residual active coordinates.
/// This preprocessing has no 128-coordinate cap; only the residual
/// Gauss-sum kernel does. Constant positive weights on each reachable
/// support multiply once. Unsupported supports/weights permit a
/// sound contradiction but otherwise cause a decline, never an
/// approximate count.
///
/// The phase expansion still costs 2^h for residual phase rank h.
/// interface_states limits those Gauss sums; work covers sparse
/// preprocessing and a conservative polynomial operation proxy for
/// the existing unmetered Gauss-sum implementation.
pub fn contract_symbolic_quadratic_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    budget:PairwiseTransferBudget)->Result<Option<SymbolicQuadraticContraction>,Gf2Error>
{
    contract_symbolic_phase_impl(width,blocks,budget,false,SymbolicPhasePolicy::default(),None)
}

/// Exact cubic support reduction, with bounded residual branching.
/// The original quadratic-only entrypoint retains its admission
/// rules. Cubic mode uses the same sparse representation, affine
/// substitution and existing Gauss sums; it does not approximate
/// cubic equations by a quadratic relaxation.
pub fn contract_symbolic_cubic_transfer(width:usize,blocks:&[DynamicWeight<'_>],
    budget:PairwiseTransferBudget)->Result<Option<SymbolicQuadraticContraction>,Gf2Error>
{
    contract_symbolic_phase_impl(width,blocks,budget,true,SymbolicPhasePolicy::default(),None)
}

/// Search and scheduling policy. The separator width is an upper
/// bound; the planner prefers narrower admitted cuts and checks the
/// remaining state allowance before enlarging it. Parallel work is
/// opt-in and limited to one independent batch per contraction.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct SymbolicPhasePolicy{
    pub max_separator_width:usize,
    pub parallel:Option<ParallelBudget>,
    pub minimum_parallel_groups:usize,
    pub minimum_parallel_rank:usize,
}
impl Default for SymbolicPhasePolicy{
    fn default()->Self{
        Self{max_separator_width:6,parallel:None,
            minimum_parallel_groups:4,minimum_parallel_rank:24}
    }
}

/// Configurable exact symbolic phase contraction. Worker scratch
/// reservations bound the scheduled input/response payload, not the
/// full heap or thread-stack usage of the recursive phase solver.
/// Workers draw from a common atomic state/work allowance. Its
/// exhaustion returns a budget error, never a partial exact count.
/// The existing serial entrypoints remain available unchanged.
pub fn contract_symbolic_phase_planned(width:usize,blocks:&[DynamicWeight<'_>],
    budget:PairwiseTransferBudget,cubic:bool,policy:SymbolicPhasePolicy)
    ->Result<Option<SymbolicQuadraticContraction>,Gf2Error>
{
    if policy.max_separator_width>PHASE_SEPARATOR_WIDTH{
        return Err(Gf2Error::InvalidShape);
    }
    contract_symbolic_phase_impl(width,blocks,budget,cubic,policy,None)
}

/// The three measured terminal or recursive strategies. Costs are
/// normalized by their original logical work proxies, never used
/// as substitutes for state or work admission.
#[derive(Clone,Copy,Debug,Eq,PartialEq,Ord,PartialOrd)]
pub enum SymbolicPhaseRoute{Gauss,Direct,Separator}

const PHASE_CALIBRATION_SCALE:u128=1024;
const PHASE_CALIBRATION_MAX:u128=1_000_000_000*PHASE_CALIBRATION_SCALE;
const PHASE_CALIBRATION_MIN_SAMPLES:u64=3;

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct PhaseRouteCalibration{
    pub samples:u64,
    /// Exponentially smoothed nanoseconds per proxy work unit,
    /// scaled by 1024. This is measured, not a timing guarantee.
    pub scaled_nanos_per_work:u128,
}

#[derive(Clone,Debug,Default,Eq,PartialEq)]
pub struct SymbolicPhaseCalibration{
    // Coarse rank strata avoid mixing tiny setup-dominated work
    // with large kernels. Four buckets times three routes.
    buckets:[[PhaseRouteCalibration;3];4],
}

fn phase_rank_bucket(rank:usize)->usize{
    match rank{0..=8=>0,9..=20=>1,21..=64=>2,_=>3}
}

fn phase_route_index(route:SymbolicPhaseRoute)->usize{
    match route{
        SymbolicPhaseRoute::Gauss=>0,
        SymbolicPhaseRoute::Direct=>1,
        SymbolicPhaseRoute::Separator=>2,
    }
}

impl SymbolicPhaseCalibration{
    pub fn route(&self,rank:usize,route:SymbolicPhaseRoute)->PhaseRouteCalibration{
        self.buckets[phase_rank_bucket(rank)][phase_route_index(route)]
    }

    /// Accept a completed measurement. Outliers are bounded to
    /// four times (or one quarter of) the preceding estimate
    /// before the 1/4 EWMA update. Zero elapsed durations are
    /// ignored rather than making an operator appear free.
    pub fn observe(&mut self,rank:usize,route:SymbolicPhaseRoute,proxy_work:u128,elapsed_nanos:u128){
        if proxy_work==0||elapsed_nanos==0{return;}
        let entry=&mut self.buckets[phase_rank_bucket(rank)][phase_route_index(route)];
        let measured=(elapsed_nanos.saturating_mul(PHASE_CALIBRATION_SCALE)/proxy_work)
            .clamp(1,PHASE_CALIBRATION_MAX);
        entry.scaled_nanos_per_work=if entry.samples==0{measured}else{
            let prior=entry.scaled_nanos_per_work;
            let bounded=measured.clamp((prior/4).max(1),prior.saturating_mul(4).min(PHASE_CALIBRATION_MAX));
            (prior*3+bounded)/4
        }.max(1);
        entry.samples=entry.samples.saturating_add(1);
    }
}

#[derive(Clone,Copy,Default)]
struct PhaseMeasurement{
    samples:u64,
    work:u128,
    nanos:u128,
}

/// A strategy key is weaker than a result-cache key: it records
/// complete equation scopes, not polynomial coefficients. Equal
/// keys therefore do NOT imply equal counts. A stored separator is
/// just a hint and must be certified against the current equations.
/// Repeated scopes are retained because their cost can differ from
/// that of a single equation. Coordinate and row order may change.
#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct PhaseStructureKey{
    rank:usize,
    width_limit:usize,
    scopes:Vec<Vec<usize>>,
}
const PHASE_STRATEGY_ENTRIES:usize=64;
const PHASE_STRATEGY_WORDS:usize=8192;
const PHASE_STRATEGY_LOCAL_WORDS:usize=512;

#[derive(Clone,Debug,Default,Eq,PartialEq)]
struct PhaseStrategyCache{
    plans:BTreeMap<PhaseStructureKey,Vec<usize>>,
    words:usize,
}
impl PhaseStrategyCache{
    fn payload(key:&PhaseStructureKey,coordinates:&[usize])->Option<usize>{
        key.scopes.iter().try_fold(3usize.checked_add(coordinates.len())?,|n,scope|
            n.checked_add(1)?.checked_add(scope.len()))
    }

    fn remember(&mut self,key:PhaseStructureKey,coordinates:Vec<usize>){
        let Some(words)=Self::payload(&key,&coordinates)else{return;};
        if words>PHASE_STRATEGY_LOCAL_WORDS||coordinates.is_empty()
            ||coordinates.len()>key.width_limit
            ||coordinates.iter().any(|&v|v>=key.rank)
            ||coordinates.windows(2).any(|p|p[0]>=p[1]){return;}
        if self.plans.contains_key(&key){return;}
        if self.plans.len()>=PHASE_STRATEGY_ENTRIES
            ||words>PHASE_STRATEGY_WORDS.saturating_sub(self.words){return;}
        self.plans.insert(key,coordinates);
        self.words+=words;
    }

    fn merge(&mut self,learned:&Self){
        // Bounded admission, not a result store or a global cache.
        // Stable key order makes publication independent of worker
        // completion order when the set of observations is fixed.
        for (key,coordinates) in &learned.plans{
            self.remember(key.clone(),coordinates.clone());
        }
    }
}

struct PhaseCalibrationRun{
    // Immutable snapshot for the entire query, including workers.
    // Timing of one thread cannot change another thread's plan.
    prior:SymbolicPhaseCalibration,
    prior_plans:PhaseStrategyCache,
    learned_plans:Mutex<PhaseStrategyCache>,
    prior_results:Option<PhaseResultHistory>,
    touched_results:Mutex<BTreeSet<PhaseResidualKey>>,
    learned_results:Mutex<Option<PhaseMemoStore>>,
    observations:Mutex<[[PhaseMeasurement;3];4]>,
}

impl PhaseCalibrationRun{
    fn new(prior:SymbolicPhaseCalibration)->Self{
        Self::with_plans(prior,PhaseStrategyCache::default())
    }

    fn with_plans(prior:SymbolicPhaseCalibration,prior_plans:PhaseStrategyCache)->Self{
        Self{prior,prior_plans,learned_plans:Mutex::new(PhaseStrategyCache::default()),
            prior_results:None,touched_results:Mutex::new(BTreeSet::new()),
            learned_results:Mutex::new(None),
            observations:Mutex::new([[PhaseMeasurement::default();3];4])}
    }

    fn with_results(mut self,history:PhaseResultHistory)->Self{
        self.prior_results=Some(history);
        self
    }

    fn historical_value(&self,key:&PhaseResidualKey)->Option<TransferNatural>{
        let entry=self.prior_results.as_ref()?.entries.get(key)?;
        // At most the number of retained history entries can be
        // touched. No counting or arithmetic while holding the lock.
        if let Ok(mut touched)=self.touched_results.lock(){
            if !touched.contains(key){touched.insert(key.clone());}
        }
        Some(TransferNatural::Exact(entry.value))
    }

    fn stage_results(&self,store:PhaseMemoStore){
        if self.prior_results.is_some(){
            if let Ok(mut learned)=self.learned_results.lock(){*learned=Some(store);}
        }
    }

    fn publish_results(&self,destination:&mut PhaseResultHistory){
        if self.prior_results.is_none(){return;}
        let (Ok(touched),Ok(mut learned))=(self.touched_results.lock(),self.learned_results.lock())
            else{return;};
        let store=learned.take().unwrap_or_default();
        destination.commit(&touched,store);
    }

    fn publish_plans(&self,destination:&mut PhaseStrategyCache){
        if let Ok(learned)=self.learned_plans.lock(){destination.merge(&learned);}
    }

    fn record(&self,rank:usize,route:SymbolicPhaseRoute,proxy_work:u128,elapsed_nanos:u128){
        if proxy_work==0||elapsed_nanos==0{return;}
        // Instrumentation must not change the mathematical outcome.
        // On poisoning, discard this optional observation.
        if let Ok(mut observations)=self.observations.lock(){
            let entry=&mut observations[phase_rank_bucket(rank)][phase_route_index(route)];
            entry.samples=entry.samples.saturating_add(1);
            entry.work=entry.work.saturating_add(proxy_work);
            entry.nanos=entry.nanos.saturating_add(elapsed_nanos);
        }
    }

    fn finish(&self,profile:&mut SymbolicPhaseCalibration){
        let Ok(observations)=self.observations.lock()else{return;};
        let ranks=[8usize,20,64,65];
        let routes=[SymbolicPhaseRoute::Gauss,SymbolicPhaseRoute::Direct,SymbolicPhaseRoute::Separator];
        // Deterministic order, independent of thread completion
        // order. Aggregate one work-weighted sample per stratum
        // per successful contraction rather than over-weighting a
        // query with thousands of nearly identical subproblems.
        for (i,&rank) in ranks.iter().enumerate(){
            for (j,&route) in routes.iter().enumerate(){
                let entry=observations[i][j];
                if entry.samples!=0{profile.observe(rank,route,entry.work,entry.nanos);}
            }
        }
    }
}

/// A reusable opt-in session with process-local calibration.
/// No global state, dependency, persistent file or background
/// thread. Only successful complete contractions train the model;
/// failed/declined evaluations leave it unchanged. The ordinary
/// deterministic entrypoints do not read a clock.
#[derive(Clone,Debug,Default)]
pub struct SymbolicPhaseSession{
    calibration:SymbolicPhaseCalibration,
    strategies:PhaseStrategyCache,
    results:PhaseResultHistory,
}

impl SymbolicPhaseSession{
    pub fn new(calibration:SymbolicPhaseCalibration)->Self{
        Self{calibration,strategies:PhaseStrategyCache::default(),results:PhaseResultHistory::default()}
    }
    pub fn calibration(&self)->&SymbolicPhaseCalibration{&self.calibration}
    pub fn reset_calibration(&mut self){self.calibration=SymbolicPhaseCalibration::default();}
    pub fn cached_strategies(&self)->usize{self.strategies.plans.len()}
    pub fn strategy_words(&self)->usize{self.strategies.words}
    pub fn clear_strategies(&mut self){self.strategies=PhaseStrategyCache::default();}
    pub fn cached_results(&self)->usize{self.results.entries.len()}
    pub fn cached_result_terms(&self)->usize{self.results.terms}
    pub fn clear_results(&mut self){self.results=PhaseResultHistory::default();}

    /// Reuse exact subcounts from prior successful incremental calls.
    /// Cached work consumes no enumeration states, but current input
    /// validation, symbolic reduction, key generation and arithmetic
    /// still use the current budget. The bounded history snapshot
    /// and publication are session bookkeeping, not enumeration.
    pub fn evaluate_incremental(&mut self,width:usize,blocks:&[DynamicWeight<'_>],
        budget:PairwiseTransferBudget,cubic:bool,policy:SymbolicPhasePolicy)
        ->Result<Option<SymbolicQuadraticContraction>,Gf2Error>
    {
        if policy.max_separator_width>PHASE_SEPARATOR_WIDTH{return Err(Gf2Error::InvalidShape);}
        let run=Arc::new(PhaseCalibrationRun::with_plans(self.calibration.clone(),self.strategies.clone())
            .with_results(self.results.clone()));
        let result=contract_symbolic_phase_impl(width,blocks,budget,cubic,policy,Some(run.clone()))?;
        if result.is_some(){
            run.finish(&mut self.calibration);
            run.publish_plans(&mut self.strategies);
            run.publish_results(&mut self.results);
        }
        Ok(result)
    }

    pub fn evaluate(&mut self,width:usize,blocks:&[DynamicWeight<'_>],
        budget:PairwiseTransferBudget,cubic:bool,policy:SymbolicPhasePolicy)
        ->Result<Option<SymbolicQuadraticContraction>,Gf2Error>
    {
        if policy.max_separator_width>PHASE_SEPARATOR_WIDTH{return Err(Gf2Error::InvalidShape);}
        let run=Arc::new(PhaseCalibrationRun::with_plans(self.calibration.clone(),self.strategies.clone()));
        let result=contract_symbolic_phase_impl(width,blocks,budget,cubic,policy,Some(run.clone()))?;
        if result.is_some(){
            run.finish(&mut self.calibration);
            run.publish_plans(&mut self.strategies);
        }
        Ok(result)
    }
}

fn contract_symbolic_phase_impl(width:usize,blocks:&[DynamicWeight<'_>],
    budget:PairwiseTransferBudget,cubic:bool,policy:SymbolicPhasePolicy,
    calibration:Option<Arc<PhaseCalibrationRun>>)
    ->Result<Option<SymbolicQuadraticContraction>,Gf2Error>
{
    let mut m=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
        reduction:None,symmetry:None,global:None};
    let basis=prepare_transfer_basis(width,blocks,&mut m)?;
    let mut stats=SymbolicQuadraticStats{coordinate_rank:basis.rank,..Default::default()};
    let mut rows=Vec::new();
    let mut scalar=TransferNatural::ONE;
    for (block,local) in blocks.iter().zip(&basis.locals){
        let Some((phase,weight))=sparse_support_phase(block,local,&basis.expressions,if cubic{3}else{2},&mut m)?
            else{stats.unsupported_factors+=1;continue;};
        if let Some(w)=weight{scalar=scalar.mul(TransferNatural::Exact(w));}
        else{stats.unsupported_factors+=1;}
        if !phase.is_empty(){
            stats.quadratic_equations+=usize::from(matches!(phase.last(),Some(PhaseTerm::Pair(..))));
            stats.cubic_equations+=usize::from(matches!(phase.last(),Some(PhaseTerm::Triple(..))));
            rows.push(phase);
        }
    }
    let complete=stats.unsupported_factors==0;
    let Some(rows)=sparse_phase_fixed_point(rows,&mut stats,cubic&&complete,&mut m)?
        else{return Ok(Some(quadratic_zero(stats,&m)));};
    if !complete{return Ok(None);}
    let removed=phase_removed_dimensions(&stats)?;
    let free=width.checked_sub(removed).ok_or(Gf2Error::NonIntegral)?;
    stats.residual_phase_rank=rows.len();
    let mut active=phase_coordinates(&rows,&mut m)?;
    stats.residual_coordinates=active.len();
    if active.len()>free{return Err(Gf2Error::NonIntegral);}
    let mut memo=PhaseResidualMemo{policy,calibration,..Default::default()};
    let Some(count)=count_sparse_residual(rows,&mut active,free,&mut stats,&mut m,cubic,0,&mut memo)?
        else{return Ok(None);};
    let value=scalar.mul(count).value()?;
    // Stage only after checked root arithmetic succeeds. The
    // session publishes nothing on error or structural decline.
    if let Some(run)=memo.calibration.clone(){
        if run.prior_results.is_some(){
            if let Some(store)=memo.into_completed_store(){run.stage_results(store);}
        }
    }
    stats.work=m.stats.work;
    Ok(Some(SymbolicQuadraticContraction{value,stats}))
}

fn phase_coordinates(rows:&[SparsePhase],m:&mut TransferMeter)->Result<BTreeSet<usize>,Gf2Error>{
    let mut used=BTreeSet::<usize>::new();
    for row in rows{
        for &t in row{
            m.work(1)?;
            match t{
                PhaseTerm::Constant=>{},
                PhaseTerm::Linear(x)=>{used.insert(x);},
                PhaseTerm::Pair(a,b)=>{used.insert(a);used.insert(b);},
                PhaseTerm::Triple(a,b,c)=>{used.insert(a);used.insert(b);used.insert(c);},
            }
        }
    }
    Ok(used)
}


/// Partition whole equations, not individual monomials. Terms on
/// different variable sets inside one equation can still couple
/// those sets by XOR. Joining all rows sharing any variable gives
/// disjoint Cartesian solution spaces. A constant-only nonzero row
/// is handled before this partition (it has no solutions).
fn residual_component_labels(rows:&[SparsePhase],m:&mut TransferMeter)
    ->Result<Option<Vec<usize>>,Gf2Error>
{
    if rows.len()<2{return Ok(None);}
    m.work(rows.len())?;
    let mut union=super::Components::new(rows.len());
    let mut owners=BTreeMap::<usize,usize>::new();
    for (i,row) in rows.iter().enumerate(){
        m.work(1)?;
        for &term in row{
            m.work(1)?;
            visit_phase_variables(term,|v,_|{
                m.work(1)?;
                if let Some(&j)=owners.get(&v){union.join(i,j);}
                else{owners.insert(v,i);}
                Ok(())
            })?;
        }
    }
    m.work(rows.len())?;
    let labels:Vec<_>=(0..rows.len()).map(|i|union.root(i)).collect();
    if labels.iter().all(|&x|x==labels[0]){Ok(None)}
    else{Ok(Some(labels))}
}

const PHASE_MEMO_ENTRIES:usize=256;
const PHASE_MEMO_TERMS:usize=16_384;
const PHASE_MEMO_LOCAL_TERMS:usize=256;

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct PhaseResidualKey{
    rank:usize,
    rows:Vec<SparsePhase>,
}

#[derive(Default)]
struct PhaseMemoStore{
    values:BTreeMap<PhaseResidualKey,TransferNatural>,
    terms:usize,
}
#[derive(Default)]
struct PhaseResidualMemo{
    values:BTreeMap<PhaseResidualKey,TransferNatural>,
    terms:usize,
    shared:Option<Arc<Mutex<PhaseMemoStore>>>,
    calibration:Option<Arc<PhaseCalibrationRun>>,
    policy:SymbolicPhasePolicy,
    parallel_used:bool,
}

/// Historical entries contain only representable exact counts of
/// active coordinates. Overflow-class values are useful within one
/// query but are deliberately excluded from the reusable history.
/// Coefficients, constants and complete rows are in the key; scalar
/// factor weights and unused coordinates are outside it.
#[derive(Clone,Debug,Eq,PartialEq)]
struct PhaseHistoryEntry{
    value:u128,
    terms:usize,
    generation:u64,
}

#[derive(Clone,Debug,Default,Eq,PartialEq)]
struct PhaseResultHistory{
    entries:BTreeMap<PhaseResidualKey,PhaseHistoryEntry>,
    terms:usize,
    generation:u64,
}

impl PhaseResultHistory{
    fn payload(key:&PhaseResidualKey)->Option<usize>{
        key.rows.iter().try_fold(0usize,|n,row|n.checked_add(row.len().max(1)))
    }

    fn commit(&mut self,touched:&BTreeSet<PhaseResidualKey>,store:PhaseMemoStore){
        self.generation=self.generation.saturating_add(1);
        for key in touched{
            if let Some(entry)=self.entries.get_mut(key){entry.generation=self.generation;}
        }
        // Query-local exact completions are published in key order.
        // Entries touched or computed in this generation are equally
        // recent. Evict old entries by generation, then by exact key.
        for (key,value) in store.values{
            let TransferNatural::Exact(value)=value else{continue;};
            let Some(terms)=Self::payload(&key)else{continue;};
            if terms>PHASE_MEMO_LOCAL_TERMS||terms>PHASE_MEMO_TERMS{continue;}
            if let Some(old)=self.entries.get_mut(&key){
                // The live memo checks consistency against history.
                debug_assert_eq!(old.value,value);
                old.generation=self.generation;
                continue;
            }
            while self.entries.len()>=PHASE_MEMO_ENTRIES
                ||terms>PHASE_MEMO_TERMS.saturating_sub(self.terms){
                let Some(victim)=self.entries.iter().min_by(|(ka,a),(kb,b)|
                    (a.generation,*ka).cmp(&(b.generation,*kb))).map(|(key,_)|key.clone())
                    else{break;};
                if let Some(old)=self.entries.remove(&victim){self.terms-=old.terms;}
            }
            if self.entries.len()<PHASE_MEMO_ENTRIES
                &&terms<=PHASE_MEMO_TERMS.saturating_sub(self.terms){
                self.entries.insert(key,PhaseHistoryEntry{value,terms,generation:self.generation});
                self.terms+=terms;
            }
        }
    }
}

/// Canonical under order-preserving renumbering of active coordinates
/// and reordering of equations. This is intentionally not an
/// arbitrary graph-isomorphism or polynomial-equivalence oracle.
/// Equal keys prove identical Boolean systems. No probabilistic
/// hashes, scalar weights or unused coordinates enter the key.
fn residual_memo_key(rows:&[SparsePhase],used:&BTreeSet<usize>,m:&mut TransferMeter)
    ->Result<Option<(PhaseResidualKey,usize)>,Gf2Error>
{
    let mut terms=0usize;
    for row in rows{
        m.work(1)?;
        terms=terms.checked_add(row.len().max(1)).ok_or(Gf2Error::StateBudget)?;
        if terms>PHASE_MEMO_LOCAL_TERMS{return Ok(None);}
    }
    let estimate=terms.checked_mul(8).and_then(|n|n.checked_add(used.len()))
        .ok_or(Gf2Error::StateBudget)?;
    // Cache discovery is optional. Leave room for actual evaluation.
    if estimate>m.budget.work.saturating_sub(m.stats.work)/8{return Ok(None);}
    m.work(estimate)?;
    let ids:BTreeMap<_,_>=used.iter().enumerate().map(|(i,&v)|(v,i)).collect();
    let mut normalized=Vec::with_capacity(rows.len());
    for row in rows{
        let mut next=SparsePhase::new();
        for &term in row{
            let get=|v:&usize|ids.get(v).copied().ok_or(Gf2Error::NonIntegral);
            let renamed=match term{
                PhaseTerm::Constant=>PhaseTerm::Constant,
                PhaseTerm::Linear(a)=>PhaseTerm::Linear(get(&a)?),
                PhaseTerm::Pair(a,b)=>PhaseTerm::Pair(get(&a)?,get(&b)?),
                PhaseTerm::Triple(a,b,c)=>PhaseTerm::Triple(get(&a)?,get(&b)?,get(&c)?),
            };
            next.insert(renamed);
        }
        normalized.push(next);
    }
    normalized.sort_unstable();
    normalized.dedup();
    Ok(Some((PhaseResidualKey{rank:used.len(),rows:normalized},terms)))
}

impl PhaseResidualMemo{
    fn lookup(&self,key:&PhaseResidualKey,stats:&mut SymbolicQuadraticStats)
        ->Result<Option<TransferNatural>,Gf2Error>
    {
        let local=if let Some(shared)=&self.shared{
            let store=shared.lock().map_err(|_|Gf2Error::NonIntegral)?;
            let value=store.values.get(key).copied();
            if value.is_some(){
                stats.parallel_shared_memo_hits=stats.parallel_shared_memo_hits.checked_add(1)
                    .ok_or(Gf2Error::StateBudget)?;
            }
            value
        }else{self.values.get(key).copied()};
        if local.is_some(){return Ok(local);}
        if let Some(value)=self.calibration.as_ref().and_then(|run|run.historical_value(key)){
            stats.historical_memo_hits=stats.historical_memo_hits.checked_add(1)
                .ok_or(Gf2Error::StateBudget)?;
            return Ok(Some(value));
        }
        Ok(None)
    }

    fn into_completed_store(self)->Option<PhaseMemoStore>{
        if let Some(shared)=self.shared{
            // All scoped workers are joined before root completion.
            // If another owner remains, decline optional publication.
            Arc::try_unwrap(shared).ok()?.into_inner().ok()
        }else{
            Some(PhaseMemoStore{values:self.values,terms:self.terms})
        }
    }

    fn remember(&mut self,key:PhaseResidualKey,terms:usize,value:TransferNatural,
        stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter)->Result<(),Gf2Error>
    {
        // Charge before locking. No evaluation or recursive work
        // takes place while the shared store is locked. Concurrent
        // identical completions are idempotent and must agree.
        if let Some(old)=self.calibration.as_ref().and_then(|run|run.prior_results.as_ref())
            .and_then(|history|history.entries.get(&key)){
            if value!=TransferNatural::Exact(old.value){return Err(Gf2Error::NonIntegral);}
            return Ok(());
        }
        if terms>m.remaining_phase_work(){return Ok(());}
        if let Some(shared)=&self.shared{
            m.work(terms)?;
            let mut store=shared.lock().map_err(|_|Gf2Error::NonIntegral)?;
            if let Some(&old)=store.values.get(&key){
                if old!=value{return Err(Gf2Error::NonIntegral);}
                return Ok(());
            }
            if store.values.len()>=PHASE_MEMO_ENTRIES
                ||terms>PHASE_MEMO_TERMS.saturating_sub(store.terms){return Ok(());}
            store.values.insert(key,value);
            store.terms=store.terms.checked_add(terms).ok_or(Gf2Error::StateBudget)?;
            stats.component_memo_entries=store.values.len();
            stats.component_memo_terms=store.terms;
        }else{
            if let Some(&old)=self.values.get(&key){
                if old!=value{return Err(Gf2Error::NonIntegral);}
                return Ok(());
            }
            if self.values.len()>=PHASE_MEMO_ENTRIES
                ||terms>PHASE_MEMO_TERMS.saturating_sub(self.terms){return Ok(());}
            m.work(terms)?;
            self.values.insert(key,value);
            self.terms=self.terms.checked_add(terms).ok_or(Gf2Error::StateBudget)?;
            stats.component_memo_entries=self.values.len();
            stats.component_memo_terms=self.terms;
        }
        Ok(())
    }
}

#[derive(Clone,Copy)]
struct PhaseJobShape{
    rank:usize,
    terms:usize,
    responses:usize,
}

struct PhaseJobResult<T>{
    value:Option<T>,
    work:usize,
    stats:SymbolicQuadraticStats,
}

/// Dynamic largest-ready-job scheduling with a shared atomic
/// state/work ledger. No worker is limited by an arbitrary equal
/// share of the total resources. Each worker uses a serial policy,
/// a scoped resource ledger and a shared exact-result cache.
/// Scratch reservations cover scheduled payload only.
fn execute_phase_batch<T:Send,F:Fn(usize,PairwiseTransferBudget,SymbolicPhasePolicy,
    Arc<PhaseBatchLedger>,Arc<Mutex<PhaseMemoStore>>)
    ->Result<PhaseJobResult<T>,Gf2Error>+Sync>(
    shapes:&[PhaseJobShape],stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,
    memo:&mut PhaseResidualMemo,run:F
)->Result<Option<Vec<Option<T>>>,Gf2Error>
{
    let Some(policy)=memo.policy.parallel else{return Ok(None);};
    if memo.parallel_used||policy.workers<2
        ||shapes.len()<memo.policy.minimum_parallel_groups.max(2){
        return Ok(None);
    }
    let rank=shapes.iter().try_fold(0usize,|n,s|n.checked_add(s.rank)
        .ok_or(Gf2Error::StateBudget))?;
    if rank<memo.policy.minimum_parallel_rank{return Ok(None);}
    let n=shapes.len();
    let remaining_states=m.budget.interface_states.checked_sub(stats.branch_states)
        .and_then(|n|n.checked_sub(stats.gauss_sums)).ok_or(Gf2Error::StateBudget)?;
    let states=remaining_states.min(policy.states);
    let remaining_work=m.budget.work.saturating_sub(m.stats.work);
    // Reserve aggregation and bookkeeping headroom for the caller.
    let work=remaining_work-remaining_work/4;
    if work/n<64{return Ok(None);}
    let mut jobs=Vec::with_capacity(n);
    for shape in shapes{
        m.work(1)?;
        let scratch=shape.terms.checked_mul(8)
            .and_then(|v|shape.rank.checked_mul(2).and_then(|r|v.checked_add(r)))
            .and_then(|v|shape.responses.checked_mul(4).and_then(|r|v.checked_add(r)))
            .ok_or(Gf2Error::StateBudget)?;
        if scratch>policy.scratch_words{return Ok(None);}
        // The scheduler admits scratch here. Actual state charges
        // are made by the shared ledger before symbolic expansion.
        jobs.push(Job{states:0,scratch_words:scratch,
            estimated_cost:(shape.terms as u128).saturating_mul(shape.responses as u128)
                .saturating_mul((shape.rank as u128)+1)});
    }
    // Building the batch itself consumes work; do not launch if
    // that would eat into the workers' reserved aggregate quotas.
    if work>m.budget.work.saturating_sub(m.stats.work){return Ok(None);}
    memo.parallel_used=true;
    let local_policy=SymbolicPhasePolicy{parallel:None,..memo.policy};
    let ledger=Arc::new(PhaseBatchLedger{work:AtomicUsize::new(work),states:AtomicUsize::new(states)});
    let shared=Arc::new(Mutex::new(PhaseMemoStore{
        values:std::mem::take(&mut memo.values),terms:std::mem::take(&mut memo.terms),
    }));
    memo.shared=Some(shared.clone());
    let local_budget=PairwiseTransferBudget{work,interface_states:states,..m.budget};
    let (results,scheduling)=parallel::execute(&jobs,ParallelBudget{
        states:0, ..policy
    },|i|run(i,local_budget,local_policy,ledger.clone(),shared.clone()))?;
    let consumed_work=work-ledger.work.load(Ordering::Relaxed);
    let consumed_states=states-ledger.states.load(Ordering::Relaxed);
    stats.parallel_batches=stats.parallel_batches.checked_add(1).ok_or(Gf2Error::StateBudget)?;
    stats.parallel_jobs=stats.parallel_jobs.checked_add(scheduling.jobs).ok_or(Gf2Error::StateBudget)?;
    stats.parallel_workers=stats.parallel_workers.max(scheduling.workers);
    stats.parallel_reserved_states=stats.parallel_reserved_states.checked_add(states)
        .ok_or(Gf2Error::StateBudget)?;
    stats.parallel_peak_scratch_words=stats.parallel_peak_scratch_words.max(scheduling.peak_scratch_words);
    let mut out=Vec::with_capacity(n);
    let mut reported_work=0usize;
    let mut reported_states=0usize;
    for result in results{
        let actual=result.stats.branch_states.checked_add(result.stats.gauss_sums)
            .ok_or(Gf2Error::StateBudget)?;
        reported_work=reported_work.checked_add(result.work).ok_or(Gf2Error::StateBudget)?;
        reported_states=reported_states.checked_add(actual).ok_or(Gf2Error::StateBudget)?;
        merge_phase_parallel_stats(stats,&result.stats)?;
        out.push(result.value);
    }
    if reported_work!=consumed_work||reported_states!=consumed_states{
        return Err(Gf2Error::NonIntegral);
    }
    m.work(consumed_work)?;
    stats.parallel_consumed_states=stats.parallel_consumed_states.checked_add(consumed_states)
        .ok_or(Gf2Error::StateBudget)?;
    let store=shared.lock().map_err(|_|Gf2Error::NonIntegral)?;
    stats.component_memo_entries=store.values.len();
    stats.component_memo_terms=store.terms;
    if stats.branch_states.checked_add(stats.gauss_sums).ok_or(Gf2Error::StateBudget)?
        >m.budget.interface_states{return Err(Gf2Error::NonIntegral);}
    Ok(Some(out))
}

fn merge_phase_parallel_stats(stats:&mut SymbolicQuadraticStats,local:&SymbolicQuadraticStats)
    ->Result<(),Gf2Error>
{
    merge_phase_branch_stats(stats,local)?;
    // Worker stats already report their own nested branch counters;
    // those must not be interpreted as root eliminated dimensions.
    stats.branch_nonlinear_eliminations=stats.branch_nonlinear_eliminations
        .checked_add(local.branch_nonlinear_eliminations).ok_or(Gf2Error::StateBudget)?;
    macro_rules! add{($($field:ident),* $(,)?)=>{$(
        stats.$field=stats.$field.checked_add(local.$field).ok_or(Gf2Error::StateBudget)?;
    )*};}
    add!(gauss_sums,branch_states,feedback_branches,component_splits,
        component_evaluations,component_memo_hits,historical_memo_hits,parallel_shared_memo_hits,separator_trials,
        separator_splits,separator_states,separator_local_evaluations,
        separator_local_reuses,separator_work,cost_decisions,calibrated_decisions,
        strategy_hits,strategy_rejections,strategy_candidates,direct_contractions,direct_states,
        direct_work,gauss_contractions);
    stats.selected_separator_cost=stats.selected_separator_cost.saturating_add(local.selected_separator_cost);
    stats.maximum_component_rank=stats.maximum_component_rank.max(local.maximum_component_rank);
    stats.maximum_separator_rank=stats.maximum_separator_rank.max(local.maximum_separator_rank);
    // Memo entries/terms are live in the parent's cache only.
    // Worker cache payloads disappear when their scoped jobs finish.
    Ok(())
}

fn phase_job_terms(rows:&[SparsePhase],m:&mut TransferMeter)->Result<usize,Gf2Error>{
    let mut terms=0usize;
    for row in rows{
        m.work(1)?;
        terms=terms.checked_add(row.len().max(1)).ok_or(Gf2Error::StateBudget)?;
    }
    Ok(terms)
}

fn try_parallel_phase_components(parts:&[(Vec<SparsePhase>,BTreeSet<usize>)],
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,cubic:bool,depth:usize,
    memo:&mut PhaseResidualMemo)->Result<Option<Vec<Option<TransferNatural>>>,Gf2Error>
{
    if memo.policy.parallel.is_none()||memo.parallel_used{return Ok(None);}
    // Preserve the established shared memo for small/repeated jobs.
    // Parallel independent jobs are intended for nontrivial cores.
    if parts.iter().all(|(_,used)|used.len()<12){return Ok(None);}
    let mut shapes=Vec::with_capacity(parts.len());
    let mut unique=Vec::<usize>::new();
    let mut mapping=Vec::with_capacity(parts.len());
    let mut keys=BTreeMap::<PhaseResidualKey,usize>::new();
    for (i,(rows,used)) in parts.iter().enumerate(){
        if let Some((key,_))=residual_memo_key(rows,used,m)?{
            if let Some(&j)=keys.get(&key){mapping.push(j);continue;}
            keys.insert(key,unique.len());
        }
        mapping.push(unique.len());
        unique.push(i);
        shapes.push(PhaseJobShape{rank:used.len(),terms:phase_job_terms(rows,m)?,responses:1});
    }
    let calibration=memo.calibration.clone();
    let result=execute_phase_batch(&shapes,stats,m,memo,|i,budget,policy,ledger,shared|{
        let (rows,used)=&parts[unique[i]];
        let mut local_meter=TransferMeter{batch:Some(ledger),budget,stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let terms=phase_job_terms(rows,&mut local_meter)?;
        local_meter.work(terms.checked_add(used.len()).ok_or(Gf2Error::StateBudget)?)?;
        let mut local_stats=SymbolicQuadraticStats::default();
        let mut local_memo=PhaseResidualMemo{policy,shared:Some(shared),calibration:calibration.clone(),..Default::default()};
        let mut active=used.clone();
        let value=count_sparse_residual(rows.clone(),&mut active,used.len(),
            &mut local_stats,&mut local_meter,cubic,depth,&mut local_memo)?;
        Ok(PhaseJobResult{value,work:local_meter.stats.work,stats:local_stats})
    })?;
    if let Some(values)=result{
        stats.parallel_coalesced_jobs=stats.parallel_coalesced_jobs.checked_add(parts.len()-unique.len())
            .ok_or(Gf2Error::StateBudget)?;
        Ok(Some(mapping.into_iter().map(|i|values[i]).collect()))
    }else{Ok(None)}
}

/// Separate free directions from the actual active residual before
/// component discovery or memo lookup. The multiplicity of unused
/// coordinates is applied once at this level, never in the cached
/// active count. Independent component counts multiply in the
/// overflow-class semiring, including exact annihilation by zero.
fn count_sparse_residual(rows:Vec<SparsePhase>,used:&mut BTreeSet<usize>,free:usize,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,cubic:bool,depth:usize,
    memo:&mut PhaseResidualMemo)->Result<Option<TransferNatural>,Gf2Error>
{
    let rank=used.len();
    let unused=free.checked_sub(rank).ok_or(Gf2Error::NonIntegral)?;
    if rows.is_empty(){
        if rank!=0{return Err(Gf2Error::NonIntegral);}
        return Ok(Some(transfer_free_multiplier(free)));
    }
    for row in &rows{
        m.work(1)?;
        if row.len()==1&&row.contains(&PhaseTerm::Constant){
            return Ok(Some(TransferNatural::ZERO));
        }
    }
    if let Some(labels)=residual_component_labels(&rows,m)?{
        stats.component_splits=stats.component_splits.checked_add(1)
            .ok_or(Gf2Error::StateBudget)?;
        let mut groups=BTreeMap::<usize,Vec<SparsePhase>>::new();
        for (row,label) in rows.into_iter().zip(labels){
            m.work(1)?;
            groups.entry(label).or_default().push(row);
        }
        // Verify the exact rank partition before multiplying any
        // partial result. Empty equations are harmless rank-zero
        // components. Every nonconstant variable belongs to one.
        let mut parts=Vec::with_capacity(groups.len());
        let mut total_rank=0usize;
        for (_,mut rows) in groups{
            rows.retain(|row|!row.is_empty());
            let active=phase_coordinates(&rows,m)?;
            total_rank=total_rank.checked_add(active.len()).ok_or(Gf2Error::StateBudget)?;
            parts.push((rows,active));
        }
        if total_rank!=rank{return Err(Gf2Error::NonIntegral);}
        let mut product=transfer_free_multiplier(unused);
        // Prefer smaller components first to expose cheap zero
        // certificates, and keep deterministic order for ties.
        m.work(parts.len())?;
        parts.sort_by_key(|(_,active)|active.len());
        if let Some(values)=try_parallel_phase_components(&parts,stats,m,cubic,depth,memo)?{
            // A proven zero closes even if a different component
            // structurally declined. Otherwise all counts are needed.
            if values.iter().any(|v|*v==Some(TransferNatural::ZERO)){
                return Ok(Some(TransferNatural::ZERO));
            }
            for value in values{
                let Some(value)=value else{return Ok(None);};
                product=product.mul(value);
            }
            return Ok(Some(product));
        }
        for (rows,mut active) in parts{
            let local_rank=active.len();
            let Some(value)=count_sparse_residual(rows,&mut active,local_rank,
                stats,m,cubic,depth,memo)?else{return Ok(None);};
            product=product.mul(value);
            if product==TransferNatural::ZERO{break;}
        }
        return Ok(Some(product));
    }
    stats.maximum_component_rank=stats.maximum_component_rank.max(rank);
    let key=residual_memo_key(&rows,used,m)?;
    if let Some((key,_))=&key{
        if let Some(value)=memo.lookup(key,stats)?{
            stats.component_memo_hits=stats.component_memo_hits.checked_add(1)
                .ok_or(Gf2Error::StateBudget)?;
            return Ok(Some(value.mul(transfer_free_multiplier(unused))));
        }
    }
    stats.component_evaluations=stats.component_evaluations.checked_add(1)
        .ok_or(Gf2Error::StateBudget)?;
    let Some(value)=count_sparse_connected(rows,used,rank,stats,m,cubic,depth,memo)?
        else{return Ok(None);};
    if let Some((key,terms))=key{
        // A recursive branch may already have populated an
        // equivalent entry. Only new retained keys are charged.
        memo.remember(key,terms,value,stats,m)?;
    }
    Ok(Some(value.mul(transfer_free_multiplier(unused))))
}


/// A separator is a set of actual free coordinate IDs, not a set
/// of monomials. Each group owns complete equations and disjoint
/// nonseparator coordinates. Its mask records exactly which fixed
/// coordinates appear in its original equations.
struct PhaseSeparatorGroup{
    rows:Vec<usize>,
    rank:usize,
    mask:usize,
}

struct PhaseSeparatorPlan{
    coordinates:Vec<usize>,
    groups:Vec<PhaseSeparatorGroup>,
    maximum_rank:usize,
    estimated_work:u128,
}

const PHASE_SEPARATOR_CANDIDATES:usize=12;
const PHASE_SEPARATOR_TRIALS:usize=64;
const PHASE_SEPARATOR_WIDTH:usize=6;

/// The direct and Gauss work formulas are shared by planning and
/// execution. Estimates are logical work proxies, not wall-clock
/// timings. Saturation is used only for cost ranking, never for a
/// mathematical count.
#[derive(Clone,Copy,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct PhaseCost{
    work:u128,
    states:u128,
}

/// Compare only admitted routes. Use calibrated scores when every
/// contender has enough measurements in this rank stratum;
/// otherwise compare the original proxies on the same scale.
/// No exploration is forced: unobserved routes may remain
/// uncalibrated until a workload naturally selects them.
fn choose_phase_route(rank:usize,candidates:&[(SymbolicPhaseRoute,PhaseCost)],
    calibration:Option<&SymbolicPhaseCalibration>)
    ->Option<(SymbolicPhaseRoute,bool)>
{
    let calibrated=candidates.len()>1&&calibration.map_or(false,|p|
        candidates.iter().all(|&(route,_)|p.route(rank,route).samples>=PHASE_CALIBRATION_MIN_SAMPLES));
    candidates.iter().min_by_key(|&&(route,cost)|{
        let score=if calibrated{
            // The common fixed-point scale need not be divided out.
            cost.work.saturating_mul(calibration.map_or(1,|p|p.route(rank,route).scaled_nanos_per_work))
        }else{cost.work};
        (score,usize::from(route==SymbolicPhaseRoute::Separator),cost.states,route)
    }).map(|&(route,_)|(route,calibrated))
}

fn phase_measure_start(memo:&PhaseResidualMemo)->Option<std::time::Instant>{
    memo.calibration.as_ref().map(|_|std::time::Instant::now())
}

fn phase_measure_end(memo:&PhaseResidualMemo,start:Option<std::time::Instant>,
    rank:usize,route:SymbolicPhaseRoute,proxy_work:u128)
{
    if let (Some(run),Some(start))=(&memo.calibration,start){
        run.record(rank,route,proxy_work,start.elapsed().as_nanos());
    }
}

fn phase_cost_states(bits:usize)->u128{
    1u128.checked_shl(u32::try_from(bits).unwrap_or(u32::MAX)).unwrap_or(u128::MAX)
}

fn phase_gauss_cost(rank:usize,rows:usize)->PhaseCost{
    let d=(rank as u128)+1;
    let h=rows as u128;
    let sums=phase_cost_states(rows);
    let per_sum=d.saturating_pow(3).saturating_mul(8);
    let prep=h.saturating_pow(2).saturating_mul(d).saturating_mul(4);
    PhaseCost{work:prep.saturating_add(sums.saturating_mul(per_sum)),states:sums}
}

const MAX_DIRECT_PHASE_RANK:usize=20;

fn phase_direct_cost(rank:usize,rows:usize,terms:usize)->PhaseCost{
    let states=phase_cost_states(rank);
    let setup=(rank as u128).saturating_add(rows as u128)
        .saturating_add((terms as u128).saturating_mul(4));
    let per_state=1u128.saturating_add(rows as u128).saturating_add(terms as u128);
    PhaseCost{work:setup.saturating_add(states.saturating_mul(per_state)),states}
}

fn phase_cost_fits(cost:PhaseCost,work:usize,states:usize)->bool{
    cost.work<=work as u128&&cost.states<=states as u128
}

/// Estimate local response work, rather than multiplying every
/// subproblem by all global boundary assignments. Local equations
/// can shrink further after conditioning, so this estimate is not
/// an upper bound or a feasibility certificate for recursion.
fn phase_separator_cost(groups:&[PhaseSeparatorGroup],scopes:&[Vec<usize>],k:usize,
    m:&mut TransferMeter)->Result<u128,Gf2Error>
{
    let states=phase_cost_states(k);
    let mut total=states.saturating_mul((groups.len() as u128)+1);
    for group in groups{
        m.work(1)?;
        let mut terms=0usize;
        for &i in &group.rows{
            m.work(1)?;
            // Whole-equation scope size is a cheap structural proxy
            // for the number of terms that survive conditioning.
            terms=terms.saturating_add(scopes.get(i).ok_or(Gf2Error::NonIntegral)?.len().max(1));
        }
        let direct=phase_direct_cost(group.rank,group.rows.len(),terms).work;
        let gauss=phase_gauss_cost(group.rank,group.rows.len()).work;
        let local=direct.min(gauss).saturating_add((terms as u128).saturating_mul((k as u128)+1));
        total=total.saturating_add(phase_cost_states(group.mask.count_ones() as usize)
            .saturating_mul(local));
    }
    Ok(total)
}

/// Prepare exact incidence sets once per search, with all variables
/// in each equation joined even when they occur in separate terms.
/// Reuse these sets for each candidate cut; no polynomial expansion
/// or truth table is required during discovery.
fn phase_separator_scopes(rows:&[SparsePhase],m:&mut TransferMeter)
    ->Result<(Vec<Vec<usize>>,Vec<usize>),Gf2Error>
{
    let mut scopes=Vec::with_capacity(rows.len());
    let mut frequency=BTreeMap::<usize,usize>::new();
    for row in rows{
        m.work(1)?;
        let mut scope=BTreeSet::<usize>::new();
        for &term in row{
            m.work(1)?;
            visit_phase_variables(term,|v,_|{m.work(1)?;scope.insert(v);Ok(())})?;
        }
        m.work(scope.len())?;
        for &v in &scope{
            let n=frequency.entry(v).or_default();
            *n=n.checked_add(1).ok_or(Gf2Error::StateBudget)?;
        }
        scopes.push(scope.into_iter().collect());
    }
    m.work(frequency.len())?;
    let mut candidates:Vec<_>=frequency.into_iter().filter(|&(_,n)|n>=2).collect();
    candidates.sort_unstable_by_key(|&(v,n)|(std::cmp::Reverse(n),v));
    candidates.truncate(PHASE_SEPARATOR_CANDIDATES);
    Ok((scopes,candidates.into_iter().map(|(v,_)|v).collect()))
}

fn certify_phase_separator(scopes:&[Vec<usize>],rank:usize,mut coordinates:Vec<usize>,
    m:&mut TransferMeter)->Result<Option<PhaseSeparatorPlan>,Gf2Error>
{
    coordinates.sort_unstable();
    if coordinates.is_empty()||coordinates.len()>PHASE_SEPARATOR_WIDTH
        ||coordinates.windows(2).any(|p|p[0]>=p[1])||coordinates.len()>=rank{
        return Ok(None);
    }
    m.work(scopes.len())?;
    let mut union=super::Components::new(scopes.len());
    let mut owners=BTreeMap::<usize,usize>::new();
    for (i,scope) in scopes.iter().enumerate(){
        m.work(1)?;
        for &v in scope{
            m.work(1)?;
            if coordinates.binary_search(&v).is_ok(){continue;}
            if let Some(&j)=owners.get(&v){union.join(i,j);}
            else{owners.insert(v,i);}
        }
    }
    let remaining=rank.checked_sub(coordinates.len()).ok_or(Gf2Error::NonIntegral)?;
    if owners.len()!=remaining{return Err(Gf2Error::NonIntegral);}
    // Each unique nonseparator coordinate is counted exactly once.
    // Row groups with only separator variables are rank-zero guards.
    let mut groups=BTreeMap::<usize,PhaseSeparatorGroup>::new();
    for (i,scope) in scopes.iter().enumerate(){
        m.work(1+scope.len())?;
        let root=union.root(i);
        let group=groups.entry(root).or_insert_with(||PhaseSeparatorGroup{
            rows:Vec::new(),rank:0,mask:0,
        });
        group.rows.push(i);
        for &v in scope{
            if let Ok(p)=coordinates.binary_search(&v){group.mask|=1usize<<p;}
        }
    }
    for (_,i) in owners{
        m.work(1)?;
        let root=union.root(i);
        let group=groups.get_mut(&root).ok_or(Gf2Error::NonIntegral)?;
        group.rank=group.rank.checked_add(1).ok_or(Gf2Error::StateBudget)?;
    }
    let mut nonempty=0usize;
    let mut maximum_rank=0usize;
    let mut sum=0usize;
    for group in groups.values(){
        m.work(1)?;
        if group.rank!=0{nonempty+=1;}
        maximum_rank=maximum_rank.max(group.rank);
        sum=sum.checked_add(group.rank).ok_or(Gf2Error::StateBudget)?;
    }
    if sum!=remaining{return Err(Gf2Error::NonIntegral);}
    // Require a genuine split and meaningful maximum-rank decrease.
    // This is a conservative structural admission rule, not an
    // optimal treewidth certificate.
    if nonempty<2||maximum_rank>remaining-remaining/4{return Ok(None);}
    let mut groups:Vec<_>=groups.into_values().collect();
    m.work(groups.len())?;
    groups.sort_by_key(|g|g.rank);
    let estimated_work=phase_separator_cost(&groups,scopes,coordinates.len(),m)?;
    Ok(Some(PhaseSeparatorPlan{coordinates,groups,maximum_rank,estimated_work}))
}

/// Search increasing widths, within a shared capped candidate
/// allowance. Compare projected-response work across certified cuts.
/// Tie-break by width, largest residual rank, then coordinate IDs.
/// An interrupted search keeps its best already certified cut.
fn find_phase_separator(rows:&[SparsePhase],rank:usize,max_width:usize,
    trials:&mut usize,m:&mut TransferMeter)->Result<Option<PhaseSeparatorPlan>,Gf2Error>
{
    let (scopes,candidates)=phase_separator_scopes(rows,m)?;
    search_phase_separator(&scopes,&candidates,rank,max_width,trials,m)
}

fn search_phase_separator(scopes:&[Vec<usize>],candidates:&[usize],rank:usize,max_width:usize,
    trials:&mut usize,m:&mut TransferMeter)->Result<Option<PhaseSeparatorPlan>,Gf2Error>
{
    let mut best=None::<PhaseSeparatorPlan>;
    for width in 1..=max_width{
        let n=candidates.len();
        if width>n{break;}
        let mut indices:Vec<_>=(0..width).collect();
        let share=PHASE_SEPARATOR_TRIALS.saturating_sub(*trials)/(max_width-width+1);
        let limit=(*trials).checked_add(share).ok_or(Gf2Error::StateBudget)?;
        loop{
            if *trials>=limit{break;}
            *trials+=1;
            let coordinates=indices.iter().map(|&i|candidates[i]).collect();
            match certify_phase_separator(scopes,rank,coordinates,m){
                Ok(Some(plan))=>{
                    if best.as_ref().map_or(true,|old|
                        (plan.estimated_work,plan.coordinates.len(),plan.maximum_rank,&plan.coordinates)
                        <(old.estimated_work,old.coordinates.len(),old.maximum_rank,&old.coordinates)){
                        best=Some(plan);
                    }
                }
                Ok(None)=>{},
                Err(Gf2Error::StateBudget)=>return Ok(best),
                Err(e)=>return Err(e),
            }
            // Advance the combination in lexicographic order.
            let Some(i)=(0..width).rev().find(|&i|indices[i]<n-width+i)else{break;};
            indices[i]+=1;
            for j in i+1..width{indices[j]=indices[j-1]+1;}
        }
    }
    Ok(best)
}

/// Normalize every equation scope by an order-preserving bijection
/// of the active coordinates. A hint is portable across sparse
/// coordinate numbering and equation permutations. This does not
/// attempt arbitrary hypergraph isomorphism.
fn phase_structure_key(scopes:&[Vec<usize>],rank:usize,width_limit:usize,m:&mut TransferMeter)
    ->Result<Option<(PhaseStructureKey,Vec<usize>)>,Gf2Error>
{
    let mut words=3usize.checked_add(width_limit).ok_or(Gf2Error::StateBudget)?;
    for scope in scopes{
        words=words.checked_add(1).and_then(|n|n.checked_add(scope.len()))
            .ok_or(Gf2Error::StateBudget)?;
        if words>PHASE_STRATEGY_LOCAL_WORDS{return Ok(None);}
    }
    let estimate=words.checked_mul(4).and_then(|n|n.checked_add(rank))
        .ok_or(Gf2Error::StateBudget)?;
    if estimate>m.remaining_phase_work()/4{return Ok(None);}
    m.work(estimate)?;
    let active:BTreeSet<_>=scopes.iter().flatten().copied().collect();
    if active.len()!=rank{return Err(Gf2Error::NonIntegral);}
    let active:Vec<_>=active.into_iter().collect();
    let mut normalized=Vec::with_capacity(scopes.len());
    for scope in scopes{
        let row=scope.iter().map(|v|active.binary_search(v).map_err(|_|Gf2Error::NonIntegral))
            .collect::<Result<Vec<_>,_>>()?;
        normalized.push(row);
    }
    normalized.sort_unstable();
    Ok(Some((PhaseStructureKey{rank,width_limit,scopes:normalized},active)))
}

/// Look up a prior successful structural hint, then reconstruct
/// its partition from the current scopes and recompute its cost.
/// Even on a key match, no old row IDs, weights, response tables
/// or arithmetic results survive. A failed hint falls back to the
/// ordinary bounded search using the already extracted scopes.
fn find_learned_phase_separator(rows:&[SparsePhase],rank:usize,max_width:usize,
    trials:&mut usize,stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,
    run:&PhaseCalibrationRun)->Result<Option<PhaseSeparatorPlan>,Gf2Error>
{
    let (scopes,candidates)=phase_separator_scopes(rows,m)?;
    let key=phase_structure_key(&scopes,rank,max_width,m)?;
    if let Some((key,active))=&key{
        if let Some(hint)=run.prior_plans.plans.get(key){
            let mut coordinates=Vec::with_capacity(hint.len());
            for &i in hint{
                m.work(1)?;
                coordinates.push(*active.get(i).ok_or(Gf2Error::NonIntegral)?);
            }
            if coordinates.len()<=max_width{
                *trials=(*trials).checked_add(1).ok_or(Gf2Error::StateBudget)?;
                if let Some(plan)=certify_phase_separator(&scopes,rank,coordinates,m)?{
                    stats.strategy_hits=stats.strategy_hits.checked_add(1)
                        .ok_or(Gf2Error::StateBudget)?;
                    return Ok(Some(plan));
                }
            }
            stats.strategy_rejections=stats.strategy_rejections.checked_add(1)
                .ok_or(Gf2Error::StateBudget)?;
        }
    }
    let plan=search_phase_separator(&scopes,&candidates,rank,max_width,trials,m)?;
    if let (Some((key,active)),Some(plan))=(key,&plan){
        let coordinates=plan.coordinates.iter().map(|v|
            active.binary_search(v).map_err(|_|Gf2Error::NonIntegral))
            .collect::<Result<Vec<_>,_>>()?;
        // Learning is optional and bounded, and must leave the
        // trial's admitted answer usable even if no work remains.
        if let Some(words)=PhaseStrategyCache::payload(&key,&coordinates){
            if words<=m.remaining_phase_work(){
                m.work(words)?;
                if let Ok(mut learned)=run.learned_plans.lock(){
                    learned.remember(key,coordinates);
                    stats.strategy_candidates=stats.strategy_candidates.saturating_add(1);
                }
            }
        }
    }
    Ok(plan)
}

fn try_phase_separator(rows:&[SparsePhase],rank:usize,depth:usize,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter)
    ->Result<Option<PhaseSeparatorPlan>,Gf2Error>
{
    try_phase_separator_with_width(rows,rank,depth,stats,m,PHASE_SEPARATOR_WIDTH)
}

fn try_phase_separator_with_width(rows:&[SparsePhase],rank:usize,depth:usize,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,width_limit:usize)
    ->Result<Option<PhaseSeparatorPlan>,Gf2Error>
{
    try_phase_separator_with_strategy(rows,rank,depth,stats,m,width_limit,None)
}

fn try_phase_separator_with_strategy(rows:&[SparsePhase],rank:usize,depth:usize,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,width_limit:usize,
    run:Option<&PhaseCalibrationRun>)
    ->Result<Option<PhaseSeparatorPlan>,Gf2Error>
{
    // Do not perturb the cheap existing route on very small cores.
    if rows.len()<4||rank<12||depth>=64{return Ok(None);}
    let remaining=m.budget.interface_states.checked_sub(stats.branch_states)
        .and_then(|n|n.checked_sub(stats.gauss_sums)).ok_or(Gf2Error::StateBudget)?;
    let remaining=m.remaining_phase_states(remaining);
    let mut max_width=width_limit.min(PHASE_SEPARATOR_WIDTH).min(64-depth).min(rank-1);
    while max_width>0&&(1usize<<max_width)>remaining{max_width-=1;}
    if max_width==0{return Ok(None);}
    let allowance=(m.budget.work.saturating_sub(m.stats.work)/8).min(65_536);
    let allowance=m.reserve_phase_trial(allowance);
    if allowance==0{return Ok(None);}
    let mut trial=TransferMeter{batch:None,
        budget:PairwiseTransferBudget{work:allowance,..m.budget},
        stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None,
    };
    let mut trials=0usize;
    let result=if let Some(run)=run{
        find_learned_phase_separator(rows,rank,max_width,&mut trials,stats,&mut trial,run)
    }else{
        find_phase_separator(rows,rank,max_width,&mut trials,&mut trial)
    };
    let charged=trial.stats.work.min(allowance);
    stats.separator_trials=stats.separator_trials.checked_add(trials)
        .ok_or(Gf2Error::StateBudget)?;
    stats.separator_work=stats.separator_work.checked_add(charged)
        .ok_or(Gf2Error::StateBudget)?;
    m.settle_phase_trial(allowance,charged)?;
    match result{
        Ok(plan)=>Ok(plan),
        Err(Gf2Error::StateBudget)=>Ok(None),
        Err(e)=>Err(e),
    }
}

/// Merge branch-local work telemetry without double-counting
/// eliminated coordinates in the root dimension. The branch
/// itself has already been charged for the fixed separator bits.
fn merge_phase_branch_stats(stats:&mut SymbolicQuadraticStats,local:&SymbolicQuadraticStats)
    ->Result<(),Gf2Error>
{
    stats.feedback_checks=stats.feedback_checks.checked_add(local.feedback_checks)
        .ok_or(Gf2Error::StateBudget)?;
    stats.feedback_work=stats.feedback_work.checked_add(local.feedback_work)
        .ok_or(Gf2Error::StateBudget)?;
    stats.monomial_pin_rows=stats.monomial_pin_rows.checked_add(local.monomial_pin_rows)
        .ok_or(Gf2Error::StateBudget)?;
    stats.polynomial_xors=stats.polynomial_xors.checked_add(local.polynomial_xors)
        .ok_or(Gf2Error::StateBudget)?;
    stats.nonlinear_trials=stats.nonlinear_trials.checked_add(local.nonlinear_trials)
        .ok_or(Gf2Error::StateBudget)?;
    stats.nonlinear_work=stats.nonlinear_work.checked_add(local.nonlinear_work)
        .ok_or(Gf2Error::StateBudget)?;
    stats.branch_nonlinear_eliminations=stats.branch_nonlinear_eliminations
        .checked_add(local.nonlinear_eliminations).ok_or(Gf2Error::StateBudget)?;
    stats.private_incidence_visits=stats.private_incidence_visits
        .checked_add(local.private_incidence_visits).ok_or(Gf2Error::StateBudget)?;
    stats.maximum_private_chain=stats.maximum_private_chain.max(local.maximum_private_chain);
    Ok(())
}

/// Compress a global boundary assignment to the actual ports of a
/// group, preserving their ascending separator-bit order.
fn phase_project_boundary(assignment:usize,mut mask:usize)->usize{
    let mut out=0usize;
    let mut bit=0usize;
    while mask!=0{
        let p=mask.trailing_zeros() as usize;
        out|=((assignment>>p)&1)<<bit;
        bit+=1;
        mask&=mask-1;
    }
    out
}

fn phase_expand_boundary(index:usize,mut mask:usize)->usize{
    let mut out=0usize;
    let mut bit=0usize;
    while mask!=0{
        let p=mask.trailing_zeros() as usize;
        out|=((index>>bit)&1)<<p;
        bit+=1;
        mask&=mask-1;
    }
    out
}

/// Evaluate one projected local response. The group rank is the
/// original nonseparator domain, including coordinates that
/// disappear from the conditioned polynomial support.
fn evaluate_phase_response(rows:&[SparsePhase],coordinates:&[usize],group:&PhaseSeparatorGroup,
    index:usize,stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,cubic:bool,depth:usize,
    memo:&mut PhaseResidualMemo)->Result<Option<TransferNatural>,Gf2Error>
{
    let assignment=phase_expand_boundary(index,group.mask);
    let mut conditioned=Vec::with_capacity(group.rows.len());
    for &j in &group.rows{
        let row=rows.get(j).ok_or(Gf2Error::NonIntegral)?;
        m.work(1+row.len())?;
        let mut row=row.clone();
        for (bit,&v) in coordinates.iter().enumerate(){
            if group.mask>>bit&1==0{continue;}
            let rhs=if assignment>>bit&1!=0{vec![PhaseTerm::Constant]}else{Vec::new()};
            row=substitute_phase_pivot(row,v,&rhs,m)?;
        }
        if !row.is_empty(){conditioned.push(row);}
    }
    let mut local=SymbolicQuadraticStats{coordinate_rank:group.rank,..Default::default()};
    let reduced=sparse_phase_fixed_point(conditioned,&mut local,cubic,m)?;
    merge_phase_branch_stats(stats,&local)?;
    let value=if let Some(next)=reduced{
        let free=group.rank.checked_sub(phase_removed_dimensions(&local)?)
            .ok_or(Gf2Error::NonIntegral)?;
        let mut active=phase_coordinates(&next,m)?;
        let Some(count)=count_sparse_residual(next,&mut active,free,
            stats,m,cubic,depth,memo)?else{return Ok(None);};
        count
    }else{TransferNatural::ZERO};
    Ok(Some(value))
}

/// Compute a complete projected response table per worker job.
/// Guards and tiny groups stay on the serial lazy path so the
/// existing early-zero and cross-group memo opportunities remain.
/// If a worker declines structurally, use no partial response table.
fn try_parallel_phase_responses(rows:&[SparsePhase],plan:&PhaseSeparatorPlan,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,cubic:bool,depth:usize,
    memo:&mut PhaseResidualMemo)->Result<Option<Vec<Vec<TransferNatural>>>,Gf2Error>
{
    if memo.policy.parallel.is_none()||memo.parallel_used{return Ok(None);}
    if plan.groups.iter().any(|g|g.rank==0)
        ||plan.groups.iter().all(|g|g.rank<12){return Ok(None);}
    let mut shapes=Vec::with_capacity(plan.groups.len());
    for group in &plan.groups{
        let mut terms=0usize;
        for &i in &group.rows{
            m.work(1)?;
            terms=terms.checked_add(rows.get(i).ok_or(Gf2Error::NonIntegral)?.len().max(1))
                .ok_or(Gf2Error::StateBudget)?;
        }
        shapes.push(PhaseJobShape{rank:group.rank,terms,responses:1usize<<group.mask.count_ones()});
    }
    let calibration=memo.calibration.clone();
    let result=execute_phase_batch(&shapes,stats,m,memo,|i,budget,policy,ledger,shared|{
        let group=&plan.groups[i];
        let mut local_meter=TransferMeter{batch:Some(ledger),budget,stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut local_stats=SymbolicQuadraticStats::default();
        let mut local_memo=PhaseResidualMemo{policy,shared:Some(shared),calibration:calibration.clone(),..Default::default()};
        let size=1usize<<group.mask.count_ones();
        local_meter.work(size)?;
        let mut table=Vec::with_capacity(size);
        for index in 0..size{
            local_stats.separator_local_evaluations+=1;
            let Some(value)=evaluate_phase_response(rows,&plan.coordinates,group,index,
                &mut local_stats,&mut local_meter,cubic,depth,&mut local_memo)?
                else{return Ok(PhaseJobResult{value:None,work:local_meter.stats.work,stats:local_stats});};
            table.push(value);
        }
        Ok(PhaseJobResult{value:Some(table),work:local_meter.stats.work,stats:local_stats})
    })?;
    match result{
        None=>Ok(None),
        Some(tables)=>tables.into_iter().collect::<Option<Vec<_>>>()
            .map(Some).ok_or(Gf2Error::StateBudget),
    }
}

/// Evaluate the exact separator identity
/// N = sum_{s in F2^k} product_j N_j(s restricted to S_j).
/// Counts N_j include every free nonseparator coordinate of that
/// group, even when a particular assignment erases its occurrences.
/// A group response is memoized by its actual separator mask, not
/// the full boundary assignment. Temporary local tables have at
/// most 64 entries per group and are charged before allocation.
/// All enumeration, recursion and Gauss sums share the original
/// state and work allowances. No partial result is published.
fn count_phase_separator(rows:&[SparsePhase],plan:PhaseSeparatorPlan,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,cubic:bool,depth:usize,
    memo:&mut PhaseResidualMemo)->Result<Option<TransferNatural>,Gf2Error>
{
    let k=plan.coordinates.len();
    let states=1usize<<k;
    let total=stats.branch_states.checked_add(stats.gauss_sums)
        .and_then(|n|n.checked_add(states)).ok_or(Gf2Error::StateBudget)?;
    if total>m.budget.interface_states{return Err(Gf2Error::StateBudget);}
    let depth=depth.checked_add(k).ok_or(Gf2Error::StateBudget)?;
    if depth>64{return Err(Gf2Error::StateBudget);}
    m.phase_states(states)?;
    stats.branch_states+=states;
    stats.separator_states=stats.separator_states.checked_add(states).ok_or(Gf2Error::StateBudget)?;
    stats.separator_splits=stats.separator_splits.checked_add(1).ok_or(Gf2Error::StateBudget)?;
    stats.maximum_separator_rank=stats.maximum_separator_rank.max(k);
    let cells=plan.groups.iter().try_fold(0usize,|n,g|
        n.checked_add(1usize<<g.mask.count_ones()).ok_or(Gf2Error::StateBudget))?;
    m.work(cells)?;
    let mut responses:Vec<_>=plan.groups.iter().map(|g|
        vec![None::<TransferNatural>;1usize<<g.mask.count_ones()]).collect();
    // Prepare distinct group responses in parallel when admitted.
    // The serial lazy path below remains preferable for guards and
    // repeated tiny groups because it can short circuit zero products.
    if let Some(tables)=try_parallel_phase_responses(rows,&plan,stats,m,cubic,depth,memo)?{
        for (dst,src) in responses.iter_mut().zip(tables){
            for (slot,value) in dst.iter_mut().zip(src){*slot=Some(value);}
        }
    }
    let mut sum=TransferNatural::ZERO;
    for assignment in 0..states{
        m.work(1)?;
        let mut product=TransferNatural::ONE;
        for (i,group) in plan.groups.iter().enumerate(){
            m.work(1)?;
            let index=phase_project_boundary(assignment,group.mask);
            let value=if let Some(value)=responses[i][index]{
                stats.separator_local_reuses=stats.separator_local_reuses.checked_add(1)
                    .ok_or(Gf2Error::StateBudget)?;
                value
            }else{
                stats.separator_local_evaluations=stats.separator_local_evaluations.checked_add(1)
                    .ok_or(Gf2Error::StateBudget)?;
                let Some(value)=evaluate_phase_response(rows,&plan.coordinates,group,index,
                    stats,m,cubic,depth,memo)?else{return Ok(None);};
                responses[i][index]=Some(value);
                value
            };
            product=product.mul(value);
            if product==TransferNatural::ZERO{break;}
        }
        sum=sum.add(product);
    }
    Ok(Some(sum))
}

/// Direct exact enumeration of a small active coordinate domain.
/// Compile each squarefree monomial to a packed bit mask once.
/// For assignment x a monomial is true iff all its bits are in x;
/// XOR evaluates the polynomial and every row must vanish.
/// The full work and state charge is admitted before enumeration.
/// Unused ambient coordinates are accounted for by the caller.
fn count_phase_direct(rows:&[SparsePhase],used:&BTreeSet<usize>,free:usize,
    terms:usize,stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter)
    ->Result<TransferNatural,Gf2Error>
{
    let rank=used.len();
    if rank>MAX_DIRECT_PHASE_RANK||rank>free{return Err(Gf2Error::InvalidShape);}
    let cost=phase_direct_cost(rank,rows.len(),terms);
    let work=usize::try_from(cost.work).map_err(|_|Gf2Error::StateBudget)?;
    let remaining=m.budget.interface_states.checked_sub(stats.branch_states)
        .and_then(|n|n.checked_sub(stats.gauss_sums)).ok_or(Gf2Error::StateBudget)?;
    let states=state_count(rank,m.remaining_phase_states(remaining))?;
    m.work(work)?;
    m.phase_states(states)?;
    let ids:BTreeMap<_,_>=used.iter().enumerate().map(|(i,&v)|(v,i)).collect();
    let mut masks=Vec::with_capacity(rows.len());
    for row in rows{
        let mut compiled=Vec::with_capacity(row.len());
        for &term in row{
            let mut mask=0usize;
            visit_phase_variables(term,|v,_|{
                let p=ids.get(&v).ok_or(Gf2Error::NonIntegral)?;
                mask|=1usize<<*p;
                Ok(())
            })?;
            compiled.push(mask);
        }
        masks.push(compiled);
    }
    let mut count=0u128;
    for x in 0..states{
        if masks.iter().all(|row|!row.iter().fold(false,|p,&mask|p^(x&mask==mask))){
            count+=1;
        }
    }
    stats.branch_states=stats.branch_states.checked_add(states).ok_or(Gf2Error::StateBudget)?;
    stats.direct_states=stats.direct_states.checked_add(states).ok_or(Gf2Error::StateBudget)?;
    stats.direct_work=stats.direct_work.checked_add(work).ok_or(Gf2Error::StateBudget)?;
    stats.direct_contractions=stats.direct_contractions.checked_add(1).ok_or(Gf2Error::StateBudget)?;
    Ok(TransferNatural::Exact(count).mul(transfer_free_multiplier(free-rank)))
}

/// Count the residual on its free domain. Branches are disjoint,
/// and each fixed bit removes exactly one free dimension. Count
/// branch assignments and Gauss sums against one shared allowance.
/// Branch-local affine/private eliminations are not added to the
/// top-level eliminated-dimension count. Depth is explicitly capped.
fn count_sparse_connected(rows:Vec<SparsePhase>,used:&mut BTreeSet<usize>,free:usize,
    stats:&mut SymbolicQuadraticStats,m:&mut TransferMeter,cubic:bool,depth:usize,
    memo:&mut PhaseResidualMemo)->Result<Option<TransferNatural>,Gf2Error>
{
    let rank=used.len();
    if rank>free{return Err(Gf2Error::NonIntegral);}
    if rows.is_empty(){return Ok(Some(transfer_free_multiplier(free)));}
    let mut frequency=BTreeMap::<usize,usize>::new();
    let mut terms=0usize;
    for row in &rows{
        for &term in row{
            m.work(1)?;
            terms=terms.checked_add(1).ok_or(Gf2Error::StateBudget)?;
            if let PhaseTerm::Triple(a,b,c)=term{
                for x in [a,b,c]{
                    let n=frequency.entry(x).or_default();
                    *n=n.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                }
            }
        }
    }
    let feedback=if cubic&&rows.len()>=4{
        try_feedback_phase_pivot(rows.iter(),stats,m)?
    }else{None};
    if feedback.is_none(){
        let remaining=m.budget.interface_states.checked_sub(stats.branch_states)
            .and_then(|n|n.checked_sub(stats.gauss_sums)).ok_or(Gf2Error::StateBudget)?;
        let remaining=m.remaining_phase_states(remaining);
        let work=m.remaining_phase_work();
        let gauss=phase_gauss_cost(rank,rows.len());
        let direct=phase_direct_cost(rank,rows.len(),terms);
        let quadratic=frequency.is_empty();
        let gauss_admitted=quadratic&&rank<=128&&phase_cost_fits(gauss,work,remaining);
        // Keep the existing tiny-core phase path, including the
        // scalar two-sum quadratic identity. Dense small cores can
        // still use direct evaluation when the phase expansion
        // cannot be admitted.
        let direct_admitted=rank<=MAX_DIRECT_PHASE_RANK&&phase_cost_fits(direct,work,remaining)
            &&(rank>=8||(quadratic&&!gauss_admitted));
        // Cheap quadratic cores do not need a graph search. For
        // other cores discover a cut and compare its projected
        // response estimate with the admissible complete routes.
        let best_complete=match (gauss_admitted,direct_admitted){
            (true,true)=>Some(gauss.min(direct)),
            (true,false)=>Some(gauss),
            (false,true)=>Some(direct),
            _=>None,
        };
        let plan=if best_complete.map_or(false,|cost|cost.work<=2048){
            None
        }else{
            try_phase_separator_with_strategy(&rows,rank,depth,stats,m,
                memo.policy.max_separator_width,memo.calibration.as_deref())?
        };
        // Discovery itself consumed work. Recheck all complete
        // route admissions before selecting one.
        let work=m.remaining_phase_work();
        let remaining=m.remaining_phase_states(remaining);
        let gauss_admitted=gauss_admitted&&phase_cost_fits(gauss,work,remaining);
        let direct_admitted=direct_admitted&&phase_cost_fits(direct,work,remaining);
        stats.cost_decisions=stats.cost_decisions.checked_add(1).ok_or(Gf2Error::StateBudget)?;
        let mut candidates=Vec::with_capacity(3);
        if gauss_admitted{candidates.push((SymbolicPhaseRoute::Gauss,gauss));}
        if direct_admitted{candidates.push((SymbolicPhaseRoute::Direct,direct));}
        if let Some(plan)=&plan{
            candidates.push((SymbolicPhaseRoute::Separator,PhaseCost{
                work:plan.estimated_work,states:phase_cost_states(plan.coordinates.len()),
            }));
        }
        let choice=choose_phase_route(rank,&candidates,
            memo.calibration.as_ref().map(|run|&run.prior));
        if let Some((route,calibrated))=choice{
            if calibrated{
                stats.calibrated_decisions=stats.calibrated_decisions.checked_add(1)
                    .ok_or(Gf2Error::StateBudget)?;
            }
            match route{
                SymbolicPhaseRoute::Separator=>{
                    let plan=plan.ok_or(Gf2Error::NonIntegral)?;
                    let proxy=plan.estimated_work;
                    stats.selected_separator_cost=stats.selected_separator_cost.saturating_add(
                        usize::try_from(proxy).unwrap_or(usize::MAX));
                    let start=phase_measure_start(memo);
                    let result=count_phase_separator(&rows,plan,stats,m,cubic,depth,memo)?;
                    if result.is_some(){
                        phase_measure_end(memo,start,rank,route,proxy);
                    }
                    return Ok(result);
                }
                SymbolicPhaseRoute::Direct=>{
                    let start=phase_measure_start(memo);
                    let result=count_phase_direct(&rows,used,free,terms,stats,m)?;
                    phase_measure_end(memo,start,rank,route,direct.work);
                    return Ok(Some(result));
                }
                SymbolicPhaseRoute::Gauss=>{},
            }
        }
    }
    let pivot=feedback.or_else(||frequency.iter()
        .max_by_key(|(x,n)|(**n,std::cmp::Reverse(**x))).map(|(&x,_)|x));
    if let Some(pivot)=pivot{
        if !cubic{return Ok(None);}
        if !used.contains(&pivot){return Err(Gf2Error::NonIntegral);}
        if depth>=64{return Err(Gf2Error::StateBudget);}
        let total=stats.branch_states.checked_add(stats.gauss_sums)
            .and_then(|n|n.checked_add(2)).ok_or(Gf2Error::StateBudget)?;
        if total>m.budget.interface_states{return Err(Gf2Error::StateBudget);}
        m.phase_states(2)?;
        stats.branch_states+=2;
        if feedback.is_some(){
            stats.feedback_branches=stats.feedback_branches.checked_add(1)
                .ok_or(Gf2Error::StateBudget)?;
        }
        let free=free.checked_sub(1).ok_or(Gf2Error::NonIntegral)?;
        let mut sum=TransferNatural::ZERO;
        for value in [false,true]{
            let rhs=if value{vec![PhaseTerm::Constant]}else{Vec::new()};
            let mut next=Vec::with_capacity(rows.len());
            for row in &rows{
                m.work(row.len())?;
                next.push(substitute_phase_pivot(row.clone(),pivot,&rhs,m)?);
            }
            let mut local=SymbolicQuadraticStats{coordinate_rank:rank.checked_sub(1).ok_or(Gf2Error::NonIntegral)?,..Default::default()};
            let reduced=sparse_phase_fixed_point(next,&mut local,true,m)?;
            // Retain discovery telemetry even on contradictory branches.
            merge_phase_branch_stats(stats,&local)?;
            let Some(next)=reduced else{continue;};
            let remaining=free.checked_sub(phase_removed_dimensions(&local)?)
                .ok_or(Gf2Error::NonIntegral)?;
            let mut active=phase_coordinates(&next,m)?;
            let Some(count)=count_sparse_residual(next,&mut active,remaining,stats,m,cubic,depth+1,memo)?
                else{return Ok(None);};
            sum=sum.add(count);
        }
        return Ok(Some(sum));
    }
    if rank>128{return Ok(None);}
    let h=rows.len();
    let remaining=m.budget.interface_states.checked_sub(stats.branch_states)
        .and_then(|n|n.checked_sub(stats.gauss_sums)).ok_or(Gf2Error::StateBudget)?;
    let sums=state_count(h,m.remaining_phase_states(remaining))?;
    m.phase_states(sums)?;
    let cost=phase_gauss_cost(rank,h);
    let start=phase_measure_start(memo);
    m.work(usize::try_from(cost.work).map_err(|_|Gf2Error::StateBudget)?)?;
    stats.gauss_contractions=stats.gauss_contractions.checked_add(1)
        .ok_or(Gf2Error::StateBudget)?;
    let ids:BTreeMap<_,_>=used.iter().enumerate().map(|(i,&x)|(x,i)).collect();
    let mut phases=Vec::with_capacity(h);
    for row in rows{
        let mut phase=super::phase::QuadraticPhase::new(rank)?;
        for term in row{
            match term{
                PhaseTerm::Constant=>phase.toggle_constant(),
                PhaseTerm::Linear(x)=>phase.add_linear(1u128<<ids[&x],false)?,
                PhaseTerm::Pair(a,b)=>phase.add_product(1u128<<ids[&a],false,
                    1u128<<ids[&b],false)?,
                PhaseTerm::Triple(..)=>return Err(Gf2Error::NonIntegral),
            }
        }
        phases.push(phase);
    }
    let count=super::phase::count_phases(&super::mobius::AffineSpace::full(rank)?,&phases,sums)?;
    if count.phase_rank!=h||count.gauss_sums!=sums{return Err(Gf2Error::NonIntegral);}
    stats.gauss_sums=stats.gauss_sums.checked_add(count.gauss_sums).ok_or(Gf2Error::StateBudget)?;
    phase_measure_end(memo,start,rank,SymbolicPhaseRoute::Gauss,cost.work);
    Ok(Some(TransferNatural::Exact(count.value).mul(transfer_free_multiplier(free-rank))))
}

fn try_symbolic_transfer(width:usize,blocks:&[DynamicWeight<'_>],transfer:PairwiseTransferBudget)
    ->Result<Option<RecursiveContraction>,Gf2Error>
{
    match contract_symbolic_affine_transfer(width,blocks,3,transfer){
        Ok(Some(r))=>{
            let nodes=r.stats.constraint_rank.checked_add(r.stats.residual_rank)
                .and_then(|n|n.checked_add(1)).ok_or(Gf2Error::StateBudget)?;
            Ok(Some(RecursiveContraction{value:r.value,nodes,
                interface_states:r.stats.interface_states,
                maximum_interface_rank:r.stats.maximum_interface_rank}))
        }
        Ok(None)|Err(Gf2Error::StateBudget)=>{
            match contract_symbolic_quadratic_transfer(width,blocks,transfer){
                Ok(Some(r))=>Ok(Some(RecursiveContraction{value:r.value,
                    nodes:r.stats.coordinate_rank.checked_add(1).ok_or(Gf2Error::StateBudget)?,
                    interface_states:r.stats.gauss_sums.checked_add(r.stats.branch_states)
                        .ok_or(Gf2Error::StateBudget)?,
                    maximum_interface_rank:r.stats.maximum_separator_rank})),
                Ok(None)|Err(Gf2Error::StateBudget)=>{
                    match contract_symbolic_cubic_transfer(width,blocks,transfer){
                        Ok(Some(r))=>Ok(Some(RecursiveContraction{value:r.value,
                            nodes:r.stats.coordinate_rank.checked_add(1).ok_or(Gf2Error::StateBudget)?,
                            interface_states:r.stats.gauss_sums.checked_add(r.stats.branch_states)
                                .ok_or(Gf2Error::StateBudget)?,
                            maximum_interface_rank:r.stats.maximum_separator_rank})),
                        Ok(None)|Err(Gf2Error::StateBudget)=>Ok(None),
                        Err(e)=>Err(e),
                    }
                }
                Err(e)=>Err(e),
            }
        }
        Err(e)=>Err(e),
    }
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
    // The ordinary dynamic fallback can admit the low-width transfer
    // route before recursive separator discovery. Its independent
    // planning allowance is capped, and local table states consume
    // the same interface allowance. Keep the explicit recursive and
    // parallel-planned APIs unchanged.
    if blocks.len()>=4&&budget.nodes>1{
        let transfer=PairwiseTransferBudget{max_forms:budget.nodes-1,
            max_factors:budget.nodes.saturating_mul(4),
            work:budget.nodes.saturating_mul(256).min(1_000_000),
            interface_states:budget.interfaces};
        // First keep the cheap distinct-independent-form route.
        // On structural decline, give the basis-changing route its own
        // bounded planning allowance. Both consume at most the supplied
        // node/interface budget for any accepted contraction.
        let mut symbolic_attempted=false;
        let candidate=match contract_bounded_transfer(width,blocks,3,transfer){
            Ok(Some(r))=>Some(r),
            Ok(None)=>match contract_basis_transfer(width,blocks,3,transfer){
                Ok(Some(r))=>Some(r.contraction),
                Ok(None)=>{
                    // A structurally rejected initial basis can still
                    // admit a low-width representation after exchange.
                    // Give this rare fallback its own bounded allowance;
                    // successful ordinary transfers pay no search cost.
                    // Values can disconnect the apparent high-width
                    // core even before an expensive basis exchange.
                    match contract_reduced_basis_transfer(width,blocks,3,transfer){
                        Ok(Some(r))=>Some(r.result.contraction),
                        Ok(None)|Err(Gf2Error::StateBudget)=>{
                            symbolic_attempted=true;
                            if let Some(r)=try_symbolic_transfer(width,blocks,transfer)?{
                                return Ok(r);
                            }
                            let global=GlobalTransferOptions{checks:8,work:transfer.work/2};
                            let quotient=match contract_global_symmetry_transfer(width,blocks,3,transfer,global){
                                Ok(r)=>r.map(|r|r.result.contraction),
                                Err(Gf2Error::StateBudget)=>None,
                                Err(e)=>return Err(e),
                            };
                            let quotient=if quotient.is_some(){quotient}else{
                                let product=ProductSymmetryOptions{trials:128,rewrites:32,work:transfer.work/3};
                                match contract_wide_product_symmetry_transfer(width,blocks,3,transfer,global,product,6){
                                    Ok(r)=>r.map(|r|r.result.result.contraction),
                                    Err(Gf2Error::StateBudget)=>None,
                                    Err(e)=>return Err(e),
                                }
                            };
                            if let Some(r)=quotient{Some(r)}else{
                            let symmetry=AffineTransferOptions{trials:64,rewrites:16,work:transfer.work/3};
                            match contract_affine_transfer(width,blocks,3,transfer,symmetry){
                                Ok(Some(r))=>Some(r.result.contraction),
                                Ok(None)|Err(Gf2Error::StateBudget)=>{
                                    let options=BasisSearchOptions{rounds:4,trials:64,work:transfer.work/3};
                                    match contract_optimized_basis_transfer(width,blocks,3,transfer,options){
                                        Ok(r)=>r.map(|r|r.result.contraction),
                                        Err(Gf2Error::StateBudget)=>None,
                                        Err(e)=>return Err(e),
                                    }
                                }
                                Err(e)=>return Err(e),
                            }
                            }
                        }
                        Err(e)=>return Err(e),
                    }
                }
                Err(Gf2Error::StateBudget)=>None,
                Err(e)=>return Err(e),
            },
            Err(Gf2Error::StateBudget)=>None,
            Err(e)=>return Err(e),
        };
        if let Some(r)=candidate{
            return Ok(RecursiveContraction{value:r.value,
                nodes:r.stats.eliminated+1,interface_states:r.stats.interface_states,
                maximum_interface_rank:r.stats.maximum_interface_rank});
        }
        // Earlier routes can exhaust their boundary allowance before
        // reaching structural decline. Symbolic compensation is also
        // admissible with zero interface states.
        if !symbolic_attempted{
            if let Some(r)=try_symbolic_transfer(width,blocks,transfer)?{return Ok(r);}
        }
    }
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
        let expected=(0..n).fold((1u128,1u128),|(a,b),_|(a+b,a)).0;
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

    fn transfer_budget()->PairwiseTransferBudget{
        PairwiseTransferBudget{max_forms:4096,max_factors:16384,
            work:1_000_000,interface_states:100_000}
    }

    #[test]
    fn pairwise_weighted_cycles_match_exhaustive_contraction(){
        for n in 3..=8usize{
            let forms:Vec<_>=(0..n).map(|i|[v(n+2,&[i]),v(n+2,&[(i+1)%n])]).collect();
            let weights:Vec<_>=(0..n).map(|i|[1+(i%3) as u128,2,3,(i%2) as u128]).collect();
            let blocks:Vec<_>=forms.iter().zip(&weights).map(|(f,w)|
                DynamicWeight{forms:f,weights:w}).collect();
            let result=contract_pairwise(n+2,&blocks,transfer_budget()).unwrap().unwrap();
            assert_eq!(result.value,dynamic::contract(n+2,&blocks,1<<n).unwrap().value);
            assert_eq!(result.stats.rank,n);
            assert_eq!(result.stats.eliminated,n);
            assert_eq!(result.stats.maximum_interface_rank,2);
            assert!(result.stats.interface_states<=4*n);
        }
    }

    #[test]
    fn equality_cycle_above_fixed_width_needs_only_local_interfaces(){
        let n=256usize;
        let forms:Vec<_>=(0..n).map(|i|[v(n,&[i]),v(n,&[(i+1)%n])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,0,0,1]}).collect();
        let result=contract_pairwise(n,&blocks,transfer_budget()).unwrap().unwrap();
        assert_eq!(result.value,2);
        assert_eq!(result.stats.interface_states,4*(n-2)+3);
        assert!(result.stats.work<=(n+1)*256);
        let integrated=contract(n,&blocks,RecursiveBudget{nodes:n+1,interfaces:4*n}).unwrap();
        assert_eq!(integrated.value,2);assert_eq!(integrated.nodes,n+1);
        assert_eq!(integrated.maximum_interface_rank,2);
    }

    #[test]
    fn pairwise_elimination_handles_trees_and_shared_triangle_boundaries(){
        let n=7usize;
        let edges=[(0,1),(1,2),(2,0),(1,3),(3,2),(3,4),(3,5),(5,6)];
        let forms:Vec<_>=edges.iter().map(|&(a,b)|[v(n,&[a]),v(n,&[b])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[2,3,5,0]}).collect();
        let result=contract_pairwise(n,&blocks,transfer_budget()).unwrap().unwrap();
        assert_eq!(result.value,dynamic::contract(n,&blocks,1<<n).unwrap().value);
        assert!(result.stats.fused_edges>0);
        assert_eq!(result.stats.maximum_interface_rank,2);
    }

    #[test]
    fn dependent_forms_and_high_degree_cores_decline_instead_of_guessing(){
        let a=[v(3,&[0]),v(3,&[1])];
        let b=[v(3,&[0,1])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1,2,3,5]},
            DynamicWeight{forms:&b,weights:&[1,2]}];
        assert_eq!(contract_pairwise(3,&blocks,transfer_budget()),Ok(None));
        let forms:Vec<_>=(0..4).flat_map(|i|(i+1..4).map(move|j|[v(4,&[i]),v(4,&[j])])).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,2,3,5]}).collect();
        assert_eq!(contract_pairwise(4,&blocks,transfer_budget()),Ok(None));
    }

    #[test]
    fn repeated_zero_forms_and_asymmetric_weights_preserve_bit_orientation(){
        let a=[v(5,&[0]),v(5,&[]),v(5,&[0])];
        let b=[v(5,&[1]),v(5,&[0])];
        let c=[v(5,&[1]),v(5,&[2])];
        let blocks=[DynamicWeight{forms:&a,weights:&[2,19,17,13,11,3,7,5]},
            DynamicWeight{forms:&b,weights:&[1,2,7,11]},
            DynamicWeight{forms:&c,weights:&[1,3,5,0]}];
        let result=contract_pairwise(5,&blocks,transfer_budget()).unwrap().unwrap();
        assert_eq!(result.value,dynamic::contract(5,&blocks,32).unwrap().value);
        assert_eq!(result.stats.rank,3);
    }

    #[test]
    fn above_range_intermediate_can_be_annihilated_exactly(){
        let a=[v(2,&[0])];let b=[v(2,&[1])];
        let blocks=[DynamicWeight{forms:&a,weights:&[u128::MAX,u128::MAX]},
            DynamicWeight{forms:&a,weights:&[2,2]},
            DynamicWeight{forms:&b,weights:&[0,0]}];
        assert_eq!(contract_pairwise(2,&blocks,transfer_budget()).unwrap().unwrap().value,0);
        assert_eq!(contract_pairwise(2,&blocks[..2],transfer_budget()),Err(Gf2Error::Overflow));
        let a=[v(1,&[0])];
        let blocks=[DynamicWeight{forms:&a,weights:&[u128::MAX,1]},
            DynamicWeight{forms:&a,weights:&[2,1]},
            DynamicWeight{forms:&a,weights:&[0,1]}];
        assert_eq!(contract_pairwise(1,&blocks,transfer_budget()).unwrap().unwrap().value,1);
    }

    #[test]
    fn transfer_budget_exhaustion_and_invalid_shapes_are_explicit(){
        let f=[v(2,&[0]),v(2,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,5]}];
        for b in [PairwiseTransferBudget{max_forms:1,..transfer_budget()},
            PairwiseTransferBudget{max_factors:0,..transfer_budget()},
            PairwiseTransferBudget{work:1,..transfer_budget()},
            PairwiseTransferBudget{interface_states:1,..transfer_budget()}]{
            assert_eq!(contract_pairwise(2,&blocks,b),Err(Gf2Error::StateBudget));
        }
        assert_eq!(contract_pairwise(1,&blocks,transfer_budget()),Err(Gf2Error::InvalidShape));
    }

    #[test]
    fn ternary_chain_messages_match_exact_enumeration(){
        for n in 3..=9usize{
            let forms:Vec<_>=(0..n-2).map(|i|[v(n+1,&[i]),v(n+1,&[i+1]),v(n+1,&[i+2])]).collect();
            let weights:Vec<_>=(0..n-2).map(|i|[1,2+(i%2) as u128,3,0,2,1,1,4]).collect();
            let blocks:Vec<_>=forms.iter().zip(&weights).map(|(f,w)|
                DynamicWeight{forms:f,weights:w}).collect();
            assert_eq!(contract_pairwise(n+1,&blocks,transfer_budget()),Ok(None));
            let result=contract_bounded_transfer(n+1,&blocks,2,transfer_budget()).unwrap().unwrap();
            assert_eq!(result.value,dynamic::contract(n+1,&blocks,1<<n).unwrap().value);
            assert_eq!(result.stats.rank,n);
            assert_eq!(result.stats.maximum_interface_rank,2);
            assert!(result.stats.interface_states<=4*n);
        }
    }

    #[test]
    fn width_three_contracts_cliques_with_exact_local_messages(){
        let n=7usize;
        // Two K4 scopes overlap on one vertex; triangle factors encode
        // their primal adjacency without materializing either clique.
        let triples=[[0,1,2],[0,2,3],[0,1,3],[1,2,3],
            [3,4,5],[3,5,6],[3,4,6],[4,5,6]];
        let forms:Vec<_>=triples.iter().map(|t|
            [v(n,&[t[0]]),v(n,&[t[1]]),v(n,&[t[2]])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,2,0,3,4,1,2,0]}).collect();
        assert_eq!(contract_bounded_transfer(n,&blocks,2,transfer_budget()),Ok(None));
        let result=contract_bounded_transfer(n,&blocks,3,transfer_budget()).unwrap().unwrap();
        assert_eq!(result.value,dynamic::contract(n,&blocks,1<<n).unwrap().value);
        assert_eq!(result.stats.maximum_interface_rank,3);
        assert_eq!(result.stats.eliminated,n);
    }

    #[test]
    fn ternary_equality_chain_scales_past_fixed_coordinate_width(){
        let n=256usize;
        let forms:Vec<_>=(0..n-2).map(|i|[v(n,&[i]),v(n,&[i+1]),v(n,&[i+2])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0,0,0,0,0,0,1]}).collect();
        let result=contract_bounded_transfer(n,&blocks,3,transfer_budget()).unwrap().unwrap();
        assert_eq!(result.value,2);
        assert_eq!(result.stats.interface_states,4*(n-2)+3);
        assert!(result.stats.work<=(n+1)*256);
        let integrated=contract(n,&blocks,RecursiveBudget{nodes:n+1,interfaces:4*n}).unwrap();
        assert_eq!(integrated.value,2);assert_eq!(integrated.nodes,n+1);
    }

    #[test]
    fn high_degree_hub_does_not_require_repeated_global_scope_searches(){
        let n=200usize;
        let forms:Vec<_>=(1..n).map(|i|[v(n,&[0]),v(n,&[i])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0,0,1]}).collect();
        let result=contract_bounded_transfer(n,&blocks,1,transfer_budget()).unwrap().unwrap();
        assert_eq!(result.value,2);
        assert_eq!(result.stats.interface_states,2*(n-1)+1);
        assert!(result.stats.work<200*n);
    }

    #[test]
    fn hypergraph_transfer_rejects_nonindependent_or_excessive_interfaces(){
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[0,1])];
        let b=[DynamicWeight{forms:&f,weights:&[1,0,0,0,0,0,0,1]}];
        assert_eq!(contract_bounded_transfer(3,&b,3,transfer_budget()),Ok(None));
        assert_eq!(contract_bounded_transfer(3,&b,4,transfer_budget()),Err(Gf2Error::InvalidShape));
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let b=[DynamicWeight{forms:&f,weights:&[1,0,0,0,0,0,0,1]}];
        assert_eq!(contract_bounded_transfer(3,&b,1,transfer_budget()),Ok(None));
        assert_eq!(contract_bounded_transfer(3,&b,3,PairwiseTransferBudget{
            interface_states:6,..transfer_budget()}),Err(Gf2Error::StateBudget));
    }

    #[test]
    fn basis_pullback_counts_dependent_forms_with_free_multiplicity(){
        let a=[v(5,&[0,3]),v(5,&[1,4]),v(5,&[0,1,3,4])];
        let b=[v(5,&[0,1,3,4]),v(5,&[0,3])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1,2,3,4,5,6,7,8]},
            DynamicWeight{forms:&b,weights:&[2,0,3,5]}];
        assert_eq!(contract_bounded_transfer(5,&blocks,3,transfer_budget()),Ok(None));
        let got=contract_basis_transfer(5,&blocks,2,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.distinct_forms,3);assert_eq!(got.dependent_forms,1);
        assert_eq!(got.contraction.stats.rank,2);
        assert_eq!(got.maximum_local_scope,2);
        assert_eq!(got.contraction.value,dynamic::contract(5,&blocks,32).unwrap().value);
    }

    #[test]
    fn sparse_basis_witnesses_reconstruct_every_original_form(){
        let forms:Vec<_>=(1..16usize).map(|mask|{
            let indices:Vec<_>=(0..4).filter(|&i|mask&(1usize<<i)!=0).collect();
            v(130,&indices.iter().map(|&i|i*43).collect::<Vec<_>>())
        }).collect();
        let refs:Vec<_>=forms.iter().collect();
        let frequency:Vec<_>=(0..forms.len()).map(|i|(7*i)%11+1).collect();
        let mut meter=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
        let (rank,expressions)=sparse_transfer_basis(130,&refs,&frequency,&mut meter).unwrap();
        assert_eq!(rank,4);
        let mut selected=vec![None;rank];
        for (f,c) in forms.iter().zip(&expressions){
            if let [j]=c.as_slice(){selected[*j]=Some(f);}
        }
        for (f,c) in forms.iter().zip(&expressions){
            let mut reconstructed=BitVector::zero(130);
            for &j in c{reconstructed.xor_assign(selected[j].unwrap()).unwrap();}
            assert_eq!(&reconstructed,f);
        }
    }

    #[test]
    fn basis_transfer_contracts_a_long_chain_with_redundant_parity_ports(){
        let n=130usize;
        let forms:Vec<_>=(0..n-1).map(|i|
            [v(n,&[i]),v(n,&[i+1]),v(n,&[i,i+1])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0,0,1,0,0,0,0]}).collect();
        let got=contract_basis_transfer(n,&blocks,2,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.contraction.value,2);
        assert_eq!(got.distinct_forms,2*n-1);
        assert_eq!(got.dependent_forms,n-1);
        assert_eq!(got.contraction.stats.rank,n);
        assert_eq!(got.maximum_local_scope,2);
        assert_eq!(got.contraction.stats.maximum_interface_rank,1);
        assert_eq!(got.contraction.stats.interface_states,2*n-1);
        let integrated=contract(n,&blocks,RecursiveBudget{nodes:3*n,interfaces:4*n}).unwrap();
        assert_eq!(integrated.value,2);assert_eq!(integrated.nodes,n+1);
    }

    #[test]
    fn basis_transfer_matches_small_weighted_maps_including_zero_and_repeated_forms(){
        for a in 0..8u64{for b in 0..8u64{for c in 0..8u64{
            let forms=[BitVector::from_words(3,vec![a]).unwrap(),
                BitVector::from_words(3,vec![b]).unwrap(),
                BitVector::from_words(3,vec![a^b]).unwrap()];
            let last=[BitVector::from_words(3,vec![c]).unwrap(),
                BitVector::from_words(3,vec![a]).unwrap()];
            let blocks=[DynamicWeight{forms:&forms,weights:&[1,2,0,3,4,1,5,0]},
                DynamicWeight{forms:&last,weights:&[2,0,1,3]}];
            let got=contract_basis_transfer(3,&blocks,3,transfer_budget()).unwrap().unwrap();
            assert_eq!(got.contraction.value,dynamic::contract(3,&blocks,32).unwrap().value);
        }}}
    }

    #[test]
    fn basis_transfer_declines_large_pullback_and_honors_budgets(){
        // More frequent unit forms are selected first. The remaining
        // form then has four coordinates and cannot become a local table.
        let units:Vec<_>=(0..4).map(|i|[v(4,&[i])]).collect();
        let parity=[v(4,&[0,1,2,3])];
        let mut blocks=Vec::new();
        for f in &units{
            blocks.push(DynamicWeight{forms:f,weights:&[1,2]});
            blocks.push(DynamicWeight{forms:f,weights:&[2,1]});
        }
        blocks.push(DynamicWeight{forms:&parity,weights:&[1,0]});
        assert_eq!(contract_basis_transfer(4,&blocks,3,transfer_budget()),Ok(None));
        assert_eq!(contract_basis_transfer(4,&blocks,3,PairwiseTransferBudget{
            work:1,..transfer_budget()}),Err(Gf2Error::StateBudget));
        assert_eq!(contract_basis_transfer(4,&blocks,4,transfer_budget()),Err(Gf2Error::InvalidShape));
    }

    fn basis_search_options()->BasisSearchOptions{
        BasisSearchOptions{rounds:8,trials:128,work:300_000}
    }

    #[test]
    fn invertible_basis_exchange_preserves_all_original_forms(){
        let forms:Vec<_>=(1..16usize).map(|mask|{
            let indices:Vec<_>=(0..4).filter(|&i|mask&(1usize<<i)!=0).collect();
            v(4,&indices)
        }).collect();
        let refs:Vec<_>=forms.iter().collect();
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
        let (rank,expressions)=sparse_transfer_basis(4,&refs,&vec![1;forms.len()],&mut m).unwrap();
        assert_eq!(rank,4);
        for (id,row) in expressions.iter().enumerate(){
            if row.len()<2{continue;}
            for &j in row{
                let next=exchange_transfer_basis(&expressions,id,j,&mut m).unwrap();
                assert_eq!(next[id],vec![j]);
                let mut selected=vec![None;rank];
                for (form,coordinates) in forms.iter().zip(&next){
                    if let [k]=coordinates.as_slice(){
                        assert!(selected[*k].replace(form).is_none());
                    }
                }
                for (form,coordinates) in forms.iter().zip(&next){
                    let mut reconstructed=BitVector::zero(4);
                    for &k in coordinates{reconstructed.xor_assign(selected[k].unwrap()).unwrap();}
                    assert_eq!(&reconstructed,form);
                }
            }
        }
    }

    #[test]
    fn exchange_search_recovers_a_rejected_four_coordinate_pullback(){
        let units:Vec<_>=(0..4).map(|i|[v(4,&[i])]).collect();
        let left=[v(4,&[0,1])];let right=[v(4,&[2,3])];
        let parity=[v(4,&[0,1,2,3])];
        let mut blocks=Vec::new();
        for f in &units{
            blocks.push(DynamicWeight{forms:f,weights:&[1,2]});
            blocks.push(DynamicWeight{forms:f,weights:&[1,3]});
            blocks.push(DynamicWeight{forms:f,weights:&[2,1]});
        }
        blocks.extend([DynamicWeight{forms:&left,weights:&[1,2]},
            DynamicWeight{forms:&right,weights:&[3,1]},
            DynamicWeight{forms:&parity,weights:&[1,0]}]);
        assert_eq!(contract_basis_transfer(4,&blocks,3,transfer_budget()),Ok(None));
        let got=contract_optimized_basis_transfer(4,&blocks,3,transfer_budget(),
            basis_search_options()).unwrap().unwrap();
        assert!(got.search.exchanges>=1);
        assert_eq!(got.search.initial_width,None);
        assert_eq!(got.search.final_width,Some(1));
        assert_eq!(got.result.contraction.stats.maximum_interface_rank,1);
        assert_eq!(got.result.contraction.value,dynamic::contract(4,&blocks,16).unwrap().value);
        let integrated=contract(4,&blocks,RecursiveBudget{nodes:128,interfaces:32}).unwrap();
        assert_eq!(integrated.value,got.result.contraction.value);
        assert_eq!(integrated.nodes,5);
    }

    #[test]
    fn exchange_search_reduces_an_already_admitted_boundary(){
        let units:Vec<_>=(0..3).map(|i|[v(3,&[i])]).collect();
        let pair=[v(3,&[0,1])];let triple=[v(3,&[0,1,2])];
        let mut blocks=Vec::new();
        for f in &units{
            blocks.push(DynamicWeight{forms:f,weights:&[1,2]});
            blocks.push(DynamicWeight{forms:f,weights:&[2,3]});
        }
        blocks.extend([DynamicWeight{forms:&pair,weights:&[1,3]},
            DynamicWeight{forms:&triple,weights:&[2,1]}]);
        let original=contract_basis_transfer(3,&blocks,3,transfer_budget()).unwrap().unwrap();
        assert_eq!(original.contraction.stats.maximum_interface_rank,2);
        let got=contract_optimized_basis_transfer(3,&blocks,3,transfer_budget(),
            basis_search_options()).unwrap().unwrap();
        assert_eq!(got.search.initial_width,Some(2));
        assert_eq!(got.search.final_width,Some(1));
        assert_eq!(got.search.initial_interface_states,Some(7));
        assert_eq!(got.search.final_interface_states,Some(5));
        assert_eq!(got.result.contraction.stats.interface_states,5);
        assert_eq!(got.result.contraction.value,original.contraction.value);
    }

    #[test]
    fn optimized_basis_is_exact_on_small_weighted_dependent_maps(){
        for a in 1..8u64{for b in 1..8u64{for c in 1..8u64{
            let f=[BitVector::from_words(3,vec![a]).unwrap(),
                BitVector::from_words(3,vec![b]).unwrap(),
                BitVector::from_words(3,vec![a^b]).unwrap()];
            let g=[BitVector::from_words(3,vec![c]).unwrap(),
                BitVector::from_words(3,vec![b^c]).unwrap()];
            let blocks=[DynamicWeight{forms:&f,weights:&[1,2,0,3,2,4,0,1]},
                DynamicWeight{forms:&g,weights:&[3,1,2,0]}];
            let got=contract_optimized_basis_transfer(3,&blocks,3,transfer_budget(),
                basis_search_options()).unwrap().unwrap();
            assert_eq!(got.result.contraction.value,dynamic::contract(3,&blocks,32).unwrap().value);
            assert!(got.search.completed_trials<=got.search.attempted_trials);
            if let Some(n)=got.search.final_interface_states{
                assert_eq!(n,got.result.contraction.stats.interface_states);
            }
        }}}
    }

    #[test]
    fn optional_search_exhaustion_preserves_the_original_basis_and_total_budget(){
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[0,1])];
        let g=[v(3,&[2]),v(3,&[1,2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,4,5,6,7,8]},
            DynamicWeight{forms:&g,weights:&[1,3,2,1]}];
        let ordinary=contract_basis_transfer(3,&blocks,3,transfer_budget()).unwrap().unwrap();
        let got=contract_optimized_basis_transfer(3,&blocks,3,transfer_budget(),
            BasisSearchOptions{rounds:8,trials:128,work:1}).unwrap().unwrap();
        assert_eq!(got.search.planning_work,1);
        assert_eq!(got.search.exchanges,0);
        assert_eq!(got.result.contraction.value,ordinary.contraction.value);
        assert_eq!(got.result.contraction.stats.work,ordinary.contraction.stats.work+1);
        let disabled=contract_optimized_basis_transfer(3,&blocks,3,transfer_budget(),
            BasisSearchOptions{rounds:8,trials:0,work:10000}).unwrap().unwrap();
        assert_eq!(disabled.result,ordinary);
        assert_eq!(disabled.search,BasisSearchStats::default());
        let bounded=contract_optimized_basis_transfer(3,&blocks,3,transfer_budget(),
            BasisSearchOptions{rounds:8,trials:1,work:10000}).unwrap().unwrap();
        assert!(bounded.search.attempted_trials<=1);
        assert_eq!(bounded.result.contraction.value,ordinary.contraction.value);
    }

    #[test]
    fn local_rank_one_factors_disconnect_a_dense_clique(){
        let n=6usize;
        let forms:Vec<_>=(0..n).flat_map(|i|(i+1..n).map(move|j|
            [v(n,&[i]),v(n,&[j])])).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[2,3,4,6]}).collect();
        assert_eq!(contract_basis_transfer(n,&blocks,3,transfer_budget()),Ok(None));
        let got=contract_reduced_basis_transfer(n,&blocks,0,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.result.contraction.value,dynamic::contract(n,&blocks,64).unwrap().value);
        assert_eq!(got.result.contraction.stats.rank,n);
        assert_eq!(got.result.contraction.stats.maximum_interface_rank,0);
        assert_eq!(got.result.contraction.stats.interface_states,n);
        assert_eq!(got.reduction.separable_splits,forms.len());
        let integrated=contract(n,&blocks,RecursiveBudget{nodes:128,interfaces:64}).unwrap();
        assert_eq!(integrated.value,got.result.contraction.value);
        assert_eq!(integrated.maximum_interface_rank,0);
    }

    #[test]
    fn generated_parity_message_drops_its_entire_boundary(){
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,0,0,1,0,1,1,0]}];
        let ordinary=contract_basis_transfer(3,&blocks,2,transfer_budget()).unwrap().unwrap();
        let got=contract_reduced_basis_transfer(3,&blocks,2,transfer_budget()).unwrap().unwrap();
        assert_eq!(ordinary.contraction.stats.interface_states,7);
        assert_eq!(got.result.contraction.stats.interface_states,6);
        assert_eq!(got.result.contraction.value,4);
        assert_eq!(got.reduction.removed_coordinates,2);
    }

    #[test]
    fn nonseparable_factors_can_become_constant_after_fusion(){
        let f=[v(2,&[0]),v(2,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,2,2,1]},
            DynamicWeight{forms:&f,weights:&[2,1,1,2]}];
        let got=contract_reduced_basis_transfer(2,&blocks,0,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.result.contraction.value,8);
        assert_eq!(got.result.contraction.stats.interface_states,2);
        assert_eq!(got.reduction.removed_coordinates,2);
        assert_eq!(got.result.contraction.stats.fused_edges,1);
    }

    #[test]
    fn reduced_tables_preserve_zero_rows_and_overflow_classes(){
        let f=[v(2,&[0]),v(2,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[0,6,0,9]}];
        let got=contract_reduced_basis_transfer(2,&blocks,0,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.result.contraction.value,15);
        assert_eq!(got.reduction.separable_splits,1);
        let a=[v(2,&[0])];let b=[v(2,&[1])];
        let blocks=[DynamicWeight{forms:&a,weights:&[u128::MAX,1]},
            DynamicWeight{forms:&a,weights:&[2,1]},
            DynamicWeight{forms:&b,weights:&[0,0]}];
        assert_eq!(contract_reduced_basis_transfer(2,&blocks,0,transfer_budget())
            .unwrap().unwrap().result.contraction.value,0);
        assert_eq!(contract_reduced_basis_transfer(2,&blocks[..2],0,transfer_budget()),
            Err(Gf2Error::Overflow));
    }

    #[test]
    fn reduced_transfer_matches_weighted_small_maps_with_dependent_forms(){
        for a in 0..8u64{for b in 0..8u64{for c in 0..8u64{
            let f=[BitVector::from_words(3,vec![a]).unwrap(),
                BitVector::from_words(3,vec![b]).unwrap(),
                BitVector::from_words(3,vec![a^b]).unwrap()];
            let g=[BitVector::from_words(3,vec![c]).unwrap(),
                BitVector::from_words(3,vec![b]).unwrap()];
            let blocks=[DynamicWeight{forms:&f,weights:&[0,2,3,4,1,2,5,0]},
                DynamicWeight{forms:&g,weights:&[2,4,3,6]}];
            let got=contract_reduced_basis_transfer(3,&blocks,3,transfer_budget()).unwrap().unwrap();
            assert_eq!(got.result.contraction.value,dynamic::contract(3,&blocks,32).unwrap().value);
        }}}
    }

    #[test]
    fn numeric_reduction_charges_its_work_and_keeps_free_bits(){
        let f=[v(5,&[0]),v(5,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[2,2,3,3]}];
        let got=contract_reduced_basis_transfer(5,&blocks,0,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.result.contraction.value,80);
        assert_eq!(got.result.contraction.stats.rank,2);
        assert_eq!(got.result.contraction.stats.interface_states,2);
        let used=got.result.contraction.stats.work;
        assert_eq!(contract_reduced_basis_transfer(5,&blocks,0,PairwiseTransferBudget{
            work:used-1,..transfer_budget()}),Err(Gf2Error::StateBudget));
    }

    fn affine_transfer_options()->AffineTransferOptions{
        AffineTransferOptions{trials:4096,rewrites:256,work:300_000}
    }

    #[test]
    fn affine_shear_reduces_parity_chain_to_independent_unary_factors(){
        let n=12usize;
        let forms:Vec<_>=(0..n-1).map(|i|[v(n,&[i]),v(n,&[i+1])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[2,1,1,2]}).collect();
        assert_eq!(contract_reduced_basis_transfer(n,&blocks,0,transfer_budget()),Ok(None));
        let got=contract_affine_transfer(n,&blocks,0,transfer_budget(),
            affine_transfer_options()).unwrap().unwrap();
        assert_eq!(got.result.contraction.value,2*3u128.pow((n-1) as u32));
        assert_eq!(got.result.contraction.stats.rank,n);
        assert_eq!(got.result.contraction.stats.maximum_interface_rank,0);
        assert_eq!(got.result.contraction.stats.interface_states,n);
        assert_eq!(got.symmetry.accepted_rewrites,n-1);
        assert!(got.symmetry.removed_incidences>=n-1);
    }

    #[test]
    fn symmetry_of_generated_message_is_detected_after_elimination(){
        let f=[v(3,&[0]),v(3,&[1])];
        let g=[v(3,&[0]),v(3,&[2])];
        let h=[v(3,&[1]),v(3,&[2])];
        // Sum_x F(x,a)G(x,b) gives [10,5,5,10].
        // Multiplication by H gives [20,5,5,20].
        let blocks=[DynamicWeight{forms:&f,weights:&[2,1,1,3]},
            DynamicWeight{forms:&g,weights:&[5,0,1,3]},
            DynamicWeight{forms:&h,weights:&[2,1,1,2]}];
        let ordinary=contract_reduced_basis_transfer(3,&blocks,2,transfer_budget()).unwrap().unwrap();
        let got=contract_affine_transfer(3,&blocks,2,transfer_budget(),
            affine_transfer_options()).unwrap().unwrap();
        assert_eq!(got.result.contraction.value,50);
        assert_eq!(got.result.contraction.value,ordinary.result.contraction.value);
        assert_eq!(got.symmetry.accepted_rewrites,1);
        assert_eq!(got.result.contraction.stats.interface_states,6);
        assert_eq!(ordinary.result.contraction.stats.interface_states,7);
    }

    #[test]
    fn shear_transforms_other_affected_factors_pointwise(){
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let scope=vec![1,3,4];
        let table:Vec<_>=(0..8u128).map(TransferNatural::Exact).collect();
        let (new,weights)=shear_transfer_factor(&scope,&table,0,&[1,4],&mut m).unwrap();
        assert_eq!(new,vec![0,1,3,4]);
        for y in 0..16usize{
            let p=y&1;
            let x=((y>>1)&1)^p;
            let z=(y>>2)&1;
            let t=((y>>3)&1)^p;
            assert_eq!(weights[y],table[x+2*z+4*t]);
        }
    }

    #[test]
    fn affine_transfer_matches_small_weighted_maps_including_dependent_forms(){
        for a in 1..8u64{for b in 1..8u64{for c in 1..8u64{
            let f=[BitVector::from_words(3,vec![a]).unwrap(),
                BitVector::from_words(3,vec![b]).unwrap()];
            let g=[BitVector::from_words(3,vec![c]).unwrap(),
                BitVector::from_words(3,vec![a^b]).unwrap()];
            let blocks=[DynamicWeight{forms:&f,weights:&[2,1,1,2]},
                DynamicWeight{forms:&g,weights:&[3,0,2,1]}];
            let got=contract_affine_transfer(3,&blocks,3,transfer_budget(),
                affine_transfer_options()).unwrap().unwrap();
            assert_eq!(got.result.contraction.value,dynamic::contract(3,&blocks,32).unwrap().value);
        }}}
    }

    #[test]
    fn symmetry_search_declines_expansion_and_preserves_exact_result(){
        let n=5usize;
        let forms:Vec<_>=(0..n).flat_map(|i|(i+1..n).map(move|j|
            [v(n,&[i]),v(n,&[j])])).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[2,1,1,2]}).collect();
        // Each candidate removes one incidence but introduces at
        // least three others. It cannot certify width three.
        assert_eq!(contract_affine_transfer(n,&blocks,3,transfer_budget(),
            affine_transfer_options()),Ok(None));
        let f=[v(2,&[0]),v(2,&[1])];
        let b=[DynamicWeight{forms:&f,weights:&[2,1,1,2]}];
        let ordinary=contract_reduced_basis_transfer(2,&b,1,transfer_budget()).unwrap().unwrap();
        for options in [AffineTransferOptions{trials:0,..affine_transfer_options()},
            AffineTransferOptions{rewrites:0,..affine_transfer_options()},
            AffineTransferOptions{work:1,..affine_transfer_options()}]{
            let got=contract_affine_transfer(2,&b,1,transfer_budget(),options).unwrap().unwrap();
            assert_eq!(got.symmetry.accepted_rewrites,0);
            assert!(got.symmetry.planning_work<=options.work);
            assert_eq!(got.result.contraction.value,ordinary.result.contraction.value);
        }
    }

    fn global_transfer_options()->GlobalTransferOptions{
        GlobalTransferOptions{checks:32,work:300_000}
    }

    #[test]
    fn common_translation_quotient_reduces_two_dense_components(){
        let n=10usize;
        let forms:Vec<_>=(0..n).flat_map(|i|
            ((i+1)..n).filter(move|&j|j/5==i/5).map(move|j|[v(n,&[i]),v(n,&[j])]))
            .collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0,0,1]}).collect();
        assert_eq!(contract_reduced_basis_transfer(n,&blocks,3,transfer_budget()),Ok(None));
        let got=contract_global_symmetry_transfer(n,&blocks,3,transfer_budget(),
            global_transfer_options()).unwrap().unwrap();
        assert_eq!(got.result.contraction.value,4);
        assert_eq!(got.global.removed_dimensions,2);
        assert_eq!(got.global.quotients,1);
        assert_eq!(got.result.contraction.stats.rank,n);
        assert_eq!(got.result.contraction.stats.eliminated,n);
        assert_eq!(got.result.contraction.stats.maximum_interface_rank,3);
        assert!(got.result.contraction.stats.interface_states<=30);
        assert_eq!(dynamic::contract(n,&blocks,1<<n).unwrap().value,4);
        let integrated=contract(n,&blocks,RecursiveBudget{nodes:512,interfaces:64}).unwrap();
        assert_eq!(integrated.value,4);
        assert_eq!(integrated.interface_states,0);
        assert_eq!(integrated.maximum_interface_rank,0);
    }

    #[test]
    fn global_quotient_recovers_rank_loss_in_a_generated_message(){
        let f=[v(3,&[0]),v(3,&[1])];
        let g=[v(3,&[0]),v(3,&[2])];
        let h=[v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[2,1,1,3]},
            DynamicWeight{forms:&g,weights:&[5,0,1,3]},
            DynamicWeight{forms:&h,weights:&[2,1,1,2]}];
        let got=contract_global_symmetry_transfer(3,&blocks,2,transfer_budget(),
            global_transfer_options()).unwrap().unwrap();
        assert_eq!(got.result.contraction.value,50);
        assert_eq!(got.global.removed_dimensions,1);
        assert_eq!(got.result.contraction.stats.eliminated,3);
        assert_eq!(got.result.contraction.stats.interface_states,5);
    }

    #[test]
    fn global_character_quotient_is_exact_for_every_boolean_three_bit_table(){
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        for pattern in 0..256usize{
            let table:Vec<_>=(0..8).map(|i|
                TransferNatural::Exact(((pattern>>i)&1) as u128)).collect();
            let (masks,weights)=transfer_characters(&table,&mut m).unwrap();
            let stabilizers=(0..8usize).filter(|&t|
                (0..8usize).all(|x|table[x]==table[x^t])).count();
            assert_eq!(stabilizers*weights.len(),8);
            for (x,&expected) in table.iter().enumerate(){
                let key=masks.iter().enumerate().fold(0usize,|key,(i,&c)|
                    key|((((x&c).count_ones()&1) as usize)<<i));
                assert_eq!(weights[key],expected);
            }
        }
    }

    #[test]
    fn global_quotient_removes_free_dimensions_beyond_scalar_width(){
        let n=192usize;
        let forms:Vec<_>=(0..n).map(|i|[v(n,&[i])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[0,0]}).collect();
        let got=contract_global_symmetry_transfer(n,&blocks,0,transfer_budget(),
            global_transfer_options()).unwrap().unwrap();
        assert_eq!(got.result.contraction.value,0);
        assert_eq!(got.global.removed_dimensions,n);
        assert_eq!(got.result.contraction.stats.interface_states,0);
        let nonzero:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,1]}).collect();
        assert_eq!(contract_global_symmetry_transfer(n,&nonzero,0,transfer_budget(),
            global_transfer_options()),Err(Gf2Error::Overflow));
    }

    #[test]
    fn global_quotient_preserves_dependent_forms_and_budget_declines(){
        for a in 0..8u64{for b in 0..8u64{
            let f=[BitVector::from_words(3,vec![a]).unwrap(),
                BitVector::from_words(3,vec![b]).unwrap()];
            let g=[BitVector::from_words(3,vec![a^b]).unwrap()];
            let blocks=[DynamicWeight{forms:&f,weights:&[2,1,1,2]},
                DynamicWeight{forms:&g,weights:&[3,5]}];
            let got=contract_global_symmetry_transfer(3,&blocks,3,transfer_budget(),
                global_transfer_options()).unwrap().unwrap();
            assert_eq!(got.result.contraction.value,dynamic::contract(3,&blocks,32).unwrap().value);
            let disabled=contract_global_symmetry_transfer(3,&blocks,3,transfer_budget(),
                GlobalTransferOptions{checks:0,work:0}).unwrap().unwrap();
            assert_eq!(disabled.global,GlobalTransferStats::default());
            assert_eq!(disabled.result.contraction.value,got.result.contraction.value);
            assert!(got.global.planning_work<=global_transfer_options().work);
        }}
    }

    fn product_symmetry_options()->ProductSymmetryOptions{
        ProductSymmetryOptions{trials:4096,rewrites:256,work:300_000}
    }

    #[test]
    fn product_symmetry_detects_inconsistent_parity_triangle(){
        let a=[v(3,&[0]),v(3,&[1])];
        let b=[v(3,&[1]),v(3,&[2])];
        let c=[v(3,&[0]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1,0,0,1]},
            DynamicWeight{forms:&b,weights:&[1,0,0,1]},
            DynamicWeight{forms:&c,weights:&[0,1,1,0]}];
        let got=contract_product_symmetry_transfer(3,&blocks,0,transfer_budget(),
            global_transfer_options(),product_symmetry_options()).unwrap().unwrap();
        assert_eq!(got.result.result.contraction.value,0);
        assert_eq!(got.product.accepted_groups,1);
        assert_eq!(got.product.consumed_factors,3);
        assert_eq!(got.product.local_rank_gain,2);
        assert_eq!(got.result.global.removed_dimensions,3);
        assert_eq!(got.result.result.contraction.stats.interface_states,0);
    }

    #[test]
    fn product_exposes_nonaxis_translation_hidden_by_a_unary_pin(){
        let a=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let b=[v(3,&[0])];
        let blocks=[DynamicWeight{forms:&a,weights:&[2,3,1,7,1,11,2,13]},
            DynamicWeight{forms:&b,weights:&[1,0]}];
        assert_eq!(contract_global_symmetry_transfer(3,&blocks,0,transfer_budget(),
            global_transfer_options()),Ok(None));
        let got=contract_product_symmetry_transfer(3,&blocks,0,transfer_budget(),
            global_transfer_options(),product_symmetry_options()).unwrap().unwrap();
        assert_eq!(got.result.result.contraction.value,6);
        assert_eq!(got.product.accepted_groups,1);
        assert_eq!(got.product.local_rank_gain,1);
        assert_eq!(got.result.global.removed_dimensions,1);
        assert_eq!(got.result.result.contraction.stats.interface_states,2);
    }

    #[test]
    fn repeated_pin_compensation_disconnects_dense_hypergraph(){
        let n=5usize;
        let pin=[v(n,&[0])];
        let forms:Vec<_>=(1..n).flat_map(|i|(i+1..n).map(move|j|
            [v(n,&[0]),v(n,&[i]),v(n,&[j])])).collect();
        let mut blocks=vec![DynamicWeight{forms:&pin,weights:&[1,0]}];
        blocks.extend(forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[2,3,2,5,2,7,2,11]}));
        assert_eq!(contract_global_symmetry_transfer(n,&blocks,3,transfer_budget(),
            global_transfer_options()),Ok(None));
        let got=contract_product_symmetry_transfer(n,&blocks,0,transfer_budget(),
            global_transfer_options(),product_symmetry_options()).unwrap().unwrap();
        assert_eq!(got.result.result.contraction.value,1024);
        assert_eq!(got.product.accepted_groups,6);
        assert_eq!(got.product.local_rank_gain,12);
        assert_eq!(got.result.global.removed_dimensions,4);
        assert_eq!(got.result.result.contraction.stats.interface_states,1);
        assert_eq!(contract(n,&blocks,RecursiveBudget{nodes:512,interfaces:32}).unwrap().value,1024);
    }

    #[test]
    fn product_symmetry_preserves_exact_weighted_small_maps(){
        let a=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let b=[v(3,&[0])];
        let c=[v(3,&[1]),v(3,&[2])];
        for pattern in 0..256usize{
            let weights:Vec<_>=(0..8).map(|i|if pattern>>i&1!=0{2+(i%3) as u128}else{0}).collect();
            let blocks=[DynamicWeight{forms:&a,weights:&weights},
                DynamicWeight{forms:&b,weights:&[1,0]},
                DynamicWeight{forms:&c,weights:&[2,1,1,2]}];
            let got=contract_product_symmetry_transfer(3,&blocks,3,transfer_budget(),
                global_transfer_options(),product_symmetry_options()).unwrap().unwrap();
            assert_eq!(got.result.result.contraction.value,dynamic::contract(3,&blocks,32).unwrap().value);
            assert!(got.product.planning_work<=product_symmetry_options().work);
        }
    }

    #[test]
    fn product_search_budget_decline_keeps_exact_existing_route(){
        let a=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let b=[v(3,&[0])];
        let blocks=[DynamicWeight{forms:&a,weights:&[2,3,1,7,1,11,2,13]},
            DynamicWeight{forms:&b,weights:&[1,0]}];
        let original=contract_global_symmetry_transfer(3,&blocks,3,transfer_budget(),
            global_transfer_options()).unwrap().unwrap();
        for options in [ProductSymmetryOptions{trials:0,..product_symmetry_options()},
            ProductSymmetryOptions{rewrites:0,..product_symmetry_options()},
            ProductSymmetryOptions{work:1,..product_symmetry_options()}]{
            let got=contract_product_symmetry_transfer(3,&blocks,3,transfer_budget(),
                global_transfer_options(),options).unwrap().unwrap();
            assert_eq!(got.product.accepted_groups,0);
            assert_eq!(got.result.result.contraction.value,original.result.contraction.value);
            assert!(got.product.planning_work<=options.work);
        }
    }

    #[test]
    fn wide_product_detects_inconsistent_cycles_beyond_triangles(){
        for n in 4..=6usize{
            let forms:Vec<_>=(0..n).map(|i|[v(n,&[i]),v(n,&[(i+1)%n])]).collect();
            let weights:Vec<_>=(0..n).map(|i|if i==n-1{[0,1,1,0]}else{[1,0,0,1]}).collect();
            let blocks:Vec<_>=forms.iter().zip(&weights).map(|(f,w)|
                DynamicWeight{forms:f,weights:w}).collect();
            assert_eq!(contract_product_symmetry_transfer(n,&blocks,0,transfer_budget(),
                global_transfer_options(),product_symmetry_options()),Ok(None));
            let got=contract_wide_product_symmetry_transfer(n,&blocks,0,transfer_budget(),
                global_transfer_options(),product_symmetry_options(),n).unwrap().unwrap();
            assert_eq!(got.result.result.contraction.value,0);
            assert_eq!(got.product.wide_groups,1);
            assert_eq!(got.product.maximum_group_width,n);
            assert_eq!(got.product.local_rank_gain,n-1);
            assert_eq!(got.result.global.removed_dimensions,n);
            assert_eq!(got.result.result.contraction.stats.interface_states,0);
        }
    }

    #[test]
    fn wide_partition_certificate_preserves_noncontiguous_factor_axes(){
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let a=[0u128,6,9,15];
        let b=[2u128,3,5,7];
        let table:Vec<_>=(0..16usize).map(|x|{
            let i=(x&1)|(((x>>2)&1)<<1);
            let j=((x>>1)&1)|(((x>>3)&1)<<1);
            TransferNatural::Exact(a[i]*b[j])
        }).collect();
        let (left,right)=split_product_partition(&vec![0,1,2,3],&table,5,&mut m)
            .unwrap().unwrap();
        assert_eq!(left.0,vec![0,2]);assert_eq!(right.0,vec![1,3]);
        for x in 0..16usize{
            let i=(x&1)|(((x>>2)&1)<<1);
            let j=((x>>1)&1)|(((x>>3)&1)<<1);
            assert_eq!(left.1[i].mul(right.1[j]),table[x]);
        }
        let split=fit_product_factors(vec![0,1,2,3],table,&mut m).unwrap().unwrap();
        assert_eq!(split.len(),2);
        assert!(split.iter().all(|(scope,_)|scope.len()<=3));
    }

    #[test]
    fn irreducible_wide_products_never_enter_live_storage(){
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        // Full-support four-bit parity has no nontrivial multiplicative
        // partition and no individually invariant coordinate.
        let table:Vec<_>=(0..16usize).map(|x|
            TransferNatural::Exact(if x.count_ones()&1==0{2}else{1})).collect();
        assert_eq!(fit_product_factors(vec![0,1,2,3],table,&mut m).unwrap(),None);
        let mut table=vec![TransferNatural::ONE;16];
        table[15]=TransferNatural::Above;
        assert_eq!(fit_product_factors(vec![0,1,2,3],table,&mut m).unwrap(),None);
    }

    #[test]
    fn wide_product_search_has_strict_group_and_work_limits(){
        let n=5usize;
        let forms:Vec<_>=(0..n).map(|i|[v(n,&[i]),v(n,&[(i+1)%n])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[2,1,1,2]}).collect();
        let expected=dynamic::contract(n,&blocks,32).unwrap().value;
        for options in [ProductSymmetryOptions{trials:1,..product_symmetry_options()},
            ProductSymmetryOptions{work:1,..product_symmetry_options()},
            product_symmetry_options()]{
            let got=contract_wide_product_symmetry_transfer(n,&blocks,3,transfer_budget(),
                global_transfer_options(),options,6).unwrap().unwrap();
            assert_eq!(got.result.result.contraction.value,expected);
            assert!(got.product.attempted_groups<=options.trials);
            assert!(got.product.planning_work<=options.work);
            assert!(got.product.maximum_group_width<=6);
        }
        assert_eq!(contract_wide_product_symmetry_transfer(n,&blocks,3,transfer_budget(),
            global_transfer_options(),product_symmetry_options(),7),Err(Gf2Error::InvalidShape));
    }

    #[test]
    fn six_bit_character_certificate_preserves_every_local_assignment(){
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let table:Vec<_>=(0..64usize).map(|x|{
            let a=(x&0b101001).count_ones()&1;
            let b=(x&0b010110).count_ones()&1;
            TransferNatural::Exact(1+(2*a+b) as u128)
        }).collect();
        let (masks,values)=transfer_characters(&table,&mut m).unwrap();
        assert_eq!(masks.len(),2);
        for (x,&expected) in table.iter().enumerate(){
            let index=masks.iter().enumerate().fold(0usize,|a,(i,&mask)|
                a|((((x&mask).count_ones()&1) as usize)<<i));
            assert_eq!(values[index],expected);
        }
    }

    #[test]
    fn symbolic_affine_compensation_handles_arbitrary_length_cycles(){
        let n=192usize;
        let forms:Vec<_>=(0..n).map(|i|[v(n,&[i]),v(n,&[(i+1)%n])]).collect();
        let mut weights=vec![[1,0,0,1];n];
        weights[0]=[7,0,0,7];
        let b=PairwiseTransferBudget{interface_states:0,..transfer_budget()};
        {
            let blocks:Vec<_>=forms.iter().zip(&weights).map(|(f,w)|
                DynamicWeight{forms:f,weights:w}).collect();
            let got=contract_symbolic_affine_transfer(n,&blocks,0,b).unwrap().unwrap();
            assert_eq!(got.value,14);
            assert_eq!(got.stats.constraint_rank,n-1);
            assert_eq!(got.stats.constant_factors,n);
            assert_eq!(got.stats.residual_factors,0);
            assert_eq!(got.stats.interface_states,0);
            let integrated=contract(n,&blocks,RecursiveBudget{nodes:512,interfaces:0}).unwrap();
            assert_eq!(integrated.value,14);
            assert_eq!(integrated.interface_states,0);
        }
        weights[n-1]=[0,1,1,0];
        let blocks:Vec<_>=forms.iter().zip(&weights).map(|(f,w)|
            DynamicWeight{forms:f,weights:w}).collect();
        let got=contract_symbolic_affine_transfer(n,&blocks,0,b).unwrap().unwrap();
        assert_eq!(got.value,0);
        assert!(got.stats.contradiction);
        assert_eq!(got.stats.equations,n);
        assert_eq!(got.stats.interface_states,0);
    }

    #[test]
    fn symbolic_restriction_retains_offsets_weights_and_free_dimensions(){
        let a=[v(5,&[0]),v(5,&[1])];
        let b=[v(5,&[1]),v(5,&[2])];
        let c=[v(5,&[0]),v(5,&[2])];
        let blocks=[DynamicWeight{forms:&a,weights:&[0,1,1,0]},
            DynamicWeight{forms:&b,weights:&[1,0,0,1]},
            DynamicWeight{forms:&c,weights:&[2,3,5,7]}];
        let got=contract_symbolic_affine_transfer(5,&blocks,0,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,32);
        assert_eq!(got.stats.constraint_rank,2);
        assert_eq!(got.stats.residual_rank,1);
        assert_eq!(got.stats.constant_factors,2);
        assert_eq!(got.stats.interface_states,1);
        assert_eq!(got.value,dynamic::contract(5,&blocks,32).unwrap().value);
    }

    #[test]
    fn affine_hull_does_not_discard_nonaffine_support_or_varying_weights(){
        let a=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        // Three supported points in the plane x2=0: their affine
        // hull has four points, so the fourth zero must be retained.
        let blocks=[DynamicWeight{forms:&a,weights:&[2,3,5,0,0,0,0,0]}];
        let got=contract_symbolic_affine_transfer(3,&blocks,2,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,10);
        assert_eq!(got.stats.constraint_rank,1);
        assert_eq!(got.stats.constant_factors,0);
        assert_eq!(got.stats.residual_factors,1);
        let blocks=[DynamicWeight{forms:&a,weights:&[2,3,5,7,0,0,0,0]}];
        let got=contract_symbolic_affine_transfer(3,&blocks,2,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,17);
        assert_eq!(got.stats.constant_factors,0);
    }

    #[test]
    fn symbolic_affine_constraints_detect_dependent_port_contradictions(){
        let f=[v(130,&[129]),v(130,&[129])];
        let blocks=[DynamicWeight{forms:&f,weights:&[0,1,1,0]}];
        let got=contract_symbolic_affine_transfer(130,&blocks,0,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,0);
        assert!(got.stats.contradiction);
        assert_eq!(got.stats.constraint_rank,0);
        // An enormous positive multiplier followed by a contradictory
        // affine support is still exactly zero.
        let g=[v(130,&[0])];
        let blocks=[DynamicWeight{forms:&g,weights:&[u128::MAX,u128::MAX]},
            DynamicWeight{forms:&g,weights:&[2,2]},
            DynamicWeight{forms:&f,weights:&[0,1,1,0]}];
        assert_eq!(contract_symbolic_affine_transfer(130,&blocks,0,transfer_budget())
            .unwrap().unwrap().value,0);
    }

    #[test]
    fn symbolic_affine_small_weighted_maps_match_direct_counts(){
        for a in 0..8u64{for b in 0..8u64{for c in 0..8u64{
            let f=[BitVector::from_words(3,vec![a]).unwrap(),
                BitVector::from_words(3,vec![b]).unwrap()];
            let g=[BitVector::from_words(3,vec![c]).unwrap(),
                BitVector::from_words(3,vec![a^b]).unwrap()];
            let blocks=[DynamicWeight{forms:&f,weights:&[0,2,2,0]},
                DynamicWeight{forms:&g,weights:&[1,3,0,5]}];
            if let Some(got)=contract_symbolic_affine_transfer(3,&blocks,3,transfer_budget()).unwrap(){
                assert_eq!(got.value,dynamic::contract(3,&blocks,32).unwrap().value);
            }
        }}}
    }

    #[test]
    fn symbolic_affine_budget_and_shape_checks_are_explicit(){
        let f=[v(3,&[0]),v(3,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,0,0,1]}];
        assert_eq!(contract_symbolic_affine_transfer(3,&blocks,0,PairwiseTransferBudget{
            work:1,..transfer_budget()}),Err(Gf2Error::StateBudget));
        assert_eq!(contract_symbolic_affine_transfer(3,&blocks,0,PairwiseTransferBudget{
            max_forms:1,..transfer_budget()}),Err(Gf2Error::StateBudget));
        assert_eq!(contract_symbolic_affine_transfer(2,&blocks,0,transfer_budget()),
            Err(Gf2Error::InvalidShape));
        assert_eq!(contract_symbolic_affine_transfer(3,&blocks,4,transfer_budget()),
            Err(Gf2Error::InvalidShape));
        let g=[v(3,&[2])];
        let malformed=[DynamicWeight{forms:&g,weights:&[0,0]},
            DynamicWeight{forms:&f,weights:&[1,0]}];
        assert_eq!(contract_symbolic_affine_transfer(3,&malformed,0,transfer_budget()),
            Err(Gf2Error::InvalidShape));
    }

    #[test]
    fn quadratic_cancellation_exposes_affine_equation_and_removes_both_phases(){
        let f=[v(5,&[0]),v(5,&[1])];
        // xy=0 and xy+x=0 imply x=0; after substitution both
        // original quadratic conditions are identically satisfied.
        let blocks=[DynamicWeight{forms:&f,weights:&[3,3,3,0]},
            DynamicWeight{forms:&f,weights:&[5,0,5,5]}];
        let got=contract_symbolic_quadratic_transfer(5,&blocks,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,240);
        assert_eq!(got.stats.quadratic_equations,2);
        assert_eq!(got.stats.affine_eliminations,1);
        assert_eq!(got.stats.residual_phase_rank,0);
        assert_eq!(got.stats.gauss_sums,0);
    }

    #[test]
    fn quadratic_residual_uses_existing_gauss_sum_with_exact_weights(){
        let f=[v(4,&[0]),v(4,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[3,3,3,0]}];
        let got=contract_symbolic_quadratic_transfer(4,&blocks,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,36);
        assert_eq!(got.stats.residual_phase_rank,1);
        assert_eq!(got.stats.residual_coordinates,2);
        assert_eq!(got.stats.gauss_sums,2);
        assert_eq!(contract_symbolic_quadratic_transfer(4,&blocks,PairwiseTransferBudget{
            interface_states:1,..transfer_budget()}),Err(Gf2Error::StateBudget));
    }

    #[test]
    fn symbolic_phase_fixed_point_has_no_initial_128_coordinate_limit(){
        let n=130usize;
        let pins:Vec<_>=(2..n).map(|i|[v(n,&[i])]).collect();
        let f=[v(n,&[0]),v(n,&[1])];
        let mut blocks:Vec<_>=pins.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0]}).collect();
        blocks.push(DynamicWeight{forms:&f,weights:&[1,1,1,0]});
        blocks.push(DynamicWeight{forms:&f,weights:&[1,0,1,1]});
        let got=contract_symbolic_quadratic_transfer(n,&blocks,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,2);
        assert_eq!(got.stats.coordinate_rank,n);
        assert_eq!(got.stats.affine_eliminations,n-1);
        assert_eq!(got.stats.gauss_sums,0);
    }

    #[test]
    fn quadratic_support_contradiction_is_sound_with_other_unsupported_weights(){
        let f=[v(3,&[0]),v(3,&[1])];
        let g=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[2,3,5,0]},
            DynamicWeight{forms:&f,weights:&[0,0,0,7]},
            DynamicWeight{forms:&g,weights:&[1,1,1,1,1,1,1,0]}];
        let got=contract_symbolic_quadratic_transfer(3,&blocks,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,0);
        assert!(got.stats.contradiction);
        assert_eq!(got.stats.unsupported_factors,2);
        assert_eq!(contract_symbolic_quadratic_transfer(3,&blocks[..1],transfer_budget()),Ok(None));
        assert_eq!(contract_symbolic_quadratic_transfer(3,&blocks[2..],transfer_budget()),Ok(None));
    }

    #[test]
    fn quadratic_support_anf_uses_reachable_dependent_ports(){
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[0,1])];
        // Only unreachable port assignment 111 is forbidden.
        let blocks=[DynamicWeight{forms:&f,weights:&[1,1,1,1,1,1,1,0]}];
        let got=contract_symbolic_quadratic_transfer(3,&blocks,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,8);
        assert_eq!(got.stats.gauss_sums,0);
    }

    #[test]
    fn symbolic_quadratic_matches_all_small_binary_support_pairs(){
        let f=[v(3,&[0]),v(3,&[1])];
        let g=[v(3,&[0,1]),v(3,&[2])];
        for a in 0..16usize{for b in 0..16usize{
            let wa:Vec<_>=(0..4).map(|i|3*((a>>i)&1) as u128).collect();
            let wb:Vec<_>=(0..4).map(|i|5*((b>>i)&1) as u128).collect();
            let blocks=[DynamicWeight{forms:&f,weights:&wa},
                DynamicWeight{forms:&g,weights:&wb}];
            let got=contract_symbolic_quadratic_transfer(3,&blocks,transfer_budget()).unwrap().unwrap();
            assert_eq!(got.value,dynamic::contract(3,&blocks,32).unwrap().value);
        }}
    }

    #[test]
    fn cubic_cancellation_exposes_affine_consequence_without_branches(){
        let f=[v(5,&[0]),v(5,&[1]),v(5,&[2])];
        // xyz=0 and xyz+x=0 imply x=0, satisfying both.
        let blocks=[DynamicWeight{forms:&f,weights:&[3,3,3,3,3,3,3,0]},
            DynamicWeight{forms:&f,weights:&[5,0,5,0,5,0,5,5]}];
        let got=contract_symbolic_cubic_transfer(5,&blocks,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,240);
        assert_eq!(got.stats.cubic_equations,2);
        assert_eq!(got.stats.affine_eliminations,1);
        assert_eq!(got.stats.branch_states,0);
        assert_eq!(got.stats.gauss_sums,0);
    }

    #[test]
    fn private_linear_port_of_nonlinear_equation_has_one_extension(){
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        // z + xy = 0. No other occurrence of z.
        let blocks=[DynamicWeight{forms:&f,weights:&[2,2,2,0,0,0,0,2]}];
        let got=contract_symbolic_cubic_transfer(3,&blocks,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,8);
        assert_eq!(got.stats.private_eliminations,1);
        assert_eq!(got.stats.gauss_sums,0);
        assert_eq!(got.stats.branch_states,0);
    }

    #[test]
    fn cubic_residual_branches_into_exact_quadratic_gauss_sums(){
        let f=[v(4,&[0]),v(4,&[1]),v(4,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[3,3,3,3,3,3,3,0]}];
        let got=contract_symbolic_cubic_transfer(4,&blocks,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,42);
        assert_eq!(got.stats.branch_states,2);
        assert_eq!(got.stats.gauss_sums,2);
        assert_eq!(contract_symbolic_cubic_transfer(4,&blocks,PairwiseTransferBudget{
            interface_states:3,..transfer_budget()}),Err(Gf2Error::StateBudget));
        assert_eq!(contract_symbolic_quadratic_transfer(4,&blocks,transfer_budget()),Ok(None));
    }

    #[test]
    fn triple_substitution_preserves_boolean_squarefree_identities(){
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let row=[PhaseTerm::Triple(0,1,2)].into_iter().collect();
        let out=substitute_phase_pivot(row,2,&[PhaseTerm::Linear(0),PhaseTerm::Linear(1)],&mut m)
            .unwrap();
        assert!(out.is_empty()); // xy(x+y)=xy+xy=0.
        assert_eq!(phase_triple_term(2,2,2),PhaseTerm::Linear(2));
        assert_eq!(phase_triple_term(2,1,2),PhaseTerm::Pair(1,2));
    }

    #[test]
    fn cubic_support_counts_match_all_three_bit_truth_tables(){
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let g=[v(3,&[0,1]),v(3,&[1,2]),v(3,&[0,2])];
        for pattern in 0..256usize{
            let w:Vec<_>=(0..8).map(|i|3*((pattern>>i)&1) as u128).collect();
            let blocks=[DynamicWeight{forms:&f,weights:&w},
                DynamicWeight{forms:&g,weights:&[1,0,1,1,1,1,0,1]}];
            let got=contract_symbolic_cubic_transfer(3,&blocks,transfer_budget()).unwrap().unwrap();
            assert_eq!(got.value,dynamic::contract(3,&blocks,32).unwrap().value);
            assert!(got.stats.gauss_sums+got.stats.branch_states<=transfer_budget().interface_states);
        }
    }

    #[test]
    fn cubic_mode_keeps_unsupported_weights_out_of_private_elimination(){
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let g=[v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[2,2,2,0,0,0,0,2]},
            DynamicWeight{forms:&g,weights:&[1,7]}];
        assert_eq!(contract_symbolic_cubic_transfer(3,&blocks,transfer_budget()),Ok(None));
        let opposite=[DynamicWeight{forms:&f,weights:&[1,1,1,1,1,1,1,0]},
            DynamicWeight{forms:&f,weights:&[0,0,0,0,0,0,0,1]},
            DynamicWeight{forms:&g,weights:&[1,7]}];
        let got=contract_symbolic_cubic_transfer(3,&opposite,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,0);
        assert!(got.stats.contradiction);
    }

    #[test]
    fn shared_nonlinear_definition_removes_redundant_equation_without_branching(){
        // x=ab and ax+b*x=0: after substitution both terms
        // become ab, so the second equation vanishes.
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let g=[v(3,&[0]),v(3,&[1,2])];
        // Coordinate order x,a,b. First table is x=ab.
        let h=[v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,0,1,0,1,0,0,1]},
            DynamicWeight{forms:&g,weights:&[1,1,1,0]},
            DynamicWeight{forms:&h,weights:&[1,1,1,1]}];
        let got=contract_symbolic_cubic_transfer(3,&blocks,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,4);
        assert_eq!(got.stats.nonlinear_eliminations,1);
        assert_eq!(got.stats.gauss_sums,0);
        assert_eq!(got.stats.branch_states,0);
    }

    #[test]
    fn shared_definition_substitution_preserves_nontrivial_residual(){
        // x=ab, ax=0 -> ab=0. Exactly three extensions.
        let f=[v(4,&[0]),v(4,&[1]),v(4,&[2])];
        let g=[v(4,&[0]),v(4,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[3,0,3,0,3,0,0,3]},
            DynamicWeight{forms:&g,weights:&[5,5,5,0]}];
        let got=contract_symbolic_cubic_transfer(4,&blocks,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,90);
        assert_eq!(got.stats.nonlinear_eliminations,1);
        assert_eq!(got.stats.residual_phase_rank,1);
        assert_eq!(got.stats.gauss_sums,2);
        assert_eq!(got.value,dynamic::contract(4,&blocks,16).unwrap().value);
    }

    #[test]
    fn shared_nonlinear_substitution_checks_degree_after_exact_cancellation(){
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let rhs=[PhaseTerm::Pair(1,2),PhaseTerm::Pair(1,3)].into_iter().collect();
        let row=[PhaseTerm::Triple(0,2,3)].into_iter().collect();
        // x*b*c with x=ab+ac gives abc+abc=0.
        assert_eq!(substitute_shared_phase(&row,0,&rhs,&mut m).unwrap(),
            Some(SparsePhase::new()));
        let rhs=[PhaseTerm::Pair(1,2)].into_iter().collect();
        let row=[PhaseTerm::Triple(0,3,4)].into_iter().collect();
        assert_eq!(substitute_shared_phase(&row,0,&rhs,&mut m).unwrap(),None);
        // Two separate terms have identical degree-four expansion.
        let rhs=[PhaseTerm::Pair(1,2),PhaseTerm::Pair(2,3)].into_iter().collect();
        let row=[PhaseTerm::Triple(0,1,4),PhaseTerm::Triple(0,3,4)].into_iter().collect();
        let expected=[PhaseTerm::Triple(1,2,4),PhaseTerm::Triple(2,3,4)].into_iter().collect();
        assert_eq!(substitute_shared_phase(&row,0,&rhs,&mut m).unwrap(),Some(expected));
    }

    #[test]
    fn shared_phase_rewrite_does_not_accept_self_referential_definition(){
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let rhs=[PhaseTerm::Pair(0,1)].into_iter().collect();
        let row=[PhaseTerm::Linear(0)].into_iter().collect();
        assert_eq!(substitute_shared_phase(&row,0,&rhs,&mut m),Err(Gf2Error::NonIntegral));
        let equation=[PhaseTerm::Linear(0),PhaseTerm::Pair(0,1)].into_iter().collect();
        let basis=[(PhaseTerm::Pair(0,1),equation)].into_iter().collect();
        let mut stats=SymbolicQuadraticStats{coordinate_rank:2,..Default::default()};
        assert!(try_shared_phase_rewrite(&basis,&mut stats,&mut m).unwrap().is_none());
        assert_eq!(stats.nonlinear_trials,0);
    }

    #[test]
    fn shared_phase_substitutions_match_all_small_reachable_support_pairs(){
        let f=[v(3,&[0]),v(3,&[1]),v(3,&[2])];
        let g=[v(3,&[0]),v(3,&[1,2])];
        for pattern in 0..16usize{
            let weights:Vec<_>=(0..4).map(|i|((pattern>>i)&1) as u128).collect();
            let blocks=[DynamicWeight{forms:&f,weights:&[1,0,1,0,1,0,0,1]},
                DynamicWeight{forms:&g,weights:&weights}];
            let got=contract_symbolic_cubic_transfer(3,&blocks,transfer_budget()).unwrap().unwrap();
            assert_eq!(got.value,dynamic::contract(3,&blocks,32).unwrap().value);
            assert!(got.stats.work<=transfer_budget().work);
        }
    }

    #[test]
    fn private_nonlinear_chain_is_peeled_in_one_incidence_pass(){
        let n=192usize;
        // x_i = a*x_(i-1). Two unconstrained source bits, and
        // exactly one extension of each of the 190 output bits.
        let forms:Vec<_>=(2..n).map(|i|
            [v(n,&[i]),v(n,&[i-1]),v(n,&[0])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0,1,0,1,0,0,1]}).collect();
        let got=contract_symbolic_cubic_transfer(n,&blocks,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,4);
        assert_eq!(got.stats.coordinate_rank,n);
        assert_eq!(got.stats.private_eliminations,n-2);
        assert_eq!(got.stats.private_chain_passes,1);
        assert_eq!(got.stats.maximum_private_chain,n-2);
        assert_eq!(got.stats.private_incidence_visits,6*(n-2));
        assert_eq!(got.stats.gauss_sums+got.stats.branch_states,0);
    }

    #[test]
    fn chain_peeling_releases_a_shared_dependency_only_after_all_consumers(){
        // x2=x0*x1, x3=x2*x0, x4=x2*x1.
        let rows:[SparsePhase;3]=[
            [PhaseTerm::Linear(2),PhaseTerm::Pair(0,1)].into_iter().collect(),
            [PhaseTerm::Linear(3),PhaseTerm::Pair(0,2)].into_iter().collect(),
            [PhaseTerm::Linear(4),PhaseTerm::Pair(1,2)].into_iter().collect(),
        ];
        let mut basis:BTreeMap<_,_>=[
            (PhaseTerm::Pair(0,1),rows[0].clone()),
            (PhaseTerm::Pair(0,2),rows[1].clone()),
            (PhaseTerm::Pair(1,2),rows[2].clone()),
        ].into_iter().collect();
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let got=peel_private_phase_chains(&mut basis,&mut m).unwrap();
        assert_eq!(got.removed,3);
        assert_eq!(got.maximum_chain,2);
        assert_eq!(got.visits,18);
        assert!(basis.is_empty());
    }

    #[test]
    fn cyclic_nonlinear_definitions_are_not_deleted_as_private_chains(){
        // x1=x0*x2 and x2=x0*x1. For x0=0 there is one
        // assignment; for x0=1 there are two.
        let a=[v(3,&[1]),v(3,&[0]),v(3,&[2])];
        let b=[v(3,&[2]),v(3,&[0]),v(3,&[1])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1,0,1,0,1,0,0,1]},
            DynamicWeight{forms:&b,weights:&[1,0,1,0,1,0,0,1]}];
        let got=contract_symbolic_cubic_transfer(3,&blocks,transfer_budget()).unwrap().unwrap();
        assert_eq!(got.value,3);
        assert_eq!(got.stats.private_eliminations,0);
        assert_eq!(got.stats.maximum_private_chain,0);
        assert_eq!(got.value,dynamic::contract(3,&blocks,8).unwrap().value);
    }

    #[test]
    fn multiple_private_ports_on_one_row_remove_only_one_dimension(){
        let row:SparsePhase=[PhaseTerm::Linear(0),PhaseTerm::Linear(1),
            PhaseTerm::Pair(2,3)].into_iter().collect();
        let mut basis=[(PhaseTerm::Pair(2,3),row)].into_iter().collect();
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let got=peel_private_phase_chains(&mut basis,&mut m).unwrap();
        assert_eq!(got.removed,1);
        assert_eq!(got.maximum_chain,1);
        assert_eq!(got.visits,8);
        assert!(basis.is_empty());
    }

    #[test]
    fn private_chain_index_preserves_nonlinear_self_occurrences_and_external_consumers(){
        let a:SparsePhase=[PhaseTerm::Linear(0),PhaseTerm::Pair(0,1)].into_iter().collect();
        let b:SparsePhase=[PhaseTerm::Linear(2),PhaseTerm::Pair(0,3)].into_iter().collect();
        let c:SparsePhase=[PhaseTerm::Pair(2,4)].into_iter().collect();
        let expected:BTreeMap<_,_>=[(PhaseTerm::Pair(0,1),a),
            (PhaseTerm::Pair(0,3),b),(PhaseTerm::Pair(2,4),c)].into_iter().collect();
        let mut basis=expected.clone();
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let got=peel_private_phase_chains(&mut basis,&mut m).unwrap();
        assert_eq!(got.removed,0);
        assert_eq!(basis,expected);
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{work:1,..transfer_budget()},
            stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
        assert!(matches!(peel_private_phase_chains(&mut basis,&mut m),Err(Gf2Error::StateBudget)));
        assert_eq!(basis,expected);
    }

    #[test]
    fn feedback_cut_contracts_long_conditional_cycle_without_gauss_expansion(){
        let n=70usize;
        // x_i = a_i*x_(i+1). For arbitrary a, all x=0 works.
        // The only nonzero x solution is all x=1, requiring all a=1.
        let forms:Vec<_>=(0..n).map(|i|
            [v(2*n,&[i]),v(2*n,&[n+i]),v(2*n,&[(i+1)%n])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0,1,0,1,0,0,1]}).collect();
        let got=contract_symbolic_cubic_transfer(2*n,&blocks,PairwiseTransferBudget{
            interface_states:2,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,(1u128<<n)+1);
        assert_eq!(got.stats.coordinate_rank,2*n);
        assert_eq!(got.stats.feedback_branches,1);
        assert_eq!(got.stats.branch_states,2);
        assert_eq!(got.stats.gauss_sums,0);
        assert!(got.stats.monomial_pin_rows>=1);
    }

    #[test]
    fn feedback_discovery_returns_a_real_cycle_vertex_not_a_feeding_tail(){
        // x0 -> x1 -> x2 -> x1, and x3 -> x4 is acyclic.
        let rows:Vec<SparsePhase>=vec![
            [PhaseTerm::Linear(0),PhaseTerm::Pair(1,5)].into_iter().collect(),
            [PhaseTerm::Linear(1),PhaseTerm::Pair(2,5)].into_iter().collect(),
            [PhaseTerm::Linear(2),PhaseTerm::Pair(1,6)].into_iter().collect(),
            [PhaseTerm::Linear(3),PhaseTerm::Pair(4,5)].into_iter().collect(),
        ];
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let got=feedback_phase_pivot(rows.iter(),&mut m).unwrap();
        assert!(matches!(got,Some(1|2)));
        let acyclic:Vec<SparsePhase>=vec![
            [PhaseTerm::Linear(0),PhaseTerm::Pair(1,5)].into_iter().collect(),
            [PhaseTerm::Linear(1),PhaseTerm::Pair(2,5)].into_iter().collect(),
        ];
        assert_eq!(feedback_phase_pivot(acyclic.iter(),&mut m).unwrap(),None);
    }

    #[test]
    fn monomial_one_is_equivalent_to_all_coordinate_pins(){
        let f=[v(5,&[0]),v(5,&[1]),v(5,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[0,0,0,0,0,0,0,7]}];
        let got=contract_symbolic_cubic_transfer(5,&blocks,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,28);
        assert_eq!(got.stats.monomial_pin_rows,1);
        assert_eq!(got.stats.affine_eliminations,3);
        assert_eq!(got.stats.gauss_sums+got.stats.branch_states,0);
    }

    #[test]
    fn feedback_budget_is_shared_by_both_branches(){
        let n=4usize;
        let forms:Vec<_>=(0..n).map(|i|
            [v(2*n,&[i]),v(2*n,&[n+i]),v(2*n,&[(i+1)%n])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0,1,0,1,0,0,1]}).collect();
        assert_eq!(contract_symbolic_cubic_transfer(2*n,&blocks,PairwiseTransferBudget{
            interface_states:1,..transfer_budget()}),Err(Gf2Error::StateBudget));
        let got=contract_symbolic_cubic_transfer(2*n,&blocks,PairwiseTransferBudget{
            interface_states:2,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,17);
        assert_eq!(got.value,dynamic::contract(2*n,&blocks,256).unwrap().value);
        assert_eq!(got.stats.branch_states,2);
    }

    #[test]
    fn feedback_discovery_does_not_remove_unmatched_or_self_referential_equations(){
        let rows:Vec<SparsePhase>=vec![
            [PhaseTerm::Linear(0),PhaseTerm::Pair(0,1)].into_iter().collect(),
            [PhaseTerm::Linear(1),PhaseTerm::Pair(0,2)].into_iter().collect(),
        ];
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        assert_eq!(feedback_phase_pivot(rows.iter(),&mut m).unwrap(),None);
        let mut stats=SymbolicQuadraticStats{coordinate_rank:3,..Default::default()};
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{work:8,..transfer_budget()},
            stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
        assert_eq!(try_feedback_phase_pivot(rows.iter(),&mut stats,&mut m).unwrap(),None);
        assert_eq!(stats.feedback_checks,1);
        assert_eq!(stats.feedback_work,1);
    }

    #[test]
    fn residual_components_exceed_global_gauss_width_without_global_expansion(){
        let n=80usize;
        let forms:Vec<_>=(0..n).map(|i|[v(2*n,&[2*i]),v(2*n,&[2*i+1])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let got=contract_symbolic_quadratic_transfer(2*n,&blocks,PairwiseTransferBudget{
            interface_states:2,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,3u128.pow(n as u32));
        assert_eq!(got.stats.residual_coordinates,160);
        assert_eq!(got.stats.component_splits,1);
        assert_eq!(got.stats.component_evaluations,1);
        assert_eq!(got.stats.maximum_component_rank,2);
        assert_eq!(got.stats.component_memo_hits,n-1);
        assert_eq!(got.stats.gauss_sums,2);
    }

    #[test]
    fn residual_components_keep_free_multiplicity_outside_the_memo(){
        let rows:Vec<SparsePhase>=vec![
            [PhaseTerm::Pair(0,4)].into_iter().collect(),
            [PhaseTerm::Pair(2,7)].into_iter().collect(),
        ];
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo::default();
        let mut used=phase_coordinates(&rows,&mut m).unwrap();
        let got=count_sparse_residual(rows,&mut used,6,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        assert_eq!(got,36);
        assert_eq!(stats.component_memo_hits,1);
        let rows:Vec<SparsePhase>=vec![[PhaseTerm::Pair(8,9)].into_iter().collect()];
        let mut used=phase_coordinates(&rows,&mut m).unwrap();
        let got=count_sparse_residual(rows,&mut used,5,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        assert_eq!(got,24);
        assert_eq!(stats.component_memo_hits,2);
        assert_eq!(stats.gauss_sums,2);
    }

    #[test]
    fn residual_components_never_split_monomials_within_one_equation(){
        let rows:Vec<SparsePhase>=vec![
            [PhaseTerm::Pair(0,1),PhaseTerm::Pair(2,3)].into_iter().collect(),
            [PhaseTerm::Pair(0,1)].into_iter().collect(),
        ];
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        assert_eq!(residual_component_labels(&rows,&mut m).unwrap(),None);
        // Different constants are different cache keys.
        let mut used=phase_coordinates(&rows,&mut m).unwrap();
        let mut opposite=rows.clone();
        opposite[0].insert(PhaseTerm::Constant);
        assert_ne!(residual_memo_key(&rows,&used,&mut m).unwrap(),
            residual_memo_key(&opposite,&used,&mut m).unwrap());
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo::default();
        // Direct internal entry receives independent coefficient rows.
        let got=count_sparse_residual(rows,&mut used,4,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        assert_eq!(got,9);
    }

    #[test]
    fn independent_feedback_cycles_reuse_one_local_contraction(){
        // Each component: x_i=a_i*x_(i+1), four outputs
        // and four independent control bits. Local count is 17.
        let groups=10usize;
        let n=8*groups;
        let forms:Vec<_>=(0..groups).flat_map(|g|(0..4).map(move|i|{
            let o=8*g;
            [v(n,&[o+i]),v(n,&[o+4+i]),v(n,&[o+(i+1)%4])]
        })).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0,1,0,1,0,0,1]}).collect();
        let got=contract_symbolic_cubic_transfer(n,&blocks,PairwiseTransferBudget{
            interface_states:2,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,17u128.pow(groups as u32));
        assert_eq!(got.stats.component_splits,1);
        assert_eq!(got.stats.maximum_component_rank,8);
        assert_eq!(got.stats.component_memo_hits,groups-1);
        assert_eq!(got.stats.feedback_branches,1);
        assert_eq!(got.stats.branch_states,2);
        assert_eq!(got.stats.gauss_sums,0);
    }

    #[test]
    fn component_memo_preserves_zero_after_unrepresentable_free_multiplier(){
        let rows:Vec<SparsePhase>=vec![
            [PhaseTerm::Pair(0,1)].into_iter().collect(),
            [PhaseTerm::Constant].into_iter().collect(),
        ];
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo::default();
        let mut used=phase_coordinates(&rows,&mut m).unwrap();
        assert_eq!(count_sparse_residual(rows,&mut used,200,&mut stats,&mut m,false,0,&mut memo)
            .unwrap(),Some(TransferNatural::ZERO));
        assert_eq!(stats.gauss_sums,0);
    }

    #[test]
    fn distinct_component_counts_share_one_state_allowance(){
        let rows:Vec<SparsePhase>=vec![
            [PhaseTerm::Pair(0,1)].into_iter().collect(),
            [PhaseTerm::Pair(2,3),PhaseTerm::Constant].into_iter().collect(),
        ];
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{
            interface_states:3,..transfer_budget()},stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo::default();
        let mut used=phase_coordinates(&rows,&mut m).unwrap();
        assert_eq!(count_sparse_residual(rows,&mut used,4,&mut stats,&mut m,false,0,&mut memo),
            Err(Gf2Error::StateBudget));
        assert_eq!(stats.gauss_sums,2);
        assert_eq!(stats.component_memo_hits,0);
    }

    #[test]
    fn two_coordinate_separator_closes_large_coupled_quadratic_system(){
        let n=20usize;
        let width=n+2;
        let forms:Vec<_>=(2..width).flat_map(|i|
            [ [v(width,&[0]),v(width,&[i])],
              [v(width,&[1]),v(width,&[i])] ]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let got=contract_symbolic_quadratic_transfer(width,&blocks,PairwiseTransferBudget{
            interface_states:4,..transfer_budget()}).unwrap().unwrap();
        // Both separator bits zero: all n leaves are free.
        // Each other separator assignment forces every leaf zero.
        assert_eq!(got.value,(1u128<<n)+3);
        assert_eq!(got.stats.maximum_separator_rank,2);
        assert_eq!(got.stats.separator_splits,1);
        assert_eq!(got.stats.separator_states,4);
        assert_eq!(got.stats.branch_states,4);
        assert_eq!(got.stats.gauss_sums,0);
        assert_eq!(got.stats.separator_local_evaluations,4*n);
    }

    #[test]
    fn separator_response_tables_reuse_only_projected_boundary_assignments(){
        let rows:Vec<SparsePhase>=vec![
            [PhaseTerm::Pair(0,2)].into_iter().collect(),
            [PhaseTerm::Pair(1,3)].into_iter().collect(),
            [PhaseTerm::Pair(0,4),PhaseTerm::Pair(1,4)].into_iter().collect(),
        ];
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{
            interface_states:4,..transfer_budget()},stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let scopes=vec![vec![0,2],vec![1,3],vec![0,1,4]];
        let plan=certify_phase_separator(&scopes,5,vec![0,1],&mut m).unwrap().unwrap();
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo::default();
        let value=count_phase_separator(&rows,plan,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        // Boundary 00,01,10,11 give 8,2,2,2 solutions.
        assert_eq!(value,14);
        assert_eq!(stats.separator_local_evaluations,8);
        assert_eq!(stats.separator_local_reuses,4);
        assert_eq!(stats.gauss_sums,0);
        assert_eq!(stats.branch_states,4);
    }

    #[test]
    fn separator_certificate_retains_whole_equation_coupling(){
        let scopes=vec![vec![0,1,2],vec![0,3,4],vec![1,3],vec![2,4]];
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        assert!(certify_phase_separator(&scopes,5,vec![0],&mut m).unwrap().is_none());
        let plan=certify_phase_separator(&scopes,5,vec![0,1,4],&mut m).unwrap().unwrap();
        assert_eq!(plan.maximum_rank,1);
        let mut covered:Vec<_>=plan.groups.iter().flat_map(|g|g.rows.iter().copied()).collect();
        covered.sort_unstable();
        assert_eq!(covered,vec![0,1,2,3]);
        assert_eq!(plan.groups.iter().map(|g|g.rank).sum::<usize>(),2);
    }

    #[test]
    fn separator_guards_are_evaluated_before_nonzero_components(){
        let rows:Vec<SparsePhase>=vec![
            [PhaseTerm::Pair(0,1),PhaseTerm::Constant].into_iter().collect(),
            [PhaseTerm::Pair(0,2)].into_iter().collect(),
            [PhaseTerm::Pair(1,3)].into_iter().collect(),
        ];
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{
            interface_states:4,..transfer_budget()},stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let plan=certify_phase_separator(&[vec![0,1],vec![0,2],vec![1,3]],
            4,vec![0,1],&mut m).unwrap().unwrap();
        assert_eq!(plan.groups[0].rank,0);
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo::default();
        let value=count_phase_separator(&rows,plan,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        assert_eq!(value,1);
        assert_eq!(stats.separator_local_evaluations,6);
        assert_eq!(stats.gauss_sums,0);
    }

    #[test]
    fn separator_search_respects_shared_state_and_work_budget(){
        let scopes:Vec<_>=(2..14).flat_map(|i|[vec![0,i],vec![1,i]]).collect();
        let rows:Vec<SparsePhase>=scopes.iter().map(|s|
            [PhaseTerm::Pair(s[0],s[1])].into_iter().collect()).collect();
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{
            interface_states:3,..transfer_budget()},stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        assert!(try_phase_separator(&rows,14,0,&mut stats,&mut m).unwrap().is_none());
        assert!(stats.separator_trials<=PHASE_SEPARATOR_TRIALS);
        assert_eq!(stats.branch_states,0);
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{
            work:8,..transfer_budget()},stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        assert!(try_phase_separator(&rows,14,0,&mut stats,&mut m).unwrap().is_none());
        assert_eq!(stats.separator_work,1);
        assert_eq!(stats.branch_states,0);
    }

    #[test]
    fn three_coordinate_separator_breaks_complete_three_by_leaf_incidence(){
        let n=12usize;
        let width=n+3;
        let forms:Vec<_>=(3..width).flat_map(|i|(0..3).map(move|j|
            [v(width,&[j]),v(width,&[i])])).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let got=contract_symbolic_quadratic_transfer(width,&blocks,PairwiseTransferBudget{
            interface_states:8,..transfer_budget()}).unwrap().unwrap();
        assert_eq!(got.value,(1u128<<n)+7);
        assert_eq!(got.stats.maximum_separator_rank,3);
        assert_eq!(got.stats.separator_states,8);
        assert_eq!(got.stats.gauss_sums,0);
    }

    #[test]
    fn adaptive_separator_handles_four_coordinate_boundary(){
        let n=12usize;
        let width=n+4;
        let forms:Vec<_>=(4..width).flat_map(|i|(0..4).map(move|j|
            [v(width,&[j]),v(width,&[i])])).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let budget=PairwiseTransferBudget{interface_states:16,..transfer_budget()};
        let got=contract_symbolic_phase_planned(width,&blocks,budget,false,
            SymbolicPhasePolicy::default()).unwrap().unwrap();
        assert_eq!(got.value,(1u128<<n)+15);
        assert_eq!(got.stats.maximum_separator_rank,4);
        assert_eq!(got.stats.separator_states,16);
        assert_eq!(got.stats.gauss_sums,0);
        let limited=SymbolicPhasePolicy{max_separator_width:3,..Default::default()};
        assert_eq!(contract_symbolic_phase_planned(width,&blocks,budget,false,limited),
            Err(Gf2Error::StateBudget));
    }

    #[test]
    fn projected_separator_index_is_bijective_on_actual_ports(){
        for mask in 0..64usize{
            for x in 0..64usize{
                let index=phase_project_boundary(x,mask);
                assert!(index<1usize<<mask.count_ones());
                assert_eq!(phase_expand_boundary(index,mask),x&mask);
            }
        }
    }

    fn test_phase_parallel_policy()->SymbolicPhasePolicy{
        SymbolicPhasePolicy{max_separator_width:6,
            parallel:Some(ParallelBudget{workers:4,states:128,scratch_words:16_384}),
            minimum_parallel_groups:2,minimum_parallel_rank:24}
    }

    #[test]
    fn parallel_residual_components_share_exact_quotas(){
        // Two separate 12-variable systems. Each forbids adjacent
        // simultaneous ones along a chain; count F_14=377 each.
        let rows:Vec<SparsePhase>=(0..2).flat_map(|g|(0..11).map(move|i|
            [PhaseTerm::Pair(g*12+i,g*12+i+1)].into_iter().collect())).collect();
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{
            work:8_000_000,interface_states:128,..transfer_budget()},
            stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo{policy:test_phase_parallel_policy(),..Default::default()};
        let mut used=phase_coordinates(&rows,&mut m).unwrap();
        // Direct component admission can decline if the per-worker
        // quota is too small; use a larger exact state reservation
        // for the unsplit quadratic leaves in this regression.
        m.budget.interface_states=8192;
        memo.policy.parallel.as_mut().unwrap().states=8192;
        m.budget.work=200_000_000;
        let got=count_sparse_residual(rows,&mut used,24,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        assert_eq!(got,377u128*377);
        // Both components are exactly equivalent, so serial memo
        // reuse avoids a redundant parallel launch altogether.
        assert_eq!(stats.parallel_batches,0);
        assert_eq!(stats.component_memo_hits,1);
        assert!(stats.branch_states+stats.gauss_sums<=8192);
        assert!(!memo.parallel_used);
    }

    #[test]
    fn parallel_batch_shares_dynamic_budgets_and_disables_nested_workers(){
        let shapes=[PhaseJobShape{rank:12,terms:2,responses:1};4];
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{
            work:10_000,interface_states:40,..transfer_budget()},
            stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo{policy:test_phase_parallel_policy(),..Default::default()};
        let values=execute_phase_batch(&shapes,&mut stats,&mut m,&mut memo,|i,b,p,ledger,_|{
            assert!(p.parallel.is_none());
            assert_eq!(b.interface_states,40);
            // One job exceeds the previous equal 10-state quota.
            let states=if i==0{25}else{2};
            PhaseBatchLedger::take(&ledger.work,100)?;
            PhaseBatchLedger::take(&ledger.states,states)?;
            Ok(PhaseJobResult{value:Some(i),work:100,
                stats:SymbolicQuadraticStats{gauss_sums:states,..Default::default()}})
        }).unwrap().unwrap();
        assert_eq!(values,vec![Some(0),Some(1),Some(2),Some(3)]);
        assert_eq!(stats.gauss_sums,31);
        assert_eq!(stats.parallel_consumed_states,31);
        assert_eq!(stats.parallel_reserved_states,40);
        assert_eq!(m.stats.work,404);
        let none=execute_phase_batch(&shapes,&mut stats,&mut m,&mut memo,|_,_,_,_,_|
            Ok(PhaseJobResult{value:Some(0),work:0,stats:Default::default()})).unwrap();
        assert_eq!(none,None);
    }

    #[test]
    fn parallel_separator_responses_match_serial_contraction(){
        // Two long paths share only the boundary bit. Conditioning
        // the bit makes each group's equations independent.
        let mut rows:Vec<SparsePhase>=Vec::new();
        let mut scopes=Vec::new();
        for g in 0..2{
            let first=1+12*g;
            let mut last=0;
            for x in first..first+12{
                scopes.push(vec![last,x]);
                rows.push([PhaseTerm::Pair(last,x)].into_iter().collect());
                last=x;
            }
        }
        let budget=PairwiseTransferBudget{work:300_000_000,interface_states:32768,..transfer_budget()};
        let mut m=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let plan=certify_phase_separator(&scopes,25,vec![0],&mut m).unwrap().unwrap();
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo::default();
        let serial=count_phase_separator(&rows,plan,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap();
        let mut m=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let plan=certify_phase_separator(&scopes,25,vec![0],&mut m).unwrap().unwrap();
        let mut stats=SymbolicQuadraticStats::default();
        let mut policy=test_phase_parallel_policy();
        policy.parallel.as_mut().unwrap().states=32768;
        let mut memo=PhaseResidualMemo{policy,..Default::default()};
        let parallel=count_phase_separator(&rows,plan,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap();
        assert_eq!(parallel,serial);
        assert_eq!(parallel.value().unwrap(),377u128*377+233u128*233);
        assert_eq!(stats.parallel_batches,1);
        assert_eq!(stats.parallel_jobs,2);
        assert_eq!(stats.separator_local_evaluations,4);
        assert!(stats.branch_states+stats.gauss_sums<=32768);
    }

    #[test]
    fn shared_phase_ledger_admits_asymmetric_work_and_refunds_trial_reservations(){
        let ledger=Arc::new(PhaseBatchLedger{work:AtomicUsize::new(100),states:AtomicUsize::new(8)});
        let budget=PairwiseTransferBudget{work:100,interface_states:8,..transfer_budget()};
        let mut a=TransferMeter{batch:Some(ledger.clone()),budget,stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut b=TransferMeter{batch:Some(ledger.clone()),budget,stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        a.work(60).unwrap();
        let held=a.reserve_phase_trial(30);
        assert_eq!(held,30);
        assert_eq!(ledger.work.load(Ordering::Relaxed),10);
        a.settle_phase_trial(held,5).unwrap();
        assert_eq!(ledger.work.load(Ordering::Relaxed),35);
        b.work(35).unwrap();
        a.phase_states(7).unwrap();
        b.phase_states(1).unwrap();
        assert_eq!(b.phase_states(1),Err(Gf2Error::StateBudget));
        assert_eq!(ledger.states.load(Ordering::Relaxed),0);
        assert_eq!(ledger.work.load(Ordering::Relaxed),0);
        assert_eq!(a.stats.work+b.stats.work,100);
    }

    #[test]
    fn shared_phase_cache_is_exact_bounded_and_idempotent(){
        let store=Arc::new(Mutex::new(PhaseMemoStore::default()));
        let mut a=PhaseResidualMemo{shared:Some(store.clone()),..Default::default()};
        let mut b=PhaseResidualMemo{shared:Some(store.clone()),..Default::default()};
        let key=PhaseResidualKey{rank:2,rows:vec![[PhaseTerm::Pair(0,1)].into_iter().collect()]};
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        a.remember(key.clone(),1,TransferNatural::Exact(3),&mut stats,&mut m).unwrap();
        assert_eq!(b.lookup(&key,&mut stats).unwrap(),Some(TransferNatural::Exact(3)));
        b.remember(key.clone(),1,TransferNatural::Exact(3),&mut stats,&mut m).unwrap();
        assert_eq!(b.remember(key,1,TransferNatural::Exact(4),&mut stats,&mut m),
            Err(Gf2Error::NonIntegral));
        let store=store.lock().unwrap();
        assert_eq!(store.values.len(),1);
        assert_eq!(store.terms,1);
        assert_eq!(stats.parallel_shared_memo_hits,1);
    }

    #[test]
    fn parallel_component_preflight_coalesces_only_exact_keys(){
        let rows:Vec<SparsePhase>=(0..3).flat_map(|g|(0..11).map(move|i|{
            let mut row:SparsePhase=[PhaseTerm::Pair(g*12+i,g*12+i+1)].into_iter().collect();
            if g==2&&i==0{row.insert(PhaseTerm::Constant);}
            row
        })).collect();
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{
            work:200_000_000,interface_states:8192,..transfer_budget()},
            stats:PairwiseTransferStats::default(),reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let mut policy=test_phase_parallel_policy();
        policy.parallel.as_mut().unwrap().states=8192;
        let mut memo=PhaseResidualMemo{policy,..Default::default()};
        let mut used=phase_coordinates(&rows,&mut m).unwrap();
        let got=count_sparse_residual(rows,&mut used,36,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        // The third chain requires its first two bits one, hence
        // the next bit zero and nine free path vertices (F_11=89).
        assert_eq!(got,377u128*377*89);
        assert_eq!(stats.parallel_jobs,2);
        assert_eq!(stats.parallel_coalesced_jobs,1);
        assert!(stats.parallel_consumed_states<=8192);
    }

    #[test]
    fn cost_planner_uses_direct_count_on_dense_small_quadratic_core(){
        // All pairwise products vanish: at most one variable is one.
        // 45 independent equations on ten coordinates make a global
        // phase expansion much larger than direct enumeration.
        let n=10usize;
        let forms:Vec<_>=(0..n).flat_map(|i|(i+1..n).map(move|j|
            [v(n,&[i]),v(n,&[j])])).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let budget=PairwiseTransferBudget{interface_states:1024,..transfer_budget()};
        let got=contract_symbolic_quadratic_transfer(n,&blocks,budget).unwrap().unwrap();
        assert_eq!(got.value,11);
        assert_eq!(got.stats.direct_contractions,1);
        assert_eq!(got.stats.direct_states,1024);
        assert_eq!(got.stats.branch_states,1024);
        assert_eq!(got.stats.gauss_sums,0);
        assert_eq!(got.stats.cost_decisions,1);
        assert_eq!(got.stats.direct_work,phase_direct_cost(n,45,45).work as usize);
        assert_eq!(contract_symbolic_quadratic_transfer(n,&blocks,PairwiseTransferBudget{
            interface_states:1023,..budget}),Err(Gf2Error::StateBudget));
    }

    #[test]
    fn cost_planner_preserves_low_phase_rank_gauss_route(){
        // One quadratic equation on twelve active coordinates:
        // sum of six disjoint products = 0.
        let rows:Vec<SparsePhase>=vec![(0..6).map(|i|
            PhaseTerm::Pair(2*i,2*i+1)).collect()];
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo::default();
        let mut active=phase_coordinates(&rows,&mut m).unwrap();
        let got=count_sparse_residual(rows,&mut active,12,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        assert_eq!(got,(4096+64)/2);
        // The polynomial phase estimate is more expensive than the
        // direct logical proxy at rank twelve, so direct may win
        // if admitted. Restrict states to certify the Gauss path.
        let rows:Vec<SparsePhase>=vec![(0..6).map(|i|
            PhaseTerm::Pair(2*i,2*i+1)).collect()];
        let mut m=TransferMeter{batch:None,budget:PairwiseTransferBudget{
            interface_states:2,..transfer_budget()},stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let mut memo=PhaseResidualMemo::default();
        let mut active=phase_coordinates(&rows,&mut m).unwrap();
        let gauss=count_sparse_residual(rows,&mut active,12,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        assert_eq!(gauss,got);
        assert_eq!(stats.gauss_contractions,1);
        assert_eq!(stats.gauss_sums,2);
        assert_eq!(stats.direct_states,0);
    }

    #[test]
    fn direct_packed_evaluation_matches_every_three_bit_polynomial(){
        let monomials=[PhaseTerm::Constant,PhaseTerm::Linear(0),PhaseTerm::Linear(1),
            PhaseTerm::Pair(0,1),PhaseTerm::Linear(2),PhaseTerm::Pair(0,2),
            PhaseTerm::Pair(1,2),PhaseTerm::Triple(0,1,2)];
        let used:BTreeSet<_>=(0..3).collect();
        for pattern in 0..256usize{
            let row:SparsePhase=monomials.iter().enumerate().filter_map(|(i,&t)|
                (pattern>>i&1!=0).then_some(t)).collect();
            let terms=row.len();
            let expected=(0..8usize).filter(|&x|{
                let mut parity=false;
                for i in 0..8usize{
                    if pattern>>i&1!=0&&x&i==i{parity=!parity;}
                }
                !parity
            }).count() as u128;
            let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
                reduction:None,symmetry:None,global:None};
            let mut stats=SymbolicQuadraticStats::default();
            let actual=count_phase_direct(&[row],&used,5,terms,&mut stats,&mut m)
                .unwrap().value().unwrap();
            assert_eq!(actual,4*expected);
            assert_eq!(stats.direct_states,8);
            assert_eq!(stats.branch_states,8);
            assert_eq!(m.stats.work,stats.direct_work);
        }
    }

    #[test]
    fn separator_cost_accounts_for_projected_responses_not_full_assignments(){
        let scopes=vec![vec![0,2],vec![1,3],vec![0,1,4]];
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let plan=certify_phase_separator(&scopes,5,vec![0,1],&mut m).unwrap().unwrap();
        let projected:usize=plan.groups.iter().map(|g|1usize<<g.mask.count_ones()).sum();
        assert_eq!(projected,8);
        assert_eq!(plan.estimated_work,phase_separator_cost(&plan.groups,&scopes,2,&mut m).unwrap());
        let full_cost=plan.groups.iter().map(|g|{
            let terms=g.rows.iter().map(|&i|scopes[i].len()).sum::<usize>();
            let local=phase_direct_cost(g.rank,g.rows.len(),terms).work
                .min(phase_gauss_cost(g.rank,g.rows.len()).work)+3*(terms as u128);
            4*local
        }).sum::<u128>()+4*((plan.groups.len() as u128)+1);
        assert!(plan.estimated_work<full_cost);
    }

    #[test]
    fn phase_cost_arithmetic_saturates_without_admitting_overflowed_routes(){
        let cost=phase_gauss_cost(usize::MAX,usize::MAX);
        assert_eq!(cost.work,u128::MAX);
        assert_eq!(cost.states,u128::MAX);
        assert!(!phase_cost_fits(cost,usize::MAX,usize::MAX));
        assert_eq!(phase_direct_cost(8,3,10).states,256);
        assert_eq!(phase_gauss_cost(8,3).states,8);
    }

    #[test]
    fn calibrated_route_selection_waits_for_comparable_observations(){
        let mut profile=SymbolicPhaseCalibration::default();
        let routes=[
            (SymbolicPhaseRoute::Gauss,PhaseCost{work:100,states:2}),
            (SymbolicPhaseRoute::Direct,PhaseCost{work:200,states:16}),
        ];
        for _ in 0..3{profile.observe(12,SymbolicPhaseRoute::Direct,200,20);}
        assert_eq!(choose_phase_route(12,&routes,Some(&profile)),
            Some((SymbolicPhaseRoute::Gauss,false)));
        for _ in 0..3{profile.observe(12,SymbolicPhaseRoute::Gauss,100,10_000);}
        assert_eq!(choose_phase_route(12,&routes,Some(&profile)),
            Some((SymbolicPhaseRoute::Direct,true)));
        assert_eq!(choose_phase_route(4,&routes,Some(&profile)),
            Some((SymbolicPhaseRoute::Gauss,false)));
        // A non-admitted route is absent, regardless of its speed.
        assert_eq!(choose_phase_route(12,&routes[..1],Some(&profile)),
            Some((SymbolicPhaseRoute::Gauss,false)));
    }

    #[test]
    fn calibration_bounds_outliers_and_ignores_zero_samples(){
        let mut profile=SymbolicPhaseCalibration::default();
        let r=SymbolicPhaseRoute::Separator;
        profile.observe(40,r,100,100);
        assert_eq!(profile.route(40,r).scaled_nanos_per_work,1024);
        profile.observe(40,r,1,u128::MAX);
        assert_eq!(profile.route(40,r).scaled_nanos_per_work,1792);
        let before=profile.clone();
        profile.observe(40,r,0,100);
        profile.observe(40,r,100,0);
        assert_eq!(profile,before);
        assert_eq!(profile.route(8,r).samples,0);
        assert_eq!(profile.route(40,r).samples,2);
    }

    #[test]
    fn calibration_run_aggregates_measurements_without_mutating_snapshot(){
        let mut profile=SymbolicPhaseCalibration::default();
        let run=PhaseCalibrationRun::new(profile.clone());
        run.record(10,SymbolicPhaseRoute::Direct,100,200);
        run.record(20,SymbolicPhaseRoute::Direct,300,1200);
        assert_eq!(run.prior,profile);
        run.finish(&mut profile);
        let entry=profile.route(12,SymbolicPhaseRoute::Direct);
        assert_eq!(entry.samples,1);
        assert_eq!(entry.scaled_nanos_per_work,3584);
        assert_eq!(run.prior.route(12,SymbolicPhaseRoute::Direct).samples,0);
    }

    #[test]
    fn calibrated_session_does_not_change_exact_count_or_failed_profile(){
        let f=[v(3,&[0]),v(3,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,1,1,0]}];
        let mut session=SymbolicPhaseSession::default();
        let policy=SymbolicPhasePolicy::default();
        let actual=session.evaluate(3,&blocks,transfer_budget(),false,policy)
            .unwrap().unwrap();
        assert_eq!(actual.value,6);
        assert_eq!(actual.value,contract_symbolic_quadratic_transfer(3,&blocks,transfer_budget())
            .unwrap().unwrap().value);
        let before=session.calibration().clone();
        assert_eq!(session.evaluate(3,&blocks,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()},false,policy),Err(Gf2Error::StateBudget));
        assert_eq!(session.calibration(),&before);
        let unsupported=[DynamicWeight{forms:&f,weights:&[1,2,3,4]}];
        assert_eq!(session.evaluate(3,&unsupported,transfer_budget(),false,policy),Ok(None));
        assert_eq!(session.calibration(),&before);
        session.reset_calibration();
        assert_eq!(session.calibration(),&SymbolicPhaseCalibration::default());
    }

    #[test]
    fn calibrated_choice_keeps_hard_state_budget_on_dense_core(){
        // Force a prior preference for Gauss, but 28 phase rows
        // would exceed 256 states. Direct counting must still win.
        let n=8usize;
        let forms:Vec<_>=(0..n).flat_map(|i|(i+1..n).map(move|j|
            [v(n,&[i]),v(n,&[j])])).collect();
        let blocks:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let mut profile=SymbolicPhaseCalibration::default();
        for _ in 0..3{
            profile.observe(n,SymbolicPhaseRoute::Gauss,1000,1);
            profile.observe(n,SymbolicPhaseRoute::Direct,1,1000);
        }
        let mut session=SymbolicPhaseSession::new(profile);
        let got=session.evaluate(n,&blocks,PairwiseTransferBudget{
            interface_states:256,..transfer_budget()},false,SymbolicPhasePolicy::default())
            .unwrap().unwrap();
        assert_eq!(got.value,9);
        assert_eq!(got.stats.direct_states,256);
        assert_eq!(got.stats.gauss_sums,0);
        assert_eq!(got.stats.calibrated_decisions,0);
    }

    #[test]
    fn strategy_key_normalizes_scopes_without_claiming_equal_counts(){
        let a=vec![vec![0,2],vec![0,5],vec![2,5]];
        let b=vec![vec![13,19],vec![7,19],vec![7,13]];
        let mut m=TransferMeter{batch:None,budget:transfer_budget(),stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let (ka,aa)=phase_structure_key(&a,3,2,&mut m).unwrap().unwrap();
        let (kb,ab)=phase_structure_key(&b,3,2,&mut m).unwrap().unwrap();
        assert_eq!(ka,kb);
        assert_eq!(aa,vec![0,2,5]);
        assert_eq!(ab,vec![7,13,19]);
        assert_ne!(ka,phase_structure_key(&b,3,1,&mut m).unwrap().unwrap().0);
        let mut duplicate=b.clone();
        duplicate.push(b[0].clone());
        assert_ne!(kb,phase_structure_key(&duplicate,3,2,&mut m).unwrap().unwrap().0);
    }

    #[test]
    fn learned_separator_is_recertified_after_renumbering_and_row_permutation(){
        let n=12usize;
        let rows:Vec<SparsePhase>=(2..n+2).flat_map(|i|
            [[PhaseTerm::Pair(0,i)].into_iter().collect(),
             [PhaseTerm::Pair(1,i)].into_iter().collect()]).collect();
        let budget=PairwiseTransferBudget{interface_states:4,..transfer_budget()};
        let mut m=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let run=PhaseCalibrationRun::new(SymbolicPhaseCalibration::default());
        let plan=try_phase_separator_with_strategy(&rows,n+2,0,&mut stats,&mut m,6,Some(&run))
            .unwrap().unwrap();
        assert_eq!(plan.coordinates,vec![0,1]);
        let mut cache=PhaseStrategyCache::default();
        run.publish_plans(&mut cache);
        assert_eq!(cache.plans.len(),1);
        let previous_trials=stats.separator_trials;
        let shifted:Vec<SparsePhase>=rows.iter().rev().map(|row|
            row.iter().map(|&term|match term{
                PhaseTerm::Pair(a,b)=>PhaseTerm::Pair(a+100,b+100),
                _=>unreachable!(),
            }).collect()).collect();
        let run=PhaseCalibrationRun::with_plans(SymbolicPhaseCalibration::default(),cache);
        let mut m=TransferMeter{batch:None,budget,stats:PairwiseTransferStats::default(),
            reduction:None,symmetry:None,global:None};
        let mut stats=SymbolicQuadraticStats::default();
        let plan=try_phase_separator_with_strategy(&shifted,n+2,0,&mut stats,&mut m,6,Some(&run))
            .unwrap().unwrap();
        assert_eq!(plan.coordinates,vec![100,101]);
        assert_eq!(stats.strategy_hits,1);
        assert_eq!(stats.separator_trials,1);
        assert!(previous_trials>1);
        let mut memo=PhaseResidualMemo::default();
        let result=count_phase_separator(&shifted,plan,&mut stats,&mut m,false,0,&mut memo)
            .unwrap().unwrap().value().unwrap();
        assert_eq!(result,(1u128<<n)+3);
    }

    #[test]
    fn phase_session_reuses_strategy_but_recomputes_weights(){
        let n=12usize;
        let width=n+2;
        let forms:Vec<_>=(2..width).flat_map(|i|
            [[v(width,&[0]),v(width,&[i])],[v(width,&[1]),v(width,&[i])]]).collect();
        let a:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let b:Vec<_>=forms.iter().enumerate().map(|(i,f)|
            DynamicWeight{forms:f,weights:if i==0{&[3,3,3,0]}else{&[1,1,1,0]}}).collect();
        let budget=PairwiseTransferBudget{interface_states:4,..transfer_budget()};
        let policy=SymbolicPhasePolicy::default();
        let mut session=SymbolicPhaseSession::default();
        let first=session.evaluate(width,&a,budget,false,policy).unwrap().unwrap();
        assert_eq!(first.value,(1u128<<n)+3);
        assert!(session.cached_strategies()>=1);
        let second=session.evaluate(width,&b,budget,false,policy).unwrap().unwrap();
        assert_eq!(second.value,3*first.value);
        assert!(second.stats.strategy_hits>=1);
        assert!(second.stats.separator_trials<first.stats.separator_trials);
        let before=session.strategies.clone();
        assert_eq!(session.evaluate(width,&b,PairwiseTransferBudget{
            interface_states:1,..budget},false,policy),Err(Gf2Error::StateBudget));
        assert_eq!(session.strategies,before);
        session.clear_strategies();
        assert_eq!(session.cached_strategies(),0);
        assert_eq!(session.strategy_words(),0);
    }

    #[test]
    fn strategy_cache_is_bounded_and_invalid_hints_are_not_admitted(){
        let mut cache=PhaseStrategyCache::default();
        for rank in 2..200usize{
            let key=PhaseStructureKey{rank,width_limit:1,scopes:vec![vec![0,1]]};
            cache.remember(key,vec![0]);
        }
        assert_eq!(cache.plans.len(),PHASE_STRATEGY_ENTRIES);
        assert!(cache.words<=PHASE_STRATEGY_WORDS);
        let mut empty=PhaseStrategyCache::default();
        let key=PhaseStructureKey{rank:3,width_limit:2,scopes:vec![vec![0,1,2]]};
        empty.remember(key.clone(),vec![1,1]);
        empty.remember(key.clone(),vec![3]);
        empty.remember(key.clone(),vec![0,1,2]);
        assert!(empty.plans.is_empty());
        empty.remember(key,vec![0,1]);
        assert_eq!(empty.plans.len(),1);
    }

    #[test]
    fn incremental_phase_session_reuses_counts_with_new_weights_and_free_dimensions(){
        let mut session=SymbolicPhaseSession::default();
        let policy=SymbolicPhasePolicy::default();
        let f=[v(2,&[0]),v(2,&[1])];
        let first=[DynamicWeight{forms:&f,weights:&[1,1,1,0]}];
        let got=session.evaluate_incremental(2,&first,transfer_budget(),false,policy)
            .unwrap().unwrap();
        assert_eq!(got.value,3);
        assert_eq!(got.stats.gauss_sums,2);
        assert_eq!(session.cached_results(),1);
        let shifted=[v(5,&[2]),v(5,&[4])];
        let next=[DynamicWeight{forms:&shifted,weights:&[7,7,7,0]}];
        let got=session.evaluate_incremental(5,&next,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()},false,policy).unwrap().unwrap();
        assert_eq!(got.value,3*7*8);
        assert_eq!(got.stats.historical_memo_hits,1);
        assert_eq!(got.stats.gauss_sums+got.stats.branch_states,0);
        assert_eq!(got.stats.component_evaluations,0);
    }

    #[test]
    fn incremental_phase_session_reuses_only_unchanged_components(){
        let n=5usize;
        let a=[v(n,&[0]),v(n,&[1])];
        let b=[v(n,&[2]),v(n,&[3]),v(n,&[4])];
        let mut session=SymbolicPhaseSession::default();
        let policy=SymbolicPhasePolicy::default();
        let first=[DynamicWeight{forms:&a,weights:&[1,1,1,0]},
            DynamicWeight{forms:&b,weights:&[1,1,1,1,1,1,1,0]}];
        let got=session.evaluate_incremental(n,&first,transfer_budget(),true,policy)
            .unwrap().unwrap();
        assert_eq!(got.value,21);
        // Keep xy=0, change the other support to a different
        // quadratic equation (forbid only a=b=1, independent of c).
        let next=[DynamicWeight{forms:&a,weights:&[1,1,1,0]},
            DynamicWeight{forms:&b,weights:&[2,2,2,0,2,2,2,0]}];
        let got=session.evaluate_incremental(n,&next,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()},true,policy).unwrap().unwrap();
        assert_eq!(got.value,36);
        assert!(got.stats.historical_memo_hits>=1);
        assert_eq!(got.stats.gauss_sums+got.stats.branch_states,0);
    }

    #[test]
    fn incremental_history_is_transactional_on_decline_overflow_and_budget_error(){
        let f=[v(3,&[0]),v(3,&[1])];
        let a=[DynamicWeight{forms:&f,weights:&[1,1,1,0]}];
        let policy=SymbolicPhasePolicy::default();
        let mut session=SymbolicPhaseSession::default();
        session.evaluate_incremental(3,&a,transfer_budget(),false,policy).unwrap().unwrap();
        let before=session.results.clone();
        let unsupported=[DynamicWeight{forms:&f,weights:&[1,2,3,4]}];
        assert_eq!(session.evaluate_incremental(3,&unsupported,transfer_budget(),false,policy),Ok(None));
        let overflow=[DynamicWeight{forms:&f,weights:&[u128::MAX,u128::MAX,u128::MAX,0]}];
        assert_eq!(session.evaluate_incremental(3,&overflow,transfer_budget(),false,policy),
            Err(Gf2Error::Overflow));
        let other=[DynamicWeight{forms:&f,weights:&[0,1,1,1]}];
        assert_eq!(session.evaluate_incremental(3,&other,PairwiseTransferBudget{
            interface_states:0,..transfer_budget()},false,policy),Err(Gf2Error::StateBudget));
        assert_eq!(session.results,before);
        session.clear_results();
        assert_eq!(session.cached_results(),0);
        assert_eq!(session.cached_result_terms(),0);
    }

    #[test]
    fn result_history_evicts_older_generations_and_rejects_overflow_class(){
        let mut history=PhaseResultHistory::default();
        let key=|i:usize|PhaseResidualKey{rank:i+2,
            rows:vec![[PhaseTerm::Pair(0,i+1)].into_iter().collect()]};
        let mut initial=PhaseMemoStore::default();
        for i in 0..PHASE_MEMO_ENTRIES{
            initial.values.insert(key(i),TransferNatural::Exact(3));
        }
        history.commit(&BTreeSet::new(),initial);
        assert_eq!(history.entries.len(),PHASE_MEMO_ENTRIES);
        let touched=[key(0)].into_iter().collect();
        let mut next=PhaseMemoStore::default();
        next.values.insert(key(PHASE_MEMO_ENTRIES),TransferNatural::Exact(5));
        next.values.insert(key(PHASE_MEMO_ENTRIES+1),TransferNatural::Above);
        history.commit(&touched,next);
        assert!(history.entries.contains_key(&key(0)));
        assert!(!history.entries.contains_key(&key(1)));
        assert!(!history.entries.contains_key(&key(PHASE_MEMO_ENTRIES+1)));
        assert_eq!(history.entries.len(),PHASE_MEMO_ENTRIES);
        assert_eq!(history.terms,PHASE_MEMO_ENTRIES);
        assert!(history.terms<=PHASE_MEMO_TERMS);
    }
}
