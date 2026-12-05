//! Incremental evaluation of immutable natural-count expression DAGs.
//! Selected source nodes become independent inputs of a prepared view.
//! Other mathematical kernels are evaluated once through the owning
//! Session. Updates never overwrite its immutable exact scalar cache.
//! Repeated edges retain their multiplicity; reverse dependencies visit
//! a shared subgraph only once per atomic batch.
use super::{Node,NodeId,Session};
use crate::gf2::Gf2Error;
use std::collections::{BTreeMap,BTreeSet};
pub mod sensitivity;

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct PlanBudget{
    pub nodes:usize,
    /// Number of original dependency edges, including repetitions.
    pub edges:usize,
}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct UpdateBudget{
    pub nodes:usize,
    /// Reverse notifications and inspected grouped incoming edges.
    pub edges:usize,
    /// Checked scalar arithmetic operations (including powers).
    pub arithmetic:usize,
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct UpdateStats{
    pub changed_inputs:usize,
    pub visited_nodes:usize,
    pub changed_nodes:usize,
    pub cutoff_nodes:usize,
    pub edges:usize,
    pub arithmetic:usize,
    pub delta_products:usize,
    pub rebuilt_products:usize,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum Difference{Unchanged,Increase(u128),Decrease(u128)}
impl Difference{
    pub fn between(old:u128,new:u128)->Self{
        match new.cmp(&old){
            std::cmp::Ordering::Equal=>Self::Unchanged,
            std::cmp::Ordering::Greater=>Self::Increase(new-old),
            std::cmp::Ordering::Less=>Self::Decrease(old-new),
        }
    }
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
struct Edge{slot:usize,multiplicity:usize}

#[derive(Clone,Debug)]
enum Op{Input,Fixed,Sum(Vec<Edge>),Product(Vec<Edge>)}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
struct ProductMeta{
    zeros:usize,
    // If a zero annihilates the result, the nonzero factors need not
    // have a representable product. None means it must be rebuilt
    // before publishing a subsequently nonzero result.
    nonzero:Option<u128>,
}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
struct State{value:u128,product:Option<ProductMeta>}
impl State{
    fn scalar(value:u128)->Self{Self{value,product:None}}
    fn product(zeros:usize,nonzero:Option<u128>)->Result<Self,Gf2Error>{
        let value=if zeros!=0{0}else{nonzero.ok_or(Gf2Error::Overflow)?};
        Ok(Self{value,product:Some(ProductMeta{zeros,nonzero})})
    }
}
#[derive(Clone,Debug)]
struct Slot{
    id:NodeId,
    op:Op,
    state:State,
    parents:Vec<Edge>,
}

/// Journals contain replacement states only. The original plan is
/// immutable throughout a transaction. Both layouts implement exactly
/// the same lookup/insert semantics.
trait StateJournal{
    fn replacement(&self,slot:usize)->Option<State>;
    fn put(&mut self,slot:usize,state:State)->Result<(),Gf2Error>;
}
impl StateJournal for BTreeMap<usize,State>{
    fn replacement(&self,slot:usize)->Option<State>{self.get(&slot).copied()}
    fn put(&mut self,slot:usize,state:State)->Result<(),Gf2Error>{
        self.insert(slot,state);Ok(())
    }
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum JournalLayout{Sparse,Dense}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct WorkspaceStats{
    pub layout:JournalLayout,
    pub journal_entries:usize,
    /// Retained capacity of the two reusable vectors, in bytes.
    /// Does not include graph storage, dirty notifications, allocator
    /// overhead or the ordinary sparse journal on fallback.
    pub retained_bytes:usize,
    pub reused_allocation:bool,
    pub inline_steps:usize,
}

/// Optional reusable numeric journal. A dense slot-to-entry directory
/// provides constant-time replacement lookup, while the actual states
/// remain in a packed touched-entry vector. Clearing visits only the
/// touched slots, not the whole graph. No unsafe code or persistent
/// graph identity is required: completed and failed transactions both
/// leave the directory empty.
pub struct DeltaWorkspace{
    max_bytes:usize,
    positions:Vec<usize>,
    entries:Vec<(usize,State)>,
    entry_limit:usize,
}
impl DeltaWorkspace{
    const EMPTY:usize=usize::MAX;

    pub fn new(max_bytes:usize)->Self{
        Self{max_bytes,positions:Vec::new(),entries:Vec::new(),entry_limit:0}
    }
    pub fn max_bytes(&self)->usize{self.max_bytes}
    pub fn retained_bytes(&self)->usize{
        self.positions.capacity().saturating_mul(std::mem::size_of::<usize>())
            .saturating_add(self.entries.capacity().saturating_mul(std::mem::size_of::<(usize,State)>()))
    }
    pub fn release(&mut self){
        self.positions=Vec::new();self.entries=Vec::new();self.entry_limit=0;
    }
    fn clear(&mut self){
        for &(slot,_) in &self.entries{self.positions[slot]=Self::EMPTY;}
        self.entries.clear();
    }
    /// Dense allocation is considered only when the caller's node
    /// allowance could touch at least a quarter of the graph. This is
    /// a bounded layout heuristic, not a prediction of actual density.
    /// Existing buffers can be reused even for a sparse transaction.
    fn prepare(&mut self,slots:usize,limit:usize)->Option<bool>{
        debug_assert!(self.entries.is_empty());
        let limit=limit.min(slots);
        if slots==0||limit==0{return None;}
        if self.positions.len()>=slots&&self.entries.capacity()>=limit{
            self.entry_limit=limit;return Some(true);
        }
        let threshold=slots/4+usize::from(slots%4!=0);
        if limit<threshold{return None;}
        let needed=slots.checked_mul(std::mem::size_of::<usize>())?
            .checked_add(limit.checked_mul(std::mem::size_of::<(usize,State)>())?)?;
        if needed>self.max_bytes{return None;}
        // Release old storage before growth so the old buffers and the
        // new ones do not coexist during a reallocation.
        self.release();
        if self.positions.try_reserve_exact(slots).is_err(){
            self.release();return None;
        }
        if self.retained_bytes()>self.max_bytes{
            self.release();return None;
        }
        if self.entries.try_reserve_exact(limit).is_err()
            ||self.retained_bytes()>self.max_bytes{
            self.release();return None;
        }
        self.positions.resize(slots,Self::EMPTY);
        self.entry_limit=limit;
        Some(false)
    }
}
impl StateJournal for DeltaWorkspace{
    fn replacement(&self,slot:usize)->Option<State>{
        let i=*self.positions.get(slot)?;
        if i==Self::EMPTY{None}else{self.entries.get(i).map(|&(_,v)|v)}
    }
    fn put(&mut self,slot:usize,state:State)->Result<(),Gf2Error>{
        let i=*self.positions.get(slot).ok_or(Gf2Error::NonIntegral)?;
        if i!=Self::EMPTY{
            let entry=self.entries.get_mut(i).ok_or(Gf2Error::NonIntegral)?;
            if entry.0!=slot{return Err(Gf2Error::NonIntegral);}
            entry.1=state;return Ok(());
        }
        if self.entries.len()>=self.entry_limit{return Err(Gf2Error::StateBudget);}
        self.positions[slot]=self.entries.len();
        self.entries.push((slot,state));
        Ok(())
    }
}

struct Meter{budget:UpdateBudget,stats:UpdateStats}
impl Meter{
    fn node(&mut self)->Result<(),Gf2Error>{
        if self.stats.visited_nodes>=self.budget.nodes{return Err(Gf2Error::StateBudget);}
        self.stats.visited_nodes+=1;Ok(())
    }
    fn edges(&mut self,n:usize)->Result<(),Gf2Error>{
        let next=self.stats.edges.checked_add(n).ok_or(Gf2Error::StateBudget)?;
        if next>self.budget.edges{return Err(Gf2Error::StateBudget);}
        self.stats.edges=next;Ok(())
    }
    fn arithmetic(&mut self)->Result<(),Gf2Error>{
        if self.stats.arithmetic>=self.budget.arithmetic{return Err(Gf2Error::StateBudget);}
        self.stats.arithmetic+=1;Ok(())
    }
}

fn add(a:u128,b:u128,m:&mut Meter)->Result<u128,Gf2Error>{
    m.arithmetic()?;a.checked_add(b).ok_or(Gf2Error::Overflow)
}
fn sub(a:u128,b:u128,m:&mut Meter)->Result<u128,Gf2Error>{
    m.arithmetic()?;a.checked_sub(b).ok_or(Gf2Error::NonIntegral)
}
fn mul(a:u128,b:u128,m:&mut Meter)->Result<u128,Gf2Error>{
    m.arithmetic()?;a.checked_mul(b).ok_or(Gf2Error::Overflow)
}
// Count exactly the checked multiplications of the specialized
// binary exponentiation. The leading set bit initializes the result
// without multiplying by one. Neutral bases need no arithmetic.
fn power_cost(base:u128,n:usize)->usize{
    if n<=1||base<=1{return 0;}
    (usize::BITS-1-n.leading_zeros()) as usize+(n.count_ones()-1) as usize
}
fn power(base:u128,n:usize,m:&mut Meter)->Result<u128,Gf2Error>{
    if n==0{return Ok(1);}
    if n==1||base<=1{return Ok(base);}
    let mut result=base;
    let top=usize::BITS-1-n.leading_zeros();
    for bit in (0..top).rev(){
        result=mul(result,result,m)?;
        if n&(1usize<<bit)!=0{result=mul(result,base,m)?;}
    }
    Ok(result)
}
fn weighted(v:u128,n:usize,m:&mut Meter)->Result<u128,Gf2Error>{
    match (v,n){
        (0,_)|(_,0)=>Ok(0),
        (_,1)=>Ok(v),
        (1,_)=>Ok(n as u128),
        _=>mul(v,n as u128,m),
    }
}
fn multiply_nonzero(a:u128,b:u128,m:&mut Meter)->Result<u128,Gf2Error>{
    if a==1{return Ok(b);}
    if b==1{return Ok(a);}
    mul(a,b,m)
}

/// A zero-annihilated product may retain an unrepresentable nonzero
/// part. Arithmetic budget exhaustion is never swallowed as overflow.
fn append_product(p:Option<u128>,v:u128,n:usize,m:&mut Meter)
    ->Result<Option<u128>,Gf2Error>
{
    let Some(p)=p else{return Ok(None);};
    match power(v,n,m).and_then(|v|multiply_nonzero(p,v,m)){
        Ok(v)=>Ok(Some(v)),
        Err(Gf2Error::Overflow)=>Ok(None),
        Err(e)=>Err(e),
    }
}

fn rebuild_product(edges:&[Edge],mut value:impl FnMut(usize)->u128,m:&mut Meter)
    ->Result<State,Gf2Error>
{
    m.edges(edges.len())?;
    let mut zeros=0usize;
    let mut nonzero=Some(1u128);
    for e in edges{
        let v=value(e.slot);
        if v==0{zeros=zeros.checked_add(e.multiplicity).ok_or(Gf2Error::Overflow)?;}
        else{nonzero=append_product(nonzero,v,e.multiplicity,m)?;}
    }
    State::product(zeros,nonzero)
}

fn grouped(children:&[NodeId],index:&BTreeMap<NodeId,usize>)->Result<Vec<Edge>,Gf2Error>{
    let mut counts=BTreeMap::<usize,usize>::new();
    for child in children{
        let i=*index.get(child).ok_or(Gf2Error::NonIntegral)?;
        let count=counts.entry(i).or_default();
        *count=count.checked_add(1).ok_or(Gf2Error::Overflow)?;
    }
    Ok(counts.into_iter().map(|(slot,multiplicity)|Edge{slot,multiplicity}).collect())
}

/// A detached prepared view of an append-only Session's expression
/// DAG. Source IDs refer to the program used at preparation; they are
/// cut points, not mutable Session nodes. Replacing a source defines
/// the value of that whole subexpression in this view. Distinct slots
/// cannot be manufactured by supplying the same interned NodeId twice.
/// Unselected mathematical leaves are immutable, evaluated exactly
/// by the Session. Only sums and products are differentiated here.
pub struct DeltaPlan{
    slots:Vec<Slot>,
    index:BTreeMap<NodeId,usize>,
    roots:Vec<usize>,
    inputs:Vec<usize>,
    original_edges:usize,
}

impl Session{
    /// Discover only dependencies reachable from the roots, stopping at
    /// explicitly selected input cuts. Compile under a graph-size cap.
    /// The ordinary Session budget still applies to initial leaf values.
    pub fn prepare_delta(&mut self,roots:&[NodeId],inputs:&[NodeId],budget:PlanBudget)
        ->Result<DeltaPlan,Gf2Error>
    {
        if roots.is_empty(){return Err(Gf2Error::InvalidShape);}
        if roots.len()>budget.nodes||inputs.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let cuts:BTreeSet<_>=inputs.iter().copied().collect();
        if cuts.len()!=inputs.len(){return Err(Gf2Error::InvalidShape);}
        for &id in roots.iter().chain(inputs){self.program.check(id)?;}
        let mut seen=BTreeSet::new();
        let mut pending=roots.to_vec();
        let mut edge_count=0usize;
        while let Some(id)=pending.pop(){
            if seen.contains(&id){continue;}
            if seen.len()>=budget.nodes{return Err(Gf2Error::StateBudget);}
            seen.insert(id);
            if cuts.contains(&id){continue;}
            if let Node::Sum(c)|Node::Product(c)=&self.program.nodes[id.0]{
                edge_count=edge_count.checked_add(c.len()).ok_or(Gf2Error::StateBudget)?;
                if edge_count>budget.edges{return Err(Gf2Error::StateBudget);}
                pending.extend_from_slice(c);
            }
        }
        if !cuts.is_subset(&seen){return Err(Gf2Error::InvalidShape);}
        // IDs are topological because Program is append-only. A child
        // cut is treated as a leaf even if it is itself a sum/product.
        let mut index=BTreeMap::new();
        let mut slots:Vec<Slot>=Vec::with_capacity(seen.len());
        let mut meter=Meter{budget:UpdateBudget{nodes:usize::MAX,edges:usize::MAX,
            arithmetic:usize::MAX},stats:UpdateStats::default()};
        for id in seen{
            let op=if cuts.contains(&id){Op::Input}else{
                match &self.program.nodes[id.0]{
                    Node::Sum(c)=>Op::Sum(grouped(c,&index)?),
                    Node::Product(c)=>Op::Product(grouped(c,&index)?),
                    _=>Op::Fixed,
                }
            };
            let state=match &op{
                Op::Input|Op::Fixed=>State::scalar(self.evaluate(id)?),
                Op::Sum(edges)=>{
                    let mut sum=0u128;
                    for e in edges{
                        sum=add(sum,weighted(slots[e.slot].state.value,e.multiplicity,&mut meter)?,&mut meter)?;
                    }
                    State::scalar(sum)
                }
                Op::Product(edges)=>rebuild_product(edges,|i|slots[i].state.value,&mut meter)?,
            };
            let slot=slots.len();
            if let Op::Sum(edges)|Op::Product(edges)=&op{
                for e in edges{
                    slots[e.slot].parents.push(Edge{slot,multiplicity:e.multiplicity});
                }
            }
            slots.push(Slot{id,op,state,parents:Vec::new()});
            index.insert(id,slot);
        }
        let roots=roots.iter().map(|id|index[id]).collect();
        let inputs=inputs.iter().map(|id|index[id]).collect();
        Ok(DeltaPlan{slots,index,roots,inputs,original_edges:edge_count})
    }
}

impl DeltaPlan{
    pub fn node_count(&self)->usize{self.slots.len()}
    pub fn edge_count(&self)->usize{self.original_edges}
    pub fn inputs(&self)->impl Iterator<Item=(NodeId,u128)>+'_{
        self.inputs.iter().map(|&i|(self.slots[i].id,self.slots[i].state.value))
    }
    pub fn roots(&self)->impl Iterator<Item=(NodeId,u128)>+'_{
        self.roots.iter().map(|&i|(self.slots[i].id,self.slots[i].state.value))
    }
    pub fn value(&self,id:NodeId)->Option<u128>{
        self.index.get(&id).map(|&i|self.slots[i].state.value)
    }

    fn current(&self,slot:usize,journal:&impl StateJournal)->u128{
        journal.replacement(slot).unwrap_or(self.slots[slot].state).value
    }

    fn notify(&self,slot:usize,dirty:&mut BTreeMap<usize,Vec<Edge>>,m:&mut Meter)
        ->Result<(),Gf2Error>
    {
        m.edges(self.slots[slot].parents.len())?;
        for p in &self.slots[slot].parents{
            dirty.entry(p.slot).or_default().push(Edge{slot,multiplicity:p.multiplicity});
        }
        Ok(())
    }

    fn sum_delta(&self,old:u128,changes:&[Edge],journal:&impl StateJournal,m:&mut Meter)
        ->Result<State,Gf2Error>
    {
        let mut value=old;
        // Exact unsigned differences. Apply every decrease before
        // every increase: the decrements are bounded by the previous
        // sum, and the final additions cannot exceed the final sum.
        // This avoids scaling two potentially large predecessor
        // contributions, and preserves cancellation across a batch.
        for e in changes{
            let before=self.slots[e.slot].state.value;
            let after=self.current(e.slot,journal);
            if before>after{
                let diff=sub(before,after,m)?;
                value=sub(value,weighted(diff,e.multiplicity,m)?,m)?;
            }
        }
        for e in changes{
            let before=self.slots[e.slot].state.value;
            let after=self.current(e.slot,journal);
            if after>before{
                let diff=sub(after,before,m)?;
                value=add(value,weighted(diff,e.multiplicity,m)?,m)?;
            }
        }
        Ok(State::scalar(value))
    }

    /// The dense update trial is limited to complete replacements or
    /// small, nearly fully changed products. In the latter case its
    /// estimated checked arithmetic excludes common new-power work
    /// and includes an upper bound for multiplying the rebuilt powers.
    /// No trial mutates cached product metadata.
    fn prefer_rebuild(&self,old:ProductMeta,edges:&[Edge],changes:&[Edge],
        journal:&impl StateJournal,m:&mut Meter)->Result<bool,Gf2Error>
    {
        if changes.len()==edges.len(){
            return Ok(edges.len()<=m.budget.edges.saturating_sub(m.stats.edges));
        }
        // Avoid discovery scans for sparse or large products. Unknown
        // hidden products retain the ordinary zero-aware recovery path.
        if old.nonzero.is_none()||edges.len()>16||changes.len()<edges.len()/2+edges.len()%2{
            return Ok(false);
        }
        // Charge both inspection passes; if optional planning cannot
        // fit, keep the already available ordinary delta route.
        let scan=edges.len().checked_add(changes.len()).ok_or(Gf2Error::StateBudget)?;
        // A rebuild additionally scans all edges. Reserve that scan
        // before selecting it; no hidden edge-budget exhaustion.
        let reserve=scan.checked_add(edges.len()).ok_or(Gf2Error::StateBudget)?;
        if reserve>m.budget.edges.saturating_sub(m.stats.edges){return Ok(false);}
        m.edges(scan)?;
        let mut rebuild=0usize;
        let mut first=true;
        for e in edges{
            let v=self.current(e.slot,journal);
            if v<=1{continue;}
            rebuild=rebuild.saturating_add(power_cost(v,e.multiplicity));
            if !first{rebuild=rebuild.saturating_add(1);}
            first=false;
        }
        let mut delta=0usize;
        for e in changes{
            let before=self.slots[e.slot].state.value;
            let after=self.current(e.slot,journal);
            if before>1{
                delta=delta.saturating_add(power_cost(before,e.multiplicity)).saturating_add(1);
            }
            if after>1{
                // Power work is unavoidable in the ordinary delta
                // path as long as its nonzero product stays finite.
                // Do not assume the final multiply is necessary.
                delta=delta.saturating_add(power_cost(after,e.multiplicity));
            }
        }
        // This is a conservative operation-count heuristic for
        // non-overflowing products, not a wall-clock guarantee.
        Ok(rebuild<delta)
    }

    fn product_delta(&self,old:ProductMeta,edges:&[Edge],changes:&[Edge],
        journal:&impl StateJournal,m:&mut Meter)->Result<State,Gf2Error>
    {
        if self.prefer_rebuild(old,edges,changes,journal,m)?{
            m.stats.rebuilt_products+=1;
            return rebuild_product(edges,|i|self.current(i,journal),m);
        }
        let mut zeros=old.zeros;
        let mut nonzero=old.nonzero;
        // Remove all predecessor factors before inserting replacements.
        // If a nonzero product was representable, each removed power
        // divides it exactly. Multiplicity is preserved without division
        // by a zero-valued input.
        for e in changes{
            let v=self.slots[e.slot].state.value;
            if v==0{
                zeros=zeros.checked_sub(e.multiplicity).ok_or(Gf2Error::NonIntegral)?;
            }else if v!=1{
                if let Some(p)=nonzero{
                let d=power(v,e.multiplicity,m)?;
                m.arithmetic()?;
                if d==0||p%d!=0{return Err(Gf2Error::NonIntegral);}
                nonzero=Some(p/d);
                }
            }
        }
        for e in changes{
            let v=self.current(e.slot,journal);
            if v==0{zeros=zeros.checked_add(e.multiplicity).ok_or(Gf2Error::Overflow)?;}
            else{nonzero=append_product(nonzero,v,e.multiplicity,m)?;}
        }
        if zeros==0&&nonzero.is_none(){
            if old.nonzero.is_some(){return Err(Gf2Error::Overflow);}
            // The old product was zero and its hidden nonzero factor
            // product had overflowed. Rebuild exactly when the last
            // zero disappears, possibly after simultaneous decreases.
            m.stats.rebuilt_products+=1;
            return rebuild_product(edges,|i|self.current(i,journal),m);
        }
        m.stats.delta_products+=1;
        State::product(zeros,nonzero)
    }

    /// Evaluate replacement expressions with the ordinary exact Session
    /// evaluator, then propagate their certified scalar values as one
    /// atomic batch. Source IDs refer to this prepared view; replacement
    /// IDs refer to the supplied Session (which may be a different
    /// program). No cached result is transplanted between programs.
    ///
    /// The Session's cumulative evaluation budget is separate from the
    /// update budget. Completed exact replacement evaluations can remain
    /// cached even if another replacement or the subsequent delta fails.
    /// The prepared view itself is unchanged on any error.
    pub fn apply_certified(&mut self,session:&mut Session,replacements:&[(NodeId,NodeId)],
        budget:UpdateBudget)->Result<UpdateStats,Gf2Error>
    {
        if replacements.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let mut seen=BTreeSet::new();
        // Validate the entire batch before performing expensive kernels.
        for &(source,replacement) in replacements{
            let i=*self.index.get(&source).ok_or(Gf2Error::InvalidShape)?;
            if !matches!(self.slots[i].op,Op::Input)||!seen.insert(i){
                return Err(Gf2Error::InvalidShape);
            }
            session.program.check(replacement)?;
        }
        let mut values=BTreeMap::new();
        let mut edits=Vec::with_capacity(replacements.len());
        for &(source,replacement) in replacements{
            let value=if let Some(&v)=values.get(&replacement){v}else{
                let v=session.evaluate(replacement)?;
                values.insert(replacement,v);v
            };
            edits.push((source,value));
        }
        self.apply(&edits,budget)
    }

    /// All changes are atomic, including the hidden nonzero-product
    /// metadata. Dirty nodes are processed in dependency order; an
    /// unchanged output cuts off propagation even when metadata changes.
    /// Duplicate source edits are rejected. Budget exhaustion/overflow
    /// leaves every previous root and input value intact.
    pub fn apply(&mut self,edits:&[(NodeId,u128)],budget:UpdateBudget)
        ->Result<UpdateStats,Gf2Error>
    {
        self.apply_with_chain_stats(edits,budget).map(|(stats,_)|stats)
    }

    /// The second result counts operator visits which bypassed the
    /// dirty-map insertion and removal. Mathematical budget charges
    /// remain identical to the ordinary topological queue.
    pub fn apply_with_chain_stats(&mut self,edits:&[(NodeId,u128)],budget:UpdateBudget)
        ->Result<(UpdateStats,usize),Gf2Error>
    {
        self.apply_mode(edits,budget,true)
    }

    fn dirty_state(&self,i:usize,changes:&[Edge],journal:&impl StateJournal,
        m:&mut Meter)->Result<State,Gf2Error>
    {
        m.node()?;
        m.edges(changes.len())?;
        let old=self.slots[i].state;
        match &self.slots[i].op{
            Op::Sum(_)=>self.sum_delta(old.value,changes,journal,m),
            Op::Product(edges)=>self.product_delta(old.product.ok_or(Gf2Error::NonIntegral)?,
                edges,changes,journal,m),
            _=>Err(Gf2Error::NonIntegral),
        }
    }

    fn evaluate_dirty(&self,i:usize,changes:&[Edge],journal:&mut impl StateJournal,
        m:&mut Meter)->Result<bool,Gf2Error>
    {
        let old=self.slots[i].state;
        let next=self.dirty_state(i,changes,journal,m)?;
        // Preserve hidden product metadata even at a visible cutoff.
        if next!=old{journal.put(i,next)?;}
        if next.value!=old.value{
            m.stats.changed_nodes+=1;Ok(true)
        }else{
            m.stats.cutoff_nodes+=1;Ok(false)
        }
    }

    fn apply_mode(&mut self,edits:&[(NodeId,u128)],budget:UpdateBudget,inline:bool)
        ->Result<(UpdateStats,usize),Gf2Error>
    {
        let mut journal=BTreeMap::<usize,State>::new();
        let (stats,steps)=self.run_transaction(edits,budget,inline,&mut journal)?;
        for (i,state) in journal{self.slots[i].state=state;}
        Ok((stats,steps))
    }

    /// Reuse a caller-owned numeric journal when its dense layout fits
    /// the specified capacity and current update allowance. Otherwise
    /// use the original sparse map. The workspace cap covers reusable
    /// journal storage only; it is not a cap on total transaction RAM.
    /// Allocation failure in preparation is a sparse fallback, not a
    /// partially committed transaction.
    pub fn apply_with_workspace(&mut self,edits:&[(NodeId,u128)],budget:UpdateBudget,
        workspace:&mut DeltaWorkspace)->Result<(UpdateStats,WorkspaceStats),Gf2Error>
    {
        if edits.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        if let Some(reused)=workspace.prepare(self.slots.len(),budget.nodes){
            let result=self.run_transaction(edits,budget,true,workspace);
            let count=workspace.entries.len();
            if result.is_ok(){
                for &(i,state) in &workspace.entries{self.slots[i].state=state;}
            }
            // Clear on both normal error and success. No stale states
            // can be observed if the workspace is used on another DAG.
            workspace.clear();
            let (stats,steps)=result?;
            return Ok((stats,WorkspaceStats{layout:JournalLayout::Dense,
                journal_entries:count,retained_bytes:workspace.retained_bytes(),
                reused_allocation:reused,inline_steps:steps}));
        }
        let mut journal=BTreeMap::<usize,State>::new();
        let (stats,steps)=self.run_transaction(edits,budget,true,&mut journal)?;
        let count=journal.len();
        for (i,state) in journal{self.slots[i].state=state;}
        Ok((stats,WorkspaceStats{layout:JournalLayout::Sparse,
            journal_entries:count,retained_bytes:workspace.retained_bytes(),
            reused_allocation:false,inline_steps:steps}))
    }

    fn run_transaction(&self,edits:&[(NodeId,u128)],budget:UpdateBudget,inline:bool,
        journal:&mut impl StateJournal)->Result<(UpdateStats,usize),Gf2Error>
    {
        if edits.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let mut m=Meter{budget,stats:UpdateStats::default()};
        let mut seen=BTreeSet::new();
        let mut dirty=BTreeMap::<usize,Vec<Edge>>::new();
        for &(id,value) in edits{
            let i=*self.index.get(&id).ok_or(Gf2Error::InvalidShape)?;
            if !matches!(self.slots[i].op,Op::Input)||!seen.insert(i){
                return Err(Gf2Error::InvalidShape);
            }
            m.node()?;
            if self.slots[i].state.value==value{continue;}
            journal.put(i,State::scalar(value))?;
            m.stats.changed_inputs+=1;
            m.stats.changed_nodes+=1;
            self.notify(i,&mut dirty,&mut m)?;
        }
        let mut inline_steps=0usize;
        while let Some((mut i,changes))=dirty.pop_first(){
            if !self.evaluate_dirty(i,&changes,journal,&mut m)?{continue;}
            loop{
                // Inline only when there is exactly one outgoing edge
                // and its destination strictly precedes every pending
                // dirty node. Topological ordering proves that no
                // pending predecessor can contribute another change.
                // A notification already at the destination prevents
                // inlining, so joins retain complete batch semantics.
                if inline{
                    if let [parent]=self.slots[i].parents.as_slice(){
                        if parent.slot<=i{return Err(Gf2Error::NonIntegral);}
                        if dirty.first_key_value().map_or(true,|(&next,_)|parent.slot<next){
                            m.edges(1)?;
                            let change=[Edge{slot:i,multiplicity:parent.multiplicity}];
                            i=parent.slot;
                            inline_steps=inline_steps.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                            if !self.evaluate_dirty(i,&change,journal,&mut m)?{break;}
                            continue;
                        }
                    }
                }
                self.notify(i,&mut dirty,&mut m)?;
                break;
            }
        }
        Ok((m.stats,inline_steps))
    }
}


/// Opt-in frontier scheduling for a coupled arithmetic DAG. Logical
/// payload limits exclude allocator overhead, the immutable graph and
/// thread stacks. The scheduler's states allowance counts parallel
/// operator visits cumulatively across all waves of one transaction.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct FrontierPolicy{
    pub execution:crate::gf2::parallel::ParallelBudget,
    pub minimum_jobs:usize,
    pub minimum_estimated_work:u128,
    pub max_parallel_rounds:usize,
    /// Limit both the extracted ready batch and returned worker states.
    pub max_frontier_jobs:usize,
    /// Number of pending grouped-edge notifications.
    pub max_pending_edges:usize,
    /// Number of replacement states retained until final commit.
    pub max_journal_entries:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct FrontierStats{
    pub update:UpdateStats,
    pub parallel_rounds:usize,
    pub serial_rounds:usize,
    pub parallel_nodes:usize,
    pub peak_workers:usize,
    pub peak_scratch_words:usize,
    pub peak_frontier_jobs:usize,
    pub peak_pending_edges:usize,
    pub peak_journal_entries:usize,
}

/// Priority learning is explicit and bounded independently of
/// mathematical update budgets. Observed work is an operation count,
/// not a wall-clock duration. Every successful refresh visits at most
/// the admitted nodes and original edge occurrences.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct CriticalPathPolicy{
    pub preparation:PlanBudget,
    /// Refresh the estimated remaining path after this many successful
    /// transactions. Zero disables learning and retains static costs.
    pub refresh_every:usize,
    /// Integer smoothing denominator. 1 uses the latest observation;
    /// larger values retain more of the prior estimate.
    pub smoothing:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct CriticalPathStats{
    pub frontier:FrontierStats,
    pub prioritized_nodes:usize,
    pub observed_nodes:usize,
    pub refreshed:bool,
    pub maximum_estimated_path:u128,
}

struct PathPriorities{
    policy:CriticalPathPolicy,
    weights:Vec<u128>,
    tails:Vec<u128>,
    maximum:u128,
    observations:BTreeMap<usize,u128>,
    updates:usize,
}

fn estimated_operator_work(slot:&Slot)->u128{
    match &slot.op{
        Op::Input|Op::Fixed=>1,
        Op::Sum(c)=>1u128.saturating_add(3u128.saturating_mul(c.len() as u128)),
        Op::Product(c)=>c.iter().fold(1u128,|cost,e|{
            // Bit length and population count approximate the work of
            // computing old and new powers, plus scalar bookkeeping.
            let power=if e.multiplicity<=1{0}else{
                (usize::BITS-1-e.multiplicity.leading_zeros()) as u128
                    +(e.multiplicity.count_ones()-1) as u128
            };
            cost.saturating_add(4+2*power)
        }),
    }
}

fn observed_operator_work(edges:usize,arithmetic:usize)->u128{
    1u128.saturating_add(edges as u128).saturating_add(arithmetic as u128)
}

fn remaining_paths(plan:&DeltaPlan,weights:&[u128],tails:&mut [u128]){
    // Nonnegative max-plus recurrence: tail(v) = w(v) +
    // max_{v -> p} tail(p). Reverse topological traversal is exact
    // for the estimated weights (saturating only at u128::MAX).
    for i in (0..plan.slots.len()).rev(){
        let successor=plan.slots[i].parents.iter().map(|p|tails[p.slot]).max().unwrap_or(0);
        tails[i]=weights[i].saturating_add(successor);
    }
}

impl PathPriorities{
    fn new(plan:&DeltaPlan,policy:CriticalPathPolicy)->Result<Self,Gf2Error>{
        if policy.smoothing==0{return Err(Gf2Error::InvalidShape);}
        if plan.node_count()>policy.preparation.nodes||plan.edge_count()>policy.preparation.edges{
            return Err(Gf2Error::StateBudget);
        }
        let weights:Vec<_>=plan.slots.iter().map(estimated_operator_work).collect();
        let mut tails=vec![0;weights.len()];
        remaining_paths(plan,&weights,&mut tails);
        let maximum=tails.iter().copied().max().unwrap_or(0);
        Ok(Self{policy,weights,tails,maximum,observations:BTreeMap::new(),updates:0})
    }

    fn observe(&mut self,plan:&DeltaPlan,observed:Vec<(usize,u128)>)->bool{
        if self.policy.refresh_every==0{return false;}
        // One latest observation per slot, bounded by the fixed graph.
        for (i,cost) in observed{self.observations.insert(i,cost);}
        self.updates=self.updates.saturating_add(1);
        if self.updates<self.policy.refresh_every{return false;}
        self.updates=0;
        if self.observations.is_empty(){return false;}
        let d=self.policy.smoothing as u128;
        for (i,new) in std::mem::take(&mut self.observations){
            // Exact integer movement towards the observation, without
            // multiplying a potentially large cost by the denominator.
            let old=self.weights[i];
            self.weights[i]=if new>=old{old+(new-old)/d}else{old-(old-new)/d};
        }
        remaining_paths(plan,&self.weights,&mut self.tails);
        self.maximum=self.tails.iter().copied().max().unwrap_or(0);
        true
    }
}

type FrontierQueue=BTreeMap<(usize,std::cmp::Reverse<u128>,usize),Vec<Edge>>;

/// A prepared level schedule owns its exact original DeltaPlan.
/// No polynomial rewrite or approximate dependency analysis occurs.
/// Levels are computed once; each changed batch traverses only
/// notifications caused by changed values. Every edge goes from a
/// strictly lower level to a higher level. This remains true even
/// when original topological IDs interleave independent branches.
pub struct FrontierDeltaPlan{
    plan:DeltaPlan,
    levels:Vec<usize>,
    level_count:usize,
    priorities:Option<PathPriorities>,
}

fn frontier_merge(m:&mut Meter,s:UpdateStats)->Result<(),Gf2Error>{
    // Only the coordinator writes the transaction meter. Each worker
    // has a separately reserved local allowance.
    macro_rules! merge{
        ($($field:ident),*)=>{$(
            m.stats.$field=m.stats.$field.checked_add(s.$field)
                .ok_or(Gf2Error::StateBudget)?;
        )*};
    }
    merge!(changed_inputs,visited_nodes,changed_nodes,cutoff_nodes,edges,arithmetic,
        delta_products,rebuilt_products);
    if m.stats.visited_nodes>m.budget.nodes||m.stats.edges>m.budget.edges
        ||m.stats.arithmetic>m.budget.arithmetic{return Err(Gf2Error::StateBudget);}
    Ok(())
}

impl DeltaPlan{
    /// Consume the original plan and prepare its reusable schedule.
    /// No state is recomputed. The caller should keep the original
    /// plan if it cannot afford the supplied preparation allowance.
    pub fn into_frontier(self,budget:PlanBudget)->Result<FrontierDeltaPlan,Gf2Error>{
        if self.node_count()>budget.nodes||self.edge_count()>budget.edges{
            return Err(Gf2Error::StateBudget);
        }
        let mut levels:Vec<usize>=Vec::with_capacity(self.node_count());
        let mut level_count=0usize;
        for (i,s) in self.slots.iter().enumerate(){
            let mut level=0usize;
            if let Op::Sum(c)|Op::Product(c)=&s.op{
                for e in c{
                    if e.slot>=i||e.multiplicity==0{return Err(Gf2Error::NonIntegral);}
                    let next=levels[e.slot].checked_add(1).ok_or(Gf2Error::StateBudget)?;
                    level=level.max(next);
                }
            }
            level_count=level_count.max(level.checked_add(1).ok_or(Gf2Error::StateBudget)?);
            levels.push(level);
        }
        Ok(FrontierDeltaPlan{plan:self,levels,level_count,priorities:None})
    }
}

impl FrontierDeltaPlan{
    pub fn plan(&self)->&DeltaPlan{&self.plan}
    pub fn into_inner(self)->DeltaPlan{self.plan}
    pub fn level_count(&self)->usize{self.level_count}
    pub fn value(&self,id:NodeId)->Option<u128>{self.plan.value(id)}

    /// Prepare a weighted critical-path schedule without changing
    /// any graph state. The preparation budget bounds each refresh;
    /// the two dense cost arrays and observation map are O(nodes).
    pub fn enable_critical_path(&mut self,policy:CriticalPathPolicy)->Result<(),Gf2Error>{
        let priorities=PathPriorities::new(&self.plan,policy)?;
        self.priorities=Some(priorities);
        Ok(())
    }
    pub fn disable_critical_path(&mut self){self.priorities=None;}
    pub fn estimated_remaining_path(&self,id:NodeId)->Option<u128>{
        let i=*self.plan.index.get(&id)?;
        Some(*self.priorities.as_ref()?.tails.get(i)?)
    }
    fn priority(&self,i:usize)->u128{
        self.priorities.as_ref().map_or(0,|p|p.tails[i])
    }
    fn learning(&self)->bool{
        self.priorities.as_ref().is_some_and(|p|p.policy.refresh_every!=0)
    }

    fn notify(&self,i:usize,dirty:&mut FrontierQueue,pending:&mut usize,
        m:&mut Meter,stats:&mut FrontierStats,policy:FrontierPolicy)->Result<(),Gf2Error>
    {
        let parents=&self.plan.slots[i].parents;
        let n=pending.checked_add(parents.len()).ok_or(Gf2Error::StateBudget)?;
        if n>policy.max_pending_edges{return Err(Gf2Error::StateBudget);}
        m.edges(parents.len())?;
        for p in parents{
            if self.levels[p.slot]<=self.levels[i]{return Err(Gf2Error::NonIntegral);}
            dirty.entry((self.levels[p.slot],std::cmp::Reverse(self.priority(p.slot)),p.slot)).or_default()
                .push(Edge{slot:i,multiplicity:p.multiplicity});
        }
        *pending=n;
        stats.peak_pending_edges=stats.peak_pending_edges.max(n);
        Ok(())
    }

    fn record(journal:&mut BTreeMap<usize,State>,i:usize,state:State,
        stats:&mut FrontierStats,policy:FrontierPolicy)->Result<(),Gf2Error>
    {
        if !journal.contains_key(&i)&&journal.len()>=policy.max_journal_entries{
            return Err(Gf2Error::StateBudget);
        }
        journal.insert(i,state);
        stats.peak_journal_entries=stats.peak_journal_entries.max(journal.len());
        Ok(())
    }

    /// The arithmetic transfer itself allocates no graph-sized scratch.
    /// Reserve a conservative fixed logical payload for its local
    /// state/meter and returned scalar. Input journals and ready-edge
    /// vectors are shared read-only and capped separately.
    fn admit(&self,ready:&[(usize,Vec<Edge>)],m:&Meter,stats:&FrontierStats,
        policy:FrontierPolicy)->Option<(Vec<crate::gf2::parallel::Job>,Vec<UpdateBudget>)>
    {
        use crate::gf2::parallel::Job;
        if policy.execution.workers<2||ready.len()<policy.minimum_jobs.max(2)
            ||stats.parallel_rounds>=policy.max_parallel_rounds
            ||ready.len()>policy.execution.states.saturating_sub(stats.parallel_nodes)
            ||ready.len()>m.budget.nodes.saturating_sub(m.stats.visited_nodes){
            return None;
        }
        let scratch=std::mem::size_of::<(State,Meter,UpdateStats,Edge)>()
            .checked_add(7)?/8;
        if scratch>policy.execution.scratch_words{return None;}
        let mut jobs=Vec::with_capacity(ready.len());
        let mut bounds=Vec::with_capacity(ready.len());
        let mut edges=0usize;
        let mut arithmetic=0usize;
        for (i,changes) in ready{
            let s=&self.plan.slots[*i];
            let (work,local_edges)=match &s.op{
                Op::Sum(_)=>(changes.len().checked_mul(3)?,changes.len()),
                // Incoming changes, optional planning scans and one
                // rebuild total at most four full incoming edge scans.
                // Old/new powers and a recovery rebuild are bounded
                // by three binary powers per grouped operand.
                Op::Product(c)=>(c.len().checked_mul(6*usize::BITS as usize+16)?,
                    c.len().checked_mul(4)?),
                _=>return None,
            };
            edges=edges.checked_add(local_edges)?.checked_add(s.parents.len())?;
            arithmetic=arithmetic.checked_add(work)?;
            if edges>m.budget.edges.saturating_sub(m.stats.edges)
                ||arithmetic>m.budget.arithmetic.saturating_sub(m.stats.arithmetic){
                return None;
            }
            bounds.push(UpdateBudget{nodes:1,edges:local_edges,arithmetic:work});
            jobs.push(Job{states:1,scratch_words:scratch,estimated_cost:if self.priorities.is_some(){
                self.priority(*i)
            }else{work as u128}});
        }
        if (arithmetic as u128)<policy.minimum_estimated_work{return None;}
        Some((jobs,bounds))
    }

    /// Apply one atomic batch. Every wave reads the preceding journal
    /// immutably, so all same-level operators can execute independently.
    /// A wave is split into bounded chunks; new notifications always
    /// target a higher level and cannot overtake remaining ready nodes.
    /// Resource declines select serial execution before spawning.
    /// Worker errors or budget exhaustion publish no states at all.
    /// Arithmetic order across independent branches may differ from
    /// the original ID-ordered executor, including budget exhaustion.
    pub fn apply(&mut self,edits:&[(NodeId,u128)],budget:UpdateBudget,
        policy:FrontierPolicy)->Result<FrontierStats,Gf2Error>
    {
        self.apply_with_path_stats(edits,budget,policy).map(|s|s.frontier)
    }

    /// Critical-path priorities affect only order WITHIN a ready
    /// topological level and scheduler admission order within a wave.
    /// No barrier is removed. Learning is published only after the
    /// mathematical transaction commits; errors leave priorities and
    /// observations untouched. Estimates are heuristic operation
    /// counts, not a proof of minimum parallel makespan.
    pub fn apply_with_path_stats(&mut self,edits:&[(NodeId,u128)],budget:UpdateBudget,
        policy:FrontierPolicy)->Result<CriticalPathStats,Gf2Error>
    {
        if policy.max_frontier_jobs==0{return Err(Gf2Error::InvalidShape);}
        if edits.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let mut m=Meter{budget,stats:UpdateStats::default()};
        let mut stats=FrontierStats::default();
        let mut observed=Vec::new();
        let learning=self.learning();
        let prioritized=self.priorities.is_some();
        let mut journal=BTreeMap::<usize,State>::new();
        let mut dirty=FrontierQueue::new();
        let mut pending=0usize;
        let mut seen=BTreeSet::new();
        for &(id,value) in edits{
            let i=*self.plan.index.get(&id).ok_or(Gf2Error::InvalidShape)?;
            if !matches!(&self.plan.slots[i].op,Op::Input)||!seen.insert(i){
                return Err(Gf2Error::InvalidShape);
            }
            m.node()?;
            if self.plan.slots[i].state.value==value{continue;}
            Self::record(&mut journal,i,State::scalar(value),&mut stats,policy)?;
            m.stats.changed_inputs+=1;
            m.stats.changed_nodes+=1;
            self.notify(i,&mut dirty,&mut pending,&mut m,&mut stats,policy)?;
        }
        while let Some((&(level,_,_),_))=dirty.first_key_value(){
            let mut ready=Vec::new();
            while ready.len()<policy.max_frontier_jobs
                &&dirty.first_key_value().is_some_and(|(&(l,_,_),_)|l==level)
            {
                let ((_,_,i),changes)=dirty.pop_first().ok_or(Gf2Error::NonIntegral)?;
                pending=pending.checked_sub(changes.len()).ok_or(Gf2Error::NonIntegral)?;
                ready.push((i,changes));
            }
            stats.peak_frontier_jobs=stats.peak_frontier_jobs.max(ready.len());
            if let Some((jobs,bounds))=self.admit(&ready,&m,&stats,policy){
                // Scoped workers never mutate the original plan or
                // journal. No per-worker copy of the graph is made.
                let execution=crate::gf2::parallel::ParallelBudget{
                    states:policy.execution.states-stats.parallel_nodes,..policy.execution};
                let (results,scheduled)=crate::gf2::parallel::execute(&jobs,execution,|j|{
                    let (i,changes)=&ready[j];
                    let mut worker=Meter{budget:bounds[j],stats:UpdateStats::default()};
                    let state=self.plan.dirty_state(*i,changes,&journal,&mut worker)?;
                    Ok((state,worker.stats))
                })?;
                stats.parallel_rounds+=1;
                stats.parallel_nodes=stats.parallel_nodes.checked_add(scheduled.jobs)
                    .ok_or(Gf2Error::StateBudget)?;
                stats.peak_workers=stats.peak_workers.max(scheduled.workers);
                stats.peak_scratch_words=stats.peak_scratch_words.max(scheduled.peak_scratch_words);
                for ((i,_),(state,work)) in ready.into_iter().zip(results){
                    if learning{observed.push((i,observed_operator_work(work.edges,work.arithmetic)));}
                    frontier_merge(&mut m,work)?;
                    self.publish_local(i,state,&mut journal,&mut dirty,&mut pending,&mut m,&mut stats,policy)?;
                }
            }else{
                stats.serial_rounds+=1;
                for (i,changes) in ready{
                    let before=m.stats;
                    let state=self.plan.dirty_state(i,&changes,&journal,&mut m)?;
                    if learning{observed.push((i,observed_operator_work(
                        m.stats.edges-before.edges,m.stats.arithmetic-before.arithmetic)));}
                    self.publish_local(i,state,&mut journal,&mut dirty,&mut pending,&mut m,&mut stats,policy)?;
                }
            }
        }
        if pending!=0{return Err(Gf2Error::NonIntegral);}
        for (i,state) in journal{self.plan.slots[i].state=state;}
        stats.update=m.stats;
        let observed_nodes=observed.len();
        let prioritized_nodes=if prioritized{m.stats.visited_nodes-edits.len()}else{0};
        let refreshed=self.priorities.as_mut().is_some_and(|p|p.observe(&self.plan,observed));
        let maximum_estimated_path=self.priorities.as_ref().map_or(0,|p|p.maximum);
        Ok(CriticalPathStats{frontier:stats,prioritized_nodes,observed_nodes,
            refreshed,maximum_estimated_path})
    }

    fn publish_local(&self,i:usize,state:State,journal:&mut BTreeMap<usize,State>,
        dirty:&mut FrontierQueue,pending:&mut usize,m:&mut Meter,stats:&mut FrontierStats,
        policy:FrontierPolicy)->Result<(),Gf2Error>
    {
        let old=self.plan.slots[i].state;
        if state!=old{Self::record(journal,i,state,stats,policy)?;}
        if state.value!=old.value{
            m.stats.changed_nodes+=1;
            self.notify(i,dirty,pending,m,stats,policy)?;
        }else{m.stats.cutoff_nodes+=1;}
        Ok(())
    }
}


/// Explicit opt-in scheduler without global topological-level barriers.
/// The discovery allowance bounds the changed-input descendant closure,
/// counting unique slots and grouped outgoing edges once. Completion
/// traverses those same edges once more. Both are separate from the
/// mathematical update budget; inactive arithmetic is never performed.
/// Storage caps cover logical payload, not total process RSS.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct DependencyReadyPolicy{
    pub frontier:FrontierPolicy,
    pub discovery:PlanBudget,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct DependencyReadyStats{
    pub frontier:FrontierStats,
    pub discovered_nodes:usize,
    pub discovered_edges:usize,
    pub released_edges:usize,
    pub skipped_operators:usize,
    pub ready_waves:usize,
    pub mixed_level_waves:usize,
    pub observed_nodes:usize,
    pub priorities_refreshed:bool,
}

#[derive(Default)]
struct PendingOperator{
    // One count per grouped incoming edge from the potential closure,
    // including the changed input cuts. Multiplicity affects arithmetic,
    // not readiness. Completion is mandatory even for unchanged values.
    remaining:usize,
    changes:Vec<Edge>,
}

type ReadyQueue=BTreeSet<(std::cmp::Reverse<u128>,usize)>;

struct DependencyClosure{
    waiting:BTreeMap<usize,PendingOperator>,
    ready:ReadyQueue,
    pending_edges:usize,
}

impl DependencyClosure{
    /// Discover every potential downstream operator once. The graph
    /// is immutable; its forward adjacency is already available in
    /// reverse dependency lists. No full-size per-transaction bitmap
    /// or transitive closure matrix is allocated.
    fn discover(plan:&DeltaPlan,changed:&[usize],budget:PlanBudget,
        stats:&mut DependencyReadyStats)->Result<Self,Gf2Error>
    {
        if changed.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let mut waiting=BTreeMap::<usize,PendingOperator>::new();
        let mut stack=changed.to_vec();
        stats.discovered_nodes=changed.len();
        while let Some(i)=stack.pop(){
            let parents=&plan.slots[i].parents;
            stats.discovered_edges=stats.discovered_edges.checked_add(parents.len())
                .ok_or(Gf2Error::StateBudget)?;
            if stats.discovered_edges>budget.edges{return Err(Gf2Error::StateBudget);}
            for edge in parents{
                let p=edge.slot;
                if p<=i||edge.multiplicity==0
                    ||!matches!(&plan.slots[p].op,Op::Sum(_)|Op::Product(_)){
                    return Err(Gf2Error::NonIntegral);
                }
                use std::collections::btree_map::Entry;
                let entry=match waiting.entry(p){
                    Entry::Vacant(e)=>{
                        if stats.discovered_nodes>=budget.nodes{return Err(Gf2Error::StateBudget);}
                        stats.discovered_nodes+=1;
                        stack.push(p);
                        e.insert(PendingOperator::default())
                    }
                    Entry::Occupied(e)=>e.into_mut(),
                };
                entry.remaining=entry.remaining.checked_add(1).ok_or(Gf2Error::StateBudget)?;
            }
        }
        Ok(Self{waiting,ready:BTreeSet::new(),pending_edges:0})
    }

    /// Release every outgoing dependency after its source is final.
    /// Send an arithmetic notification only when the scalar changed.
    /// Hidden product metadata is stored in the separate journal even
    /// when a zero result prevents mathematical propagation.
    fn complete(&mut self,plan:&FrontierDeltaPlan,i:usize,changed:bool,
        m:&mut Meter,stats:&mut DependencyReadyStats,policy:FrontierPolicy)
        ->Result<(),Gf2Error>
    {
        let parents=&plan.plan.slots[i].parents;
        stats.released_edges=stats.released_edges.checked_add(parents.len())
            .ok_or(Gf2Error::StateBudget)?;
        if stats.released_edges>stats.discovered_edges{return Err(Gf2Error::NonIntegral);}
        if changed{
            let n=self.pending_edges.checked_add(parents.len()).ok_or(Gf2Error::StateBudget)?;
            if n>policy.max_pending_edges{return Err(Gf2Error::StateBudget);}
            m.edges(parents.len())?;
            self.pending_edges=n;
            stats.frontier.peak_pending_edges=stats.frontier.peak_pending_edges.max(n);
        }
        for p in parents{
            let target=self.waiting.get_mut(&p.slot).ok_or(Gf2Error::NonIntegral)?;
            target.remaining=target.remaining.checked_sub(1).ok_or(Gf2Error::NonIntegral)?;
            if changed{target.changes.push(Edge{slot:i,multiplicity:p.multiplicity});}
            if target.remaining==0{
                if !self.ready.insert((std::cmp::Reverse(plan.priority(p.slot)),p.slot)){
                    return Err(Gf2Error::NonIntegral);
                }
            }
        }
        Ok(())
    }

    /// Remove a bounded ready antichain. Nodes on different global
    /// levels can coexist here because every potential predecessor
    /// in this transaction has already completed. Do not select any
    /// newly released node until the next wave.
    fn take_wave(&mut self,limit:usize)->Result<Vec<(usize,Vec<Edge>)>,Gf2Error>{
        let mut wave=Vec::new();
        while wave.len()<limit{
            let Some((_,i))=self.ready.pop_first()else{break;};
            let pending=self.waiting.remove(&i).ok_or(Gf2Error::NonIntegral)?;
            if pending.remaining!=0{return Err(Gf2Error::NonIntegral);}
            // Keep extracted notifications counted until the entire
            // wave finishes: later completions can allocate new ones
            // while some extracted change vectors are still live.
            wave.push((i,pending.changes));
        }
        Ok(wave)
    }

    fn consume_wave_edges(&mut self,n:usize)->Result<(),Gf2Error>{
        self.pending_edges=self.pending_edges.checked_sub(n).ok_or(Gf2Error::NonIntegral)?;
        Ok(())
    }
}

impl FrontierDeltaPlan{
    /// Exact readiness scheduling instead of global-level barriers.
    /// A sparse per-batch descendant closure certifies that a ready
    /// operator cannot receive a later change from another path.
    /// Every affected edge is released once, even through cutoffs.
    ///
    /// The existing scoped scheduler still uses wave boundaries:
    /// this removes global level barriers, not every synchronization
    /// between individual worker completions. A discovery or resource
    /// failure leaves all states and learned priorities intact; the
    /// caller may choose the ordinary sparse/level executor instead.
    pub fn apply_dependency_ready(&mut self,edits:&[(NodeId,u128)],budget:UpdateBudget,
        policy:DependencyReadyPolicy)->Result<DependencyReadyStats,Gf2Error>
    {
        self.apply_dependency_mode(edits,budget,policy,None).map(|s|s.dependency)
    }

    /// Scoped persistent workers; successors are released on individual
    /// completion messages instead of waiting for a full worker wave.
    /// The original level and ready-wave APIs remain available.
    pub fn apply_continuous(&mut self,edits:&[(NodeId,u128)],budget:UpdateBudget,
        policy:ContinuousDeltaPolicy)->Result<ContinuousDeltaStats,Gf2Error>
    {
        self.apply_dependency_mode(edits,budget,policy.dependency,Some(policy.max_dispatched_jobs))
    }

    fn apply_dependency_mode(&mut self,edits:&[(NodeId,u128)],budget:UpdateBudget,
        policy:DependencyReadyPolicy,continuous:Option<usize>)->Result<ContinuousDeltaStats,Gf2Error>
    {
        let fp=policy.frontier;
        if fp.max_frontier_jobs==0{return Err(Gf2Error::InvalidShape);}
        if edits.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let mut m=Meter{budget,stats:UpdateStats::default()};
        let mut stats=DependencyReadyStats::default();
        let mut journal=BTreeMap::<usize,State>::new();
        let mut seen=BTreeSet::new();
        let mut changed_inputs=Vec::new();
        let mut observed=Vec::new();
        let learning=self.learning();
        for &(id,value) in edits{
            let i=*self.plan.index.get(&id).ok_or(Gf2Error::InvalidShape)?;
            if !matches!(&self.plan.slots[i].op,Op::Input)||!seen.insert(i){
                return Err(Gf2Error::InvalidShape);
            }
            m.node()?;
            if self.plan.slots[i].state.value==value{continue;}
            if changed_inputs.len()>=policy.discovery.nodes{return Err(Gf2Error::StateBudget);}
            Self::record(&mut journal,i,State::scalar(value),&mut stats.frontier,fp)?;
            changed_inputs.push(i);
            m.stats.changed_inputs+=1;
            m.stats.changed_nodes+=1;
        }
        let mut closure=DependencyClosure::discover(&self.plan,&changed_inputs,
            policy.discovery,&mut stats)?;
        for i in changed_inputs{
            closure.complete(self,i,true,&mut m,&mut stats,fp)?;
        }
        let mut pool=ContinuousPoolStats::default();
        if let Some(max_jobs)=continuous{
            pool=self.run_continuous(&mut closure,&mut journal,&mut m,&mut stats,
                &mut observed,fp,max_jobs)?;
        }else{
        while !closure.ready.is_empty(){
            let wave=closure.take_wave(fp.max_frontier_jobs)?;
            stats.ready_waves+=1;
            stats.frontier.peak_frontier_jobs=stats.frontier.peak_frontier_jobs.max(wave.len());
            let mut active=Vec::with_capacity(wave.len());
            for (i,changes) in wave{
                if changes.is_empty(){
                    // A predecessor may have changed metadata while
                    // retaining its scalar, or all changes may have
                    // stopped at an earlier cutoff. This node retains
                    // its complete old state without arithmetic.
                    stats.skipped_operators+=1;
                    closure.complete(self,i,false,&mut m,&mut stats,fp)?;
                }else{active.push((i,changes));}
            }
            if active.is_empty(){continue;}
            let first_level=self.levels[active[0].0];
            if active.iter().any(|(i,_)|self.levels[*i]!=first_level){
                stats.mixed_level_waves+=1;
            }
            if let Some((jobs,bounds))=self.admit(&active,&m,&stats.frontier,fp){
                let execution=crate::gf2::parallel::ParallelBudget{
                    states:fp.execution.states-stats.frontier.parallel_nodes,..fp.execution};
                let (results,scheduled)=crate::gf2::parallel::execute(&jobs,execution,|j|{
                    let (i,changes)=&active[j];
                    let mut worker=Meter{budget:bounds[j],stats:UpdateStats::default()};
                    let state=self.plan.dirty_state(*i,changes,&journal,&mut worker)?;
                    Ok((state,worker.stats))
                })?;
                let frontier=&mut stats.frontier;
                frontier.parallel_rounds+=1;
                frontier.parallel_nodes=frontier.parallel_nodes.checked_add(scheduled.jobs)
                    .ok_or(Gf2Error::StateBudget)?;
                frontier.peak_workers=frontier.peak_workers.max(scheduled.workers);
                frontier.peak_scratch_words=frontier.peak_scratch_words.max(scheduled.peak_scratch_words);
                for ((i,changes),(state,work)) in active.into_iter().zip(results){
                    let consumed=changes.len();
                    drop(changes);
                    closure.consume_wave_edges(consumed)?;
                    if learning{observed.push((i,observed_operator_work(work.edges,work.arithmetic)));}
                    frontier_merge(&mut m,work)?;
                    self.complete_ready(i,state,&mut journal,&mut closure,&mut m,&mut stats,fp)?;
                }
            }else{
                stats.frontier.serial_rounds+=1;
                for (i,changes) in active{
                    let before=m.stats;
                    let state=self.plan.dirty_state(i,&changes,&journal,&mut m)?;
                    let consumed=changes.len();
                    drop(changes);
                    closure.consume_wave_edges(consumed)?;
                    if learning{observed.push((i,observed_operator_work(
                        m.stats.edges-before.edges,m.stats.arithmetic-before.arithmetic)));}
                    self.complete_ready(i,state,&mut journal,&mut closure,&mut m,&mut stats,fp)?;
                }
            }
        }
        }
        if !closure.waiting.is_empty()||closure.pending_edges!=0
            ||stats.released_edges!=stats.discovered_edges{
            return Err(Gf2Error::NonIntegral);
        }
        // Every arithmetic and readiness check has completed.
        for (i,state) in journal{self.plan.slots[i].state=state;}
        stats.frontier.update=m.stats;
        stats.observed_nodes=observed.len();
        stats.priorities_refreshed=self.priorities.as_mut()
            .is_some_and(|p|p.observe(&self.plan,observed));
        Ok(ContinuousDeltaStats{dependency:stats,pool})
    }

    fn complete_ready(&self,i:usize,state:State,journal:&mut BTreeMap<usize,State>,
        closure:&mut DependencyClosure,m:&mut Meter,stats:&mut DependencyReadyStats,
        policy:FrontierPolicy)->Result<(),Gf2Error>
    {
        let old=self.plan.slots[i].state;
        if state!=old{Self::record(journal,i,state,&mut stats.frontier,policy)?;}
        let changed=state.value!=old.value;
        if changed{m.stats.changed_nodes+=1;}else{m.stats.cutoff_nodes+=1;}
        closure.complete(self,i,changed,m,stats,policy)
    }
}


/// The continuous pool uses the existing discovery and arithmetic
/// budgets. max_dispatched_jobs additionally limits worker dispatches
/// per transaction. Frontier max_parallel_rounds=0 disables the pool;
/// minimum_estimated_work becomes a per-operator threshold. Worker
/// count includes the coordinator, and max_frontier_jobs limits
/// outstanding jobs. No detached or background threads are retained.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ContinuousDeltaPolicy{
    pub dependency:DependencyReadyPolicy,
    pub max_dispatched_jobs:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ContinuousPoolStats{
    pub workers_started:usize,
    pub dispatched_jobs:usize,
    pub serial_operators:usize,
    pub peak_in_flight:usize,
    /// Dispatches while another job is outstanding (not necessarily
    /// simultaneously executing on a physical core).
    pub overlapping_dispatches:usize,
    pub cross_level_dispatches:usize,
    pub peak_reserved_words:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ContinuousDeltaStats{
    pub dependency:DependencyReadyStats,
    pub pool:ContinuousPoolStats,
}

struct PoolTask{
    slot:usize,
    changes:Vec<Edge>,
    // All changed direct children are final when the task is issued.
    // Other children retain their original scalar. No graph-sized
    // journal clone or read lock is needed by the worker.
    snapshot:BTreeMap<usize,State>,
    budget:UpdateBudget,
}

#[derive(Clone,Copy)]
struct Flight{
    slot:usize,
    consumed:usize,
    reserve:UpdateBudget,
    words:usize,
}

#[derive(Default)]
struct FlightBudget{
    nodes:usize,
    edges:usize,
    arithmetic:usize,
    words:usize,
}
impl FlightBudget{
    fn admit(&self,flight:Flight,m:&Meter,words:usize)->bool{
        self.nodes.checked_add(flight.reserve.nodes)
            .is_some_and(|n|n<=m.budget.nodes.saturating_sub(m.stats.visited_nodes))
        &&self.edges.checked_add(flight.reserve.edges)
            .is_some_and(|n|n<=m.budget.edges.saturating_sub(m.stats.edges))
        &&self.arithmetic.checked_add(flight.reserve.arithmetic)
            .is_some_and(|n|n<=m.budget.arithmetic.saturating_sub(m.stats.arithmetic))
        &&self.words.checked_add(flight.words).is_some_and(|n|n<=words)
    }
    fn add(&mut self,f:Flight){
        // Called only after admit proves every addition fits.
        self.nodes+=f.reserve.nodes;
        self.edges+=f.reserve.edges;
        self.arithmetic+=f.reserve.arithmetic;
        self.words+=f.words;
    }
    fn release(&mut self,f:Flight)->Result<(),Gf2Error>{
        self.nodes=self.nodes.checked_sub(f.reserve.nodes).ok_or(Gf2Error::NonIntegral)?;
        self.edges=self.edges.checked_sub(f.reserve.edges).ok_or(Gf2Error::NonIntegral)?;
        self.arithmetic=self.arithmetic.checked_sub(f.reserve.arithmetic)
            .ok_or(Gf2Error::NonIntegral)?;
        self.words=self.words.checked_sub(f.words).ok_or(Gf2Error::NonIntegral)?;
        Ok(())
    }
}

fn task_reservation(plan:&DeltaPlan,slot:usize,changes:&[Edge])->Option<(Flight,UpdateBudget)>{
    let s=&plan.slots[slot];
    let (arithmetic,edges)=match &s.op{
        Op::Sum(_)=>(changes.len().checked_mul(3)?,changes.len()),
        Op::Product(c)=>(c.len().checked_mul(6*usize::BITS as usize+16)?,c.len().checked_mul(4)?),
        _=>return None,
    };
    let local=UpdateBudget{nodes:1,edges,arithmetic};
    let reserve=UpdateBudget{edges:edges.checked_add(s.parents.len())?,..local};
    // Logical payload: snapshot entries, transferred notifications,
    // task/result scalars and local arithmetic meter. BTreeMap node
    // overhead, allocator metadata and thread stacks are excluded.
    let bytes=changes.len().checked_mul(std::mem::size_of::<(usize,State)>()
        .checked_add(std::mem::size_of::<Edge>())?)?
        .checked_add(std::mem::size_of::<(PoolTask,Flight,Meter,State,UpdateStats)>())?;
    let words=bytes.checked_add(7)?/8;
    Some((Flight{slot,consumed:changes.len(),reserve,words},local))
}

impl FrontierDeltaPlan{
    fn run_continuous(&self,closure:&mut DependencyClosure,
        journal:&mut BTreeMap<usize,State>,m:&mut Meter,stats:&mut DependencyReadyStats,
        observed:&mut Vec<(usize,u128)>,policy:FrontierPolicy,max_jobs:usize)
        ->Result<ContinuousPoolStats,Gf2Error>
    {
        use std::sync::mpsc;
        let mut pool=ContinuousPoolStats::default();
        let limit=policy.execution.workers.min(64).saturating_sub(1)
            .min(policy.max_frontier_jobs);
        let limit=if policy.max_parallel_rounds==0||max_jobs==0
            ||closure.waiting.len()<policy.minimum_jobs.max(2){0}else{limit};
        let dispatch_limit=max_jobs.min(policy.execution.states);
        let learning=self.learning();
        std::thread::scope(|scope|->Result<(),Gf2Error>{
            type Completed=(usize,Result<(State,UpdateStats),Gf2Error>);
            let (done_tx,done_rx)=mpsc::channel::<Completed>();
            let mut senders=Vec::new();
            for worker in 0..limit{
                let (tx,rx)=mpsc::sync_channel::<PoolTask>(1);
                let done=done_tx.clone();
                let plan=&self.plan;
                match std::thread::Builder::new().spawn_scoped(scope,move||{
                    while let Ok(task)=rx.recv(){
                        let result=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||{
                            let mut meter=Meter{budget:task.budget,stats:UpdateStats::default()};
                            let value=plan.dirty_state(task.slot,&task.changes,&task.snapshot,&mut meter)?;
                            Ok((value,meter.stats))
                        })).unwrap_or(Err(Gf2Error::NonIntegral));
                        // Free task payload before reporting completion.
                        drop(task);
                        if done.send((worker,result)).is_err(){break;}
                    }
                }){
                    Ok(_)=>senders.push(tx),
                    Err(_)=>break,
                }
            }
            drop(done_tx);
            pool.workers_started=senders.len();
            let mut free:BTreeSet<_>=(0..senders.len()).collect();
            let mut flights=vec![None::<Flight>;senders.len()];
            let mut reserved=FlightBudget::default();
            let mut in_flight=0usize;
            while !closure.ready.is_empty()||in_flight!=0{
                // Fill available workers in critical-path order.
                // A zero-change operator completes on the coordinator
                // without consuming mathematical work or a worker.
                while let Some(&(_,i))=closure.ready.first(){
                    let node=closure.waiting.get(&i).ok_or(Gf2Error::NonIntegral)?;
                    if node.remaining!=0{return Err(Gf2Error::NonIntegral);}
                    if node.changes.is_empty(){
                        let (slot,_)=closure.take_wave(1)?.pop().ok_or(Gf2Error::NonIntegral)?;
                        stats.skipped_operators+=1;
                        closure.complete(self,slot,false,m,stats,policy)?;
                        continue;
                    }
                    let reservation=task_reservation(&self.plan,i,&node.changes);
                    let can_dispatch=free.first().copied().zip(reservation)
                        .filter(|(_, (f,local))|pool.dispatched_jobs<dispatch_limit
                            &&(local.arithmetic as u128)>=policy.minimum_estimated_work
                            &&reserved.admit(*f,m,policy.execution.scratch_words));
                    if let Some((worker,(flight,local)))=can_dispatch{
                        let (slot,changes)=closure.take_wave(1)?.pop().ok_or(Gf2Error::NonIntegral)?;
                        if slot!=flight.slot{return Err(Gf2Error::NonIntegral);}
                        let mut snapshot=BTreeMap::new();
                        for e in &changes{
                            let state=journal.get(&e.slot).copied().ok_or(Gf2Error::NonIntegral)?;
                            if snapshot.insert(e.slot,state).is_some(){return Err(Gf2Error::NonIntegral);}
                        }
                        if !free.remove(&worker)||flights[worker].is_some(){
                            return Err(Gf2Error::NonIntegral);
                        }
                        if in_flight!=0{pool.overlapping_dispatches+=1;}
                        if flights.iter().flatten().any(|f|self.levels[f.slot]!=self.levels[slot]){
                            pool.cross_level_dispatches+=1;
                        }
                        reserved.add(flight);
                        flights[worker]=Some(flight);
                        in_flight+=1;
                        pool.dispatched_jobs+=1;
                        pool.peak_in_flight=pool.peak_in_flight.max(in_flight);
                        pool.peak_reserved_words=pool.peak_reserved_words.max(reserved.words);
                        stats.frontier.peak_frontier_jobs=stats.frontier.peak_frontier_jobs.max(in_flight);
                        senders[worker].send(PoolTask{slot,changes,snapshot,budget:local})
                            .map_err(|_|Gf2Error::NonIntegral)?;
                        continue;
                    }
                    if in_flight!=0{
                        // Preserve all reservations. An individual
                        // completion can unblock admission immediately.
                        break;
                    }
                    // No outstanding reservation: execute directly
                    // with the actual remaining mathematical budget.
                    let (slot,changes)=closure.take_wave(1)?.pop().ok_or(Gf2Error::NonIntegral)?;
                    let before=m.stats;
                    let state=self.plan.dirty_state(slot,&changes,journal,m)?;
                    let n=changes.len();drop(changes);
                    closure.consume_wave_edges(n)?;
                    if learning{observed.push((slot,observed_operator_work(
                        m.stats.edges-before.edges,m.stats.arithmetic-before.arithmetic)));}
                    self.complete_ready(slot,state,journal,closure,m,stats,policy)?;
                    pool.serial_operators+=1;
                    stats.frontier.serial_rounds+=1;
                    stats.frontier.peak_frontier_jobs=stats.frontier.peak_frontier_jobs.max(1);
                }
                if in_flight!=0{
                    let (worker,result)=done_rx.recv().map_err(|_|Gf2Error::NonIntegral)?;
                    let flight=flights.get_mut(worker).and_then(Option::take)
                        .ok_or(Gf2Error::NonIntegral)?;
                    in_flight-=1;
                    reserved.release(flight)?;
                    closure.consume_wave_edges(flight.consumed)?;
                    let (state,work)=result?;
                    if learning{observed.push((flight.slot,observed_operator_work(work.edges,work.arithmetic)));}
                    frontier_merge(m,work)?;
                    self.complete_ready(flight.slot,state,journal,closure,m,stats,policy)?;
                    if !free.insert(worker){return Err(Gf2Error::NonIntegral);}
                }
            }
            // Dropping every sender closes the workers' receive loops.
            // On early errors the same RAII path joins all scoped
            // workers; completion messages are bounded by worker count.
            if reserved.nodes!=0||reserved.edges!=0||reserved.arithmetic!=0||reserved.words!=0{
                return Err(Gf2Error::NonIntegral);
            }
            Ok(())
        })?;
        stats.frontier.parallel_nodes=pool.dispatched_jobs;
        stats.frontier.parallel_rounds=usize::from(pool.dispatched_jobs!=0);
        if pool.dispatched_jobs!=0{
            stats.frontier.peak_workers=pool.workers_started+1;
        }
        stats.frontier.peak_scratch_words=pool.peak_reserved_words;
        Ok(pool)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::gf2::{ir::IrBudget,HybridBudget,branch::BranchBudget,
        mobius::MobiusBudget,recursive::RecursiveBudget};
    fn session()->Session{
        Session::with_normalization_budget(IrBudget{
            nodes:100000,dynamic_states:1000,branching:BranchBudget{nodes:1000,intersections:1000},
            hybrid:HybridBudget{states:1000,spectral_products:1000,phase_sums:1000,
                mobius:MobiusBudget{intersections:1000,terms:1000},
                recursive:RecursiveBudget{nodes:1000,interfaces:1000}},
        },0)
    }
    // Distinct nonconstant leaf IDs, each with a certified natural
    // initial value. Constants may have been folded by Program.
    fn leaf(s:&mut Session,n:u128)->NodeId{
        let form=[crate::gf2::dynamic::BitVector::from_indices(1,&[0]).unwrap()];
        s.binary_count(1,&[crate::gf2::dynamic::DynamicWeight{forms:&form,weights:&[0,n]}]).unwrap()
    }
    fn plan()->PlanBudget{PlanBudget{nodes:10000,edges:10000}}
    fn update()->UpdateBudget{UpdateBudget{nodes:10000,edges:10000,arithmetic:100000}}

    #[test]
    fn shared_subgraphs_and_repeated_edges_are_updated_once(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let shared=s.product(&[a,b]).unwrap();
        let root=s.sum(&[shared,shared,a]).unwrap();
        let other=s.product(&[shared,shared]).unwrap();
        let mut p=s.prepare_delta(&[root,other],&[a,b],plan()).unwrap();
        assert_eq!(p.value(root),Some(14));assert_eq!(p.value(other),Some(36));
        let stats=p.apply(&[(a,4),(b,5)],update()).unwrap();
        assert_eq!(p.value(root),Some(44));assert_eq!(p.value(other),Some(400));
        assert_eq!(stats.visited_nodes,5);
        assert_eq!(s.evaluate(root),Ok(14));
    }

    #[test]
    fn equal_output_cuts_off_all_unchanged_parents(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let pair=s.sum(&[a,b]).unwrap();let root=s.product(&[pair,pair,pair]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let stats=p.apply(&[(a,4),(b,1)],update()).unwrap();
        assert_eq!(p.value(root),Some(125));assert_eq!(stats.visited_nodes,3);
        assert_eq!(stats.cutoff_nodes,1);
        assert_eq!(stats.changed_nodes,2);
    }

    #[test]
    fn zero_product_retains_hidden_changes_and_recovers_after_overflow(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let root=s.product(&[a,b,c]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c],plan()).unwrap();
        p.apply(&[(a,0),(b,u128::MAX),(c,2)],update()).unwrap();
        assert_eq!(p.value(root),Some(0));
        p.apply(&[(c,3)],update()).unwrap();
        assert_eq!(p.value(root),Some(0));
        assert_eq!(p.apply(&[(a,1)],update()),Err(Gf2Error::Overflow));
        assert_eq!(p.value(a),Some(0));
        let stats=p.apply(&[(a,1),(b,5)],update()).unwrap();
        assert_eq!(p.value(root),Some(15));assert_eq!(stats.rebuilt_products,1);
    }

    #[test]
    fn sum_deltas_cover_unsigned_range_and_atomic_cancellation(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.sum(&[a,b]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        p.apply(&[(a,u128::MAX),(b,0)],update()).unwrap();
        assert_eq!(p.value(root),Some(u128::MAX));
        p.apply(&[(a,0),(b,u128::MAX)],update()).unwrap();
        assert_eq!(p.value(root),Some(u128::MAX));
        assert_eq!(Difference::between(u128::MAX,0),Difference::Decrease(u128::MAX));
        assert_eq!(p.apply(&[(a,1)],update()),Err(Gf2Error::Overflow));
        assert_eq!(p.value(a),Some(0));
    }

    #[test]
    fn input_cut_replaces_a_whole_certified_subexpression(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let cut=s.sum(&[a,b]).unwrap();
        let root=s.product(&[cut,cut]).unwrap();
        let mut p=s.prepare_delta(&[root],&[cut],plan()).unwrap();
        assert_eq!(p.node_count(),2);assert_eq!(p.value(a),None);
        p.apply(&[(cut,7)],update()).unwrap();
        assert_eq!(p.value(root),Some(49));assert_eq!(s.evaluate(root),Ok(25));
        assert_eq!(p.apply(&[(a,1)],update()),Err(Gf2Error::InvalidShape));
    }

    #[test]
    fn compile_and_update_limits_are_atomic(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.product(&[a,a,b]).unwrap();
        assert!(matches!(s.prepare_delta(&[root],&[a,b],PlanBudget{nodes:3,edges:2}),
            Err(Gf2Error::StateBudget)));
        let mut p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let old=p.value(root);
        for budget in [UpdateBudget{nodes:1,..update()},
            UpdateBudget{edges:0,..update()},UpdateBudget{arithmetic:0,..update()}]{
            assert_eq!(p.apply(&[(a,7)],budget),Err(Gf2Error::StateBudget));
            assert_eq!(p.value(root),old);assert_eq!(p.value(a),Some(2));
        }
        assert_eq!(p.apply(&[(a,7),(a,8)],update()),Err(Gf2Error::InvalidShape));
        assert_eq!(p.value(root),old);
        p.apply(&[(a,7)],update()).unwrap();
        assert_eq!(p.value(root),Some(147));
    }

    #[test]
    fn many_versions_match_direct_polynomial_evaluation(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let ab=s.sum(&[a,b]).unwrap();
        let square=s.product(&[ab,ab]).unwrap();
        let bc=s.product(&[b,c,c]).unwrap();
        let root=s.sum(&[square,bc,a]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c],plan()).unwrap();
        for i in 0..128u128{
            let x=i%7;let y=(i*3)%11;let z=(i*5)%13;
            p.apply(&[(a,x),(b,y),(c,z)],update()).unwrap();
            assert_eq!(p.value(root),Some((x+y)*(x+y)+y*z*z+x));
        }
    }

    #[test]
    fn certified_replacements_are_evaluated_once_and_do_not_mutate_original_ir(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.product(&[a,b]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let replacement=leaf(&mut s,7);
        let before=s.stats().evaluated;
        let stats=p.apply_certified(&mut s,&[(a,replacement),(b,replacement)],update()).unwrap();
        assert_eq!(p.value(root),Some(49));
        assert_eq!(stats.changed_inputs,2);
        assert_eq!(s.stats().evaluated,before+1);
        assert_eq!(s.evaluate(root),Ok(6));
    }

    #[test]
    fn invalid_or_overflowing_certified_batch_leaves_prepared_graph_unchanged(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.sum(&[a,b]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let max=s.constant(u128::MAX);
        let one=s.constant(1);
        let before=s.stats().evaluated;
        assert_eq!(p.apply_certified(&mut s,&[(a,max),(root,one)],update()),
            Err(Gf2Error::InvalidShape));
        assert_eq!(s.stats().evaluated,before);
        assert_eq!(p.apply_certified(&mut s,&[(a,max),(b,one)],update()),
            Err(Gf2Error::Overflow));
        assert_eq!(p.value(root),Some(5));
        assert_eq!(p.value(a),Some(2));
        assert_eq!(p.value(b),Some(3));
    }

    #[test]
    fn certified_tensor_replacement_can_come_from_an_independent_program(){
        use crate::tensor::{TensorTrain,parity::AxisBinding};
        use crate::gf2::dynamic::BitVector;
        let mut original=session();
        let a=leaf(&mut original,2);let b=leaf(&mut original,3);
        let root=original.product(&[a,b]).unwrap();
        let mut p=original.prepare_delta(&[root],&[a],plan()).unwrap();
        let mut replacement_program=session();
        let tensor=TensorTrain::from_separable_sum(&[1],
            &[vec![vec![2,3],vec![1,2]]],&mut 1000).unwrap();
        let axis=AxisBinding::new(vec![BitVector::from_indices(1,&[0]).unwrap()],vec![1,1],1).unwrap();
        let replacement=replacement_program.tensor_parity_count(1,tensor,vec![axis.clone(),axis]).unwrap();
        p.apply_certified(&mut replacement_program,&[(a,replacement)],update()).unwrap();
        assert_eq!(p.value(a),Some(8));
        assert_eq!(p.value(root),Some(24));
        assert_eq!(original.evaluate(root),Ok(6));
    }

    #[test]
    fn neutral_and_small_powers_use_exact_specialized_arithmetic(){
        let mut m=Meter{budget:UpdateBudget{nodes:0,edges:0,arithmetic:0},stats:UpdateStats::default()};
        assert_eq!(power(u128::MAX,1,&mut m),Ok(u128::MAX));
        assert_eq!(power(0,usize::MAX,&mut m),Ok(0));
        assert_eq!(power(1,usize::MAX,&mut m),Ok(1));
        assert_eq!(power(0,0,&mut m),Ok(1));
        assert_eq!(weighted(u128::MAX,1,&mut m),Ok(u128::MAX));
        assert_eq!(weighted(0,usize::MAX,&mut m),Ok(0));
        assert_eq!(append_product(Some(1),u128::MAX,1,&mut m),Ok(Some(u128::MAX)));
        for exponent in 1..=16usize{
            let cost=power_cost(3,exponent);
            let mut m=Meter{budget:UpdateBudget{nodes:0,edges:0,arithmetic:cost},stats:UpdateStats::default()};
            assert_eq!(power(3,exponent,&mut m),Ok(3u128.pow(exponent as u32)));
            assert_eq!(m.stats.arithmetic,cost);
        }
    }

    #[test]
    fn weighted_sum_changes_cancel_across_the_unsigned_range(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.sum(&[a,a,b,b]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let half=u128::MAX/2;
        p.apply(&[(a,half),(b,0)],update()).unwrap();
        let stats=p.apply(&[(a,0),(b,half)],update()).unwrap();
        assert_eq!(p.value(root),Some(u128::MAX-1));
        assert_eq!(stats.arithmetic,6);
        assert_eq!(p.apply(&[(a,1)],update()),Err(Gf2Error::Overflow));
        assert_eq!(p.value(a),Some(0));
    }

    #[test]
    fn complete_product_replacement_rebuilds_without_old_power_divisions(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.product(&[a,a,b,b]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let stats=p.apply(&[(a,4),(b,5)],UpdateBudget{arithmetic:3,..update()}).unwrap();
        assert_eq!(p.value(root),Some(400));
        assert_eq!(stats.rebuilt_products,1);
        assert_eq!(stats.arithmetic,3);
        assert_eq!(p.apply(&[(a,7),(b,8)],UpdateBudget{arithmetic:2,..update()}),
            Err(Gf2Error::StateBudget));
        assert_eq!(p.value(root),Some(400));assert_eq!(p.value(a),Some(4));
    }

    #[test]
    fn dense_power_edits_choose_rebuild_while_sparse_edits_keep_delta(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let root=s.product(&[a,a,a,a,b,b,b,b,c]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c],plan()).unwrap();
        let dense=p.apply(&[(a,3),(b,2)],update()).unwrap();
        assert_eq!(p.value(root),Some(5184));
        assert_eq!(dense.rebuilt_products,1);
        let sparse=p.apply(&[(c,5)],update()).unwrap();
        assert_eq!(p.value(root),Some(6480));
        assert_eq!(sparse.delta_products,1);
        assert_eq!(sparse.rebuilt_products,0);
    }

    #[test]
    fn fully_replaced_zero_product_can_recover_from_hidden_overflow(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let root=s.product(&[a,b,c]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c],plan()).unwrap();
        p.apply(&[(a,0),(b,u128::MAX),(c,2)],update()).unwrap();
        assert_eq!(p.value(root),Some(0));
        let stats=p.apply(&[(a,1),(b,5),(c,3)],update()).unwrap();
        assert_eq!(p.value(root),Some(15));assert_eq!(stats.rebuilt_products,1);
    }

    // Explicit topology prevents Program normalization from flattening
    // the chains that these scheduling tests need to exercise.
    fn explicit_graph(spec:Vec<(Op,u128)>,roots:Vec<usize>)->DeltaPlan{
        let mut slots:Vec<Slot>=Vec::new();
        let mut inputs=Vec::new();
        let mut index=BTreeMap::new();
        let mut original_edges=0usize;
        let mut m=Meter{budget:update(),stats:UpdateStats::default()};
        for (i,(op,v)) in spec.into_iter().enumerate(){
            let state=match &op{
                Op::Input=>{inputs.push(i);State::scalar(v)}
                Op::Fixed=>State::scalar(v),
                Op::Sum(c)=>State::scalar(c.iter().map(|e|
                    slots[e.slot].state.value*e.multiplicity as u128).sum()),
                Op::Product(c)=>rebuild_product(c,|j|slots[j].state.value,&mut m).unwrap(),
            };
            if let Op::Sum(c)|Op::Product(c)=&op{
                for e in c{
                    assert!(e.slot<i);
                    slots[e.slot].parents.push(Edge{slot:i,multiplicity:e.multiplicity});
                    original_edges+=e.multiplicity;
                }
            }
            let id=NodeId(i);
            index.insert(id,i);
            slots.push(Slot{id,op,state,parents:Vec::new()});
        }
        DeltaPlan{slots,index,roots,inputs,original_edges}
    }
    fn edge(slot:usize,multiplicity:usize)->Edge{Edge{slot,multiplicity}}

    #[test]
    fn inline_chain_preserves_intermediates_and_budget_charges(){
        let spec=vec![
            (Op::Input,2),(Op::Fixed,3),
            (Op::Sum(vec![edge(0,1),edge(1,1)]),0),
            (Op::Product(vec![edge(2,2)]),0),
            (Op::Sum(vec![edge(1,1),edge(3,1)]),0),
            (Op::Product(vec![edge(1,1),edge(4,1)]),0),
        ];
        let mut queued=explicit_graph(spec.clone(),vec![3,5]);
        let mut p=explicit_graph(spec,vec![3,5]);
        let edits=[(NodeId(0),4)];
        let (expected,steps)=queued.apply_mode(&edits,update(),false).unwrap();
        assert_eq!(steps,0);
        let (actual,steps)=p.apply_with_chain_stats(&edits,UpdateBudget{
            nodes:expected.visited_nodes,edges:expected.edges,arithmetic:expected.arithmetic}).unwrap();
        assert_eq!(actual,expected);assert_eq!(steps,3);
        for (a,b) in p.slots.iter().zip(&queued.slots){assert_eq!(a.state,b.state);}
        assert_eq!(p.value(NodeId(3)),Some(49));
        assert_eq!(p.value(NodeId(5)),Some(156));
    }

    #[test]
    fn pending_predecessor_and_existing_notification_block_inline_join(){
        let spec=vec![
            (Op::Input,2),(Op::Input,3),
            (Op::Sum(vec![edge(0,2)]),0),
            (Op::Product(vec![edge(1,2)]),0),
            (Op::Sum(vec![edge(2,1),edge(3,1)]),0),
            (Op::Product(vec![edge(4,2)]),0),
        ];
        let mut queued=explicit_graph(spec.clone(),vec![5]);
        let mut p=explicit_graph(spec,vec![5]);
        let edits=[(NodeId(0),4),(NodeId(1),5)];
        let (expected,_)=queued.apply_mode(&edits,update(),false).unwrap();
        let (stats,inline)=p.apply_with_chain_stats(&edits,update()).unwrap();
        assert_eq!(inline,1);assert_eq!(stats,expected);
        for (a,b) in p.slots.iter().zip(&queued.slots){assert_eq!(a.state,b.state);}
        assert_eq!(p.value(NodeId(5)),Some(1089));
    }

    #[test]
    fn chain_cutoff_preserves_hidden_metadata_and_later_recovers(){
        let mut p=explicit_graph(vec![
            (Op::Input,0),(Op::Input,3),(Op::Fixed,7),
            (Op::Product(vec![edge(0,1),edge(1,1)]),0),
            (Op::Sum(vec![edge(2,1),edge(3,1)]),0),
        ],vec![4]);
        let (s,inline)=p.apply_with_chain_stats(&[(NodeId(1),5)],update()).unwrap();
        assert_eq!(s.cutoff_nodes,1);assert_eq!(inline,0);
        assert_eq!(p.slots[3].state.product.unwrap().nonzero,Some(5));
        assert_eq!(p.value(NodeId(4)),Some(7));
        let (_,inline)=p.apply_with_chain_stats(&[(NodeId(0),2)],update()).unwrap();
        assert_eq!(inline,1);assert_eq!(p.value(NodeId(4)),Some(17));
    }

    #[test]
    fn inline_overflow_and_budget_exhaustion_are_atomic(){
        let mut p=explicit_graph(vec![
            (Op::Input,2),(Op::Fixed,1),(Op::Fixed,0),
            (Op::Sum(vec![edge(0,1),edge(1,1)]),0),
            (Op::Product(vec![edge(3,2)]),0),
            (Op::Product(vec![edge(2,1),edge(4,1)]),0),
        ],vec![5]);
        let old:Vec<_>=p.slots.iter().map(|s|s.state).collect();
        assert_eq!(p.apply_with_chain_stats(&[(NodeId(0),u128::MAX/2)],update()),
            Err(Gf2Error::Overflow));
        assert_eq!(p.slots.iter().map(|s|s.state).collect::<Vec<_>>(),old);
        assert_eq!(p.apply_with_chain_stats(&[(NodeId(0),4)],UpdateBudget{nodes:2,..update()}),
            Err(Gf2Error::StateBudget));
        assert_eq!(p.slots.iter().map(|s|s.state).collect::<Vec<_>>(),old);
    }

    #[test]
    fn long_chain_execution_is_iterative_and_queue_equivalent(){
        let mut spec=vec![(Op::Input,1),(Op::Fixed,1)];
        for i in 2..258{
            spec.push((Op::Sum(vec![edge(if i==2{0}else{i-1},1),edge(1,1)]),0));
        }
        let mut queued=explicit_graph(spec.clone(),vec![257]);
        let mut p=explicit_graph(spec,vec![257]);
        let edits=[(NodeId(0),9)];
        let (expected,_)=queued.apply_mode(&edits,update(),false).unwrap();
        let (stats,inline)=p.apply_with_chain_stats(&edits,update()).unwrap();
        assert_eq!(stats,expected);assert_eq!(inline,255);
        assert_eq!(p.value(NodeId(257)),Some(265));
        for (a,b) in p.slots.iter().zip(&queued.slots){assert_eq!(a.state,b.state);}
    }

    #[test]
    fn reusable_dense_journal_matches_sparse_on_multiple_batches(){
        let spec=vec![
            (Op::Input,2),(Op::Input,3),(Op::Fixed,7),
            (Op::Sum(vec![edge(0,2),edge(1,1)]),0),
            (Op::Product(vec![edge(0,1),edge(3,2)]),0),
            (Op::Sum(vec![edge(2,1),edge(4,1)]),0),
        ];
        let mut sparse=explicit_graph(spec.clone(),vec![5]);
        let mut dense=explicit_graph(spec,vec![5]);
        let mut w=DeltaWorkspace::new(65536);
        for i in 0..64u128{
            let edits=[(NodeId(0),i%7),(NodeId(1),i%11)];
            let (expected,inline)=sparse.apply_with_chain_stats(&edits,update()).unwrap();
            let (actual,stats)=dense.apply_with_workspace(&edits,update(),&mut w).unwrap();
            assert_eq!(actual,expected);assert_eq!(stats.inline_steps,inline);
            assert_eq!(stats.layout,JournalLayout::Dense);
            assert_eq!(stats.reused_allocation,i!=0);
            assert!(stats.retained_bytes<=w.max_bytes());
            assert!(w.entries.is_empty());
            for (a,b) in dense.slots.iter().zip(&sparse.slots){assert_eq!(a.state,b.state);}
        }
    }

    #[test]
    fn insufficient_workspace_capacity_falls_back_to_sparse(){
        let mut p=explicit_graph(vec![(Op::Input,2),(Op::Input,3),
            (Op::Product(vec![edge(0,1),edge(1,1)]),0)],vec![2]);
        let mut w=DeltaWorkspace::new(0);
        let (_,stats)=p.apply_with_workspace(&[(NodeId(0),4)],update(),&mut w).unwrap();
        assert_eq!(stats.layout,JournalLayout::Sparse);assert_eq!(stats.retained_bytes,0);
        assert_eq!(p.value(NodeId(2)),Some(12));
        let mut w=DeltaWorkspace::new(65536);
        let mut spec=vec![(Op::Input,1),(Op::Fixed,1)];
        for _ in 2..128{spec.push((Op::Fixed,0));}
        let mut p=explicit_graph(spec,vec![0]);
        let (_,stats)=p.apply_with_workspace(&[(NodeId(0),2)],UpdateBudget{nodes:1,..update()},&mut w).unwrap();
        assert_eq!(stats.layout,JournalLayout::Sparse);
        assert_eq!(w.retained_bytes(),0);assert_eq!(p.value(NodeId(0)),Some(2));
    }

    #[test]
    fn dense_journal_clears_after_errors_and_preserves_hidden_metadata(){
        let mut p=explicit_graph(vec![(Op::Input,0),(Op::Input,3),(Op::Input,2),
            (Op::Product(vec![edge(0,1),edge(1,1),edge(2,1)]),0)],vec![3]);
        let mut w=DeltaWorkspace::new(65536);
        p.apply_with_workspace(&[(NodeId(1),u128::MAX)],update(),&mut w).unwrap();
        assert_eq!(p.value(NodeId(3)),Some(0));
        assert_eq!(p.slots[3].state.product.unwrap().nonzero,None);
        assert_eq!(p.apply_with_workspace(&[(NodeId(0),1)],update(),&mut w),Err(Gf2Error::Overflow));
        assert!(w.entries.is_empty());
        assert_eq!(p.value(NodeId(0)),Some(0));
        assert_eq!(p.apply_with_workspace(&[(NodeId(1),5),(NodeId(1),6)],update(),&mut w),
            Err(Gf2Error::InvalidShape));
        assert!(w.entries.is_empty());
        let (_,stats)=p.apply_with_workspace(&[(NodeId(0),1),(NodeId(1),5)],update(),&mut w).unwrap();
        assert!(stats.reused_allocation);assert_eq!(p.value(NodeId(3)),Some(10));
    }

    #[test]
    fn workspace_can_be_reused_across_unrelated_graphs_and_released(){
        let mut p=explicit_graph(vec![(Op::Input,2),(Op::Fixed,7),
            (Op::Sum(vec![edge(0,1),edge(1,1)]),0)],vec![2]);
        let mut w=DeltaWorkspace::new(65536);
        p.apply_with_workspace(&[(NodeId(0),8)],update(),&mut w).unwrap();
        let mut q=explicit_graph(vec![(Op::Input,5),(Op::Input,6),
            (Op::Product(vec![edge(0,1),edge(1,1)]),0)],vec![2]);
        let (_,stats)=q.apply_with_workspace(&[(NodeId(1),4)],update(),&mut w).unwrap();
        assert!(stats.reused_allocation);assert_eq!(q.value(NodeId(2)),Some(20));
        assert_eq!(p.value(NodeId(2)),Some(15));
        w.release();assert_eq!(w.retained_bytes(),0);
    }

    #[test]
    fn workspace_budget_exhaustion_does_not_publish_partial_journal(){
        let mut p=explicit_graph(vec![(Op::Input,2),(Op::Fixed,3),
            (Op::Sum(vec![edge(0,1),edge(1,1)]),0),
            (Op::Product(vec![edge(2,2)]),0)],vec![3]);
        let mut w=DeltaWorkspace::new(65536);
        assert_eq!(p.apply_with_workspace(&[(NodeId(0),8)],UpdateBudget{nodes:2,..update()},&mut w),
            Err(Gf2Error::StateBudget));
        assert!(w.entries.is_empty());assert_eq!(p.value(NodeId(3)),Some(25));
        p.apply_with_workspace(&[(NodeId(0),8)],update(),&mut w).unwrap();
        assert_eq!(p.value(NodeId(3)),Some(121));
    }

    fn frontier_policy()->FrontierPolicy{
        FrontierPolicy{execution:crate::gf2::parallel::ParallelBudget{
            workers:4,states:10000,scratch_words:10000},
            minimum_jobs:2,minimum_estimated_work:0,max_parallel_rounds:100,
            max_frontier_jobs:128,max_pending_edges:10000,max_journal_entries:10000}
    }

    #[test]
    fn frontier_parallelizes_coupled_diamond_and_preserves_every_state(){
        let spec=vec![
            (Op::Input,2),(Op::Input,3),
            (Op::Sum(vec![edge(0,1),edge(1,1)]),0),
            (Op::Product(vec![edge(0,1),edge(1,1)]),0),
            (Op::Product(vec![edge(2,2)]),0),
            (Op::Sum(vec![edge(3,2)]),0),
            (Op::Sum(vec![edge(4,1),edge(5,1)]),0),
        ];
        let mut serial=explicit_graph(spec.clone(),vec![6]);
        let mut p=explicit_graph(spec,vec![6]).into_frontier(plan()).unwrap();
        assert_eq!(p.level_count(),4);
        for i in 0..32u128{
            let edits=[(NodeId(0),i%7),(NodeId(1),(i*3)%11)];
            serial.apply(&edits,update()).unwrap();
            let stats=p.apply(&edits,update(),frontier_policy()).unwrap();
            if i==0{assert_eq!(stats.parallel_rounds,2);assert_eq!(stats.parallel_nodes,4);}
            for (a,b) in p.plan().slots.iter().zip(&serial.slots){assert_eq!(a.state,b.state);}
            assert_eq!(p.value(NodeId(6)),serial.value(NodeId(6)));
        }
    }

    #[test]
    fn bounded_chunks_cannot_overtake_remaining_same_level_predecessors(){
        let spec=vec![
            (Op::Input,2),
            (Op::Sum(vec![edge(0,2)]),0),
            (Op::Sum(vec![edge(0,3)]),0),
            (Op::Sum(vec![edge(0,4)]),0),
            (Op::Sum(vec![edge(1,1),edge(2,1),edge(3,1)]),0),
        ];
        let mut p=explicit_graph(spec,vec![4]).into_frontier(plan()).unwrap();
        let stats=p.apply(&[(NodeId(0),7)],update(),FrontierPolicy{
            max_frontier_jobs:2,..frontier_policy()}).unwrap();
        assert_eq!(p.value(NodeId(4)),Some(63));
        assert_eq!(stats.parallel_rounds,1);
        assert_eq!(stats.serial_rounds,2);
        assert_eq!(stats.peak_frontier_jobs,2);
    }

    #[test]
    fn frontier_worker_error_or_memory_limit_preserves_all_original_states(){
        let spec=vec![
            (Op::Input,2),(Op::Input,3),
            (Op::Product(vec![edge(0,2)]),0),
            (Op::Product(vec![edge(1,2)]),0),
            (Op::Sum(vec![edge(2,1),edge(3,1)]),0),
        ];
        let mut p=explicit_graph(spec,vec![4]).into_frontier(plan()).unwrap();
        let old:Vec<_>=p.plan().slots.iter().map(|s|s.state).collect();
        assert_eq!(p.apply(&[(NodeId(0),u128::MAX),(NodeId(1),5)],update(),
            frontier_policy()),Err(Gf2Error::Overflow));
        let edits=[(NodeId(0),4),(NodeId(1),5)];
        for policy in [FrontierPolicy{max_pending_edges:1,..frontier_policy()},
            FrontierPolicy{max_journal_entries:2,..frontier_policy()}]{
            assert_eq!(p.apply(&edits,update(),policy),Err(Gf2Error::StateBudget));
            assert_eq!(p.plan().slots.iter().map(|s|s.state).collect::<Vec<_>>(),old);
        }
        p.apply(&edits,update(),frontier_policy()).unwrap();
        assert_eq!(p.value(NodeId(4)),Some(41));
    }

    #[test]
    fn frontier_resource_decline_uses_serial_and_keeps_zero_metadata(){
        let spec=vec![
            (Op::Input,0),(Op::Input,3),
            (Op::Product(vec![edge(0,1),edge(1,1)]),0),
            (Op::Sum(vec![edge(1,2)]),0),
            (Op::Sum(vec![edge(2,1),edge(3,1)]),0),
        ];
        let mut p=explicit_graph(spec,vec![4]).into_frontier(plan()).unwrap();
        let policy=FrontierPolicy{execution:crate::gf2::parallel::ParallelBudget{
            workers:4,states:0,scratch_words:0},..frontier_policy()};
        let stats=p.apply(&[(NodeId(1),5)],update(),policy).unwrap();
        assert_eq!(stats.parallel_rounds,0);
        assert_eq!(p.plan().slots[2].state.product.unwrap().nonzero,Some(5));
        assert_eq!(p.value(NodeId(4)),Some(10));
        p.apply(&[(NodeId(0),2)],update(),policy).unwrap();
        assert_eq!(p.value(NodeId(4)),Some(20));
        let mut original=p.into_inner();
        original.apply(&[(NodeId(1),4)],update()).unwrap();
        assert_eq!(original.value(NodeId(4)),Some(16));
    }

    #[test]
    fn frontier_parallel_allowance_is_cumulative_across_levels(){
        let spec=vec![
            (Op::Input,2),
            (Op::Sum(vec![edge(0,2)]),0),
            (Op::Sum(vec![edge(0,3)]),0),
            (Op::Product(vec![edge(1,2)]),0),
            (Op::Product(vec![edge(2,2)]),0),
            (Op::Sum(vec![edge(3,1),edge(4,1)]),0),
        ];
        let mut p=explicit_graph(spec,vec![5]).into_frontier(plan()).unwrap();
        let policy=FrontierPolicy{execution:crate::gf2::parallel::ParallelBudget{
            workers:4,states:2,scratch_words:10000},..frontier_policy()};
        let stats=p.apply(&[(NodeId(0),4)],update(),policy).unwrap();
        assert_eq!(stats.parallel_nodes,2);
        assert_eq!(stats.parallel_rounds,1);assert_eq!(stats.serial_rounds,2);
        assert_eq!(p.value(NodeId(5)),Some(208));
    }

    fn critical_policy()->CriticalPathPolicy{
        CriticalPathPolicy{preparation:plan(),refresh_every:1,smoothing:1}
    }

    #[test]
    fn weighted_remaining_paths_rank_longer_successor_chains(){
        let spec=vec![
            (Op::Input,2),
            (Op::Sum(vec![edge(0,2)]),0),
            (Op::Sum(vec![edge(0,3)]),0),
            (Op::Product(vec![edge(2,2)]),0),
            (Op::Sum(vec![edge(1,1),edge(3,1)]),0),
        ];
        let mut p=explicit_graph(spec,vec![4]).into_frontier(plan()).unwrap();
        p.enable_critical_path(critical_policy()).unwrap();
        let a=p.estimated_remaining_path(NodeId(1)).unwrap();
        let b=p.estimated_remaining_path(NodeId(2)).unwrap();
        assert!(b>a);
        let mut dirty=FrontierQueue::new();
        let mut m=Meter{budget:update(),stats:UpdateStats::default()};
        let mut pending=0;let mut stats=FrontierStats::default();
        p.notify(0,&mut dirty,&mut pending,&mut m,&mut stats,frontier_policy()).unwrap();
        assert_eq!(dirty.pop_first().unwrap().0.2,2);
        let result=p.apply_with_path_stats(&[(NodeId(0),4)],update(),frontier_policy()).unwrap();
        assert!(result.refreshed);assert_eq!(result.prioritized_nodes,4);
        assert_eq!(result.observed_nodes,4);assert_eq!(p.value(NodeId(4)),Some(152));
    }

    #[test]
    fn learned_costs_update_on_success_only_and_preserve_exact_states(){
        let spec=vec![
            (Op::Input,2),(Op::Input,3),
            (Op::Product(vec![edge(0,2)]),0),
            (Op::Sum(vec![edge(1,2)]),0),
            (Op::Sum(vec![edge(2,1),edge(3,1)]),0),
        ];
        let mut serial=explicit_graph(spec.clone(),vec![4]);
        let mut p=explicit_graph(spec,vec![4]).into_frontier(plan()).unwrap();
        p.enable_critical_path(CriticalPathPolicy{refresh_every:2,..critical_policy()}).unwrap();
        let initial=p.priorities.as_ref().unwrap().tails.clone();
        let edits=[(NodeId(0),4),(NodeId(1),5)];
        let r=p.apply_with_path_stats(&edits,update(),frontier_policy()).unwrap();
        serial.apply(&edits,update()).unwrap();
        assert!(!r.refreshed);
        let previous=p.priorities.as_ref().unwrap().observations.clone();
        assert_eq!(p.apply_with_path_stats(&[(NodeId(0),u128::MAX)],update(),frontier_policy()),
            Err(Gf2Error::Overflow));
        assert_eq!(p.priorities.as_ref().unwrap().observations,previous);
        assert_eq!(p.priorities.as_ref().unwrap().tails,initial);
        let edits=[(NodeId(0),5),(NodeId(1),6)];
        let r=p.apply_with_path_stats(&edits,update(),frontier_policy()).unwrap();
        serial.apply(&edits,update()).unwrap();
        assert!(r.refreshed);
        assert!(p.priorities.as_ref().unwrap().observations.is_empty());
        for (a,b) in p.plan().slots.iter().zip(&serial.slots){assert_eq!(a.state,b.state);}
    }

    #[test]
    fn priority_learning_can_be_disabled_and_preparation_is_bounded(){
        let mut p=explicit_graph(vec![(Op::Input,2),
            (Op::Sum(vec![edge(0,2)]),0)],vec![1]).into_frontier(plan()).unwrap();
        assert_eq!(p.enable_critical_path(CriticalPathPolicy{
            preparation:PlanBudget{nodes:1,edges:10},..critical_policy()}),Err(Gf2Error::StateBudget));
        assert_eq!(p.enable_critical_path(CriticalPathPolicy{
            smoothing:0,..critical_policy()}),Err(Gf2Error::InvalidShape));
        p.enable_critical_path(CriticalPathPolicy{refresh_every:0,..critical_policy()}).unwrap();
        let before=p.estimated_remaining_path(NodeId(0));
        let r=p.apply_with_path_stats(&[(NodeId(0),7)],update(),frontier_policy()).unwrap();
        assert!(!r.refreshed);assert_eq!(r.observed_nodes,0);
        assert_eq!(p.estimated_remaining_path(NodeId(0)),before);
        p.disable_critical_path();
        assert_eq!(p.estimated_remaining_path(NodeId(0)),None);
        let r=p.apply_with_path_stats(&[(NodeId(0),8)],update(),frontier_policy()).unwrap();
        assert_eq!(r.prioritized_nodes,0);assert_eq!(p.value(NodeId(1)),Some(16));
    }

    #[test]
    fn prioritized_chunking_preserves_same_level_join_dependencies(){
        let spec=vec![(Op::Input,2),
            (Op::Sum(vec![edge(0,2)]),0),(Op::Sum(vec![edge(0,3)]),0),
            (Op::Sum(vec![edge(0,4)]),0),
            (Op::Product(vec![edge(3,2)]),0),
            (Op::Sum(vec![edge(1,1),edge(2,1),edge(4,1)]),0)];
        let mut serial=explicit_graph(spec.clone(),vec![5]);
        let mut p=explicit_graph(spec,vec![5]).into_frontier(plan()).unwrap();
        p.enable_critical_path(critical_policy()).unwrap();
        let policy=FrontierPolicy{max_frontier_jobs:2,..frontier_policy()};
        for i in 0..32u128{
            let edits=[(NodeId(0),i%9)];
            p.apply(&edits,update(),policy).unwrap();
            serial.apply(&edits,update()).unwrap();
            assert_eq!(p.value(NodeId(5)),serial.value(NodeId(5)));
            for (a,b) in p.plan().slots.iter().zip(&serial.slots){assert_eq!(a.state,b.state);}
        }
    }

    #[test]
    fn integer_smoothing_moves_costs_toward_observed_work(){
        let p=explicit_graph(vec![(Op::Input,2),
            (Op::Product(vec![edge(0,4)]),0)],vec![1]);
        let mut priorities=PathPriorities::new(&p,CriticalPathPolicy{
            smoothing:2,..critical_policy()}).unwrap();
        let old=priorities.weights[1];
        assert!(priorities.observe(&p,vec![(1,old+10)]));
        assert_eq!(priorities.weights[1],old+5);
        assert!(priorities.observe(&p,vec![(1,old-1)]));
        assert_eq!(priorities.weights[1],old+2);
    }

    fn dependency_policy()->DependencyReadyPolicy{
        DependencyReadyPolicy{frontier:frontier_policy(),discovery:plan()}
    }

    #[test]
    fn ready_scheduler_combines_different_levels_without_overtaking_joins(){
        // Node 4 has global level 2, but its other predecessor is
        // unchanged. It can execute together with level-1 node 3.
        let spec=vec![
            (Op::Input,2),(Op::Input,3),
            (Op::Product(vec![edge(1,2)]),0),
            (Op::Sum(vec![edge(0,2)]),0),
            (Op::Sum(vec![edge(0,1),edge(2,1)]),0),
            (Op::Product(vec![edge(3,1),edge(4,1)]),0),
        ];
        let mut reference=explicit_graph(spec.clone(),vec![5]);
        let mut p=explicit_graph(spec,vec![5]).into_frontier(plan()).unwrap();
        let edits=[(NodeId(0),4)];
        let stats=p.apply_dependency_ready(&edits,update(),dependency_policy()).unwrap();
        reference.apply(&edits,update()).unwrap();
        assert_eq!(stats.mixed_level_waves,1);
        assert_eq!(stats.frontier.parallel_nodes,2);
        assert_eq!(stats.discovered_nodes,4);
        assert_eq!(stats.discovered_edges,4);
        assert_eq!(stats.released_edges,4);
        assert_eq!(p.value(NodeId(5)),Some(104));
        for (a,b) in p.plan().slots.iter().zip(&reference.slots){assert_eq!(a.state.value,b.state.value);}
    }

    #[test]
    fn ready_counts_all_changed_predecessors_before_evaluating_join(){
        let spec=vec![(Op::Input,2),(Op::Input,3),
            (Op::Sum(vec![edge(0,2)]),0),
            (Op::Product(vec![edge(1,2)]),0),
            (Op::Sum(vec![edge(2,1),edge(3,1)]),0),
            (Op::Product(vec![edge(4,2)]),0)];
        let mut reference=explicit_graph(spec.clone(),vec![5]);
        let mut p=explicit_graph(spec,vec![5]).into_frontier(plan()).unwrap();
        p.enable_critical_path(critical_policy()).unwrap();
        let mut policy=dependency_policy();
        policy.frontier.max_frontier_jobs=1;
        for i in 0..32u128{
            let edits=[(NodeId(0),i%7),(NodeId(1),i%5)];
            reference.apply(&edits,update()).unwrap();
            let stats=p.apply_dependency_ready(&edits,update(),policy).unwrap();
            assert_eq!(stats.released_edges,stats.discovered_edges);
            assert_eq!(p.value(NodeId(5)),reference.value(NodeId(5)));
            for (a,b) in p.plan().slots.iter().zip(&reference.slots){assert_eq!(a.state.value,b.state.value);}
        }
    }

    #[test]
    fn ready_releases_unchanged_paths_and_retains_zero_metadata(){
        let spec=vec![(Op::Input,0),(Op::Input,3),
            (Op::Product(vec![edge(0,1),edge(1,1)]),0),
            (Op::Sum(vec![edge(2,2)]),0),
            (Op::Sum(vec![edge(3,1),edge(1,1)]),0)];
        let mut p=explicit_graph(spec,vec![4]).into_frontier(plan()).unwrap();
        let stats=p.apply_dependency_ready(&[(NodeId(1),5)],update(),dependency_policy()).unwrap();
        assert_eq!(stats.skipped_operators,1);
        assert_eq!(stats.frontier.update.cutoff_nodes,1);
        assert_eq!(p.plan().slots[2].state.product.unwrap().nonzero,Some(5));
        assert_eq!(p.value(NodeId(4)),Some(5));
        p.apply_dependency_ready(&[(NodeId(0),2)],update(),dependency_policy()).unwrap();
        assert_eq!(p.value(NodeId(4)),Some(25));
    }

    #[test]
    fn dependency_limits_and_worker_errors_do_not_commit_partial_state(){
        let spec=vec![(Op::Input,2),(Op::Input,3),
            (Op::Product(vec![edge(0,2)]),0),
            (Op::Product(vec![edge(1,2)]),0),
            (Op::Sum(vec![edge(2,1),edge(3,1)]),0)];
        let mut p=explicit_graph(spec,vec![4]).into_frontier(plan()).unwrap();
        p.enable_critical_path(critical_policy()).unwrap();
        let old:Vec<_>=p.plan().slots.iter().map(|s|s.state).collect();
        let weights=p.priorities.as_ref().unwrap().weights.clone();
        let edits=[(NodeId(0),4),(NodeId(1),5)];
        for discovery in [PlanBudget{nodes:2,edges:100},PlanBudget{nodes:100,edges:2}]{
            assert_eq!(p.apply_dependency_ready(&edits,update(),DependencyReadyPolicy{
                discovery,..dependency_policy()}),Err(Gf2Error::StateBudget));
        }
        let mut policy=dependency_policy();
        policy.frontier.max_pending_edges=1;
        assert_eq!(p.apply_dependency_ready(&edits,update(),policy),Err(Gf2Error::StateBudget));
        assert_eq!(p.apply_dependency_ready(&[(NodeId(0),u128::MAX),(NodeId(1),5)],
            update(),dependency_policy()),Err(Gf2Error::Overflow));
        assert_eq!(p.plan().slots.iter().map(|s|s.state).collect::<Vec<_>>(),old);
        assert_eq!(p.priorities.as_ref().unwrap().weights,weights);
        let got=p.apply_dependency_ready(&edits,update(),dependency_policy()).unwrap();
        assert!(got.priorities_refreshed);assert_eq!(p.value(NodeId(4)),Some(41));
    }

    #[test]
    fn dependency_scheduler_only_discovers_actual_changed_inputs(){
        let spec=vec![(Op::Input,2),(Op::Input,3),
            (Op::Sum(vec![edge(0,2)]),0),
            (Op::Product(vec![edge(1,2)]),0)];
        let mut p=explicit_graph(spec,vec![2,3]).into_frontier(plan()).unwrap();
        let policy=DependencyReadyPolicy{discovery:PlanBudget{nodes:0,edges:0},
            ..dependency_policy()};
        let stats=p.apply_dependency_ready(&[(NodeId(0),2),(NodeId(1),3)],update(),policy).unwrap();
        assert_eq!(stats.discovered_nodes,0);assert_eq!(stats.ready_waves,0);
        assert_eq!(stats.frontier.update.visited_nodes,2);
        assert_eq!(p.value(NodeId(2)),Some(4));assert_eq!(p.value(NodeId(3)),Some(9));
    }

    fn continuous_policy()->ContinuousDeltaPolicy{
        ContinuousDeltaPolicy{dependency:dependency_policy(),max_dispatched_jobs:10000}
    }

    #[test]
    fn continuous_pool_accepts_independent_ready_nodes_across_levels(){
        let spec=vec![
            (Op::Input,2),(Op::Input,3),
            (Op::Product(vec![edge(1,2)]),0),
            (Op::Sum(vec![edge(0,2)]),0),
            (Op::Sum(vec![edge(0,1),edge(2,1)]),0),
            (Op::Product(vec![edge(3,1),edge(4,1)]),0),
        ];
        let mut p=explicit_graph(spec,vec![5]).into_frontier(plan()).unwrap();
        let r=p.apply_continuous(&[(NodeId(0),4)],update(),continuous_policy()).unwrap();
        assert_eq!(p.value(NodeId(5)),Some(104));
        assert_eq!(r.dependency.discovered_edges,r.dependency.released_edges);
        // Thread creation may be unavailable on a constrained host.
        if r.pool.workers_started>=2{
            assert!(r.pool.peak_in_flight>=2);
            assert!(r.pool.cross_level_dispatches>=1);
            assert!(r.pool.overlapping_dispatches>=1);
        }
    }

    #[test]
    fn continuous_repeated_diamond_updates_match_reference(){
        let spec=vec![(Op::Input,2),(Op::Input,3),
            (Op::Sum(vec![edge(0,2),edge(1,1)]),0),
            (Op::Product(vec![edge(0,1),edge(1,1)]),0),
            (Op::Product(vec![edge(2,2)]),0),
            (Op::Sum(vec![edge(2,1),edge(3,1)]),0),
            (Op::Sum(vec![edge(4,1),edge(5,1)]),0)];
        let mut reference=explicit_graph(spec.clone(),vec![6]);
        let mut p=explicit_graph(spec,vec![6]).into_frontier(plan()).unwrap();
        p.enable_critical_path(critical_policy()).unwrap();
        for i in 0..64u128{
            let edits=[(NodeId(0),i%7),(NodeId(1),i%11)];
            reference.apply(&edits,update()).unwrap();
            let r=p.apply_continuous(&edits,update(),continuous_policy()).unwrap();
            assert_eq!(r.dependency.discovered_edges,r.dependency.released_edges);
            for (a,b) in p.plan().slots.iter().zip(&reference.slots){
                assert_eq!(a.state.value,b.state.value);
            }
        }
    }

    #[test]
    fn continuous_respects_global_dispatch_and_scratch_limits(){
        let spec=vec![(Op::Input,2),(Op::Sum(vec![edge(0,2)]),0),
            (Op::Sum(vec![edge(0,3)]),0),(Op::Product(vec![edge(1,1),edge(2,1)]),0)];
        let mut p=explicit_graph(spec,vec![3]).into_frontier(plan()).unwrap();
        let mut policy=continuous_policy();
        policy.max_dispatched_jobs=1;
        let r=p.apply_continuous(&[(NodeId(0),4)],update(),policy).unwrap();
        assert!(r.pool.dispatched_jobs<=1);
        assert_eq!(r.pool.dispatched_jobs+r.pool.serial_operators,3);
        assert_eq!(p.value(NodeId(3)),Some(96));
        policy.dependency.frontier.execution.scratch_words=0;
        let r=p.apply_continuous(&[(NodeId(0),5)],update(),policy).unwrap();
        assert_eq!(r.pool.dispatched_jobs,0);assert_eq!(r.pool.serial_operators,3);
        assert_eq!(p.value(NodeId(3)),Some(150));
    }

    #[test]
    fn continuous_worker_failure_leaves_graph_and_learning_unmodified(){
        let spec=vec![(Op::Input,2),(Op::Input,3),
            (Op::Product(vec![edge(0,2)]),0),
            (Op::Product(vec![edge(1,2)]),0),
            (Op::Sum(vec![edge(2,1),edge(3,1)]),0)];
        let mut p=explicit_graph(spec,vec![4]).into_frontier(plan()).unwrap();
        p.enable_critical_path(critical_policy()).unwrap();
        let old:Vec<_>=p.plan().slots.iter().map(|s|s.state).collect();
        let weights=p.priorities.as_ref().unwrap().weights.clone();
        assert_eq!(p.apply_continuous(&[(NodeId(0),u128::MAX),(NodeId(1),5)],
            update(),continuous_policy()),Err(Gf2Error::Overflow));
        assert_eq!(p.plan().slots.iter().map(|s|s.state).collect::<Vec<_>>(),old);
        assert_eq!(p.priorities.as_ref().unwrap().weights,weights);
        let r=p.apply_continuous(&[(NodeId(0),4),(NodeId(1),5)],update(),
            continuous_policy()).unwrap();
        assert!(r.dependency.priorities_refreshed);
        assert_eq!(p.value(NodeId(4)),Some(41));
    }

    #[test]
    fn continuous_zero_cutoff_releases_dependencies_without_worker_arithmetic(){
        let spec=vec![(Op::Input,0),(Op::Input,3),
            (Op::Product(vec![edge(0,1),edge(1,1)]),0),
            (Op::Sum(vec![edge(2,2)]),0),
            (Op::Sum(vec![edge(3,1),edge(1,1)]),0)];
        let mut p=explicit_graph(spec,vec![4]).into_frontier(plan()).unwrap();
        let r=p.apply_continuous(&[(NodeId(1),5)],update(),continuous_policy()).unwrap();
        assert_eq!(r.dependency.skipped_operators,1);
        assert_eq!(p.plan().slots[2].state.product.unwrap().nonzero,Some(5));
        assert_eq!(p.value(NodeId(4)),Some(5));
        p.apply_continuous(&[(NodeId(0),2)],update(),continuous_policy()).unwrap();
        assert_eq!(p.value(NodeId(4)),Some(25));
    }
}
