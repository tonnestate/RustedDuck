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

    fn evaluate_dirty(&self,i:usize,changes:&[Edge],journal:&mut impl StateJournal,
        m:&mut Meter)->Result<bool,Gf2Error>
    {
        m.node()?;
        m.edges(changes.len())?;
        let old=self.slots[i].state;
        let next=match &self.slots[i].op{
            Op::Sum(_)=>self.sum_delta(old.value,changes,journal,m)?,
            Op::Product(edges)=>self.product_delta(old.product.ok_or(Gf2Error::NonIntegral)?,
                edges,changes,journal,m)?,
            _=>return Err(Gf2Error::NonIntegral),
        };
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
}
