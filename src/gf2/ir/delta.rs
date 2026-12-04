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
fn power(mut base:u128,mut n:usize,m:&mut Meter)->Result<u128,Gf2Error>{
    let mut result=1u128;
    while n!=0{
        if n&1!=0{result=mul(result,base,m)?;}
        n>>=1;
        if n!=0{base=mul(base,base,m)?;}
    }
    Ok(result)
}
fn weighted(v:u128,n:usize,m:&mut Meter)->Result<u128,Gf2Error>{mul(v,n as u128,m)}

/// A zero-annihilated product may retain an unrepresentable nonzero
/// part. Arithmetic budget exhaustion is never swallowed as overflow.
fn append_product(p:Option<u128>,v:u128,n:usize,m:&mut Meter)
    ->Result<Option<u128>,Gf2Error>
{
    let Some(p)=p else{return Ok(None);};
    match power(v,n,m).and_then(|v|mul(p,v,m)){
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

    fn current(&self,slot:usize,journal:&BTreeMap<usize,State>)->u128{
        journal.get(&slot).copied().unwrap_or(self.slots[slot].state).value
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

    fn sum_delta(&self,old:u128,changes:&[Edge],journal:&BTreeMap<usize,State>,m:&mut Meter)
        ->Result<State,Gf2Error>
    {
        let mut value=old;
        // Remove all old terms first. This avoids signed differences and
        // intermediate overflow when one input rises and another falls.
        for e in changes{
            let v=weighted(self.slots[e.slot].state.value,e.multiplicity,m)?;
            value=sub(value,v,m)?;
        }
        for e in changes{
            let v=weighted(self.current(e.slot,journal),e.multiplicity,m)?;
            value=add(value,v,m)?;
        }
        Ok(State::scalar(value))
    }

    fn product_delta(&self,old:ProductMeta,edges:&[Edge],changes:&[Edge],
        journal:&BTreeMap<usize,State>,m:&mut Meter)->Result<State,Gf2Error>
    {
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
            }else if let Some(p)=nonzero{
                let d=power(v,e.multiplicity,m)?;
                m.arithmetic()?;
                if d==0||p%d!=0{return Err(Gf2Error::NonIntegral);}
                nonzero=Some(p/d);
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
        if edits.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let mut m=Meter{budget,stats:UpdateStats::default()};
        let mut seen=BTreeSet::new();
        let mut journal=BTreeMap::<usize,State>::new();
        let mut dirty=BTreeMap::<usize,Vec<Edge>>::new();
        for &(id,value) in edits{
            let i=*self.index.get(&id).ok_or(Gf2Error::InvalidShape)?;
            if !matches!(self.slots[i].op,Op::Input)||!seen.insert(i){
                return Err(Gf2Error::InvalidShape);
            }
            m.node()?;
            if self.slots[i].state.value==value{continue;}
            journal.insert(i,State::scalar(value));
            m.stats.changed_inputs+=1;
            m.stats.changed_nodes+=1;
            self.notify(i,&mut dirty,&mut m)?;
        }
        while let Some((i,changes))=dirty.pop_first(){
            m.node()?;
            m.edges(changes.len())?;
            let old=self.slots[i].state;
            let next=match &self.slots[i].op{
                Op::Sum(_)=>self.sum_delta(old.value,&changes,&journal,&mut m)?,
                Op::Product(edges)=>self.product_delta(old.product.ok_or(Gf2Error::NonIntegral)?,
                    edges,&changes,&journal,&mut m)?,
                _=>return Err(Gf2Error::NonIntegral),
            };
            if next!=old{journal.insert(i,next);}
            if next.value!=old.value{
                m.stats.changed_nodes+=1;
                self.notify(i,&mut dirty,&mut m)?;
            }else{m.stats.cutoff_nodes+=1;}
        }
        for (i,state) in journal{self.slots[i].state=state;}
        Ok(m.stats)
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
}
