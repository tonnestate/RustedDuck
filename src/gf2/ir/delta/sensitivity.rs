//! Exact sensitivity of the prepared nonnegative polynomial view.
//! Global support, single-input dependence at the current point, and
//! first derivatives are distinct notions. No cancellation between
//! positive polynomial coefficients is possible. Fixed leaves are
//! fixed scalars; input cuts are independent indeterminates.
use super::{DeltaPlan,Edge,NodeId,Op,Slot,State};
use crate::gf2::Gf2Error;
use std::collections::{BTreeMap,BTreeSet};

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct SensitivityBudget{
    /// Bound the complete prepared view (including unrelated roots).
    pub nodes:usize,
    /// Inspected grouped dependency edges across all analysis passes.
    pub edges:usize,
    /// Packed u64 support payload, including two working rows.
    /// Other graph metadata and allocator overhead are excluded.
    pub mask_words:usize,
    pub word_ops:usize,
    pub arithmetic:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct SensitivityStats{
    pub nodes:usize,
    pub edges:usize,
    pub mask_words:usize,
    pub word_ops:usize,
    pub arithmetic:usize,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum Magnitude{
    Exact(u128),
    /// The mathematical nonnegative integer exceeds u128::MAX.
    AboveU128,
}
impl Magnitude{
    fn zero(self)->bool{self==Self::Exact(0)}
    fn add(self,rhs:Self,m:&mut Meter)->Result<Self,Gf2Error>{
        m.arithmetic()?;
        Ok(match (self,rhs){
            (Self::Exact(a),Self::Exact(b))=>a.checked_add(b)
                .map_or(Self::AboveU128,Self::Exact),
            _=>Self::AboveU128,
        })
    }
    fn mul(self,rhs:Self,m:&mut Meter)->Result<Self,Gf2Error>{
        m.arithmetic()?;
        if self.zero()||rhs.zero(){return Ok(Self::Exact(0));}
        Ok(match (self,rhs){
            (Self::Exact(a),Self::Exact(b))=>a.checked_mul(b)
                .map_or(Self::AboveU128,Self::Exact),
            _=>Self::AboveU128,
        })
    }
    fn pow(mut self,mut n:usize,m:&mut Meter)->Result<Self,Gf2Error>{
        let mut out=Self::Exact(1);
        while n!=0{
            if n&1!=0{out=out.mul(self,m)?;}
            n>>=1;
            if n!=0{self=self.mul(self,m)?;}
        }
        Ok(out)
    }
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct InputSensitivity{
    pub input:NodeId,
    /// Some assignment of the independent inputs makes changing this
    /// input change the root, over the natural numbers.
    pub global:bool,
    /// With every OTHER input fixed at its current value, the
    /// univariate polynomial in this input is nonconstant.
    pub single_input:bool,
    /// Formal first derivative at the current input assignment.
    pub derivative:Magnitude,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct Sensitivity{
    pub root:NodeId,
    pub value:u128,
    pub inputs:Vec<InputSensitivity>,
    pub stats:SensitivityStats,
}

struct Meter{budget:SensitivityBudget,stats:SensitivityStats}
impl Meter{
    fn add(target:&mut usize,n:usize,limit:usize)->Result<(),Gf2Error>{
        let next=target.checked_add(n).ok_or(Gf2Error::StateBudget)?;
        if next>limit{return Err(Gf2Error::StateBudget);}
        *target=next;Ok(())
    }
    fn edges(&mut self,n:usize)->Result<(),Gf2Error>{
        Self::add(&mut self.stats.edges,n,self.budget.edges)
    }
    fn words(&mut self,n:usize)->Result<(),Gf2Error>{
        Self::add(&mut self.stats.word_ops,n,self.budget.word_ops)
    }
    fn arithmetic(&mut self)->Result<(),Gf2Error>{
        Self::add(&mut self.stats.arithmetic,1,self.budget.arithmetic)
    }
}

fn children(slot:&Slot)->&[Edge]{
    match &slot.op{
        Op::Sum(c)|Op::Product(c)=>c,
        _=>&[],
    }
}

fn union(dst:&mut [u64],src:&[u64],m:&mut Meter)->Result<(),Gf2Error>{
    m.words(dst.len())?;
    for (a,&b) in dst.iter_mut().zip(src){*a|=b;}
    Ok(())
}
fn intersect(dst:&mut [u64],src:&[u64],m:&mut Meter)->Result<(),Gf2Error>{
    m.words(dst.len())?;
    for (a,&b) in dst.iter_mut().zip(src){*a&=b;}
    Ok(())
}
fn bit(mask:&[u64],i:usize)->bool{
    mask.get(i/64).is_some_and(|&w|w>>(i%64)&1!=0)
}

/// Reachable slots in this root's dependency closure. The preparation
/// already guarantees acyclicity and topological slot numbering.
fn reachable(plan:&DeltaPlan,root:usize,m:&mut Meter)->Result<Vec<bool>,Gf2Error>{
    let n=plan.slots.len();
    if n>m.budget.nodes{return Err(Gf2Error::StateBudget);}
    m.stats.nodes=n;
    let mut seen=vec![false;n];
    let mut pending=vec![root];
    while let Some(i)=pending.pop(){
        if seen[i]{continue;}
        seen[i]=true;
        let c=children(&plan.slots[i]);
        m.edges(c.len())?;
        pending.extend(c.iter().map(|e|e.slot));
    }
    Ok(seen)
}

#[derive(Clone,Copy,Debug,Default)]
struct ProjectionFlag{
    viable:bool,
    dependent:bool,
}

/// To collapse constant subgraphs, individual input masks are unnecessary.
/// Nonnegative coefficients give exact zero and dependence certificates
/// with two booleans per node. A nonzero product of nonzero polynomials
/// depends on the union of their variables; no terms can cancel.
fn projection_flags(plan:&DeltaPlan,root:usize,m:&mut Meter)
    ->Result<Vec<ProjectionFlag>,Gf2Error>
{
    let reachable=reachable(plan,root,m)?;
    let mut flags=vec![ProjectionFlag::default();plan.slots.len()];
    for (i,s) in plan.slots.iter().enumerate(){
        if !reachable[i]{continue;}
        let flag=match &s.op{
            Op::Input=>ProjectionFlag{viable:true,dependent:true},
            Op::Fixed=>ProjectionFlag{viable:s.state.value!=0,dependent:false},
            Op::Sum(c)=>{
                m.edges(c.len())?;
                ProjectionFlag{viable:c.iter().any(|e|flags[e.slot].viable),
                    dependent:c.iter().any(|e|flags[e.slot].dependent)}
            }
            Op::Product(c)=>{
                m.edges(c.len())?;
                let viable=c.iter().all(|e|flags[e.slot].viable);
                ProjectionFlag{viable,dependent:viable&&c.iter().any(|e|flags[e.slot].dependent)}
            }
        };
        flags[i]=flag;
    }
    Ok(flags)
}

struct Supports{
    reachable:Vec<bool>,
    global:Vec<Vec<u64>>,
    local:Vec<Vec<u64>>,
}

fn supports(plan:&DeltaPlan,root:usize,m:&mut Meter)->Result<Supports,Gf2Error>{
    let n=plan.slots.len();
    let inputs=plan.inputs.len();
    if n>m.budget.nodes{return Err(Gf2Error::StateBudget);}
    let words=inputs/64+usize::from(inputs%64!=0);
    let payload=n.checked_mul(2).and_then(|v|v.checked_add(2))
        .and_then(|v|v.checked_mul(words)).ok_or(Gf2Error::StateBudget)?;
    if payload>m.budget.mask_words{return Err(Gf2Error::StateBudget);}
    m.stats.nodes=n;m.stats.mask_words=payload;
    // Count initialization as word operations as well.
    m.words(payload)?;
    let reachable=reachable(plan,root,m)?;
    let mut viable=vec![false;n];
    let mut global=vec![vec![0u64;words];n];
    let mut local=vec![vec![0u64;words];n];
    let positions:BTreeMap<_,_>=plan.inputs.iter().enumerate().map(|(i,&s)|(s,i)).collect();
    for (i,s) in plan.slots.iter().enumerate(){
        if !reachable[i]{continue;}
        let mut g=vec![0u64;words];
        let mut l=vec![0u64;words];
        match &s.op{
            Op::Input=>{
                let j=*positions.get(&i).ok_or(Gf2Error::NonIntegral)?;
                m.words(2)?;
                g[j/64]|=1u64<<(j%64);l[j/64]|=1u64<<(j%64);
                viable[i]=true;
            }
            Op::Fixed=>viable[i]=s.state.value!=0,
            Op::Sum(c)=>{
                m.edges(c.len())?;
                for e in c{
                    let child_viable=viable[e.slot];
                    viable[i]|=child_viable;
                    union(&mut g,&global[e.slot],m)?;
                    union(&mut l,&local[e.slot],m)?;
                }
            }
            Op::Product(c)=>{
                m.edges(c.len())?;
                viable[i]=c.iter().all(|e|viable[e.slot]);
                if viable[i]{
                    for e in c{union(&mut g,&global[e.slot],m)?;}
                }
                if s.state.value!=0{
                    for e in c{union(&mut l,&local[e.slot],m)?;}
                }else{
                    // With other inputs fixed, a zero-valued product
                    // becomes nonzero iff the SAME variable can make
                    // every zero child nonzero. Multiplicity does not
                    // change this support, but does affect derivatives.
                    let mut first=true;
                    for e in c.iter().filter(|e|plan.slots[e.slot].state.value==0){
                        if first{union(&mut l,&local[e.slot],m)?;first=false;}
                        else{intersect(&mut l,&local[e.slot],m)?;}
                    }
                    if first{return Err(Gf2Error::NonIntegral);}
                }
            }
        }
        global[i]=g;local[i]=l;
    }
    Ok(Supports{reachable,global,local})
}

/// Local derivative of the product with respect to one distinct child.
/// A hidden product can be unrepresentable or previously unknown when
/// zeros annihilate it. Recompute that product rather than treating an
/// old None as a proof of overflow after subsequent input decreases.
fn derivative_product(plan:&DeltaPlan,s:&Slot,c:&[Edge],e:Edge,
    m:&mut Meter)->Result<Magnitude,Gf2Error>
{
    let meta=s.state.product.ok_or(Gf2Error::NonIntegral)?;
    let v=plan.slots[e.slot].state.value;
    if meta.zeros==0{
        m.arithmetic()?;
        if v==0||s.state.value%v!=0{return Err(Gf2Error::NonIntegral);}
        return Magnitude::Exact(s.state.value/v)
            .mul(Magnitude::Exact(e.multiplicity as u128),m);
    }
    if meta.zeros!=1||v!=0||e.multiplicity!=1{return Ok(Magnitude::Exact(0));}
    if let Some(p)=meta.nonzero{return Ok(Magnitude::Exact(p));}
    m.edges(c.len())?;
    let mut out=Magnitude::Exact(1);
    for f in c{
        if f.slot==e.slot{continue;}
        let v=plan.slots[f.slot].state.value;
        if v==0{return Err(Gf2Error::NonIntegral);}
        out=out.mul(Magnitude::Exact(v).pow(f.multiplicity,m)?,m)?;
    }
    Ok(out)
}

fn adjoints(plan:&DeltaPlan,root:usize,s:&Supports,m:&mut Meter)
    ->Result<Vec<Magnitude>,Gf2Error>
{
    let mut a=vec![Magnitude::Exact(0);plan.slots.len()];
    a[root]=Magnitude::Exact(1);
    for i in (0..=root).rev(){
        if !s.reachable[i]||a[i].zero(){continue;}
        let parent=a[i];
        let slot=&plan.slots[i];
        let c=children(slot);
        m.edges(c.len())?;
        for &e in c{
            // A globally constant child cannot affect any source
            // derivative; avoid even forming its unused adjoint.
            m.words(s.global[e.slot].len())?;
            if !s.global[e.slot].iter().any(|&v|v!=0){continue;}
            let d=match &slot.op{
                Op::Sum(_)=>Magnitude::Exact(e.multiplicity as u128),
                Op::Product(_)=>derivative_product(plan,slot,c,e,m)?,
                _=>return Err(Gf2Error::NonIntegral),
            };
            let term=parent.mul(d,m)?;
            a[e.slot]=a[e.slot].add(term,m)?;
        }
    }
    Ok(a)
}

impl DeltaPlan{
    /// Exact support and reverse-mode formal gradient of one declared
    /// root. Statements concern the nonnegative polynomial represented
    /// by this prepared view, not other IR nodes or arbitrary SQL.
    /// A formal dependency may require values outside the execution
    /// range to manifest; no universal representability is asserted.
    pub fn sensitivity(&self,root:NodeId,budget:SensitivityBudget)
        ->Result<Sensitivity,Gf2Error>
    {
        let root_slot=*self.index.get(&root).ok_or(Gf2Error::InvalidShape)?;
        if !self.roots.contains(&root_slot){return Err(Gf2Error::InvalidShape);}
        let mut m=Meter{budget,stats:SensitivityStats::default()};
        let s=supports(self,root_slot,&mut m)?;
        let a=adjoints(self,root_slot,&s,&mut m)?;
        m.words(self.inputs.len().checked_mul(2).ok_or(Gf2Error::StateBudget)?)?;
        let inputs=self.inputs.iter().enumerate().map(|(i,&slot)|InputSensitivity{
            input:self.slots[slot].id,global:bit(&s.global[root_slot],i),
            single_input:bit(&s.local[root_slot],i),derivative:a[slot],
        }).collect();
        Ok(Sensitivity{root,value:self.slots[root_slot].state.value,inputs,stats:m.stats})
    }

    /// Build a detached, root-only execution plan. Collapse every
    /// globally constant subgraph and omit identically zero summands.
    /// No locally inactive but globally live input is removed.
    /// The original view and the immutable Session remain unchanged.
    pub fn project_root(&self,root:NodeId,budget:SensitivityBudget)
        ->Result<(DeltaPlan,SensitivityStats),Gf2Error>
    {
        let root_slot=*self.index.get(&root).ok_or(Gf2Error::InvalidShape)?;
        if !self.roots.contains(&root_slot){return Err(Gf2Error::InvalidShape);}
        let mut m=Meter{budget,stats:SensitivityStats::default()};
        // Projection does not need per-input masks or derivatives.
        let flags=projection_flags(self,root_slot,&mut m)?;
        let fixed:Vec<_>=flags.iter().map(|f|!f.dependent).collect();
        let mut seen=BTreeSet::new();
        let mut pending=vec![root_slot];
        while let Some(i)=pending.pop(){
            if !seen.insert(i)||fixed[i]{continue;}
            let op=&self.slots[i].op;
            let c=children(&self.slots[i]);
            m.edges(c.len())?;
            for e in c{
                if matches!(op,Op::Sum(_))&&!flags[e.slot].viable{continue;}
                pending.push(e.slot);
            }
        }
        let mut remap=BTreeMap::new();
        let mut index=BTreeMap::new();
        let mut slots:Vec<Slot>=Vec::with_capacity(seen.len());
        let mut original_edges=0usize;
        for i in seen{
            let old=&self.slots[i];
            let op=if fixed[i]{Op::Fixed}else{
                match &old.op{
                    Op::Input=>Op::Input,
                    Op::Sum(c)|Op::Product(c)=>{
                        m.edges(c.len())?;
                        let sum=matches!(&old.op,Op::Sum(_));
                        let mut edges=Vec::new();
                        for e in c{
                            if sum&&!flags[e.slot].viable{continue;}
                            let slot=*remap.get(&e.slot).ok_or(Gf2Error::NonIntegral)?;
                            edges.push(Edge{slot,multiplicity:e.multiplicity});
                            original_edges=original_edges.checked_add(e.multiplicity)
                                .ok_or(Gf2Error::StateBudget)?;
                        }
                        if sum{Op::Sum(edges)}else{Op::Product(edges)}
                    }
                    Op::Fixed=>return Err(Gf2Error::NonIntegral),
                }
            };
            let slot=slots.len();
            if let Op::Sum(c)|Op::Product(c)=&op{
                for e in c{slots[e.slot].parents.push(Edge{slot,multiplicity:e.multiplicity});}
            }
            let state=if fixed[i]{State::scalar(old.state.value)}else{old.state};
            slots.push(Slot{id:old.id,op,state,parents:Vec::new()});
            remap.insert(i,slot);index.insert(old.id,slot);
        }
        let inputs=self.inputs.iter().filter_map(|i|remap.get(i).copied())
            .filter(|&i|matches!(&slots[i].op,Op::Input)).collect();
        let roots=vec![*remap.get(&root_slot).ok_or(Gf2Error::NonIntegral)?];
        Ok((DeltaPlan{slots,index,roots,inputs,original_edges},m.stats))
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use super::super::{PlanBudget,UpdateBudget};
    use crate::gf2::{ir::{Session,IrBudget},HybridBudget,branch::BranchBudget,
        mobius::MobiusBudget,recursive::RecursiveBudget};
    fn session()->Session{
        Session::with_normalization_budget(IrBudget{
            nodes:100000,dynamic_states:1000,branching:BranchBudget{nodes:1000,intersections:1000},
            hybrid:HybridBudget{states:1000,spectral_products:1000,phase_sums:1000,
                mobius:MobiusBudget{intersections:1000,terms:1000},
                recursive:RecursiveBudget{nodes:1000,interfaces:1000}},
        },0)
    }
    fn leaf(s:&mut Session,n:u128)->NodeId{
        let form=[crate::gf2::dynamic::BitVector::from_indices(1,&[0]).unwrap()];
        s.binary_count(1,&[crate::gf2::dynamic::DynamicWeight{forms:&form,weights:&[0,n]}]).unwrap()
    }
    fn plan()->PlanBudget{PlanBudget{nodes:10000,edges:10000}}
    fn update()->UpdateBudget{UpdateBudget{nodes:10000,edges:10000,arithmetic:100000}}
    fn budget()->SensitivityBudget{SensitivityBudget{
        nodes:10000,edges:100000,mask_words:100000,word_ops:100000,arithmetic:100000}}
    fn input(a:&Sensitivity,id:NodeId)->InputSensitivity{
        *a.inputs.iter().find(|p|p.input==id).unwrap()
    }

    #[test]
    fn reverse_gradient_counts_shared_paths_and_repeated_edges(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let xy=s.product(&[x,y]).unwrap();
        let square=s.product(&[xy,xy]).unwrap();
        let root=s.sum(&[square,xy,x]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        let a=p.sensitivity(root,budget()).unwrap();
        assert_eq!(a.value,44);
        assert_eq!(input(&a,x).derivative,Magnitude::Exact(40));
        assert_eq!(input(&a,y).derivative,Magnitude::Exact(26));
        assert!(a.inputs.iter().all(|i|i.global&&i.single_input));
    }

    #[test]
    fn zero_derivative_is_not_zero_dependence(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let x2=s.product(&[x,x]).unwrap();
        let root=s.product(&[x2,y]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        p.apply(&[(x,0)],update()).unwrap();
        let a=p.sensitivity(root,budget()).unwrap();
        assert_eq!(input(&a,x),InputSensitivity{input:x,global:true,
            single_input:true,derivative:Magnitude::Exact(0)});
        assert_eq!(input(&a,y),InputSensitivity{input:y,global:true,
            single_input:false,derivative:Magnitude::Exact(0)});
        p.apply(&[(y,0)],update()).unwrap();
        let a=p.sensitivity(root,budget()).unwrap();
        assert!(a.inputs.iter().all(|i|i.global&&!i.single_input&&i.derivative.zero()));
    }

    #[test]
    fn zero_children_intersect_the_same_input_support(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let z=leaf(&mut s,4);
        let a=s.sum(&[x,y]).unwrap();let b=s.sum(&[x,z]).unwrap();
        let root=s.product(&[a,b]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        p.apply(&[(x,0),(y,0),(z,0)],update()).unwrap();
        let a=p.sensitivity(root,budget()).unwrap();
        assert!(input(&a,x).single_input);
        assert!(!input(&a,y).single_input&&!input(&a,z).single_input);
        assert!(a.inputs.iter().all(|i|i.derivative.zero()));
    }

    #[test]
    fn derivative_recovers_unknown_hidden_product_after_decreases(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);let z=leaf(&mut s,4);
        let root=s.product(&[x,y,z]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        p.apply(&[(x,0),(y,u128::MAX),(z,2)],update()).unwrap();
        let a=p.sensitivity(root,budget()).unwrap();
        assert_eq!(input(&a,x).derivative,Magnitude::AboveU128);
        assert!(input(&a,x).single_input);
        p.apply(&[(y,5)],update()).unwrap();
        let a=p.sensitivity(root,budget()).unwrap();
        assert_eq!(input(&a,x).derivative,Magnitude::Exact(10));
    }

    #[test]
    fn projection_prunes_permanently_zero_subgraphs_but_keeps_live_zeros(){
        let mut s=session();
        let x=leaf(&mut s,2);let y=leaf(&mut s,3);let z=leaf(&mut s,4);
        // An opaque count leaf with value zero, not a folded Constant(0).
        let form=[crate::gf2::dynamic::BitVector::from_indices(1,&[0]).unwrap()];
        let a=[crate::gf2::dynamic::DynamicWeight{forms:&form,weights:&[1,0]},
            crate::gf2::dynamic::DynamicWeight{forms:&form,weights:&[0,1]}];
        // Use a fixed zero product of nonconstant expressions in the
        // detached view: y is held at zero, and only x/z are input cuts.
        let zero=s.binary_count(1,&a).unwrap();
        // Constant folding may eliminate this particular zero. Instead
        // prepare a fixed opaque affine count with zero value by a
        // union of two proper affine defects.
        use crate::gf2::mobius::AffineSpace;
        let base=AffineSpace::full(1).unwrap();
        let a=AffineSpace::from_equations(1,&[(1,false)]).unwrap().unwrap();
        let b=AffineSpace::from_equations(1,&[(1,true)]).unwrap().unwrap();
        let fixed=s.affine_count(base,vec![a,b]).unwrap();
        assert_eq!(s.evaluate(fixed),Ok(0));
        assert_eq!(s.evaluate(zero),Ok(0));
        let dead=s.product(&[x,fixed]).unwrap();
        let live=s.product(&[y,z]).unwrap();
        let root=s.sum(&[dead,live]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        p.apply(&[(y,0)],update()).unwrap();
        let a=p.sensitivity(root,budget()).unwrap();
        assert!(!input(&a,x).global);
        assert!(input(&a,z).global&&!input(&a,z).single_input);
        let (mut q,_)=p.project_root(root,budget()).unwrap();
        assert!(q.node_count()<p.node_count());
        assert_eq!(q.inputs().map(|(id,_)|id).collect::<Vec<_>>(),vec![y,z]);
        assert_eq!(q.apply(&[(x,9)],update()),Err(Gf2Error::InvalidShape));
        q.apply(&[(y,5),(z,7)],update()).unwrap();
        p.apply(&[(x,9),(y,5),(z,7)],update()).unwrap();
        assert_eq!(q.value(root),p.value(root));
        assert_eq!(q.value(root),Some(35));
    }

    #[test]
    fn budgets_fail_without_mutating_the_prepared_view(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let root=s.product(&[x,y]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        for b in [SensitivityBudget{nodes:1,..budget()},
            SensitivityBudget{edges:0,..budget()},
            SensitivityBudget{mask_words:0,..budget()},
            SensitivityBudget{word_ops:0,..budget()},
            SensitivityBudget{arithmetic:0,..budget()}]{
            assert_eq!(p.sensitivity(root,b),Err(Gf2Error::StateBudget));
        }
        assert_eq!(p.value(root),Some(6));
    }

    #[test]
    fn projection_needs_no_input_masks_or_derivative_arithmetic(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let root=s.product(&[x,y]).unwrap();
        let other=s.sum(&[x,y]).unwrap();
        let p=s.prepare_delta(&[root,other],&[x,y],plan()).unwrap();
        let (mut q,stats)=p.project_root(root,SensitivityBudget{
            mask_words:0,word_ops:0,arithmetic:0,..budget()}).unwrap();
        assert_eq!(stats.mask_words,0);
        assert_eq!(q.value(other),None);
        q.apply(&[(x,5)],update()).unwrap();
        assert_eq!(q.value(root),Some(15));
        assert_eq!(p.value(root),Some(6));
    }

    #[test]
    fn packed_masks_cover_multiple_words_and_exclude_other_roots(){
        let mut s=session();
        let ids:Vec<_>=(1..=70u128).map(|v|leaf(&mut s,v)).collect();
        let root=s.sum(&ids[..65]).unwrap();
        let other=s.sum(&ids[65..]).unwrap();
        let p=s.prepare_delta(&[root,other],&ids,plan()).unwrap();
        let a=p.sensitivity(root,budget()).unwrap();
        assert_eq!(a.value,2145);
        for (i,item) in a.inputs.iter().enumerate(){
            assert_eq!(item.global,i<65);
            assert_eq!(item.single_input,i<65);
            assert_eq!(item.derivative,Magnitude::Exact(u128::from(i<65)));
        }
        let (q,_)=p.project_root(root,budget()).unwrap();
        assert_eq!(q.inputs().count(),65);
        assert_eq!(q.value(root),Some(2145));
    }
}
