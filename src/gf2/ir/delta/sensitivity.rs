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

/// Separate limits for the truncated Taylor algebra. No full symbolic
/// polynomial is expanded. All requested exponents are bounded by the
/// rectangular coefficient table; the product of (order+1) is charged
/// before allocating any table. Limits apply cumulatively to both
/// evaluation points, except the peak coefficient-cell allowance.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct HigherOrderBudget{
    pub nodes:usize,
    pub edges:usize,
    pub coefficient_cells:usize,
    pub candidate_pairs:usize,
    pub index_ops:usize,
    pub arithmetic:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct HigherOrderStats{
    pub nodes:usize,
    pub edges:usize,
    pub coefficient_cells:usize,
    pub candidate_pairs:usize,
    pub index_ops:usize,
    pub arithmetic:usize,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct HigherOrderSensitivity{
    pub root:NodeId,
    /// Multi-index in the caller's requested variable order.
    pub orders:Vec<(NodeId,usize)>,
    /// Coefficient of the requested monomial in F(current + t).
    pub coefficient:Magnitude,
    /// coefficient * product of the requested factorials.
    pub derivative:Magnitude,
    /// The mixed derivative polynomial is not identically zero.
    /// Positivity makes evaluation at the all-ones input decisive.
    pub global:bool,
    pub stats:HigherOrderStats,
}

struct JetLayout{
    radices:Vec<usize>,
    strides:Vec<usize>,
    cells:usize,
}
impl JetLayout{
    fn new(orders:&[(NodeId,usize)],limit:usize)->Result<Self,Gf2Error>{
        if orders.is_empty(){return Err(Gf2Error::InvalidShape);}
        let mut radices=Vec::new();
        let mut strides=Vec::new();
        let mut cells=1usize;
        for &(_,order) in orders{
            if order==0{return Err(Gf2Error::InvalidShape);}
            let radix=order.checked_add(1).ok_or(Gf2Error::StateBudget)?;
            strides.push(cells);
            cells=cells.checked_mul(radix).ok_or(Gf2Error::StateBudget)?;
            if cells>limit{return Err(Gf2Error::StateBudget);}
            radices.push(radix);
        }
        Ok(Self{radices,strides,cells})
    }
    fn scalar(&self,value:Magnitude)->Vec<Magnitude>{
        let mut jet=vec![Magnitude::Exact(0);self.cells];
        jet[0]=value;jet
    }
    fn combined(&self,a:usize,b:usize,m:&mut JetMeter)->Result<Option<usize>,Gf2Error>{
        for (&radix,&stride) in self.radices.iter().zip(&self.strides){
            m.index(1)?;
            let x=(a/stride)%radix;
            let y=(b/stride)%radix;
            // Do not permit a carry between Taylor variables.
            if x>=radix-y{return Ok(None);}
        }
        let i=a.checked_add(b).ok_or(Gf2Error::NonIntegral)?;
        if i>=self.cells{return Err(Gf2Error::NonIntegral);}
        Ok(Some(i))
    }
}
struct JetMeter{
    arithmetic:Meter,
    budget:HigherOrderBudget,
    pairs:usize,
    index_ops:usize,
    cells:usize,
}
impl JetMeter{
    fn new(budget:HigherOrderBudget)->Self{
        Self{arithmetic:Meter{budget:SensitivityBudget{nodes:budget.nodes,
            edges:budget.edges,mask_words:0,word_ops:0,arithmetic:budget.arithmetic},
            stats:SensitivityStats::default()},budget,pairs:0,index_ops:0,cells:0}
    }
    fn pairs(&mut self,n:usize)->Result<(),Gf2Error>{
        Meter::add(&mut self.pairs,n,self.budget.candidate_pairs)
    }
    fn index(&mut self,n:usize)->Result<(),Gf2Error>{
        Meter::add(&mut self.index_ops,n,self.budget.index_ops)
    }
    fn stats(&self)->HigherOrderStats{
        HigherOrderStats{nodes:self.arithmetic.stats.nodes,edges:self.arithmetic.stats.edges,
            coefficient_cells:self.cells,candidate_pairs:self.pairs,index_ops:self.index_ops,
            arithmetic:self.arithmetic.stats.arithmetic}
    }
}
type Jet=Vec<Magnitude>;

fn jet_mul(a:&Jet,b:&Jet,layout:&JetLayout,m:&mut JetMeter)->Result<Jet,Gf2Error>{
    let mut out=layout.scalar(Magnitude::Exact(0));
    // Charge outer scans even if the entire first jet is zero. Charge
    // every inner candidate, including those rejected by truncation.
    m.index(layout.cells)?;
    for (i,&x) in a.iter().enumerate(){
        if x.zero(){continue;}
        m.pairs(b.len())?;
        for (j,&y) in b.iter().enumerate(){
            if y.zero(){continue;}
            if let Some(k)=layout.combined(i,j,m)?{
                let term=x.mul(y,&mut m.arithmetic)?;
                out[k]=out[k].add(term,&mut m.arithmetic)?;
            }
        }
    }
    Ok(out)
}

fn jet_pow(jet:&Jet,mut order:usize,layout:&JetLayout,m:&mut JetMeter)
    ->Result<Jet,Gf2Error>
{
    if order==1{m.index(layout.cells)?;return Ok(jet.clone());}
    let mut out=layout.scalar(Magnitude::Exact(1));
    let mut base=jet.clone();
    m.index(layout.cells)?;
    while order!=0{
        if order&1!=0{out=jet_mul(&out,&base,layout,m)?;}
        order>>=1;
        if order!=0{base=jet_mul(&base,&base,layout,m)?;}
    }
    Ok(out)
}

/// Evaluate F(point+t) modulo t_i^(order_i+1). The positive coefficient
/// semiring distinguishes exact zero from values above u128::MAX.
/// Thus a large intermediate can be annihilated by a later zero
/// without being mistaken for an exact finite coefficient.
fn evaluate_jet(plan:&DeltaPlan,root:usize,reachable:&[bool],
    positions:&BTreeMap<usize,usize>,layout:&JetLayout,ones:bool,m:&mut JetMeter)
    ->Result<Magnitude,Gf2Error>
{
    let mut values:Vec<Option<Jet>>=(0..plan.slots.len()).map(|_|None).collect();
    for (i,slot) in plan.slots.iter().enumerate(){
        if !reachable[i]{continue;}
        m.index(layout.cells)?;
        let jet=match &slot.op{
            Op::Input=>{
                let mut jet=layout.scalar(Magnitude::Exact(if ones{1}else{slot.state.value}));
                if let Some(&j)=positions.get(&i){jet[layout.strides[j]]=Magnitude::Exact(1);}
                jet
            }
            Op::Fixed=>layout.scalar(Magnitude::Exact(slot.state.value)),
            Op::Sum(edges)=>{
                m.arithmetic.edges(edges.len())?;
                let mut jet=layout.scalar(Magnitude::Exact(0));
                for e in edges{
                    let child=values[e.slot].as_ref().ok_or(Gf2Error::NonIntegral)?;
                    for (dst,&v) in jet.iter_mut().zip(child){
                        if v.zero(){m.index(1)?;continue;}
                        let term=v.mul(Magnitude::Exact(e.multiplicity as u128),&mut m.arithmetic)?;
                        *dst=dst.add(term,&mut m.arithmetic)?;
                    }
                }
                jet
            }
            Op::Product(edges)=>{
                m.arithmetic.edges(edges.len())?;
                let mut jet=layout.scalar(Magnitude::Exact(1));
                for e in edges{
                    let child=values[e.slot].as_ref().ok_or(Gf2Error::NonIntegral)?;
                    let power=jet_pow(child,e.multiplicity,layout,m)?;
                    jet=jet_mul(&jet,&power,layout,m)?;
                }
                jet
            }
        };
        if !ones&&jet[0]!=Magnitude::Exact(slot.state.value){
            return Err(Gf2Error::NonIntegral);
        }
        values[i]=Some(jet);
    }
    values[root].as_ref().and_then(|v|v.last()).copied().ok_or(Gf2Error::NonIntegral)
}

impl DeltaPlan{
    /// Exact mixed partial of arbitrary requested positive orders
    /// subject to the supplied rectangular jet budget. Repeated
    /// variables must be supplied as one (input,order) entry. Fixed
    /// leaves are not differentiated. This analysis never changes the
    /// prepared view, even when its arithmetic or storage budget fails.
    pub fn higher_order(&self,root:NodeId,orders:&[(NodeId,usize)],budget:HigherOrderBudget)
        ->Result<HigherOrderSensitivity,Gf2Error>
    {
        let root_slot=*self.index.get(&root).ok_or(Gf2Error::InvalidShape)?;
        if !self.roots.contains(&root_slot){return Err(Gf2Error::InvalidShape);}
        if self.slots.len()>budget.nodes||orders.len()>self.inputs.len(){
            return Err(Gf2Error::StateBudget);
        }
        let mut positions=BTreeMap::new();
        for (j,&(id,order)) in orders.iter().enumerate(){
            let slot=*self.index.get(&id).ok_or(Gf2Error::InvalidShape)?;
            if order==0||!matches!(&self.slots[slot].op,Op::Input)
                ||positions.insert(slot,j).is_some(){return Err(Gf2Error::InvalidShape);}
        }
        let layout=JetLayout::new(orders,budget.coefficient_cells)?;
        let mut m=JetMeter::new(budget);
        let reachable=reachable(self,root_slot,&mut m.arithmetic)?;
        // Stored jets plus six full scratch jets for multiplication,
        // exponentiation and construction. Metadata is excluded.
        let cells=reachable.iter().filter(|&&b|b).count().checked_add(6)
            .and_then(|n|n.checked_mul(layout.cells)).ok_or(Gf2Error::StateBudget)?;
        if cells>budget.coefficient_cells{return Err(Gf2Error::StateBudget);}
        m.cells=cells;
        let coefficient=evaluate_jet(self,root_slot,&reachable,&positions,&layout,false,&mut m)?;
        let global=if coefficient.zero(){
            !evaluate_jet(self,root_slot,&reachable,&positions,&layout,true,&mut m)?.zero()
        }else{true};
        let mut derivative=coefficient;
        if !derivative.zero(){
            for &(_,order) in orders{
                for k in 2..=order{
                    derivative=derivative.mul(Magnitude::Exact(k as u128),&mut m.arithmetic)?;
                    // Once positive overflow is established, further
                    // positive factors cannot restore representability.
                    if derivative==Magnitude::AboveU128{break;}
                }
            }
        }
        Ok(HigherOrderSensitivity{root,orders:orders.to_vec(),coefficient,derivative,global,stats:m.stats()})
    }
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct InteractionGroups{
    pub root:NodeId,
    /// Exact connected components of the graph with edge (x,y) iff
    /// x != y and the mixed partial d_x d_y F is not identically zero.
    /// Isolated but globally live inputs are retained as singleton groups.
    pub groups:Vec<Vec<NodeId>>,
    pub inactive_inputs:Vec<NodeId>,
    pub stats:SensitivityStats,
}

struct Components{parent:Vec<usize>,size:Vec<usize>}
impl Components{
    fn new(n:usize)->Self{Self{parent:(0..n).collect(),size:vec![1;n]}}
    fn root(&mut self,mut x:usize,m:&mut Meter)->Result<usize,Gf2Error>{
        loop{
            m.words(1)?;
            let p=self.parent[x];
            if p==x{return Ok(x);}
            self.parent[x]=self.parent[p];
            x=self.parent[x];
        }
    }
    fn merge(&mut self,a:usize,b:usize,m:&mut Meter)->Result<(),Gf2Error>{
        let mut a=self.root(a,m)?;let mut b=self.root(b,m)?;
        if a==b{return Ok(());}
        if self.size[a]<self.size[b]{std::mem::swap(&mut a,&mut b);}
        self.parent[b]=a;
        self.size[a]=self.size[a].checked_add(self.size[b]).ok_or(Gf2Error::StateBudget)?;
        Ok(())
    }
}

impl DeltaPlan{
    /// Discover additive interaction components without enumerating
    /// input pairs. At every live product with at least two dependent
    /// factor occurrences, the cross-factor interaction graph connects
    /// the union of their supports. Repeated factors count as multiple
    /// occurrences. Sums introduce no new cross-factor interactions.
    ///
    /// The resulting partition is the finest additive partition of the
    /// nonconstant input support, not a factorization of arbitrary SQL
    /// or a claim that the original execution graph has been split.
    pub fn interaction_groups(&self,root:NodeId,budget:SensitivityBudget)
        ->Result<InteractionGroups,Gf2Error>
    {
        let root_slot=*self.index.get(&root).ok_or(Gf2Error::InvalidShape)?;
        if !self.roots.contains(&root_slot){return Err(Gf2Error::InvalidShape);}
        let mut m=Meter{budget,stats:SensitivityStats::default()};
        let s=supports(self,root_slot,&mut m)?;
        self.groups_from_support(root,root_slot,&s,&mut m)
    }

    fn groups_from_support(&self,root:NodeId,root_slot:usize,s:&Supports,m:&mut Meter)
        ->Result<InteractionGroups,Gf2Error>
    {
        let mut components=Components::new(self.inputs.len());
        let mut live=vec![false;self.slots.len()];
        live[root_slot]=true;
        for i in (0..=root_slot).rev(){
            if !live[i]{continue;}
            m.words(s.global[i].len())?;
            if !s.global[i].iter().any(|&v|v!=0){continue;}
            let slot=&self.slots[i];
            let children=children(slot);
            m.edges(children.len())?;
            let mut occurrences=0usize;
            for e in children{
                m.words(s.global[e.slot].len())?;
                if !s.global[e.slot].iter().any(|&v|v!=0){continue;}
                live[e.slot]=true;
                occurrences=occurrences.saturating_add(e.multiplicity);
            }
            if !matches!(&slot.op,Op::Product(_))||occurrences<2{continue;}
            // Every variable belongs to at least one of the dependent
            // factors. With two such occurrences, cross edges connect
            // the union, even if the occurrences share variables.
            let mut anchor=None;
            for (w,&bits) in s.global[i].iter().enumerate(){
                m.words(1)?;
                let mut bits=bits;
                while bits!=0{
                    m.words(1)?;
                    let j=w*64+bits.trailing_zeros() as usize;
                    bits&=bits-1;
                    if j>=self.inputs.len(){return Err(Gf2Error::NonIntegral);}
                    if let Some(a)=anchor{components.merge(a,j,m)?;}
                    else{anchor=Some(j);}
                }
            }
        }
        let mut groups=BTreeMap::<usize,Vec<NodeId>>::new();
        let mut inactive_inputs=Vec::new();
        for (j,&slot) in self.inputs.iter().enumerate(){
            m.words(1)?;
            let id=self.slots[slot].id;
            if bit(&s.global[root_slot],j){
                groups.entry(components.root(j,m)?).or_default().push(id);
            }else{inactive_inputs.push(id);}
        }
        let mut groups:Vec<_>=groups.into_values().collect();
        for g in &mut groups{g.sort_unstable();}
        groups.sort();
        inactive_inputs.sort_unstable();
        Ok(InteractionGroups{root,groups,inactive_inputs,stats:m.stats})
    }
}


/// Retained storage is capped across ALL independent plans, including
/// copied fixed leaves and repeated dependency edges. Analysis budgets
/// are shared with the interaction-partition pass.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct DecompositionBudget{
    pub analysis:SensitivityBudget,
    pub retained_nodes:usize,
    pub retained_edges:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct DecompositionStats{
    pub analysis:SensitivityStats,
    pub groups:usize,
    pub retained_nodes:usize,
    pub retained_edges:usize,
    pub frontier_terms:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct DecompositionUpdateStats{
    pub update:super::UpdateStats,
    pub visited_groups:usize,
    pub changed_groups:usize,
    pub reused_groups:usize,
    pub inactive_edits:usize,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
enum Owner{Constant,Single(usize),Mixed,Outside}

fn owners(plan:&DeltaPlan,s:&Supports,groups:&[Vec<NodeId>],m:&mut Meter)
    ->Result<Vec<Owner>,Gf2Error>
{
    let mut group_by_id=BTreeMap::new();
    for (g,ids) in groups.iter().enumerate(){
        for &id in ids{
            m.words(1)?;
            if group_by_id.insert(id,g).is_some(){return Err(Gf2Error::NonIntegral);}
        }
    }
    let input_groups:Vec<_>=plan.inputs.iter().map(|&i|
        group_by_id.get(&plan.slots[i].id).copied()).collect();
    let mut out=vec![Owner::Constant;plan.slots.len()];
    for (i,mask) in s.global.iter().enumerate(){
        if !s.reachable[i]{continue;}
        let mut owner=Owner::Constant;
        for (w,&bits) in mask.iter().enumerate(){
            m.words(1)?;
            let mut bits=bits;
            while bits!=0{
                m.words(1)?;
                let j=w*64+bits.trailing_zeros() as usize;
                bits&=bits-1;
                let g=*input_groups.get(j).ok_or(Gf2Error::NonIntegral)?;
                owner=match (owner,g){
                    (Owner::Outside,_)|(_,None)=>Owner::Outside,
                    (Owner::Constant,Some(g))=>Owner::Single(g),
                    (Owner::Single(a),Some(b)) if a==b=>Owner::Single(a),
                    _=>Owner::Mixed,
                };
            }
        }
        out[i]=owner;
    }
    Ok(out)
}

type Frontier=Vec<(usize,Magnitude)>;

/// Expand only additive boundaries crossing group ownership. A mixed
/// product necessarily has exactly one dependent factor occurrence:
/// otherwise the partition would have joined all its variables. Its
/// other factors are fixed nonnegative scalars. Accumulate shared paths
/// once in reverse topological order instead of expanding monomials.
fn additive_frontiers(plan:&DeltaPlan,root:usize,owners:&[Owner],groups:usize,m:&mut Meter)
    ->Result<(u128,Vec<Frontier>),Gf2Error>
{
    let mut weights=vec![Magnitude::Exact(0);plan.slots.len()];
    weights[root]=Magnitude::Exact(1);
    let mut constant=Magnitude::Exact(0);
    let mut terms=vec![Frontier::new();groups];
    for i in (0..=root).rev(){
        m.words(1)?;
        let w=weights[i];
        if w.zero(){continue;}
        let slot=&plan.slots[i];
        match owners[i]{
            Owner::Constant=>{
                let term=w.mul(Magnitude::Exact(slot.state.value),m)?;
                constant=constant.add(term,m)?;
            }
            Owner::Single(g)=>terms[g].push((i,w)),
            Owner::Outside=>return Err(Gf2Error::NonIntegral),
            Owner::Mixed=>match &slot.op{
                Op::Sum(c)=>{
                    m.edges(c.len())?;
                    for e in c{
                        let scaled=w.mul(Magnitude::Exact(e.multiplicity as u128),m)?;
                        weights[e.slot]=weights[e.slot].add(scaled,m)?;
                    }
                }
                Op::Product(c)=>{
                    m.edges(c.len())?;
                    let mut dependent=None;
                    let mut scalar=w;
                    for e in c{
                        if owners[e.slot]==Owner::Constant{
                            let p=Magnitude::Exact(plan.slots[e.slot].state.value)
                                .pow(e.multiplicity,m)?;
                            scalar=scalar.mul(p,m)?;
                        }else{
                            if e.multiplicity!=1||dependent.replace(e.slot).is_some(){
                                return Err(Gf2Error::NonIntegral);
                            }
                        }
                    }
                    let child=dependent.ok_or(Gf2Error::NonIntegral)?;
                    if owners[child]!=Owner::Mixed{return Err(Gf2Error::NonIntegral);}
                    weights[child]=weights[child].add(scalar,m)?;
                }
                _=>return Err(Gf2Error::NonIntegral),
            },
        }
    }
    for t in &mut terms{t.sort_by_key(|&(i,_)|i);}
    match constant{
        Magnitude::Exact(v)=>Ok((v,terms)),
        Magnitude::AboveU128=>Err(Gf2Error::Overflow),
    }
}

struct GroupPlan{
    inputs:Vec<NodeId>,
    plan:DeltaPlan,
    terms:Frontier,
    value:u128,
}

fn keep_edge(plan:&DeltaPlan,owners:&[Owner],sum:bool,e:&Edge)->bool{
    !(sum&&owners[e.slot]==Owner::Constant&&plan.slots[e.slot].state.value==0)
}

fn copy_group(plan:&DeltaPlan,owners:&[Owner],g:usize,ids:&[NodeId],terms:&Frontier,
    budget:DecompositionBudget,stats:&mut DecompositionStats,m:&mut Meter)
    ->Result<GroupPlan,Gf2Error>
{
    if terms.is_empty(){return Err(Gf2Error::NonIntegral);}
    let mut seen=BTreeSet::new();
    let mut pending:Vec<_>=terms.iter().map(|&(i,_)|i).collect();
    let mut original_edges=0usize;
    while let Some(i)=pending.pop(){
        if !seen.insert(i){continue;}
        Meter::add(&mut stats.retained_nodes,1,budget.retained_nodes)?;
        match owners[i]{
            Owner::Constant=>continue,
            Owner::Single(owner) if owner==g=>{},
            _=>return Err(Gf2Error::NonIntegral),
        }
        let op=&plan.slots[i].op;
        let c=children(&plan.slots[i]);
        let sum=matches!(op,Op::Sum(_));
        m.edges(c.len())?;
        for e in c{
            if !keep_edge(plan,owners,sum,e){continue;}
            Meter::add(&mut stats.retained_edges,e.multiplicity,budget.retained_edges)?;
            original_edges=original_edges.checked_add(e.multiplicity).ok_or(Gf2Error::StateBudget)?;
            pending.push(e.slot);
        }
    }
    let mut remap=BTreeMap::new();
    let mut index=BTreeMap::new();
    let mut slots:Vec<Slot>=Vec::with_capacity(seen.len());
    let mut inputs=Vec::new();
    for i in seen{
        let old=&plan.slots[i];
        let op=if owners[i]==Owner::Constant{Op::Fixed}else{
            match &old.op{
                Op::Input=>Op::Input,
                Op::Sum(c)|Op::Product(c)=>{
                    let sum=matches!(&old.op,Op::Sum(_));
                    m.edges(c.len())?;
                    let mut edges=Vec::new();
                    for e in c{
                        if !keep_edge(plan,owners,sum,e){continue;}
                        let slot=*remap.get(&e.slot).ok_or(Gf2Error::NonIntegral)?;
                        edges.push(Edge{slot,multiplicity:e.multiplicity});
                    }
                    if sum{Op::Sum(edges)}else{Op::Product(edges)}
                }
                Op::Fixed=>return Err(Gf2Error::NonIntegral),
            }
        };
        let slot=slots.len();
        if matches!(&op,Op::Input){inputs.push(slot);}
        if let Op::Sum(c)|Op::Product(c)=&op{
            for e in c{slots[e.slot].parents.push(Edge{slot,multiplicity:e.multiplicity});}
        }
        let state=if owners[i]==Owner::Constant{State::scalar(old.state.value)}else{old.state};
        slots.push(Slot{id:old.id,op,state,parents:Vec::new()});
        remap.insert(i,slot);index.insert(old.id,slot);
    }
    if inputs.iter().map(|&i|slots[i].id).ne(ids.iter().copied()){
        return Err(Gf2Error::NonIntegral);
    }
    let local:Frontier=terms.iter().map(|&(i,w)|
        Ok((*remap.get(&i).ok_or(Gf2Error::NonIntegral)?,w))).collect::<Result<_,Gf2Error>>()?;
    let mut value=Magnitude::Exact(0);
    for &(i,w) in &local{
        let term=w.mul(Magnitude::Exact(slots[i].state.value),m)?;
        value=value.add(term,m)?;
    }
    let value=match value{Magnitude::Exact(v)=>v,Magnitude::AboveU128=>return Err(Gf2Error::Overflow)};
    let roots=local.iter().map(|&(i,_)|i).collect();
    stats.frontier_terms=stats.frontier_terms.checked_add(local.len()).ok_or(Gf2Error::StateBudget)?;
    Ok(GroupPlan{inputs:ids.to_vec(),plan:DeltaPlan{slots,index,roots,inputs,original_edges},
        terms:local,value})
}

/// Exact root polynomial F = constant + sum_g F_g. Each group owns
/// disjoint mutable inputs. Fixed coefficients may be shared or copied,
/// with all copies charged at preparation. Mixed additive nodes are
/// absent from the mutable plans. This is a root-only polynomial
/// execution view: discarded intermediate overflow constraints need
/// not match the original graph's execution limits.
pub struct DecomposedPlan{
    root:NodeId,
    constant:u128,
    value:u128,
    groups:Vec<GroupPlan>,
    input_group:BTreeMap<NodeId,usize>,
    inactive:BTreeMap<NodeId,u128>,
}

impl DeltaPlan{
    /// Construct independent executable plans from the exact mixed
    /// derivative partition. The original plan is never modified.
    pub fn decompose_additive(&self,root:NodeId,budget:DecompositionBudget)
        ->Result<(DecomposedPlan,DecompositionStats),Gf2Error>
    {
        let root_slot=*self.index.get(&root).ok_or(Gf2Error::InvalidShape)?;
        if !self.roots.contains(&root_slot){return Err(Gf2Error::InvalidShape);}
        let mut m=Meter{budget:budget.analysis,stats:SensitivityStats::default()};
        let s=supports(self,root_slot,&mut m)?;
        let partition=self.groups_from_support(root,root_slot,&s,&mut m)?;
        let ownership=owners(self,&s,&partition.groups,&mut m)?;
        let (constant,terms)=additive_frontiers(self,root_slot,&ownership,partition.groups.len(),&mut m)?;
        // Full support masks are no longer needed during retained-plan
        // construction. Do not retain them in the executable result.
        drop(s);
        let mut stats=DecompositionStats{groups:partition.groups.len(),..Default::default()};
        let mut groups=Vec::with_capacity(partition.groups.len());
        let mut input_group=BTreeMap::new();
        let mut value=Magnitude::Exact(constant);
        for (g,(ids,terms)) in partition.groups.iter().zip(&terms).enumerate(){
            let group=copy_group(self,&ownership,g,ids,terms,budget,&mut stats,&mut m)?;
            for &id in ids{input_group.insert(id,g);}
            value=value.add(Magnitude::Exact(group.value),&mut m)?;
            groups.push(group);
        }
        let value=match value{Magnitude::Exact(v)=>v,Magnitude::AboveU128=>return Err(Gf2Error::Overflow)};
        if value!=self.slots[root_slot].state.value{return Err(Gf2Error::NonIntegral);}
        let inactive=partition.inactive_inputs.into_iter().map(|id|
            Ok((id,self.value(id).ok_or(Gf2Error::NonIntegral)?))).collect::<Result<_,Gf2Error>>()?;
        stats.analysis=m.stats;
        Ok((DecomposedPlan{root,constant,value,groups,input_group,inactive},stats))
    }
}

type Journal=BTreeMap<usize,State>;

/// Run the original exact delta rules against an immutable group plan.
/// Return only changed states, not a clone of the entire graph. The
/// caller commits all groups together after the aggregate is checked.
fn preview_plan(plan:&DeltaPlan,edits:&[(NodeId,u128)],m:&mut super::Meter)
    ->Result<Journal,Gf2Error>
{
    let mut journal=Journal::new();
    let mut dirty=BTreeMap::<usize,Vec<Edge>>::new();
    for &(id,value) in edits{
        let i=*plan.index.get(&id).ok_or(Gf2Error::NonIntegral)?;
        if !matches!(&plan.slots[i].op,Op::Input){return Err(Gf2Error::NonIntegral);}
        m.node()?;
        if plan.slots[i].state.value==value{continue;}
        journal.insert(i,State::scalar(value));
        m.stats.changed_inputs+=1;
        m.stats.changed_nodes+=1;
        plan.notify(i,&mut dirty,m)?;
    }
    while let Some((i,changes))=dirty.pop_first(){
        m.node()?;
        m.edges(changes.len())?;
        let old=plan.slots[i].state;
        let next=match &plan.slots[i].op{
            Op::Sum(_)=>plan.sum_delta(old.value,&changes,&journal,m)?,
            Op::Product(c)=>plan.product_delta(old.product.ok_or(Gf2Error::NonIntegral)?,
                c,&changes,&journal,m)?,
            _=>return Err(Gf2Error::NonIntegral),
        };
        if next!=old{journal.insert(i,next);}
        if next.value!=old.value{
            m.stats.changed_nodes+=1;
            plan.notify(i,&mut dirty,m)?;
        }else{m.stats.cutoff_nodes+=1;}
    }
    Ok(journal)
}

fn preview_group(group:&GroupPlan,edits:&[(NodeId,u128)],m:&mut super::Meter)
    ->Result<(Journal,u128),Gf2Error>
{
    let plan=&group.plan;
    let journal=preview_plan(plan,edits,m)?;
    if journal.is_empty(){return Ok((journal,group.value));}
    let mut value=0u128;
    m.edges(group.terms.len())?;
    for &(slot,weight) in &group.terms{
        let v=plan.current(slot,&journal);
        if v==0{continue;}
        let w=match weight{Magnitude::Exact(w)=>w,Magnitude::AboveU128=>return Err(Gf2Error::Overflow)};
        let term=super::mul(v,w,m)?;
        value=super::add(value,term,m)?;
    }
    Ok((journal,value))
}

impl DecomposedPlan{
    pub fn root(&self)->NodeId{self.root}
    pub fn value(&self)->u128{self.value}
    pub fn constant(&self)->u128{self.constant}
    pub fn groups(&self)->impl Iterator<Item=(&[NodeId],u128)>+'_{
        self.groups.iter().map(|g|(g.inputs.as_slice(),g.value))
    }
    pub fn input_value(&self,id:NodeId)->Option<u128>{
        if let Some(&g)=self.input_group.get(&id){self.groups[g].plan.value(id)}
        else{self.inactive.get(&id).copied()}
    }

    /// One shared node/edge/arithmetic budget across changed groups
    /// and final aggregation. Unchanged groups need no graph traversal.
    /// Globally inactive input edits retain their assigned value but
    /// require no mathematical transfer. All edits are atomic, including
    /// product metadata and the aggregate root.
    pub fn apply(&mut self,edits:&[(NodeId,u128)],budget:super::UpdateBudget)
        ->Result<DecompositionUpdateStats,Gf2Error>
    {
        let mut m=super::Meter{budget,stats:super::UpdateStats::default()};
        let (grouped,inactive)=self.stage_edits(edits,&mut m)?;
        let mut pending=Vec::with_capacity(grouped.len());
        for (g,edits) in grouped{
            let (journal,value)=preview_group(&self.groups[g],&edits,&mut m)?;
            pending.push((g,journal,value));
        }
        self.commit_groups(pending,inactive,&mut m)
    }

    fn stage_edits(&self,edits:&[(NodeId,u128)],m:&mut super::Meter)
        ->Result<(BTreeMap<usize,Vec<(NodeId,u128)>>,Vec<(NodeId,u128)>),Gf2Error>
    {
        if edits.len()>m.budget.nodes.saturating_sub(m.stats.visited_nodes){
            return Err(Gf2Error::StateBudget);
        }
        let mut seen=BTreeSet::new();
        let mut grouped=BTreeMap::<usize,Vec<(NodeId,u128)>>::new();
        let mut inactive=Vec::new();
        for &(id,value) in edits{
            if !seen.insert(id){return Err(Gf2Error::InvalidShape);}
            if let Some(&g)=self.input_group.get(&id){
                grouped.entry(g).or_default().push((id,value));
            }else if let Some(&old)=self.inactive.get(&id){
                m.node()?;
                if old!=value{inactive.push((id,value));m.stats.changed_inputs+=1;}
            }else{return Err(Gf2Error::InvalidShape);}
        }
        Ok((grouped,inactive))
    }

    fn commit_groups(&mut self,pending:Vec<(usize,Journal,u128)>,inactive:Vec<(NodeId,u128)>,
        m:&mut super::Meter)->Result<DecompositionUpdateStats,Gf2Error>
    {
        let mut stats=DecompositionUpdateStats{visited_groups:pending.len(),
            reused_groups:self.groups.len()-pending.len(),inactive_edits:inactive.len(),
            changed_groups:pending.iter().filter(|(g,_,new)|*new!=self.groups[*g].value).count(),
            ..Default::default()};
        let mut value=self.value;
        // Remove all changed old group contributions before adding
        // the new ones. A simultaneous rise/fall cannot overflow just
        // because the groups happened to be processed in this order.
        for (g,_,new) in &pending{
            if *new!=self.groups[*g].value{value=super::sub(value,self.groups[*g].value,m)?;}
        }
        for (g,_,new) in &pending{
            if *new!=self.groups[*g].value{value=super::add(value,*new,m)?;}
        }
        for (g,journal,new) in pending{
            let group=&mut self.groups[g];
            for (i,state) in journal{group.plan.slots[i].state=state;}
            group.value=new;
        }
        for (id,new) in inactive{self.inactive.insert(id,new);}
        self.value=value;
        stats.update=m.stats;
        Ok(stats)
    }
}



/// Opt-in parallel execution of independent additive group updates.
/// The scheduler's state allowance counts reserved node visits, not
/// the smaller number of actual visits. The two storage caps count
/// logical payload only, not allocator overhead, maps' spare capacity,
/// thread stacks, immutable graphs or the caller's edit slice.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ParallelDeltaPolicy{
    pub execution:crate::gf2::parallel::ParallelBudget,
    /// All returned journals remain live until the root is checked.
    pub retained_journal_words:usize,
    pub minimum_groups:usize,
    pub minimum_reserved_nodes:usize,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ParallelDeltaStats{
    pub update:DecompositionUpdateStats,
    pub scheduling:crate::gf2::parallel::ParallelStats,
    pub reserved:super::UpdateBudget,
    pub reserved_journal_words:usize,
}

fn payload_words<T>()->usize{
    let bytes=std::mem::size_of::<T>();
    bytes/8+usize::from(bytes%8!=0)
}

fn add_budget(a:&mut super::UpdateBudget,b:super::UpdateBudget)->Option<()>{
    a.nodes=a.nodes.checked_add(b.nodes)?;
    a.edges=a.edges.checked_add(b.edges)?;
    a.arithmetic=a.arithmetic.checked_add(b.arithmetic)?;
    Some(())
}
fn fits_budget(a:super::UpdateBudget,b:super::UpdateBudget)->bool{
    a.nodes<=b.nodes&&a.edges<=b.edges&&a.arithmetic<=b.arithmetic
}

/// Bound one complete group transaction. Each operator is visited
/// at most once in topological order, with at most one notification
/// per grouped edge. Use multiplicity-inclusive original_edges as a
/// conservative upper bound for grouped edges. At most five passes
/// over edges cover notifications, incoming changes, both optional
/// planning scans, and a rebuild. A binary power uses fewer than
/// 2*usize::BITS multiplications. Three powers per edge cover old
/// removal, insertion and possible recovery; extra scalar arithmetic
/// covers division, weighting and accumulation. Frontier aggregation
/// contributes at most two operations per term.
fn group_reservation(group:&GroupPlan)->Option<super::UpdateBudget>{
    let nodes=group.plan.node_count();
    let edges=group.plan.edge_count();
    let terms=group.terms.len();
    Some(super::UpdateBudget{
        nodes,
        edges:edges.checked_mul(5)?.checked_add(terms)?,
        arithmetic:edges.checked_mul(6*usize::BITS as usize+16)?
            .checked_add(terms.checked_mul(2)?)?,
    })
}

/// Combine counters using checked additions, preserving the global
/// mathematical budget. Non-budget counters are bounded by visits
/// in each worker but are checked as well.
fn merge_worker_stats(m:&mut super::Meter,s:super::UpdateStats)->Result<(),Gf2Error>{
    let v=&mut m.stats;
    macro_rules! merge{
        ($($field:ident),*)=>{$(
            v.$field=v.$field.checked_add(s.$field).ok_or(Gf2Error::StateBudget)?;
        )*};
    }
    merge!(changed_inputs,visited_nodes,changed_nodes,cutoff_nodes,edges,arithmetic,
        delta_products,rebuilt_products);
    if !fits_budget(super::UpdateBudget{nodes:v.visited_nodes,edges:v.edges,
        arithmetic:v.arithmetic},m.budget){return Err(Gf2Error::StateBudget);}
    Ok(())
}

impl DecomposedPlan{
    /// Parallelize only when every independent job can reserve its
    /// worst-case operation counts and both logical storage budgets
    /// admit the entire transaction. A preflight decline returns None
    /// WITHOUT executing group operators or publishing input edits.
    /// The caller can use apply() on that same batch.
    ///
    /// Worker errors are returned without retry or partial publication.
    /// Per-job journals are disjoint, and the final scalar sum is checked
    /// in deterministic group order before committing any changes.
    pub fn try_apply_parallel(&mut self,edits:&[(NodeId,u128)],budget:super::UpdateBudget,
        policy:ParallelDeltaPolicy)->Result<Option<ParallelDeltaStats>,Gf2Error>
    {
        use crate::gf2::parallel::{self,Job};
        let mut m=super::Meter{budget,stats:super::UpdateStats::default()};
        let (grouped,inactive)=self.stage_edits(edits,&mut m)?;
        if policy.execution.workers<2||grouped.len()<policy.minimum_groups.max(2){
            return Ok(None);
        }
        let batches:Vec<_>=grouped.into_iter().collect();
        let mut reserved=super::UpdateBudget{nodes:m.stats.visited_nodes,
            edges:m.stats.edges,arithmetic:m.stats.arithmetic};
        // Every changed group may contribute one subtraction and one
        // addition. Reserve these before admitting any worker.
        let Some(aggregate)=batches.len().checked_mul(2)else{return Ok(None);};
        let Some(arithmetic)=reserved.arithmetic.checked_add(aggregate)else{return Ok(None);};
        reserved.arithmetic=arithmetic;
        let mut journals=0usize;
        let mut bounds=Vec::with_capacity(batches.len());
        let mut jobs=Vec::with_capacity(batches.len());
        let mut total_states=0usize;
        for (g,edits) in &batches{
            let group=&self.groups[*g];
            let Some(bound)=group_reservation(group)else{return Ok(None);};
            if add_budget(&mut reserved,bound).is_none()||!fits_budget(reserved,budget){
                return Ok(None);
            }
            let Some(words)=bound.nodes.checked_mul(payload_words::<(usize,State)>())
                .and_then(|n|journals.checked_add(n))else{return Ok(None);};
            journals=words;
            if journals>policy.retained_journal_words{return Ok(None);}
            // Logical temporary payload: one dirty-map key per node,
            // at most one pending edge per original occurrence, and
            // validation/worker edit indices. Result states are reserved
            // separately above, even after a worker finishes.
            let Some(scratch)=bound.nodes.checked_mul(payload_words::<usize>())
                .and_then(|n|group.plan.edge_count().checked_mul(payload_words::<Edge>())
                    .and_then(|e|n.checked_add(e)))
                .and_then(|n|edits.len().checked_mul(payload_words::<(NodeId,u128)>())
                    .and_then(|e|n.checked_add(e)))
                else{return Ok(None);};
            if scratch>policy.execution.scratch_words{return Ok(None);}
            let Some(states)=total_states.checked_add(bound.nodes)else{return Ok(None);};
            total_states=states;
            if total_states>policy.execution.states{return Ok(None);}
            jobs.push(Job{states:bound.nodes,scratch_words:scratch,
                estimated_cost:bound.arithmetic as u128});
            bounds.push(bound);
        }
        if total_states<policy.minimum_reserved_nodes{return Ok(None);}
        let (results,scheduling)=parallel::execute(&jobs,policy.execution,|i|{
            let (g,edits)=&batches[i];
            let mut worker=super::Meter{budget:bounds[i],stats:super::UpdateStats::default()};
            let (journal,value)=preview_group(&self.groups[*g],edits,&mut worker)?;
            if journal.len()>bounds[i].nodes{return Err(Gf2Error::NonIntegral);}
            Ok((journal,value,worker.stats))
        })?;
        let mut pending=Vec::with_capacity(results.len());
        for ((g,_),(journal,value,stats)) in batches.into_iter().zip(results){
            merge_worker_stats(&mut m,stats)?;
            pending.push((g,journal,value));
        }
        let update=self.commit_groups(pending,inactive,&mut m)?;
        Ok(Some(ParallelDeltaStats{update,scheduling,reserved,
            reserved_journal_words:journals}))
    }
}

/// Bounds for structural factor extraction. Temporary edges count
/// distinct grouped operands; retained edges count their multiplicities.
/// Signature entries count cumulative stored factor maps and input
/// supports, not bytes or allocator overhead.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct FactorizationBudget{
    pub decomposition:DecompositionBudget,
    pub temporary_nodes:usize,
    pub temporary_edges:usize,
    pub signature_entries:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct FactorizationStats{
    pub analysis:SensitivityStats,
    pub temporary_nodes:usize,
    pub temporary_edges:usize,
    pub signature_entries:usize,
    pub factored_sums:usize,
    pub extracted_occurrences:usize,
    pub groups:usize,
    pub retained_nodes:usize,
    pub retained_edges:usize,
}

type FactorMap=BTreeMap<usize,usize>;

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
enum FactorShape{
    Input(NodeId),
    Fixed(u128),
    Sum(Vec<(usize,usize)>),
    Product(Vec<(usize,usize)>),
}
impl FactorShape{
    fn operands(&self)->&[(usize,usize)]{
        match self{Self::Sum(c)|Self::Product(c)=>c,_=>&[]}
    }
}

struct FactorArena{
    nodes:Vec<FactorShape>,
    index:BTreeMap<FactorShape,usize>,
    budget:FactorizationBudget,
    stats:FactorizationStats,
}
impl FactorArena{
    fn new(budget:FactorizationBudget)->Self{
        Self{nodes:Vec::new(),index:BTreeMap::new(),budget,stats:FactorizationStats::default()}
    }
    fn intern(&mut self,shape:FactorShape,m:&mut Meter)->Result<usize,Gf2Error>{
        m.words(shape.operands().len().checked_add(1).ok_or(Gf2Error::StateBudget)?)?;
        if let Some(&i)=self.index.get(&shape){return Ok(i);}
        Meter::add(&mut self.stats.temporary_nodes,1,self.budget.temporary_nodes)?;
        Meter::add(&mut self.stats.temporary_edges,shape.operands().len(),self.budget.temporary_edges)?;
        let i=self.nodes.len();
        if shape.operands().iter().any(|&(child,n)|child>=i||n==0){
            return Err(Gf2Error::NonIntegral);
        }
        self.nodes.push(shape.clone());
        self.index.insert(shape,i);
        Ok(i)
    }
    fn scalar(&mut self,v:u128,m:&mut Meter)->Result<FactorMap,Gf2Error>{
        if v==1{return Ok(FactorMap::new());}
        Ok(BTreeMap::from([(self.intern(FactorShape::Fixed(v),m)?,1)]))
    }
    fn account(&mut self,n:usize)->Result<(),Gf2Error>{
        Meter::add(&mut self.stats.signature_entries,n,self.budget.signature_entries)
    }
    fn product(&mut self,factors:&FactorMap,m:&mut Meter)->Result<usize,Gf2Error>{
        if factors.is_empty(){return self.intern(FactorShape::Fixed(1),m);}
        if factors.len()==1{
            let (&i,&n)=factors.first_key_value().ok_or(Gf2Error::NonIntegral)?;
            if n==1{return Ok(i);}
        }
        self.intern(FactorShape::Product(factors.iter().map(|(&i,&n)|(i,n)).collect()),m)
    }
    fn sum(&mut self,terms:FactorMap,m:&mut Meter)->Result<usize,Gf2Error>{
        if terms.is_empty(){return self.intern(FactorShape::Fixed(0),m);}
        if terms.len()==1{
            let (&i,&n)=terms.first_key_value().ok_or(Gf2Error::NonIntegral)?;
            if n==1{return Ok(i);}
        }
        self.intern(FactorShape::Sum(terms.into_iter().collect()),m)
    }
}

fn merge_factors(dst:&mut FactorMap,src:&FactorMap,power:usize,limit:usize,m:&mut Meter)
    ->Result<(),Gf2Error>
{
    m.words(src.len())?;
    for (&i,&n) in src{
        let n=n.checked_mul(power).ok_or(Gf2Error::StateBudget)?;
        if !dst.contains_key(&i)&&dst.len()>=limit{return Err(Gf2Error::StateBudget);}
        let v=dst.entry(i).or_default();
        *v=v.checked_add(n).ok_or(Gf2Error::StateBudget)?;
    }
    Ok(())
}

/// Bottom-up structural factor certificates. Products add exponents;
/// sums intersect the exact atom multisets of nonzero summands and
/// intern the residual sum. No division by an evaluated value, no
/// polynomial expansion, and no sampled identity test is used.
fn extract_factors(plan:&DeltaPlan,root:usize,arena:&mut FactorArena,m:&mut Meter)
    ->Result<(FactorMap,Vec<usize>),Gf2Error>
{
    let flags=projection_flags(plan,root,m)?;
    // Reserve all original input IDs, even if a fixed zero branch
    // removes them. Their values remain editable in the detached view.
    let mut inputs=Vec::with_capacity(plan.inputs.len());
    for &i in &plan.inputs{
        inputs.push(arena.intern(FactorShape::Input(plan.slots[i].id),m)?);
    }
    let mut live=vec![false;plan.slots.len()];
    let mut pending=vec![root];
    while let Some(i)=pending.pop(){
        if live[i]{continue;}
        live[i]=true;
        if !flags[i].dependent{continue;}
        let c=children(&plan.slots[i]);
        m.edges(c.len())?;
        pending.extend(c.iter().filter(|e|flags[e.slot].viable).map(|e|e.slot));
    }
    let mut signatures:Vec<Option<FactorMap>>=(0..plan.slots.len()).map(|_|None).collect();
    for (i,slot) in plan.slots.iter().enumerate(){
        if !live[i]{continue;}
        let map=if !flags[i].dependent{
            arena.scalar(slot.state.value,m)?
        }else{
            match &slot.op{
                Op::Input=>BTreeMap::from([(arena.intern(FactorShape::Input(slot.id),m)?,1)]),
                Op::Fixed=>return Err(Gf2Error::NonIntegral),
                Op::Product(c)=>{
                    m.edges(c.len())?;
                    let mut out=FactorMap::new();
                    for e in c{
                        let child=signatures[e.slot].as_ref().ok_or(Gf2Error::NonIntegral)?;
                        merge_factors(&mut out,child,e.multiplicity,arena.budget.signature_entries,m)?;
                    }
                    out
                }
                Op::Sum(c)=>{
                    m.edges(c.len())?;
                    let active:Vec<_>=c.iter().filter(|e|flags[e.slot].viable).collect();
                    let first=active.first().ok_or(Gf2Error::NonIntegral)?;
                    let mut common=signatures[first.slot].as_ref().ok_or(Gf2Error::NonIntegral)?.clone();
                    for e in active.iter().skip(1){
                        let child=signatures[e.slot].as_ref().ok_or(Gf2Error::NonIntegral)?;
                        m.words(common.len())?;
                        common.retain(|i,n|{
                            *n=(*n).min(child.get(i).copied().unwrap_or(0));*n!=0
                        });
                    }
                    if !common.is_empty(){
                        arena.stats.factored_sums=arena.stats.factored_sums.checked_add(1)
                            .ok_or(Gf2Error::StateBudget)?;
                        for &n in common.values(){
                            arena.stats.extracted_occurrences=arena.stats.extracted_occurrences
                                .checked_add(n).ok_or(Gf2Error::StateBudget)?;
                        }
                    }
                    let mut terms=FactorMap::new();
                    for e in active{
                        let child=signatures[e.slot].as_ref().ok_or(Gf2Error::NonIntegral)?;
                        m.words(child.len())?;
                        let residual:FactorMap=child.iter().filter_map(|(&i,&n)|{
                            let n=n-common.get(&i).copied().unwrap_or(0);
                            (n!=0).then_some((i,n))
                        }).collect();
                        let term=arena.product(&residual,m)?;
                        let count=terms.entry(term).or_default();
                        *count=count.checked_add(e.multiplicity).ok_or(Gf2Error::StateBudget)?;
                    }
                    let atom=arena.sum(terms,m)?;
                    if arena.nodes[atom]!=FactorShape::Fixed(1){
                        let n=common.entry(atom).or_default();
                        *n=n.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                    }
                    common
                }
            }
        };
        arena.account(map.len())?;
        signatures[i]=Some(map);
    }
    Ok((signatures[root].take().ok_or(Gf2Error::NonIntegral)?,inputs))
}

/// A factor's actual support is the set of its input leaves after
/// globally constant branches have been removed. Shared atoms are
/// visited once per factor; the analysis budget pays for each visit.
fn factor_inputs(arena:&FactorArena,root:usize,m:&mut Meter)->Result<Vec<NodeId>,Gf2Error>{
    let mut seen=BTreeSet::new();
    let mut ids=BTreeSet::new();
    let mut pending=vec![root];
    while let Some(i)=pending.pop(){
        m.words(1)?;
        if !seen.insert(i){continue;}
        let node=arena.nodes.get(i).ok_or(Gf2Error::NonIntegral)?;
        if let FactorShape::Input(id)=node{ids.insert(*id);}
        m.edges(node.operands().len())?;
        pending.extend(node.operands().iter().map(|&(i,_)|i));
    }
    Ok(ids.into_iter().collect())
}

struct FactorGroup{
    inputs:Vec<NodeId>,
    root:usize,
}

/// Group overlapping factor supports by union-find. Unlike additive
/// interaction groups, independent PRODUCT factors need no shared
/// mutable input. Constants belong only to the final multiplication.
fn product_groups(arena:&mut FactorArena,factors:&FactorMap,m:&mut Meter)
    ->Result<(usize,Vec<FactorGroup>),Gf2Error>
{
    let atoms:Vec<_>=factors.iter().map(|(&i,&n)|(i,n)).collect();
    let mut supports=Vec::with_capacity(atoms.len());
    let mut first=BTreeMap::<NodeId,usize>::new();
    let mut components=Components::new(atoms.len());
    for (j,&(i,_)) in atoms.iter().enumerate(){
        let ids=factor_inputs(arena,i,m)?;
        arena.account(ids.len())?;
        for &id in &ids{
            m.words(1)?;
            if let Some(&k)=first.get(&id){components.merge(j,k,m)?;}
            else{first.insert(id,j);}
        }
        supports.push(ids);
    }
    let mut constant=FactorMap::new();
    let mut groups=BTreeMap::<usize,(FactorMap,BTreeSet<NodeId>)>::new();
    for (j,&(i,n)) in atoms.iter().enumerate(){
        m.words(1)?;
        if supports[j].is_empty(){constant.insert(i,n);continue;}
        let g=components.root(j,m)?;
        let (f,ids)=groups.entry(g).or_default();
        f.insert(i,n);
        ids.extend(supports[j].iter().copied());
    }
    let mut result=Vec::new();
    for (f,ids) in groups.into_values(){
        result.push(FactorGroup{inputs:ids.into_iter().collect(),root:arena.product(&f,m)?});
    }
    result.sort_by(|a,b|a.inputs.cmp(&b.inputs));
    for g in &result{
        let n=constant.entry(g.root).or_default();
        *n=n.checked_add(1).ok_or(Gf2Error::StateBudget)?;
    }
    let root=arena.product(&constant,m)?;
    Ok((root,result))
}

fn factor_state(op:&Op,slots:&[Slot],m:&mut Meter)->Result<State,Gf2Error>{
    match op{
        Op::Sum(c)=>{
            let mut value=Magnitude::Exact(0);
            for e in c{
                let term=Magnitude::Exact(slots[e.slot].state.value)
                    .mul(Magnitude::Exact(e.multiplicity as u128),m)?;
                value=value.add(term,m)?;
            }
            match value{Magnitude::Exact(v)=>Ok(State::scalar(v)),
                Magnitude::AboveU128=>Err(Gf2Error::Overflow)}
        }
        Op::Product(c)=>{
            let mut zeros=0usize;
            let mut nonzero=Magnitude::Exact(1);
            for e in c{
                let v=slots[e.slot].state.value;
                if v==0{zeros=zeros.checked_add(e.multiplicity).ok_or(Gf2Error::StateBudget)?;}
                else{
                    let p=Magnitude::Exact(v).pow(e.multiplicity,m)?;
                    nonzero=nonzero.mul(p,m)?;
                }
            }
            State::product(zeros,match nonzero{Magnitude::Exact(v)=>Some(v),Magnitude::AboveU128=>None})
        }
        _=>Err(Gf2Error::NonIntegral),
    }
}

/// Materialize only the final factored closure plus isolated original
/// inputs. Synthetic operation IDs cannot collide with source IDs.
/// Initialization rechecks the exact aggregate value; the structural
/// identities, not this single evaluation, certify the rewrite.
fn compile_factors(source:&DeltaPlan,arena:&mut FactorArena,root:usize,inputs:&[usize],
    groups:&[FactorGroup],m:&mut Meter)->Result<(DeltaPlan,NodeId,Vec<NodeId>),Gf2Error>
{
    let mut seen=BTreeSet::new();
    let mut pending=inputs.to_vec();pending.push(root);
    while let Some(i)=pending.pop(){
        if !seen.insert(i){continue;}
        Meter::add(&mut arena.stats.retained_nodes,1,arena.budget.decomposition.retained_nodes)?;
        let c=arena.nodes[i].operands();
        m.edges(c.len())?;
        for &(j,n) in c{
            Meter::add(&mut arena.stats.retained_edges,n,arena.budget.decomposition.retained_edges)?;
            pending.push(j);
        }
    }
    let mut next_id=source.slots.iter().map(|s|s.id.0).max().unwrap_or(0);
    let mut remap=BTreeMap::new();
    let mut index=BTreeMap::new();
    let mut slots:Vec<Slot>=Vec::with_capacity(seen.len());
    for i in seen{
        let shape=&arena.nodes[i];
        let (id,op,state)=match shape{
            FactorShape::Input(id)=>(*id,Op::Input,State::scalar(source.value(*id).ok_or(Gf2Error::NonIntegral)?)),
            FactorShape::Fixed(v)=>{
                next_id=next_id.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                (NodeId(next_id),Op::Fixed,State::scalar(*v))
            }
            FactorShape::Sum(c)|FactorShape::Product(c)=>{
                next_id=next_id.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                m.edges(c.len())?;
                let edges=c.iter().map(|&(j,n)|Ok(Edge{
                    slot:*remap.get(&j).ok_or(Gf2Error::NonIntegral)?,multiplicity:n
                })).collect::<Result<Vec<_>,Gf2Error>>()?;
                let op=if matches!(shape,FactorShape::Sum(_)){Op::Sum(edges)}else{Op::Product(edges)};
                let state=factor_state(&op,&slots,m)?;
                (NodeId(next_id),op,state)
            }
        };
        let slot=slots.len();
        if let Op::Sum(c)|Op::Product(c)=&op{
            for e in c{slots[e.slot].parents.push(Edge{slot,multiplicity:e.multiplicity});}
        }
        slots.push(Slot{id,op,state,parents:Vec::new()});
        remap.insert(i,slot);index.insert(id,slot);
    }
    let root_slot=*remap.get(&root).ok_or(Gf2Error::NonIntegral)?;
    let group_roots=groups.iter().map(|g|{
        let i=*remap.get(&g.root).ok_or(Gf2Error::NonIntegral)?;
        Ok(slots[i].id)
    }).collect::<Result<Vec<_>,Gf2Error>>()?;
    let inputs=inputs.iter().map(|i|remap.get(i).copied().ok_or(Gf2Error::NonIntegral))
        .collect::<Result<Vec<_>,Gf2Error>>()?;
    let root_id=slots[root_slot].id;
    Ok((DeltaPlan{slots,index,roots:vec![root_slot],inputs,original_edges:arena.stats.retained_edges},
        root_id,group_roots))
}

/// A root-only structural factorization. The original source IDs
/// remain the public inputs; rewritten internal IDs are never exposed.
/// Nonnegative integer identities hold for every assignment, but new
/// intermediate products/sums may exceed the u128 execution range.
/// Such preparation or update attempts decline rather than approximate.
pub struct FactoredPlan{
    root:NodeId,
    plan:DeltaPlan,
    result:NodeId,
    groups:Vec<(Vec<NodeId>,NodeId)>,
    input_group:BTreeMap<NodeId,usize>,
}

impl DeltaPlan{
    /// Extract structurally identical common factors from sums,
    /// consolidate powers, and group disjoint product supports.
    /// This is a sufficient structural factorization, not complete
    /// irreducible polynomial factorization.
    pub fn decompose_multiplicative(&self,root:NodeId,budget:FactorizationBudget)
        ->Result<(FactoredPlan,FactorizationStats),Gf2Error>
    {
        let root_slot=*self.index.get(&root).ok_or(Gf2Error::InvalidShape)?;
        if !self.roots.contains(&root_slot){return Err(Gf2Error::InvalidShape);}
        let mut m=Meter{budget:budget.decomposition.analysis,stats:SensitivityStats::default()};
        let mut arena=FactorArena::new(budget);
        let (factors,inputs)=extract_factors(self,root_slot,&mut arena,&mut m)?;
        let (result,groups)=product_groups(&mut arena,&factors,&mut m)?;
        let (plan,result,group_roots)=compile_factors(self,&mut arena,result,&inputs,&groups,&mut m)?;
        if plan.value(result)!=self.value(root){return Err(Gf2Error::NonIntegral);}
        let mut input_group=BTreeMap::new();
        let groups:Vec<_>=groups.into_iter().zip(group_roots).map(|(g,r)|(g.inputs,r)).collect();
        for (i,(ids,_)) in groups.iter().enumerate(){
            for &id in ids{
                if input_group.insert(id,i).is_some(){return Err(Gf2Error::NonIntegral);}
            }
        }
        arena.stats.groups=groups.len();arena.stats.analysis=m.stats;
        Ok((FactoredPlan{root,plan,result,groups,input_group},arena.stats))
    }
}

impl FactoredPlan{
    pub fn root(&self)->NodeId{self.root}
    pub fn value(&self)->u128{self.plan.value(self.result).expect("validated factored root")}
    pub fn input_value(&self,id:NodeId)->Option<u128>{
        let i=*self.plan.index.get(&id)?;
        matches!(&self.plan.slots[i].op,Op::Input).then_some(self.plan.slots[i].state.value)
    }
    pub fn groups(&self)->impl Iterator<Item=(&[NodeId],u128)>+'_{
        self.groups.iter().map(|(ids,r)|(ids.as_slice(),self.plan.value(*r).expect("validated factor root")))
    }
    /// Use the original transaction journal and zero-product metadata.
    /// Independent group roots have disjoint mutable closures. Only
    /// changed inputs notify their ancestors, and the final product is
    /// updated using the exact remove/insert rules.
    pub fn apply(&mut self,edits:&[(NodeId,u128)],budget:super::UpdateBudget)
        ->Result<DecompositionUpdateStats,Gf2Error>
    {
        if edits.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let mut touched=BTreeMap::new();
        let mut inactive_edits=0usize;
        for &(id,value) in edits{
            let old=self.input_value(id).ok_or(Gf2Error::InvalidShape)?;
            if let Some(&g)=self.input_group.get(&id){
                touched.entry(g).or_insert_with(||self.plan.value(self.groups[g].1).expect("validated factor root"));
            }else if old!=value{inactive_edits+=1;}
        }
        let update=self.plan.apply(edits,budget)?;
        let changed_groups=touched.iter().filter(|(g,v)|self.plan.value(self.groups[**g].1)!=Some(**v)).count();
        Ok(DecompositionUpdateStats{update,visited_groups:touched.len(),
            changed_groups,reused_groups:self.groups.len()-touched.len(),inactive_edits})
    }
}


/// Nested structural decomposition, using the same cumulative
/// preparation budgets as the original factor extraction. These
/// counters describe certified boundaries encountered during the
/// rewrite, not necessarily distinct retained operations.
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct HybridDecompositionStats{
    pub factorization:FactorizationStats,
    pub additive_splits:usize,
    pub multiplicative_splits:usize,
    pub local_factorizations:usize,
    pub rewritten_operations:usize,
    pub retained_operations:usize,
}

/// Collapse a product-only closure using reverse topological
/// propagation of powers. Shared products are visited once instead
/// of expanding repeated paths. Sum nodes are indivisible atoms.
fn product_signature(arena:&mut FactorArena,root:usize,m:&mut Meter)
    ->Result<FactorMap,Gf2Error>
{
    let mut pending=BTreeMap::from([(root,1usize)]);
    let mut atoms=FactorMap::new();
    while let Some((i,power))=pending.pop_last(){
        m.words(1)?;
        match arena.nodes.get(i).ok_or(Gf2Error::NonIntegral)?{
            FactorShape::Product(c)=>{
                m.edges(c.len())?;
                for &(j,n) in c{
                    if j>=i{return Err(Gf2Error::NonIntegral);}
                    let n=n.checked_mul(power).ok_or(Gf2Error::StateBudget)?;
                    if !pending.contains_key(&j)&&pending.len()>=arena.budget.signature_entries{
                        return Err(Gf2Error::StateBudget);
                    }
                    let e=pending.entry(j).or_default();
                    *e=e.checked_add(n).ok_or(Gf2Error::StateBudget)?;
                }
            }
            FactorShape::Fixed(1)=>{},
            _=>{
                if atoms.len()>=arena.budget.signature_entries{return Err(Gf2Error::StateBudget);}
                // Topological propagation guarantees all incoming
                // multiplicities have already been merged.
                if atoms.insert(i,power).is_some(){return Err(Gf2Error::NonIntegral);}
            }
        }
    }
    arena.account(atoms.len())?;
    Ok(atoms)
}

/// Partition additive terms by exact overlap of their mutable input
/// supports. A term with empty support stays at the outer sum.
/// This is a safe structural partition; the complete mixed-partial
/// analysis may expose additional separations within a term.
fn sum_components(arena:&mut FactorArena,terms:&FactorMap,m:&mut Meter)
    ->Result<(FactorMap,Vec<FactorMap>),Gf2Error>
{
    let entries:Vec<_>=terms.iter().map(|(&i,&n)|(i,n)).collect();
    let mut components=Components::new(entries.len());
    let mut first=BTreeMap::<NodeId,usize>::new();
    let mut dependent=Vec::with_capacity(entries.len());
    for (j,&(i,_)) in entries.iter().enumerate(){
        let ids=factor_inputs(arena,i,m)?;
        arena.account(ids.len())?;
        dependent.push(!ids.is_empty());
        for id in ids{
            m.words(1)?;
            if let Some(&k)=first.get(&id){components.merge(j,k,m)?;}
            else{first.insert(id,j);}
        }
    }
    let mut constant=FactorMap::new();
    let mut groups=BTreeMap::<usize,FactorMap>::new();
    for (j,(i,n)) in entries.into_iter().enumerate(){
        m.words(1)?;
        if dependent[j]{groups.entry(components.root(j,m)?).or_default().insert(i,n);}
        else{constant.insert(i,n);}
    }
    Ok((constant,groups.into_values().collect()))
}

/// Apply the distributive identity inside ONE additive component.
/// Repeated terms remain weighted terms. If there is no nontrivial
/// common structural factor, the original grouped sum is retained.
/// A newly exposed product is partitioned again by input support.
fn factor_sum_component(arena:&mut FactorArena,terms:FactorMap,m:&mut Meter,
    stats:&mut HybridDecompositionStats)->Result<usize,Gf2Error>
{
    if terms.len()<2{return arena.sum(terms,m);}
    let mut signatures=Vec::with_capacity(terms.len());
    let mut common:Option<FactorMap>=None;
    for (&i,&n) in &terms{
        let factors=product_signature(arena,i,m)?;
        if let Some(c)=&mut common{
            m.words(c.len())?;
            c.retain(|j,p|{*p=(*p).min(factors.get(j).copied().unwrap_or(0));*p!=0});
        }else{
            arena.account(factors.len())?;
            common=Some(factors.clone());
        }
        signatures.push((factors,n));
        // No subsequent term can restore a removed common factor.
        if common.as_ref().is_some_and(BTreeMap::is_empty){return arena.sum(terms,m);}
    }
    let mut common=common.ok_or(Gf2Error::NonIntegral)?;
    if common.is_empty(){return arena.sum(terms,m);}
    let mut residual_terms=FactorMap::new();
    for (f,n) in signatures{
        m.words(f.len())?;
        let mut residual=FactorMap::new();
        for (i,p) in f{
            let p=p.checked_sub(common.get(&i).copied().unwrap_or(0))
                .ok_or(Gf2Error::NonIntegral)?;
            if p!=0{residual.insert(i,p);}
        }
        let atom=arena.product(&residual,m)?;
        let count=residual_terms.entry(atom).or_default();
        *count=count.checked_add(n).ok_or(Gf2Error::StateBudget)?;
    }
    let residual=arena.sum(residual_terms,m)?;
    let count=common.entry(residual).or_default();
    *count=count.checked_add(1).ok_or(Gf2Error::StateBudget)?;
    arena.account(common.len())?;
    stats.local_factorizations=stats.local_factorizations.checked_add(1)
        .ok_or(Gf2Error::StateBudget)?;
    let (root,groups)=product_groups(arena,&common,m)?;
    if groups.len()>1{
        stats.multiplicative_splits=stats.multiplicative_splits.checked_add(1)
            .ok_or(Gf2Error::StateBudget)?;
    }
    Ok(root)
}

/// Rewrite every reachable original arena operation once, in
/// topological order. Nested sum and product boundaries may alternate
/// arbitrarily. New group operations use already rewritten children;
/// no recursive call stack or repeated fixed-point expansion is needed.
/// The arena interner preserves exact shared subgraphs.
fn hybrid_rewrite(arena:&mut FactorArena,root:usize,m:&mut Meter,
    stats:&mut HybridDecompositionStats)->Result<usize,Gf2Error>
{
    let original=arena.nodes.len();
    let mut live=vec![false;original];
    let mut pending=vec![root];
    while let Some(i)=pending.pop(){
        m.words(1)?;
        if i>=original{return Err(Gf2Error::NonIntegral);}
        if live[i]{continue;}
        live[i]=true;
        let c=arena.nodes[i].operands();
        m.edges(c.len())?;
        pending.extend(c.iter().map(|&(j,_)|j));
    }
    let mut remap:Vec<Option<usize>>=vec![None;original];
    for i in 0..original{
        if !live[i]{continue;}
        let shape=arena.nodes[i].clone();
        let is_sum=matches!(&shape,FactorShape::Sum(_));
        let next=match shape{
            FactorShape::Input(_)|FactorShape::Fixed(_)=>i,
            FactorShape::Sum(c)|FactorShape::Product(c)=>{
                m.edges(c.len())?;
                let mut operands=FactorMap::new();
                for (j,n) in c{
                    let j=remap.get(j).copied().flatten().ok_or(Gf2Error::NonIntegral)?;
                    let v=operands.entry(j).or_default();
                    *v=v.checked_add(n).ok_or(Gf2Error::StateBudget)?;
                }
                arena.account(operands.len())?;
                if is_sum{
                    let (mut outer,groups)=sum_components(arena,&operands,m)?;
                    if groups.len()>1{
                        stats.additive_splits=stats.additive_splits.checked_add(1)
                            .ok_or(Gf2Error::StateBudget)?;
                    }
                    for group in groups{
                        let term=factor_sum_component(arena,group,m,stats)?;
                        let count=outer.entry(term).or_default();
                        *count=count.checked_add(1).ok_or(Gf2Error::StateBudget)?;
                    }
                    arena.sum(outer,m)?
                }else{
                    // Recover factors through nested products even when
                    // a previously grouped node hides the boundary.
                    let node=arena.product(&operands,m)?;
                    let factors=product_signature(arena,node,m)?;
                    let (root,groups)=product_groups(arena,&factors,m)?;
                    if groups.len()>1{
                        stats.multiplicative_splits=stats.multiplicative_splits.checked_add(1)
                            .ok_or(Gf2Error::StateBudget)?;
                    }
                    root
                }
            }
        };
        if next!=i{
            stats.rewritten_operations=stats.rewritten_operations.checked_add(1)
                .ok_or(Gf2Error::StateBudget)?;
        }
        remap[i]=Some(next);
    }
    remap[root].ok_or(Gf2Error::NonIntegral)
}

/// One compact, detached DAG containing nested additive and
/// multiplicative regions. This deliberately reuses DeltaPlan's
/// transaction journal, product-zero metadata and exact cutoffs.
/// Source input IDs remain stable; internal rewritten IDs are private.
pub struct HybridDecomposition{
    root:NodeId,
    result:NodeId,
    plan:DeltaPlan,
}

impl DeltaPlan{
    /// Combine common-factor extraction with recursive structural
    /// independence at each sum and product. For example, ab+ac+de
    /// becomes a(b+c)+de. No complete polynomial factorization is
    /// attempted. The same cumulative limits cover both passes.
    ///
    /// The output is a root-only polynomial view. Changed evaluation
    /// order may change which intermediate values fit in u128. A
    /// declined preparation or update never modifies the source.
    pub fn decompose_hybrid(&self,root:NodeId,budget:FactorizationBudget)
        ->Result<(HybridDecomposition,HybridDecompositionStats),Gf2Error>
    {
        let root_slot=*self.index.get(&root).ok_or(Gf2Error::InvalidShape)?;
        if !self.roots.contains(&root_slot){return Err(Gf2Error::InvalidShape);}
        let mut m=Meter{budget:budget.decomposition.analysis,stats:SensitivityStats::default()};
        let mut arena=FactorArena::new(budget);
        let (factors,inputs)=extract_factors(self,root_slot,&mut arena,&mut m)?;
        let original=arena.product(&factors,&mut m)?;
        let mut stats=HybridDecompositionStats::default();
        let rewritten=hybrid_rewrite(&mut arena,original,&mut m,&mut stats)?;
        let (plan,result,_)=compile_factors(self,&mut arena,rewritten,&inputs,&[],&mut m)?;
        if plan.value(result)!=self.value(root){return Err(Gf2Error::NonIntegral);}
        stats.retained_operations=plan.slots.iter().filter(|s|
            matches!(&s.op,Op::Sum(_)|Op::Product(_))).count();
        arena.stats.analysis=m.stats;
        stats.factorization=arena.stats;
        Ok((HybridDecomposition{root,result,plan},stats))
    }
}
impl HybridDecomposition{
    pub fn root(&self)->NodeId{self.root}
    pub fn value(&self)->u128{self.plan.value(self.result).expect("validated hybrid root")}
    pub fn node_count(&self)->usize{self.plan.node_count()}
    pub fn edge_count(&self)->usize{self.plan.edge_count()}
    pub fn input_value(&self,id:NodeId)->Option<u128>{
        let i=*self.plan.index.get(&id)?;
        matches!(&self.plan.slots[i].op,Op::Input).then_some(self.plan.slots[i].state.value)
    }
    /// Validate public source IDs before passing the complete batch to
    /// the existing atomic delta executor. Unchanged independent
    /// regions are not traversed; shared descendants are visited once.
    pub fn apply(&mut self,edits:&[(NodeId,u128)],budget:super::UpdateBudget)
        ->Result<super::UpdateStats,Gf2Error>
    {
        if edits.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        for &(id,_) in edits{
            if self.input_value(id).is_none(){return Err(Gf2Error::InvalidShape);}
        }
        self.plan.apply(edits,budget)
    }
}


/// A workload scenario is an independent hypothetical batch relative
/// to the current source snapshot, not the next step of a time series.
/// Repetitions specify the expected relative frequency of that batch.
#[derive(Clone,Debug)]
pub struct UpdateScenario{
    pub edits:Vec<(NodeId,u128)>,
    pub repetitions:u64,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct RepresentationCosts{
    pub node:u64,
    pub edge:u64,
    pub arithmetic:u64,
    pub retained_node:u64,
    pub retained_edge:u64,
    pub preparation:u64,
}
impl Default for RepresentationCosts{
    fn default()->Self{
        Self{node:4,edge:1,arithmetic:1,retained_node:1,retained_edge:1,preparation:1}
    }
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct SelectionBudget{
    /// Each of the at most three candidates receives this independent
    /// preparation allowance. At most two compiled candidates coexist.
    pub preparation:FactorizationBudget,
    /// Cumulative dry-run allowance across ALL scenarios per candidate.
    /// Scenario repetition weights affect score, not actual replay work.
    pub preview:super::UpdateBudget,
    pub scenarios:usize,
    pub scenario_edits:usize,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum Representation{Original,Factored,Hybrid}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct RepresentationReport{
    pub route:Representation,
    pub nodes:usize,
    pub edges:usize,
    pub preparation:SensitivityStats,
    pub preview:super::UpdateStats,
    pub score:Option<u128>,
    pub declined:Option<Gf2Error>,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct RepresentationSelection{
    pub selected:Representation,
    pub candidates:Vec<RepresentationReport>,
}

fn cost_add(score:&mut u128,count:usize,weight:u64,repetitions:u64)->Result<(),Gf2Error>{
    let cost=(count as u128).checked_mul(u128::from(weight))
        .and_then(|v|v.checked_mul(u128::from(repetitions))).ok_or(Gf2Error::Overflow)?;
    *score=score.checked_add(cost).ok_or(Gf2Error::Overflow)?;
    Ok(())
}

/// Copy only the original root closure, plus isolated source inputs
/// from other roots. Keep original IDs, child ordering, and metadata.
/// No polynomial rewrite or constant folding is performed on this
/// reference representation.
fn original_view(source:&DeltaPlan,root:usize,budget:DecompositionBudget)
    ->Result<(HybridDecomposition,SensitivityStats),Gf2Error>
{
    let mut m=Meter{budget:budget.analysis,stats:SensitivityStats::default()};
    let mut live=reachable(source,root,&mut m)?;
    for &i in &source.inputs{live[i]=true;}
    let n=live.iter().filter(|&&b|b).count();
    if n>budget.retained_nodes{return Err(Gf2Error::StateBudget);}
    let mut remap=BTreeMap::new();
    let mut index=BTreeMap::new();
    let mut slots:Vec<Slot>=Vec::with_capacity(n);
    let mut original_edges=0usize;
    for (i,old) in source.slots.iter().enumerate(){
        if !live[i]{continue;}
        let op=match &old.op{
            Op::Input=>Op::Input,
            Op::Fixed=>Op::Fixed,
            Op::Sum(c)|Op::Product(c)=>{
                m.edges(c.len())?;
                let mut edges=Vec::with_capacity(c.len());
                for e in c{
                    Meter::add(&mut original_edges,e.multiplicity,budget.retained_edges)?;
                    edges.push(Edge{slot:*remap.get(&e.slot).ok_or(Gf2Error::NonIntegral)?,
                        multiplicity:e.multiplicity});
                }
                if matches!(&old.op,Op::Sum(_)){Op::Sum(edges)}else{Op::Product(edges)}
            }
        };
        let slot=slots.len();
        if let Op::Sum(c)|Op::Product(c)=&op{
            for e in c{slots[e.slot].parents.push(Edge{slot,multiplicity:e.multiplicity});}
        }
        slots.push(Slot{id:old.id,op,state:old.state,parents:Vec::new()});
        remap.insert(i,slot);index.insert(old.id,slot);
    }
    let inputs=source.inputs.iter().map(|i|remap.get(i).copied().ok_or(Gf2Error::NonIntegral))
        .collect::<Result<Vec<_>,Gf2Error>>()?;
    let root_slot=*remap.get(&root).ok_or(Gf2Error::NonIntegral)?;
    let id=source.slots[root].id;
    let plan=DeltaPlan{slots,index,roots:vec![root_slot],inputs,original_edges};
    Ok((HybridDecomposition{root:id,result:id,plan},m.stats))
}

fn score_candidate(candidate:&HybridDecomposition,workload:&[UpdateScenario],
    costs:RepresentationCosts,budget:super::UpdateBudget,preparation:SensitivityStats,
    expected:Option<&[u128]>)->Result<(u128,Vec<u128>,super::UpdateStats),Gf2Error>
{
    let mut score=0u128;
    cost_add(&mut score,candidate.node_count(),costs.retained_node,1)?;
    cost_add(&mut score,candidate.edge_count(),costs.retained_edge,1)?;
    for n in [preparation.nodes,preparation.edges,preparation.word_ops,preparation.arithmetic]{
        cost_add(&mut score,n,costs.preparation,1)?;
    }
    let mut m=super::Meter{budget,stats:super::UpdateStats::default()};
    let root=*candidate.plan.index.get(&candidate.result).ok_or(Gf2Error::NonIntegral)?;
    let mut values=Vec::with_capacity(workload.len());
    for (j,scenario) in workload.iter().enumerate(){
        let before=m.stats;
        let journal=preview_plan(&candidate.plan,&scenario.edits,&mut m)?;
        let value=candidate.plan.current(root,&journal);
        if let Some(expected)=expected{
            if expected.get(j).copied()!=Some(value){return Err(Gf2Error::NonIntegral);}
        }
        for (n,w) in [(m.stats.visited_nodes-before.visited_nodes,costs.node),
            (m.stats.edges-before.edges,costs.edge),
            (m.stats.arithmetic-before.arithmetic,costs.arithmetic)]{
            cost_add(&mut score,n,w,scenario.repetitions)?;
        }
        values.push(value);
        // No journal is published. The next scenario starts from the
        // same exact snapshot and does not inherit hypothetical edits.
    }
    Ok((score,values,m.stats))
}

/// Chosen representation with the original input IDs and atomic update
/// API. The selection is only optimal among the admitted candidates
/// under the supplied operation-count model and workload. It is not a
/// wall-clock prediction or a global polynomial optimization theorem.
pub struct SelectedRepresentation{
    route:Representation,
    execution:HybridDecomposition,
}
impl SelectedRepresentation{
    pub fn route(&self)->Representation{self.route}
    pub fn root(&self)->NodeId{self.execution.root()}
    pub fn value(&self)->u128{self.execution.value()}
    pub fn input_value(&self,id:NodeId)->Option<u128>{self.execution.input_value(id)}
    pub fn node_count(&self)->usize{self.execution.node_count()}
    pub fn edge_count(&self)->usize{self.execution.edge_count()}
    pub fn apply(&mut self,edits:&[(NodeId,u128)],budget:super::UpdateBudget)
        ->Result<super::UpdateStats,Gf2Error>
    {
        self.execution.apply(edits,budget)
    }
}

impl DeltaPlan{
    /// Select between the original closure, structural factorization,
    /// and nested sum/product decomposition. Every candidate has an
    /// algebraic identity certificate from its construction. Preview
    /// equality is an additional consistency check, never the sole
    /// proof of equivalence. Stable ties favor the earlier route.
    ///
    /// The original must fit the supplied preparation and preview
    /// budgets, including every scenario. A rewrite with new overflow
    /// or excessive cost is declined. Failed candidate work is bounded
    /// by its own allowances and never mutates the selected plan.
    pub fn select_representation(&self,root:NodeId,workload:&[UpdateScenario],
        costs:RepresentationCosts,budget:SelectionBudget)
        ->Result<(SelectedRepresentation,RepresentationSelection),Gf2Error>
    {
        let root_slot=*self.index.get(&root).ok_or(Gf2Error::InvalidShape)?;
        if !self.roots.contains(&root_slot)||workload.is_empty(){
            return Err(Gf2Error::InvalidShape);
        }
        if workload.len()>budget.scenarios{return Err(Gf2Error::StateBudget);}
        let mut edits=0usize;
        for scenario in workload{
            Meter::add(&mut edits,scenario.edits.len(),budget.scenario_edits)?;
            if scenario.repetitions==0{return Err(Gf2Error::InvalidShape);}
            let mut seen=BTreeSet::new();
            for &(id,_) in &scenario.edits{
                let i=*self.index.get(&id).ok_or(Gf2Error::InvalidShape)?;
                if !matches!(&self.slots[i].op,Op::Input)||!seen.insert(id){
                    return Err(Gf2Error::InvalidShape);
                }
            }
        }
        let (original,preparation)=original_view(self,root_slot,budget.preparation.decomposition)?;
        let (mut best_score,expected,preview)=score_candidate(&original,workload,costs,
            budget.preview,preparation,None)?;
        let mut reports=vec![RepresentationReport{route:Representation::Original,
            nodes:original.node_count(),edges:original.edge_count(),preparation,preview,
            score:Some(best_score),declined:None}];
        let mut best=SelectedRepresentation{route:Representation::Original,execution:original};
        for route in [Representation::Factored,Representation::Hybrid]{
            let mut report=RepresentationReport{route,nodes:0,edges:0,
                preparation:SensitivityStats::default(),preview:super::UpdateStats::default(),
                score:None,declined:None};
            let built=match route{
                Representation::Factored=>self.decompose_multiplicative(root,budget.preparation)
                    .map(|(f,s)|(HybridDecomposition{root:f.root,result:f.result,plan:f.plan},s.analysis)),
                Representation::Hybrid=>self.decompose_hybrid(root,budget.preparation)
                    .map(|(h,s)|(h,s.factorization.analysis)),
                Representation::Original=>return Err(Gf2Error::NonIntegral),
            };
            let (candidate,preparation)=match built{
                Ok(v)=>v,
                Err(e @ (Gf2Error::StateBudget|Gf2Error::Overflow))=>{
                    report.declined=Some(e);reports.push(report);continue;
                }
                Err(e)=>return Err(e),
            };
            report.nodes=candidate.node_count();report.edges=candidate.edge_count();
            report.preparation=preparation;
            match score_candidate(&candidate,workload,costs,budget.preview,preparation,Some(&expected)){
                Ok((score,_,preview))=>{
                    report.score=Some(score);report.preview=preview;
                    if score<best_score{
                        best_score=score;
                        best=SelectedRepresentation{route,execution:candidate};
                    }
                }
                Err(e @ (Gf2Error::StateBudget|Gf2Error::Overflow))=>report.declined=Some(e),
                Err(e)=>return Err(e),
            }
            reports.push(report);
        }
        let selection=RepresentationSelection{selected:best.route,candidates:reports};
        Ok((best,selection))
    }
}


/// Online optimization uses a bounded window of SUCCESSFUL real
/// transactions, not hypothetical independent scenarios. The window
/// is replayed sequentially from its reconstructed starting assignment.
/// Scores are operation counts, not measured elapsed time.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct AdaptiveRepresentationPolicy{
    pub costs:RepresentationCosts,
    pub selection:SelectionBudget,
    pub history_batches:usize,
    pub history_edits:usize,
    pub tune_every:usize,
    pub minimum_samples:usize,
    pub maximum_attempts:usize,
    /// Expected repetitions of the entire observed workload window.
    pub forecast_windows:u64,
    /// Require at least this much absolute improvement before switching.
    pub minimum_saving:u128,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
struct ObservedEdit{input:NodeId,old:u128,new:u128}
struct ObservedBatch{
    edits:Vec<ObservedEdit>,
    result:u128,
    work:super::UpdateStats,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct AdaptiveDecision{
    pub previous:Representation,
    pub selected:Representation,
    pub samples:usize,
    pub incumbent_score:u128,
    pub selected_score:u128,
    pub candidates:Vec<RepresentationReport>,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct AdaptiveUpdate{
    pub work:super::UpdateStats,
    /// A tuning failure does not roll back an already successful
    /// mathematical update. It is reported separately.
    pub tuning:Option<Result<AdaptiveDecision,Gf2Error>>,
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct AdaptiveRepresentationStats{
    pub successful_updates:usize,
    pub attempts:usize,
    pub switches:usize,
    pub discarded_batches:usize,
    pub retained_batches:usize,
    pub retained_edits:usize,
}

/// The original closure is retained as a reconstruction template.
/// The active plan is independent of it. One immutable template,
/// one active plan, a reconstructed reference and up to two candidates may
/// coexist during tuning; graph caps apply per compiled graph.
pub struct AdaptiveRepresentation{
    template:HybridDecomposition,
    active:SelectedRepresentation,
    policy:AdaptiveRepresentationPolicy,
    history:std::collections::VecDeque<ObservedBatch>,
    stats:AdaptiveRepresentationStats,
    since_attempt:usize,
}

fn observed_cost(score:&mut u128,work:super::UpdateStats,costs:RepresentationCosts,
    repeat:u64)->Result<(),Gf2Error>
{
    for (n,w) in [(work.visited_nodes,costs.node),(work.edges,costs.edge),
        (work.arithmetic,costs.arithmetic)]{
        cost_add(score,n,w,repeat)?;
    }
    Ok(())
}
fn storage_cost(plan:&HybridDecomposition,costs:RepresentationCosts)->Result<u128,Gf2Error>{
    let mut score=0;
    cost_add(&mut score,plan.node_count(),costs.retained_node,1)?;
    cost_add(&mut score,plan.edge_count(),costs.retained_edge,1)?;
    Ok(score)
}
fn preparation_cost(score:&mut u128,stats:SensitivityStats,costs:RepresentationCosts)
    ->Result<(),Gf2Error>
{
    for n in [stats.nodes,stats.edges,stats.word_ops,stats.arithmetic]{
        cost_add(score,n,costs.preparation,1)?;
    }
    Ok(())
}

/// Rebuild the ORIGINAL topology at the beginning of the history
/// window. Roll back only input assignments, then recompute all states
/// exactly. Rewritten intermediates are never transplanted into it.
fn historical_reference(adaptive:&AdaptiveRepresentation)
    ->Result<(HybridDecomposition,SensitivityStats),Gf2Error>
{
    let b=adaptive.policy.selection.preparation.decomposition;
    let root=*adaptive.template.plan.index.get(&adaptive.template.result)
        .ok_or(Gf2Error::NonIntegral)?;
    let (mut reference,stats)=original_view(&adaptive.template.plan,root,b)?;
    let mut m=Meter{budget:b.analysis,stats};
    let mut values=BTreeMap::new();
    for &slot in &reference.plan.inputs{
        m.words(1)?;
        let id=reference.plan.slots[slot].id;
        values.insert(id,adaptive.active.input_value(id).ok_or(Gf2Error::NonIntegral)?);
    }
    for batch in adaptive.history.iter().rev(){
        m.words(batch.edits.len())?;
        for e in &batch.edits{
            let v=values.get_mut(&e.input).ok_or(Gf2Error::NonIntegral)?;
            if *v!=e.new{return Err(Gf2Error::NonIntegral);}
            *v=e.old;
        }
    }
    for i in 0..reference.plan.slots.len(){
        m.words(1)?;
        let slot=&reference.plan.slots[i];
        let state=match &slot.op{
            Op::Input=>State::scalar(*values.get(&slot.id).ok_or(Gf2Error::NonIntegral)?),
            Op::Fixed=>slot.state,
            Op::Sum(c)|Op::Product(c)=>{
                m.edges(c.len())?;
                factor_state(&slot.op,&reference.plan.slots[..i],&mut m)?
            }
        };
        reference.plan.slots[i].state=state;
    }
    Ok((reference,m.stats))
}

/// Replay historical edits on a detached candidate. Each journal is
/// committed only to this private candidate, so repeated updates use
/// their true preceding states. The observed root is checked after
/// EVERY batch. The update allowance is cumulative, not per batch.
fn replay_candidate(candidate:&mut HybridDecomposition,
    history:&std::collections::VecDeque<ObservedBatch>,budget:super::UpdateBudget)
    ->Result<super::UpdateStats,Gf2Error>
{
    let mut m=super::Meter{budget,stats:super::UpdateStats::default()};
    let root=*candidate.plan.index.get(&candidate.result).ok_or(Gf2Error::NonIntegral)?;
    for batch in history{
        let mut edits=Vec::with_capacity(batch.edits.len());
        for e in &batch.edits{
            if candidate.input_value(e.input)!=Some(e.old){return Err(Gf2Error::NonIntegral);}
            edits.push((e.input,e.new));
        }
        let journal=preview_plan(&candidate.plan,&edits,&mut m)?;
        if candidate.plan.current(root,&journal)!=batch.result{return Err(Gf2Error::NonIntegral);}
        for (i,state) in journal{candidate.plan.slots[i].state=state;}
    }
    Ok(m.stats)
}

impl DeltaPlan{
    /// Start with the unmodified root closure. Future successful
    /// updates may trigger bounded, workload-driven optimization.
    /// No background threads, external files or timing assumptions.
    pub fn adaptive_representation(&self,root:NodeId,policy:AdaptiveRepresentationPolicy)
        ->Result<AdaptiveRepresentation,Gf2Error>
    {
        if policy.history_batches==0||policy.history_edits==0||policy.tune_every==0
            ||policy.minimum_samples==0||policy.minimum_samples>policy.history_batches
            ||policy.forecast_windows==0||policy.history_batches>policy.selection.scenarios
            ||policy.history_edits>policy.selection.scenario_edits{
            return Err(Gf2Error::InvalidShape);
        }
        let i=*self.index.get(&root).ok_or(Gf2Error::InvalidShape)?;
        if !self.roots.contains(&i){return Err(Gf2Error::InvalidShape);}
        let b=policy.selection.preparation.decomposition;
        let (template,_)=original_view(self,i,b)?;
        let (execution,_)=original_view(self,i,b)?;
        Ok(AdaptiveRepresentation{template,active:SelectedRepresentation{
            route:Representation::Original,execution},policy,history:Default::default(),
            stats:AdaptiveRepresentationStats::default(),since_attempt:0})
    }
}
impl AdaptiveRepresentation{
    pub fn value(&self)->u128{self.active.value()}
    pub fn route(&self)->Representation{self.active.route()}
    pub fn input_value(&self,id:NodeId)->Option<u128>{self.active.input_value(id)}
    pub fn stats(&self)->AdaptiveRepresentationStats{self.stats}

    fn clear_history(&mut self){
        self.history.clear();
        self.stats.retained_batches=0;
        self.stats.retained_edits=0;
    }
    fn observe(&mut self,batch:ObservedBatch){
        let n=batch.edits.len();
        if n>self.policy.history_edits{
            self.stats.discarded_batches=self.stats.discarded_batches
                .saturating_add(self.history.len()).saturating_add(1);
            self.clear_history();
            return;
        }
        while self.history.len()>=self.policy.history_batches
            ||n>self.policy.history_edits-self.stats.retained_edits{
            if let Some(old)=self.history.pop_front(){
                self.stats.retained_edits-=old.edits.len();
                self.stats.discarded_batches=self.stats.discarded_batches.saturating_add(1);
            }else{break;}
        }
        self.stats.retained_edits+=n;
        self.history.push_back(batch);
        self.stats.retained_batches=self.history.len();
    }

    /// The caller's update budget covers only the real transaction.
    /// Optional optimization has its own capped preparation/replay
    /// allowances and lifetime attempt limit. Failed real updates
    /// are never recorded. Oversized batches clear the replay window
    /// instead of retaining a discontinuous history.
    pub fn apply(&mut self,edits:&[(NodeId,u128)],budget:super::UpdateBudget)
        ->Result<AdaptiveUpdate,Gf2Error>
    {
        if edits.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let capture=edits.len()<=self.policy.history_edits;
        let mut observed=Vec::new();
        if capture{
            observed.reserve(edits.len());
            for &(id,new) in edits{
                let old=self.active.input_value(id).ok_or(Gf2Error::InvalidShape)?;
                observed.push(ObservedEdit{input:id,old,new});
            }
        }
        let work=self.active.apply(edits,budget)?;
        self.stats.successful_updates=self.stats.successful_updates.saturating_add(1);
        self.since_attempt=self.since_attempt.saturating_add(1);
        if capture{
            self.observe(ObservedBatch{edits:observed,result:self.active.value(),work});
        }else{
            self.stats.discarded_batches=self.stats.discarded_batches
                .saturating_add(self.history.len()).saturating_add(1);
            self.clear_history();
        }
        let tuning=if self.since_attempt>=self.policy.tune_every
            &&self.history.len()>=self.policy.minimum_samples
            &&self.stats.attempts<self.policy.maximum_attempts{
            Some(self.tune())
        }else{None};
        Ok(AdaptiveUpdate{work,tuning})
    }

    /// Compare real incumbent work to sequential candidate replays.
    /// The incumbent is charged no new preparation cost. Candidate
    /// preparation and reference reconstruction are charged once,
    /// predicted update cost over the caller's forecast horizon.
    /// A switch requires strict improvement plus the saving threshold.
    /// Only a fully replayed, current-state candidate can replace
    /// the active plan. The old history is reset on a switch because
    /// its measured costs describe the previous representation.
    pub fn tune(&mut self)->Result<AdaptiveDecision,Gf2Error>{
        if self.history.len()<self.policy.minimum_samples
            ||self.stats.attempts>=self.policy.maximum_attempts{return Err(Gf2Error::StateBudget);}
        self.stats.attempts+=1;
        self.since_attempt=0;
        let previous=self.active.route;
        let samples=self.history.len();
        let costs=self.policy.costs;
        let budget=self.policy.selection;
        let horizon=self.policy.forecast_windows;
        let mut incumbent_score=storage_cost(&self.active.execution,costs)?;
        for batch in &self.history{observed_cost(&mut incumbent_score,batch.work,costs,horizon)?;}
        let (reference,reference_work)=historical_reference(self)?;
        let root=reference.result;
        let mut best:Option<SelectedRepresentation>=None;
        let mut best_score=incumbent_score;
        let mut reports=Vec::new();
        for route in [Representation::Original,Representation::Factored,Representation::Hybrid]{
            if route==previous{continue;}
            let mut report=RepresentationReport{route,nodes:0,edges:0,
                preparation:SensitivityStats::default(),preview:super::UpdateStats::default(),
                score:None,declined:None};
            let built=match route{
                Representation::Original=>{
                    let i=*reference.plan.index.get(&root).ok_or(Gf2Error::NonIntegral)?;
                    original_view(&reference.plan,i,budget.preparation.decomposition)
                }
                Representation::Factored=>reference.plan.decompose_multiplicative(root,budget.preparation)
                    .map(|(f,s)|(HybridDecomposition{root:f.root,result:f.result,plan:f.plan},s.analysis)),
                Representation::Hybrid=>reference.plan.decompose_hybrid(root,budget.preparation)
                    .map(|(h,s)|(h,s.factorization.analysis)),
            };
            let (mut candidate,preparation)=match built{
                Ok(v)=>v,
                Err(e @ (Gf2Error::StateBudget|Gf2Error::Overflow))=>{
                    report.declined=Some(e);reports.push(report);continue;
                }
                Err(e)=>return Err(e),
            };
            report.nodes=candidate.node_count();report.edges=candidate.edge_count();
            report.preparation=preparation;
            let scored=(||{
                let work=replay_candidate(&mut candidate,&self.history,budget.preview)?;
                if candidate.value()!=self.active.value(){return Err(Gf2Error::NonIntegral);}
                let mut score=storage_cost(&candidate,costs)?;
                preparation_cost(&mut score,reference_work,costs)?;
                preparation_cost(&mut score,preparation,costs)?;
                observed_cost(&mut score,work,costs,horizon)?;
                Ok::<_,Gf2Error>((score,work))
            })();
            match scored{
                Ok((score,work))=>{
                    report.score=Some(score);report.preview=work;
                    if score<best_score&&incumbent_score-score>=self.policy.minimum_saving{
                        best_score=score;
                        best=Some(SelectedRepresentation{route,execution:candidate});
                    }
                }
                Err(e @ (Gf2Error::StateBudget|Gf2Error::Overflow))=>report.declined=Some(e),
                Err(e)=>return Err(e),
            }
            reports.push(report);
        }
        if let Some(next)=best{
            self.active=next;
            self.stats.switches=self.stats.switches.saturating_add(1);
            self.clear_history();
        }
        Ok(AdaptiveDecision{previous,selected:self.active.route,samples,
            incumbent_score,selected_score:best_score,candidates:reports})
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

    fn jet_budget()->HigherOrderBudget{
        HigherOrderBudget{nodes:10000,edges:100000,coefficient_cells:100000,
            candidate_pairs:1000000,index_ops:1000000,arithmetic:1000000}
    }

    #[test]
    fn mixed_taylor_coefficients_preserve_repeated_shared_factors(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let xy=s.product(&[x,y]).unwrap();
        let root=s.product(&[xy,xy,xy]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        // x^3 y^3: coefficient(t_x^2 t_y) = 3*x * 3*y^2.
        let r=p.higher_order(root,&[(x,2),(y,1)],jet_budget()).unwrap();
        assert_eq!(r.coefficient,Magnitude::Exact(162));
        assert_eq!(r.derivative,Magnitude::Exact(324));
        assert!(r.global);
        let reverse=p.higher_order(root,&[(y,1),(x,2)],jet_budget()).unwrap();
        assert_eq!(r.derivative,reverse.derivative);
        assert!(!p.higher_order(root,&[(x,4)],jet_budget()).unwrap().global);
    }

    #[test]
    fn zero_first_derivative_can_hide_higher_order_interaction(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let root=s.product(&[x,x,y,y]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        p.apply(&[(x,0),(y,0)],update()).unwrap();
        let lower=p.higher_order(root,&[(x,1),(y,1)],jet_budget()).unwrap();
        assert_eq!(lower.derivative,Magnitude::Exact(0));assert!(lower.global);
        let higher=p.higher_order(root,&[(x,2),(y,2)],jet_budget()).unwrap();
        assert_eq!(higher.coefficient,Magnitude::Exact(1));
        assert_eq!(higher.derivative,Magnitude::Exact(4));
        assert!(higher.global);
        assert_eq!(p.value(root),Some(0));
    }

    #[test]
    fn truncation_does_not_carry_exponents_into_another_variable(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let square=s.product(&[x,x]).unwrap();
        let root=s.sum(&[square,y]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        let r=p.higher_order(root,&[(x,1),(y,1)],jet_budget()).unwrap();
        assert_eq!(r.coefficient,Magnitude::Exact(0));assert!(!r.global);
        let r=p.higher_order(root,&[(x,1)],jet_budget()).unwrap();
        assert_eq!(r.derivative,Magnitude::Exact(4));
    }

    #[test]
    fn overflowed_coefficient_can_be_annihilated_by_exact_zero(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);let z=leaf(&mut s,4);
        let root=s.product(&[x,y,z]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        p.apply(&[(x,0),(y,u128::MAX),(z,2)],update()).unwrap();
        let r=p.higher_order(root,&[(x,1)],jet_budget()).unwrap();
        assert_eq!(r.derivative,Magnitude::AboveU128);
        p.apply(&[(z,0)],update()).unwrap();
        let r=p.higher_order(root,&[(x,1)],jet_budget()).unwrap();
        assert_eq!(r.derivative,Magnitude::Exact(0));assert!(r.global);
    }

    #[test]
    fn higher_order_budgets_and_duplicate_inputs_decline_without_mutation(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let root=s.product(&[x,y]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        for b in [HigherOrderBudget{nodes:1,..jet_budget()},
            HigherOrderBudget{edges:0,..jet_budget()},
            HigherOrderBudget{coefficient_cells:1,..jet_budget()},
            HigherOrderBudget{candidate_pairs:0,..jet_budget()},
            HigherOrderBudget{index_ops:0,..jet_budget()},
            HigherOrderBudget{arithmetic:0,..jet_budget()}]{
            assert_eq!(p.higher_order(root,&[(x,1)],b),Err(Gf2Error::StateBudget));
        }
        assert_eq!(p.higher_order(root,&[(x,1),(x,1)],jet_budget()),Err(Gf2Error::InvalidShape));
        assert_eq!(p.value(root),Some(6));
    }

    #[test]
    fn interaction_components_detect_independent_additive_groups(){
        let mut s=session();
        let x=leaf(&mut s,2);let y=leaf(&mut s,3);let z=leaf(&mut s,4);
        let w=leaf(&mut s,5);let q=leaf(&mut s,6);
        let xy=s.product(&[x,y]).unwrap();
        let zw=s.sum(&[z,w]).unwrap();
        let squared=s.product(&[zw,zw]).unwrap();
        let root=s.sum(&[xy,squared,q]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y,z,w,q],plan()).unwrap();
        let g=p.interaction_groups(root,budget()).unwrap();
        assert_eq!(g.groups,vec![vec![x,y],vec![z,w],vec![q]]);
        assert!(g.inactive_inputs.is_empty());
        // Independently verify the partition against every pair of
        // formal mixed partials in this small example.
        let ids=[x,y,z,w,q];
        for i in 0..ids.len(){for j in i+1..ids.len(){
            let r=p.higher_order(root,&[(ids[i],1),(ids[j],1)],jet_budget()).unwrap();
            assert_eq!(r.global,g.groups.iter().any(|g|g.contains(&ids[i])&&g.contains(&ids[j])));
        }}
    }

    #[test]
    fn interaction_groups_do_not_connect_permanently_annihilated_products(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);let z=leaf(&mut s,4);
        use crate::gf2::mobius::AffineSpace;
        let base=AffineSpace::full(1).unwrap();
        let a=AffineSpace::from_equations(1,&[(1,false)]).unwrap().unwrap();
        let b=AffineSpace::from_equations(1,&[(1,true)]).unwrap().unwrap();
        let zero=s.affine_count(base,vec![a,b]).unwrap();
        let dead=s.product(&[x,y,zero]).unwrap();
        let root=s.sum(&[dead,x,z]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        let g=p.interaction_groups(root,budget()).unwrap();
        assert_eq!(g.groups,vec![vec![x],vec![z]]);
        assert_eq!(g.inactive_inputs,vec![y]);
        assert!(!p.higher_order(root,&[(x,1),(y,1)],jet_budget()).unwrap().global);
    }

    fn decomposition_budget()->DecompositionBudget{
        DecompositionBudget{analysis:budget(),retained_nodes:10000,retained_edges:10000}
    }

    #[test]
    fn additive_decomposition_executes_only_affected_groups(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let z=leaf(&mut s,4);let w=leaf(&mut s,5);
        let xy=s.product(&[x,y]).unwrap();
        let z2=s.product(&[z,z]).unwrap();
        let sum=s.sum(&[xy,z2,xy,w]).unwrap();
        let scale=s.constant(7);
        let weighted=s.product(&[scale,sum]).unwrap();
        let c=s.constant(11);
        let root=s.sum(&[weighted,c]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y,z,w],plan()).unwrap();
        let (mut d,stats)=p.decompose_additive(root,decomposition_budget()).unwrap();
        assert_eq!(stats.groups,3);
        assert_eq!(d.constant(),11);
        assert_eq!(d.groups().map(|(ids,v)|(ids.to_vec(),v)).collect::<Vec<_>>(),
            vec![(vec![x,y],84),(vec![z],112),(vec![w],35)]);
        assert_eq!(d.value(),242);
        let edits=[(z,6)];
        let r=d.apply(&edits,update()).unwrap();
        p.apply(&edits,update()).unwrap();
        assert_eq!(d.value(),p.value(root).unwrap());
        assert_eq!((r.visited_groups,r.changed_groups,r.reused_groups),(1,1,2));
        assert_eq!(d.input_value(z),Some(6));
        let edits=[(x,7),(y,8),(w,2)];
        d.apply(&edits,update()).unwrap();p.apply(&edits,update()).unwrap();
        assert_eq!(d.value(),p.value(root).unwrap());
    }

    #[test]
    fn shared_mixed_additive_nodes_propagate_multiplicity_once(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let z=leaf(&mut s,4);
        let shared=s.sum(&[x,y]).unwrap();
        let scale=s.constant(3);
        let scaled=s.product(&[shared,scale]).unwrap();
        let root=s.sum(&[scaled,shared,scaled,z]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        let (mut d,_)=p.decompose_additive(root,decomposition_budget()).unwrap();
        assert_eq!(d.value(),39);
        d.apply(&[(x,5),(y,1)],update()).unwrap();
        p.apply(&[(x,5),(y,1)],update()).unwrap();
        assert_eq!(d.value(),46);
        assert_eq!(d.value(),p.value(root).unwrap());
    }

    #[test]
    fn decomposed_batch_uses_one_budget_and_is_atomic_on_root_overflow(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let root=s.sum(&[x,y]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        let (mut d,_)=p.decompose_additive(root,decomposition_budget()).unwrap();
        assert_eq!(d.apply(&[(x,7),(y,8)],super::super::UpdateBudget{nodes:1,..update()}),
            Err(Gf2Error::StateBudget));
        assert_eq!(d.value(),5);assert_eq!(d.input_value(x),Some(2));
        assert_eq!(d.apply(&[(x,u128::MAX),(y,1)],update()),Err(Gf2Error::Overflow));
        assert_eq!(d.value(),5);assert_eq!(d.input_value(y),Some(3));
        d.apply(&[(x,u128::MAX),(y,0)],update()).unwrap();
        d.apply(&[(x,0),(y,u128::MAX)],update()).unwrap();
        assert_eq!(d.value(),u128::MAX);
        assert_eq!(d.apply(&[(x,3),(x,4)],update()),Err(Gf2Error::InvalidShape));
    }

    #[test]
    fn dead_inputs_are_retained_without_graph_execution(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        use crate::gf2::mobius::AffineSpace;
        let base=AffineSpace::full(1).unwrap();
        let a=AffineSpace::from_equations(1,&[(1,false)]).unwrap().unwrap();
        let b=AffineSpace::from_equations(1,&[(1,true)]).unwrap().unwrap();
        let zero=s.affine_count(base,vec![a,b]).unwrap();
        let dead=s.product(&[x,zero]).unwrap();
        let root=s.sum(&[dead,y]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        let (mut d,stats)=p.decompose_additive(root,decomposition_budget()).unwrap();
        assert_eq!(stats.groups,1);
        assert!(stats.retained_nodes<p.node_count());
        let u=d.apply(&[(x,100)],super::super::UpdateBudget{nodes:1,edges:0,arithmetic:0}).unwrap();
        assert_eq!((u.visited_groups,u.inactive_edits),(0,1));
        assert_eq!(d.input_value(x),Some(100));assert_eq!(d.value(),3);
        d.apply(&[(y,9)],update()).unwrap();assert_eq!(d.value(),9);
    }

    #[test]
    fn decomposition_bounds_total_copies_and_never_mutates_source(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let c=s.constant(5);
        let a=s.product(&[c,x]).unwrap();let b=s.product(&[c,y]).unwrap();
        let root=s.sum(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        let (_,stats)=p.decompose_additive(root,decomposition_budget()).unwrap();
        assert_eq!(stats.retained_nodes,6); // fixed coefficient copied twice
        assert_eq!(stats.retained_edges,4);
        for budget in [DecompositionBudget{retained_nodes:5,..decomposition_budget()},
            DecompositionBudget{retained_edges:3,..decomposition_budget()}]{
            assert!(matches!(p.decompose_additive(root,budget),Err(Gf2Error::StateBudget)));
        }
        assert_eq!(p.value(root),Some(25));
    }

    #[test]
    fn independent_group_updates_preserve_hidden_zero_product_metadata(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let z=leaf(&mut s,4);let w=leaf(&mut s,5);
        let product=s.product(&[x,y,z]).unwrap();
        let root=s.sum(&[product,w]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y,z,w],plan()).unwrap();
        let (mut d,_)=p.decompose_additive(root,decomposition_budget()).unwrap();
        d.apply(&[(x,0),(y,u128::MAX),(z,2)],update()).unwrap();
        assert_eq!(d.value(),5);
        assert_eq!(d.apply(&[(x,1),(w,0)],update()),Err(Gf2Error::Overflow));
        assert_eq!(d.input_value(w),Some(5));
        let r=d.apply(&[(x,1),(y,7),(w,0)],update()).unwrap();
        assert_eq!(d.value(),14);assert_eq!(r.update.rebuilt_products,1);
    }

    #[test]
    fn constant_root_has_no_mutable_group(){
        let mut s=session();let c=s.constant(17);
        let p=s.prepare_delta(&[c],&[],plan()).unwrap();
        let (mut d,stats)=p.decompose_additive(c,decomposition_budget()).unwrap();
        assert_eq!(stats.groups,0);assert_eq!(stats.retained_nodes,0);
        assert_eq!(d.constant(),17);assert_eq!(d.value(),17);
        assert_eq!(d.apply(&[],super::super::UpdateBudget{nodes:0,edges:0,arithmetic:0}),
            Ok(DecompositionUpdateStats::default()));
    }

    fn factor_budget()->FactorizationBudget{
        FactorizationBudget{decomposition:decomposition_budget(),
            temporary_nodes:10000,temporary_edges:10000,signature_entries:10000}
    }

    #[test]
    fn common_factor_extraction_separates_disjoint_mutable_supports(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let ab=s.product(&[a,b]).unwrap();let ac=s.product(&[a,c]).unwrap();
        let root=s.sum(&[ab,ac]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c],plan()).unwrap();
        let (mut f,stats)=p.decompose_multiplicative(root,factor_budget()).unwrap();
        assert_eq!(stats.factored_sums,1);
        assert_eq!(f.groups().map(|(ids,v)|(ids.to_vec(),v)).collect::<Vec<_>>(),
            vec![(vec![a],2),(vec![b,c],7)]);
        let r=f.apply(&[(b,8)],update()).unwrap();
        p.apply(&[(b,8)],update()).unwrap();
        assert_eq!(f.value(),24);assert_eq!(f.value(),p.value(root).unwrap());
        assert_eq!((r.visited_groups,r.changed_groups,r.reused_groups),(1,1,1));
        f.apply(&[(a,0),(c,6)],update()).unwrap();
        f.apply(&[(a,5)],update()).unwrap();
        assert_eq!(f.value(),70);
    }

    #[test]
    fn common_powers_and_nested_shared_factors_are_exact(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);let z=leaf(&mut s,4);
        let x2=s.product(&[x,x]).unwrap();
        let a=s.product(&[x2,y]).unwrap();let b=s.product(&[x2,z]).unwrap();
        let sum=s.sum(&[a,b,a]).unwrap();
        let root=s.product(&[sum,sum]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        let (mut f,stats)=p.decompose_multiplicative(root,factor_budget()).unwrap();
        assert_eq!(stats.groups,2);assert!(stats.extracted_occurrences>=2);
        for i in 0..32u128{
            let a=i%4;let b=i%5;let c=i%7;
            let edits=[(x,a),(y,b),(z,c)];
            f.apply(&edits,update()).unwrap();p.apply(&edits,update()).unwrap();
            assert_eq!(f.value(),a.pow(4)*(2*b+c).pow(2));
            assert_eq!(f.value(),p.value(root).unwrap());
        }
    }

    #[test]
    fn overlapping_factors_stay_in_one_group(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);let z=leaf(&mut s,4);
        let a=s.sum(&[x,y]).unwrap();let b=s.sum(&[y,z]).unwrap();
        let root=s.product(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        let (mut f,stats)=p.decompose_multiplicative(root,factor_budget()).unwrap();
        assert_eq!(stats.groups,1);
        assert_eq!(f.groups().next().unwrap().0,&[x,y,z]);
        f.apply(&[(y,7)],update()).unwrap();assert_eq!(f.value(),99);
    }

    #[test]
    fn zero_annihilator_keeps_hidden_factor_metadata_and_atomic_recovery(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);let z=leaf(&mut s,4);
        let root=s.product(&[x,y,z]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        let (mut f,_)=p.decompose_multiplicative(root,factor_budget()).unwrap();
        f.apply(&[(x,0),(y,u128::MAX),(z,2)],update()).unwrap();
        assert_eq!(f.value(),0);
        assert_eq!(f.apply(&[(x,1)],update()),Err(Gf2Error::Overflow));
        assert_eq!(f.input_value(x),Some(0));
        f.apply(&[(x,1),(y,7)],update()).unwrap();assert_eq!(f.value(),14);
        assert_eq!(f.apply(&[(z,9)],super::super::UpdateBudget{nodes:1,..update()}),
            Err(Gf2Error::StateBudget));
        assert_eq!(f.value(),14);assert_eq!(f.input_value(z),Some(2));
    }

    #[test]
    fn fixed_zero_factors_remove_dependencies_without_losing_input_ids(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        use crate::gf2::mobius::AffineSpace;
        let base=AffineSpace::full(1).unwrap();
        let a=AffineSpace::from_equations(1,&[(1,false)]).unwrap().unwrap();
        let b=AffineSpace::from_equations(1,&[(1,true)]).unwrap().unwrap();
        let zero=s.affine_count(base,vec![a,b]).unwrap();
        let dead=s.product(&[x,zero]).unwrap();
        let root=s.sum(&[dead,y]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        let (mut f,stats)=p.decompose_multiplicative(root,factor_budget()).unwrap();
        assert_eq!(stats.groups,1);
        let r=f.apply(&[(x,100)],super::super::UpdateBudget{nodes:1,edges:0,arithmetic:0}).unwrap();
        assert_eq!((r.inactive_edits,r.visited_groups),(1,0));
        assert_eq!(f.value(),3);assert_eq!(f.input_value(x),Some(100));
        assert_eq!(f.input_value(root),None);
    }

    #[test]
    fn factorization_limits_decline_without_mutating_the_source(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);
        let root=s.product(&[x,y]).unwrap();
        let p=s.prepare_delta(&[root],&[x,y],plan()).unwrap();
        for b in [FactorizationBudget{temporary_nodes:1,..factor_budget()},
            FactorizationBudget{temporary_edges:0,..factor_budget()},
            FactorizationBudget{signature_entries:0,..factor_budget()},
            FactorizationBudget{decomposition:DecompositionBudget{retained_nodes:1,..decomposition_budget()},
                ..factor_budget()}]{
            assert!(matches!(p.decompose_multiplicative(root,b),Err(Gf2Error::StateBudget)));
        }
        assert_eq!(p.value(root),Some(6));
    }

    #[test]
    fn factoring_a_zero_input_can_decline_if_residual_is_unrepresentable(){
        let mut s=session();let x=leaf(&mut s,2);let y=leaf(&mut s,3);let z=leaf(&mut s,4);
        let xy=s.product(&[x,y]).unwrap();let xz=s.product(&[x,z]).unwrap();
        let root=s.sum(&[xy,xz]).unwrap();
        let mut p=s.prepare_delta(&[root],&[x,y,z],plan()).unwrap();
        p.apply(&[(x,0),(y,u128::MAX),(z,1)],update()).unwrap();
        assert_eq!(p.value(root),Some(0));
        assert!(matches!(p.decompose_multiplicative(root,factor_budget()),Err(Gf2Error::Overflow)));
    }

    #[test]
    fn hybrid_extracts_factors_inside_independent_additive_components(){
        let mut s=session();
        let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let d=leaf(&mut s,5);let e=leaf(&mut s,6);
        let ab=s.product(&[a,b]).unwrap();
        let ac=s.product(&[a,c]).unwrap();
        let de=s.product(&[d,e]).unwrap();
        let root=s.sum(&[ab,ac,de]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c,d,e],plan()).unwrap();
        let (mut h,stats)=p.decompose_hybrid(root,factor_budget()).unwrap();
        assert_eq!(h.value(),44);
        assert!(stats.additive_splits>0);
        assert!(stats.multiplicative_splits>0);
        assert_eq!(stats.local_factorizations,1);
        // Changing a updates its factor, not both old ab and ac.
        let edit=[(a,7)];
        let fresh=h.apply(&edit,update()).unwrap();
        let original=p.apply(&edit,update()).unwrap();
        assert_eq!(h.value(),79);
        assert_eq!(h.value(),p.value(root).unwrap());
        assert!(fresh.visited_nodes<original.visited_nodes);
        for i in 0..64u128{
            let (x,y,z,u,v)=(i%5,i%7,i%3,i%11,i%13);
            let edits=[(a,x),(b,y),(c,z),(d,u),(e,v)];
            h.apply(&edits,update()).unwrap();p.apply(&edits,update()).unwrap();
            assert_eq!(h.value(),x*(y+z)+u*v);
            assert_eq!(h.value(),p.value(root).unwrap());
        }
    }

    #[test]
    fn alternating_nested_boundaries_and_shared_powers_remain_exact(){
        let mut s=session();
        let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let d=leaf(&mut s,5);let e=leaf(&mut s,6);let f=leaf(&mut s,7);
        let ab=s.product(&[a,b]).unwrap();
        let ac=s.product(&[a,c]).unwrap();
        let de=s.product(&[d,e]).unwrap();
        let inner=s.sum(&[ab,ac,de]).unwrap();
        let square=s.product(&[inner,inner,f]).unwrap();
        let one=s.constant(1);
        let root=s.sum(&[square,one]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c,d,e,f],plan()).unwrap();
        let (mut h,stats)=p.decompose_hybrid(root,factor_budget()).unwrap();
        assert!(stats.additive_splits>0&&stats.multiplicative_splits>0);
        assert_eq!(h.value(),44u128.pow(2)*7+1);
        for i in 0..32u128{
            let edits=[(a,i%3),(c,i%5),(f,i%7)];
            p.apply(&edits,update()).unwrap();h.apply(&edits,update()).unwrap();
            assert_eq!(h.value(),p.value(root).unwrap());
            assert_eq!(h.value(),((i%3)*(3+i%5)+30).pow(2)*(i%7)+1);
        }
    }

    #[test]
    fn overlapping_additive_regions_do_not_lose_shared_input_updates(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let c=leaf(&mut s,4);let d=leaf(&mut s,5);
        let ab=s.product(&[a,b]).unwrap();let bc=s.product(&[b,c]).unwrap();
        let cd=s.product(&[c,d]).unwrap();
        let root=s.sum(&[ab,bc,cd]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c,d],plan()).unwrap();
        let (mut h,_)=p.decompose_hybrid(root,factor_budget()).unwrap();
        for i in 0..32u128{
            let edits=[(b,i%4),(c,i%7)];
            h.apply(&edits,update()).unwrap();p.apply(&edits,update()).unwrap();
            assert_eq!(h.value(),p.value(root).unwrap());
        }
    }

    #[test]
    fn hybrid_budget_declines_and_atomic_updates_preserve_previous_results(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let c=leaf(&mut s,4);let ab=s.product(&[a,b]).unwrap();
        let root=s.sum(&[ab,c]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b,c],plan()).unwrap();
        for budget in [FactorizationBudget{temporary_nodes:1,..factor_budget()},
            FactorizationBudget{temporary_edges:0,..factor_budget()},
            FactorizationBudget{signature_entries:1,..factor_budget()},
            FactorizationBudget{decomposition:DecompositionBudget{
                retained_nodes:1,..decomposition_budget()},..factor_budget()}]{
            assert!(matches!(p.decompose_hybrid(root,budget),Err(Gf2Error::StateBudget)));
        }
        let (mut h,_)=p.decompose_hybrid(root,factor_budget()).unwrap();
        assert_eq!(h.apply(&[(a,u128::MAX)],update()),Err(Gf2Error::Overflow));
        assert_eq!(h.value(),10);assert_eq!(h.input_value(a),Some(2));
        assert_eq!(h.apply(&[(a,8)],super::super::UpdateBudget{nodes:1,..update()}),
            Err(Gf2Error::StateBudget));
        assert_eq!(h.value(),10);
        assert_eq!(p.value(root),Some(10));
    }

    #[test]
    fn hybrid_keeps_inactive_input_ids_and_constant_roots(){
        let mut s=session();let a=leaf(&mut s,2);
        use crate::gf2::mobius::AffineSpace;
        let base=AffineSpace::full(1).unwrap();
        let x=AffineSpace::from_equations(1,&[(1,false)]).unwrap().unwrap();
        let y=AffineSpace::from_equations(1,&[(1,true)]).unwrap().unwrap();
        let zero=s.affine_count(base,vec![x,y]).unwrap();
        let root=s.product(&[a,zero]).unwrap();
        let p=s.prepare_delta(&[root],&[a],plan()).unwrap();
        let (mut h,stats)=p.decompose_hybrid(root,factor_budget()).unwrap();
        assert_eq!(h.value(),0);assert_eq!(stats.retained_operations,0);
        let u=h.apply(&[(a,u128::MAX)],super::super::UpdateBudget{
            nodes:1,edges:0,arithmetic:0}).unwrap();
        assert_eq!(u.visited_nodes,1);assert_eq!(h.value(),0);
        assert_eq!(h.input_value(a),Some(u128::MAX));
        assert_eq!(h.input_value(root),None);
    }

    fn selection_budget()->SelectionBudget{
        SelectionBudget{preparation:factor_budget(),preview:update(),scenarios:100,scenario_edits:1000}
    }
    fn node_cost()->RepresentationCosts{
        RepresentationCosts{node:1,edge:0,arithmetic:0,retained_node:0,retained_edge:0,preparation:0}
    }
    #[test]
    fn selector_prefers_hybrid_for_repeated_common_factor_edits(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let d=leaf(&mut s,5);let e=leaf(&mut s,6);
        let ab=s.product(&[a,b]).unwrap();let ac=s.product(&[a,c]).unwrap();
        let de=s.product(&[d,e]).unwrap();let root=s.sum(&[ab,ac,de]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c,d,e],plan()).unwrap();
        let scenario=UpdateScenario{edits:vec![(a,7)],repetitions:100};
        let (mut selected,report)=p.select_representation(root,&[scenario],node_cost(),selection_budget()).unwrap();
        assert_eq!(report.selected,Representation::Hybrid);
        assert!(report.candidates[2].score.unwrap()<report.candidates[0].score.unwrap());
        assert_eq!(selected.value(),44);assert_eq!(selected.input_value(a),Some(2));
        let edits=[(a,8),(e,9)];
        selected.apply(&edits,update()).unwrap();p.apply(&edits,update()).unwrap();
        assert_eq!(selected.value(),p.value(root).unwrap());
    }

    #[test]
    fn ties_preserve_original_and_dry_runs_do_not_change_snapshot(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.sum(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let scenarios=[UpdateScenario{edits:vec![(a,8)],repetitions:2},
            UpdateScenario{edits:vec![(b,0)],repetitions:3}];
        let costs=RepresentationCosts{node:0,edge:0,arithmetic:0,
            retained_node:0,retained_edge:0,preparation:0};
        let (selected,r)=p.select_representation(root,&scenarios,costs,selection_budget()).unwrap();
        assert_eq!(r.selected,Representation::Original);
        assert!(r.candidates.iter().all(|c|c.score==Some(0)));
        assert_eq!(selected.value(),5);assert_eq!(selected.input_value(a),Some(2));
        assert_eq!(p.value(root),Some(5));
    }

    #[test]
    fn selector_declines_rewrites_with_new_intermediate_overflow(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let ab=s.product(&[a,b]).unwrap();let ac=s.product(&[a,c]).unwrap();
        let root=s.sum(&[ab,ac]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b,c],plan()).unwrap();
        let workload=[UpdateScenario{edits:vec![(a,0),(b,u128::MAX),(c,1)],repetitions:1}];
        let (mut selected,r)=p.select_representation(root,&workload,node_cost(),selection_budget()).unwrap();
        assert_eq!(r.selected,Representation::Original);
        assert_eq!(r.candidates[1].declined,Some(Gf2Error::Overflow));
        assert_eq!(r.candidates[2].declined,Some(Gf2Error::Overflow));
        selected.apply(&workload[0].edits,update()).unwrap();
        assert_eq!(selected.value(),0);assert_eq!(p.value(root),Some(14));
    }

    #[test]
    fn selector_reuses_baseline_when_rewrite_preparation_budget_declines(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.product(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let workload=[UpdateScenario{edits:vec![(a,4)],repetitions:1}];
        let b=SelectionBudget{preparation:FactorizationBudget{temporary_nodes:0,..factor_budget()},
            ..selection_budget()};
        let (selected,r)=p.select_representation(root,&workload,node_cost(),b).unwrap();
        assert_eq!(selected.route(),Representation::Original);
        assert_eq!(r.candidates[1].declined,Some(Gf2Error::StateBudget));
        assert_eq!(r.candidates[2].declined,Some(Gf2Error::StateBudget));
    }

    #[test]
    fn workload_validation_and_cumulative_preview_limits_are_atomic(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.sum(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let bad=[UpdateScenario{edits:vec![(a,8),(a,9)],repetitions:1}];
        assert!(matches!(p.select_representation(root,&bad,node_cost(),selection_budget()),Err(Gf2Error::InvalidShape)));
        let good=[UpdateScenario{edits:vec![(a,8)],repetitions:1},
            UpdateScenario{edits:vec![(b,9)],repetitions:1}];
        for budget in [SelectionBudget{scenarios:1,..selection_budget()},
            SelectionBudget{scenario_edits:1,..selection_budget()},
            SelectionBudget{preview:super::super::UpdateBudget{nodes:3,..update()},..selection_budget()}]{
            assert!(matches!(p.select_representation(root,&good,node_cost(),budget),Err(Gf2Error::StateBudget)));
        }
        assert_eq!(p.value(root),Some(5));
    }

    fn adaptive_policy()->AdaptiveRepresentationPolicy{
        AdaptiveRepresentationPolicy{costs:node_cost(),selection:selection_budget(),
            history_batches:4,history_edits:16,tune_every:2,minimum_samples:2,
            maximum_attempts:4,forecast_windows:10,minimum_saving:1}
    }

    #[test]
    fn online_replay_switches_to_hybrid_at_the_current_assignment(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let d=leaf(&mut s,5);let e=leaf(&mut s,6);
        let ab=s.product(&[a,b]).unwrap();let ac=s.product(&[a,c]).unwrap();
        let de=s.product(&[d,e]).unwrap();let root=s.sum(&[ab,ac,de]).unwrap();
        let mut p=s.prepare_delta(&[root],&[a,b,c,d,e],plan()).unwrap();
        let mut adaptive=p.adaptive_representation(root,adaptive_policy()).unwrap();
        assert!(adaptive.apply(&[(a,7)],update()).unwrap().tuning.is_none());
        let next=adaptive.apply(&[(a,8)],update()).unwrap().tuning.unwrap().unwrap();
        assert_eq!(next.selected,Representation::Hybrid);
        assert!(next.selected_score<next.incumbent_score);
        assert_eq!(adaptive.input_value(a),Some(8));
        assert_eq!(adaptive.value(),86);
        assert_eq!(adaptive.stats().retained_batches,0);
        p.apply(&[(a,8)],update()).unwrap();
        for i in 0..12u128{
            let edits=[(a,i%5),(d,i%7)];
            adaptive.apply(&edits,update()).unwrap();p.apply(&edits,update()).unwrap();
            assert_eq!(adaptive.value(),p.value(root).unwrap());
        }
        assert!(adaptive.stats().attempts<=adaptive_policy().maximum_attempts);
    }

    #[test]
    fn history_replays_real_sequential_assignments_and_evicted_prefixes(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.product(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let policy=AdaptiveRepresentationPolicy{history_batches:2,tune_every:100,..adaptive_policy()};
        let mut q=p.adaptive_representation(root,policy).unwrap();
        for edits in [vec![(a,0)],vec![(b,7)],vec![(a,5)],vec![(b,8)]]{
            q.apply(&edits,update()).unwrap();
        }
        assert_eq!(q.stats().retained_batches,2);
        let (mut reference,_)=historical_reference(&q).unwrap();
        assert_eq!(reference.value(),0);assert_eq!(reference.input_value(b),Some(7));
        replay_candidate(&mut reference,&q.history,update()).unwrap();
        assert_eq!(reference.value(),40);
        let report=q.tune().unwrap();
        assert_eq!(report.selected,Representation::Original);
        assert_eq!(q.value(),40);
    }

    #[test]
    fn tuning_failure_is_separate_from_successful_real_updates(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.sum(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let mut policy=adaptive_policy();
        policy.selection.preview.nodes=0;
        let mut q=p.adaptive_representation(root,policy).unwrap();
        q.apply(&[(a,4)],update()).unwrap();
        let result=q.apply(&[(b,5)],update()).unwrap();
        let decision=result.tuning.unwrap().unwrap();
        assert_eq!(decision.selected,Representation::Original);
        assert!(decision.candidates.iter().all(|c|c.declined==Some(Gf2Error::StateBudget)));
        assert_eq!(q.value(),9);
        let before=q.stats();
        assert_eq!(q.apply(&[(a,u128::MAX)],update()),Err(Gf2Error::Overflow));
        assert_eq!(q.stats(),before);assert_eq!(q.value(),9);
    }

    #[test]
    fn oversized_batches_reset_history_and_hysteresis_prevents_switching(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);let c=leaf(&mut s,4);
        let ab=s.product(&[a,b]).unwrap();let ac=s.product(&[a,c]).unwrap();
        let root=s.sum(&[ab,ac]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b,c],plan()).unwrap();
        let policy=AdaptiveRepresentationPolicy{history_edits:2,minimum_saving:u128::MAX,
            ..adaptive_policy()};
        let mut q=p.adaptive_representation(root,policy).unwrap();
        q.apply(&[(a,7)],update()).unwrap();
        q.apply(&[(a,8),(b,1),(c,2)],update()).unwrap();
        assert_eq!(q.stats().retained_batches,0);
        q.apply(&[(a,3)],update()).unwrap();
        let decision=q.apply(&[(a,4)],update()).unwrap().tuning.unwrap().unwrap();
        assert_eq!(decision.selected,Representation::Original);
        assert_eq!(q.stats().switches,0);assert_eq!(q.value(),12);
    }

    #[test]
    fn adaptive_rejects_discontinuous_or_unbounded_configuration(){
        let mut s=session();let a=leaf(&mut s,2);
        let p=s.prepare_delta(&[a],&[a],plan()).unwrap();
        for policy in [AdaptiveRepresentationPolicy{history_batches:0,..adaptive_policy()},
            AdaptiveRepresentationPolicy{history_edits:1001,..adaptive_policy()},
            AdaptiveRepresentationPolicy{forecast_windows:0,..adaptive_policy()}]{
            assert!(matches!(p.adaptive_representation(a,policy),Err(Gf2Error::InvalidShape)));
        }
        assert_eq!(p.value(a),Some(2));
    }

    fn parallel_delta_policy()->ParallelDeltaPolicy{
        ParallelDeltaPolicy{execution:crate::gf2::parallel::ParallelBudget{
            workers:4,states:10000,scratch_words:10000},
            retained_journal_words:10000,minimum_groups:2,minimum_reserved_nodes:0}
    }

    #[test]
    fn parallel_additive_updates_match_serial_and_reuse_untouched_groups(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let c=leaf(&mut s,4);let d=leaf(&mut s,5);let e=leaf(&mut s,6);
        let ab=s.product(&[a,b]).unwrap();
        let cd=s.product(&[c,d]).unwrap();
        let root=s.sum(&[ab,cd,e]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b,c,d,e],plan()).unwrap();
        let (mut serial,_)=p.decompose_additive(root,decomposition_budget()).unwrap();
        let (mut parallel,_)=p.decompose_additive(root,decomposition_budget()).unwrap();
        for i in 0..32u128{
            let edits=[(a,i%7),(c,i%11)];
            let expected=serial.apply(&edits,update()).unwrap();
            let got=parallel.try_apply_parallel(&edits,update(),parallel_delta_policy())
                .unwrap().unwrap();
            assert_eq!(got.update,expected);
            assert_eq!(got.update.reused_groups,1);
            assert_eq!(got.scheduling.jobs,2);
            assert_eq!(parallel.value(),serial.value());
            assert!(got.update.update.arithmetic<=got.reserved.arithmetic);
        }
    }

    #[test]
    fn parallel_reservation_declines_without_changing_inputs(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.sum(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let (mut d,_)=p.decompose_additive(root,decomposition_budget()).unwrap();
        let edits=[(a,7),(b,8)];
        let policy=parallel_delta_policy();
        for x in [
            ParallelDeltaPolicy{retained_journal_words:0,..policy},
            ParallelDeltaPolicy{execution:crate::gf2::parallel::ParallelBudget{
                states:1,..policy.execution},..policy},
            ParallelDeltaPolicy{execution:crate::gf2::parallel::ParallelBudget{
                scratch_words:0,..policy.execution},..policy},
            ParallelDeltaPolicy{minimum_groups:3,..policy},
            ParallelDeltaPolicy{minimum_reserved_nodes:3,..policy},
        ]{
            assert_eq!(d.try_apply_parallel(&edits,update(),x),Ok(None));
            assert_eq!(d.value(),5);assert_eq!(d.input_value(a),Some(2));
        }
        assert_eq!(d.try_apply_parallel(&edits,super::super::UpdateBudget{
            arithmetic:0,..update()},policy),Ok(None));
        d.apply(&edits,update()).unwrap();assert_eq!(d.value(),15);
    }

    #[test]
    fn parallel_root_overflow_does_not_publish_successful_worker_journals(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.sum(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let (mut d,_)=p.decompose_additive(root,decomposition_budget()).unwrap();
        let policy=parallel_delta_policy();
        assert_eq!(d.try_apply_parallel(&[(a,u128::MAX),(b,1)],update(),policy),
            Err(Gf2Error::Overflow));
        assert_eq!(d.input_value(a),Some(2));assert_eq!(d.input_value(b),Some(3));
        d.try_apply_parallel(&[(a,u128::MAX),(b,0)],update(),policy).unwrap().unwrap();
        d.try_apply_parallel(&[(a,0),(b,u128::MAX)],update(),policy).unwrap().unwrap();
        assert_eq!(d.value(),u128::MAX);
    }

    #[test]
    fn worker_failure_and_duplicate_edits_are_atomic(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let c=leaf(&mut s,4);let ab=s.product(&[a,b]).unwrap();
        let root=s.sum(&[ab,c]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b,c],plan()).unwrap();
        let (mut d,_)=p.decompose_additive(root,decomposition_budget()).unwrap();
        let policy=parallel_delta_policy();
        assert_eq!(d.try_apply_parallel(&[(a,u128::MAX),(c,0)],update(),policy),
            Err(Gf2Error::Overflow));
        assert_eq!(d.value(),10);assert_eq!(d.input_value(c),Some(4));
        assert_eq!(d.try_apply_parallel(&[(a,1),(a,2),(c,0)],update(),policy),
            Err(Gf2Error::InvalidShape));
        d.try_apply_parallel(&[(a,1),(c,0)],update(),policy).unwrap().unwrap();
        assert_eq!(d.value(),3);
    }

    #[test]
    fn scheduler_respects_concurrent_scratch_reservation(){
        let mut s=session();let a=leaf(&mut s,2);let b=leaf(&mut s,3);
        let root=s.sum(&[a,b]).unwrap();
        let p=s.prepare_delta(&[root],&[a,b],plan()).unwrap();
        let (mut d,_)=p.decompose_additive(root,decomposition_budget()).unwrap();
        // One singleton group requires exactly these logical words.
        let words=payload_words::<usize>()+payload_words::<(NodeId,u128)>();
        let policy=parallel_delta_policy();
        let policy=ParallelDeltaPolicy{execution:crate::gf2::parallel::ParallelBudget{
            scratch_words:words,..policy.execution},..policy};
        let result=d.try_apply_parallel(&[(a,7),(b,8)],update(),policy).unwrap().unwrap();
        assert_eq!(result.scheduling.peak_scratch_words,words);
        assert_eq!(result.scheduling.jobs,2);
        assert_eq!(d.value(),15);
    }
}
