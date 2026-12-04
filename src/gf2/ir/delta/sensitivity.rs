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
fn preview_group(group:&GroupPlan,edits:&[(NodeId,u128)],m:&mut super::Meter)
    ->Result<(Journal,u128),Gf2Error>
{
    let plan=&group.plan;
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
        if edits.len()>budget.nodes{return Err(Gf2Error::StateBudget);}
        let mut m=super::Meter{budget,stats:super::UpdateStats::default()};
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
        let mut stats=DecompositionUpdateStats{visited_groups:grouped.len(),
            reused_groups:self.groups.len()-grouped.len(),inactive_edits:inactive.len(),..Default::default()};
        let mut pending=Vec::new();
        for (g,edits) in grouped{
            let (journal,value)=preview_group(&self.groups[g],&edits,&mut m)?;
            if value!=self.groups[g].value{stats.changed_groups+=1;}
            pending.push((g,journal,value));
        }
        let mut value=self.value;
        // Remove all changed old group contributions before adding
        // the new ones. A simultaneous rise/fall cannot overflow just
        // because the groups happened to be processed in this order.
        for (g,_,new) in &pending{
            if *new!=self.groups[*g].value{value=super::sub(value,self.groups[*g].value,&mut m)?;}
        }
        for (g,_,new) in &pending{
            if *new!=self.groups[*g].value{value=super::add(value,*new,&mut m)?;}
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
}
