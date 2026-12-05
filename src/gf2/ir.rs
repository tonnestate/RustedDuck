//! Typed mathematical count IR. Immutable hash-consed (ordered-map interned)
//! expressions share exact scalar subresults. Binary factor products, affine
//! complements and quadratic phase equations use their respective exact
//! kernels, including exact rational-weighted parity tensor counts.
//! The result type remains a natural scalar, not a general SQL value.
use super::{self as gf2, Gf2Error, HybridBudget, BinaryWeight};
use super::dynamic::{self, BitVector, DynamicBasis, DynamicWeight};
use super::mobius::{self, AffineSpace};
use super::phase::{self, QuadraticPhase};
use super::branch::{self, BranchBudget};
use super::parallel::{self,ParallelPolicy};
use super::dynamic_recursive::{self,SeparatorParallelOptions};
use super::streaming::{self,StreamingPolicy,StreamingError};
use super::canonical::{self, CanonicalCount};
use std::collections::BTreeMap;
pub mod delta;
use crate::tensor::{TensorTrain, parity::{AxisBinding, ParityBudget, AdaptiveParityBudget,
    fusion::{FusedExpression,FusionBudget},streaming::{TensorStreamingPolicy,MemoryRoute}}};

// Optional rank normalization shares the existing per-expression work allowance.
const TENSOR_NORMALIZATION_SCRATCH:usize=65_536;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NodeId(usize);

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct LocalFactor {
    forms: Vec<BitVector>,
    weights: Vec<u128>,
}

impl LocalFactor {
    pub fn forms(&self) -> &[BitVector] { &self.forms }
    pub fn weights(&self) -> &[u128] { &self.weights }

    /// Canonical local coordinates: use RREF of the original row span,
    /// not the order of the supplied forms, and remove every translation
    /// symmetry of the reachable table using the existing support quotient.
    pub fn new(width: usize, forms: &[BitVector], weights: &[u128])
        -> Result<Self,Gf2Error>
    {
        if !(1..=3).contains(&forms.len()) || weights.len()!=1usize<<forms.len()
            || forms.iter().any(|f| f.width()!=width)
        {return Err(Gf2Error::InvalidShape);}
        let basis=DynamicBasis::from_rows(width,forms)?;
        let mut canonical:Vec<_>=basis.vectors().cloned().collect();
        // Clear lower pivots from higher rows, obtaining unique RREF.
        for i in 0..canonical.len() {
            let (low,high)=canonical.split_at_mut(i+1);
            let row=&low[i];
            let pivot=row.highest().ok_or(Gf2Error::NonIntegral)?;
            for other in high {
                if other.get(pivot)==Some(true) {other.xor_assign(row)?;}
            }
        }
        let coords=DynamicBasis::from_rows(width,&canonical)?;
        let small:Vec<u128>=forms.iter().map(|f| {
            let v=coords.coordinates(f.clone())?.ok_or(Gf2Error::NonIntegral)?;
            Ok(v.words().first().copied().unwrap_or(0) as u128)
        }).collect::<Result<_,Gf2Error>>()?;
        let reduced=gf2::reduce_local(canonical.len(),&BinaryWeight{forms:&small,weights})?;
        let mut lifted=Vec::new();
        for row in reduced.forms {
            let mut v=BitVector::zero(width);
            for (i,b) in canonical.iter().enumerate() {
                if row>>i&1!=0 {v.xor_assign(b)?;}
            }
            lifted.push(v);
        }
        // Canonicalize the effective subspace itself, not just the input
        // span: different redundant presentations must have the same key.
        let mut effective:Vec<_>=DynamicBasis::from_rows(width,&lifted)?.vectors().cloned().collect();
        for i in 0..effective.len() {
            let (low,high)=effective.split_at_mut(i+1);
            let row=&low[i];
            let pivot=row.highest().ok_or(Gf2Error::NonIntegral)?;
            for other in high {
                if other.get(pivot)==Some(true) {other.xor_assign(row)?;}
            }
        }
        let basis=DynamicBasis::from_rows(width,&effective)?;
        let mut map=Vec::new();
        for row in lifted {
            let c=basis.coordinates(row)?.ok_or(Gf2Error::NonIntegral)?;
            map.push(c.words().first().copied().unwrap_or(0) as u128);
        }
        let table=(0..1usize<<effective.len()).map(|x|
            reduced.weights[gf2::parity_index(&map,x as u128)]).collect();
        Ok(Self{forms:effective,weights:table})
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Node {
    Constant(u128),
    CanonicalCount(CanonicalCount),
    Sum(Vec<NodeId>),
    Product(Vec<NodeId>),
    BinaryCount {width:usize, factors:Vec<LocalFactor>},
    AffineCount {base:AffineSpace, forbidden:Vec<AffineSpace>},
    PhaseCount {base:AffineSpace, phases:Vec<QuadraticPhase>},
    TensorParityCount {width:usize, tensor:TensorTrain, axes:Vec<AxisBinding>},
    FusedCount(FusedExpression),
}

/// IDs belong to one program. All dependencies precede their parent;
/// immutable nodes cannot create cycles. Identical keys share a node.
pub struct Program {
    nodes:Vec<Node>,
    interned:BTreeMap<Node,NodeId>,
    normalization_work:usize,
}

impl Default for Program {
    fn default()->Self {Self::with_normalization_budget(65_536)}
}

impl Program {
    pub fn new()->Self {Self::default()}
    /// Per-expression allowance for optional exact orbit normalization.
    /// Zero disables this extra path, retaining the original evaluator.
    /// The allowance is an operation proxy, not a latency or byte cap.
    pub fn with_normalization_budget(normalization_work:usize)->Self{
        Self{nodes:Vec::new(),interned:BTreeMap::new(),normalization_work}
    }

    fn certified_count(&mut self,certificate:CanonicalCount)->NodeId{
        if certificate.is_zero(){self.constant(0)}
        else{self.intern(Node::CanonicalCount(certificate))}
    }
    pub fn len(&self)->usize {self.nodes.len()}
    pub fn is_empty(&self)->bool {self.nodes.is_empty()}

    fn intern(&mut self,node:Node)->NodeId {
        if let Some(&id)=self.interned.get(&node){return id;}
        let id=NodeId(self.nodes.len());
        self.nodes.push(node.clone());
        self.interned.insert(node,id);
        id
    }

    pub fn constant(&mut self,value:u128)->NodeId {self.intern(Node::Constant(value))}

    fn check(&self,id:NodeId)->Result<(),Gf2Error> {
        if id.0<self.nodes.len(){Ok(())}else{Err(Gf2Error::InvalidShape)}
    }

    /// Bounded associative normalization. Repeated edges retain their
    /// multiplicity. On a shared DAG that would expand too far, keep
    /// its compact original expression instead of distributing it.
    fn flatten_associative(&self,children:&[NodeId],product:bool)->Option<Vec<NodeId>>{
        let mut remaining=self.normalization_work.min(4096);
        if children.len()>remaining{return None;}
        let mut pending=children.to_vec();
        let mut leaves=Vec::new();
        while let Some(id)=pending.pop(){
            remaining=remaining.checked_sub(1)?;
            let nested=match &self.nodes[id.0]{
                Node::Product(c) if product=>Some(c),
                Node::Sum(c) if !product=>Some(c),
                _=>None,
            };
            if let Some(c)=nested{
                if c.len().checked_add(pending.len())?>remaining{return None;}
                pending.extend_from_slice(c);
            }else{
                leaves.push(id);
            }
        }
        Some(leaves)
    }

    pub fn sum(&mut self,children:&[NodeId])->Result<NodeId,Gf2Error> {
        for &id in children {self.check(id)?;}
        let flattened=self.flatten_associative(children,false);
        let children=flattened.as_deref().unwrap_or(children);
        let mut nodes=Vec::new();
        let mut constant=0u128;
        for &id in children {
            match &self.nodes[id.0] {
                Node::Constant(v)=>constant=constant.checked_add(*v).ok_or(Gf2Error::Overflow)?,
                _=>nodes.push(id),
            }
        }
        if constant!=0{nodes.push(self.constant(constant));}
        nodes.sort_unstable();
        Ok(match nodes.as_slice(){
            []=>self.constant(0),[a]=>*a,_=>self.intern(Node::Sum(nodes)),
        })
    }

    pub fn product(&mut self,children:&[NodeId])->Result<NodeId,Gf2Error> {
        for &id in children {self.check(id)?;}
        let flattened=self.flatten_associative(children,true);
        let children=flattened.as_deref().unwrap_or(children);
        if children.iter().any(|id|self.nodes[id.0]==Node::Constant(0)){
            return Ok(self.constant(0));
        }
        let mut nodes=Vec::new();
        let mut constant=1u128;
        for &id in children {
            match &self.nodes[id.0] {
                Node::Constant(v)=>constant=constant.checked_mul(*v).ok_or(Gf2Error::Overflow)?,
                _=>nodes.push(id),
            }
        }
        if constant!=1{nodes.push(self.constant(constant));}
        nodes.sort_unstable();
        Ok(match nodes.as_slice(){
            []=>self.constant(1),[a]=>*a,_=>self.intern(Node::Product(nodes)),
        })
    }

    /// Pointwise factor fusion. Equal effective scopes have identical
    /// coordinate order, so table multiplication preserves semantics.
    /// If fusion would overflow, retain both factors instead.
    pub fn binary_count(&mut self,width:usize,blocks:&[DynamicWeight<'_>])
        ->Result<NodeId,Gf2Error>
    {
        let mut factors=Vec::new();
        for b in blocks {factors.push(LocalFactor::new(width,b.forms,b.weights)?);}
        if factors.iter().any(|f|f.weights.iter().all(|&w|w==0)){
            return Ok(self.constant(0));
        }
        let mut constant=1u128;
        let mut active=Vec::new();
        for f in factors {
            if f.forms.is_empty(){
                constant=constant.checked_mul(f.weights[0]).ok_or(Gf2Error::Overflow)?;
            }else{active.push(f);}
        }
        // Every successful fusion removes a factor. Renormalization may
        // expose new equal effective scopes; iterate to a fixed point.
        loop {
            let previous=active.len();
            active.sort();
            let mut fused:Vec<LocalFactor>=Vec::new();
            for f in active {
                if let Some(last)=fused.last_mut(){
                    if last.forms==f.forms {
                        if let Some(weights)=last.weights.iter().zip(&f.weights)
                            .map(|(&a,&b)|a.checked_mul(b)).collect::<Option<Vec<_>>>()
                        {
                            last.weights=weights;
                            continue;
                        }
                    }
                }
                fused.push(f);
            }
            if fused.iter().any(|f|f.weights.iter().all(|&w|w==0)){
                return Ok(self.constant(0));
            }
            let mut normalized=Vec::new();
            for f in fused {
                let f=LocalFactor::new(width,&f.forms,&f.weights)?;
                if f.forms.is_empty(){
                    constant=constant.checked_mul(f.weights[0]).ok_or(Gf2Error::Overflow)?;
                }else{normalized.push(f);}
            }
            normalized.sort();
            active=normalized;
            if active.len()==previous{break;}
        }
        // Normalization is optional and bounded. Equal certificates
        // encode equal counts by exact factorization and affine bijection,
        // not by comparing sampled values or already computed totals.
        if self.normalization_work!=0{
            let blocks:Vec<_>=active.iter().map(|f|
                DynamicWeight{forms:&f.forms,weights:&f.weights}).collect();
            if let Some(key)=canonical::canonicalize(width,&blocks,self.normalization_work)?{
                if let Some(key)=key.scaled(constant){
                    return Ok(self.certified_count(key));
                }
            }
        }
        let id=self.intern(Node::BinaryCount{width,factors:active});
        if constant==1{Ok(id)}else{
            let scalar=self.constant(constant);
            self.product(&[id,scalar])
        }
    }

    pub fn affine_count(&mut self,base:AffineSpace,mut forbidden:Vec<AffineSpace>)
        ->Result<NodeId,Gf2Error>
    {
        if forbidden.iter().any(|s|s.width()!=base.width()){return Err(Gf2Error::InvalidShape);}
        let mut clipped=Vec::new();
        for s in forbidden.drain(..){
            if let Some(s)=base.intersect(&s)?{
                if s==base{return Ok(self.constant(0));}
                clipped.push(s);
            }
        }
        clipped.sort();
        clipped.dedup();
        if self.normalization_work!=0{
            if let Some(key)=canonical::from_affine_cover(&base,&clipped,self.normalization_work)?{
                return Ok(self.certified_count(key));
            }
        }
        Ok(self.intern(Node::AffineCount{base,forbidden:clipped}))
    }

    /// A signed/rational tensor expression may enter this natural-count
    /// IR only if its evaluated result is an exact nonnegative integer.
    /// Full structural keys preserve cache correctness across representations.
    pub fn tensor_parity_count(&mut self,width:usize,tensor:TensorTrain,axes:Vec<AxisBinding>)
        ->Result<NodeId,Gf2Error>
    {
        if tensor.shape().len()!=axes.len() || tensor.shape().iter().zip(&axes).any(|(&n,a)|
            n!=a.numerators().len() || a.forms().iter().any(|f|f.width()!=width))
        {return Err(Gf2Error::InvalidShape);}
        if axes.iter().any(|a|a.numerators().iter().all(|&x|x==0)){
            return Ok(self.constant(0));
        }
        let tensor=if self.normalization_work!=0&&tensor.ranks().iter().any(|&r|r>1){
            let mut work=self.normalization_work;
            tensor.compact_for_storage(TENSOR_NORMALIZATION_SCRATCH,&mut work).unwrap_or(tensor)
        }else{tensor};
        Ok(self.intern(Node::TensorParityCount{width,tensor,axes}))
    }

    /// Sum a pointwise product on a common domain. In contrast,
    /// product() multiplies already-contracted scalar results.
    pub fn fused_count(&mut self,expression:FusedExpression)->NodeId{
        let expression=if self.normalization_work!=0{
            let mut work=self.normalization_work;
            expression.compact_storage(TENSOR_NORMALIZATION_SCRATCH,&mut work)
        }else{expression};
        self.intern(Node::FusedCount(expression))
    }

    pub fn phase_count(&mut self,base:AffineSpace,mut phases:Vec<QuadraticPhase>)
        ->Result<NodeId,Gf2Error>
    {
        if phases.iter().any(|p|p.width()!=base.width()){return Err(Gf2Error::InvalidShape);}
        phases.sort();
        phases.dedup();
        if self.normalization_work!=0{
            if let Some(key)=canonical::from_phases(&base,&phases,self.normalization_work)?{
                return Ok(self.certified_count(key));
            }
        }
        Ok(self.intern(Node::PhaseCount{base,phases}))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrBudget {
    /// Maximum distinct newly evaluated DAG nodes in a session.
    pub nodes:usize,
    /// Independent per-contraction allowances, not a global operation cap.
    pub hybrid:HybridBudget,
    pub branching:BranchBudget,
    /// For tensor parity nodes this also bounds live frequency support.
    /// hybrid.spectral_products bounds arithmetic work per tensor route.
    pub dynamic_states:usize,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct IrStats {
    pub evaluated:usize,
    pub reused:usize,
    pub canonical:usize,
    pub parallel_binary:usize,
    pub parallel_separator:usize,
    pub streamed_binary:usize,
    pub streamed_tensor:usize,
    pub tensor_streaming_declined:usize,
    pub streaming_declined:usize,
    pub fixed_binary:usize,
    pub dynamic_binary:usize,
    pub affine:usize,
    pub phase:usize,
    pub tensor_parity:usize,
    pub fused:usize,
}

/// Memoized execution of an immutable program. Only successful exact
/// results enter the cache. An iterative dependency walk avoids recursion
/// on deep scalar DAGs; a node is charged before its computation.
pub struct Evaluator<'a> {
    program:&'a Program,
    budget:IrBudget,
    parallel_policy:Option<ParallelPolicy>,
    separator_policy:Option<SeparatorParallelOptions>,
    streaming_policy:Option<StreamingPolicy>,
    tensor_streaming_policy:Option<TensorStreamingPolicy>,
    cache:BTreeMap<NodeId,u128>,
    stats:IrStats,
}

impl<'a> Evaluator<'a> {
    pub fn new(program:&'a Program,budget:IrBudget)->Self {
        Self{program,budget,parallel_policy:None,separator_policy:None,streaming_policy:None,tensor_streaming_policy:None,cache:BTreeMap::new(),stats:IrStats::default()}
    }
    pub fn stats(&self)->IrStats {self.stats}
    pub fn set_parallel_policy(&mut self,policy:Option<ParallelPolicy>){self.parallel_policy=policy;}
    pub fn set_separator_policy(&mut self,policy:Option<SeparatorParallelOptions>){self.separator_policy=policy;}
    /// Best-effort opt-in route. Its budgets constrain only streaming,
    /// not subsequent serial or parallel fallback attempts.
    pub fn set_streaming_policy(&mut self,policy:Option<StreamingPolicy>){self.streaming_policy=policy;}
    /// Allow tensor spill after the exact in-memory path declines.
    pub fn set_tensor_streaming_policy(&mut self,policy:Option<TensorStreamingPolicy>){self.tensor_streaming_policy=policy;}

    pub fn evaluate(&mut self,root:NodeId)->Result<u128,Gf2Error>{
        self.program.check(root)?;
        let mut stack=vec![(root,false)];
        while let Some((id,ready))=stack.pop(){
            if self.cache.contains_key(&id){
                self.stats.reused=self.stats.reused.saturating_add(1);
                continue;
            }
            let node=&self.program.nodes[id.0];
            if !ready {
                stack.push((id,true));
                if let Node::Sum(children)|Node::Product(children)=node {
                    for &child in children.iter().rev(){stack.push((child,false));}
                }
                continue;
            }
            if self.stats.evaluated>=self.budget.nodes{return Err(Gf2Error::StateBudget);}
            self.stats.evaluated+=1;
            let value=match node{
                Node::Constant(v)=>*v,
                Node::CanonicalCount(key)=>{
                    self.stats.canonical+=1;
                    key.value()?
                }
                Node::Sum(children)=>children.iter().try_fold(0u128,|a,id|
                    a.checked_add(self.cache[id]).ok_or(Gf2Error::Overflow))?,
                Node::Product(children)=>{
                    if children.iter().any(|id|self.cache[id]==0){0}else{
                        children.iter().try_fold(1u128,|a,id|
                            a.checked_mul(self.cache[id]).ok_or(Gf2Error::Overflow))?
                    }
                }
                Node::BinaryCount{width,factors}=>{
                    let blocks:Vec<_>=factors.iter().map(|f|DynamicWeight{
                        forms:&f.forms,weights:&f.weights}).collect();
                    let streaming_result=if let Some(policy)=&self.streaming_policy{
                        match streaming::contract(*width,&blocks,&policy.directory,policy.budget){
                            Ok(result)=>Some(result),
                            Err(StreamingError::Math(e @ (Gf2Error::InvalidShape|Gf2Error::NonIntegral)))=>return Err(e),
                            Err(_)=>{
                                self.stats.streaming_declined+=1;
                                None
                            }
                        }
                    }else{None};
                    let parallel_result=if streaming_result.is_some(){None}
                    else if let Some(policy)=self.parallel_policy{
                        match parallel::try_contract(*width,&blocks,policy){
                            Ok(result)=>result,
                            Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
                            Err(Gf2Error::InvalidShape)=>return Err(Gf2Error::InvalidShape),
                            Err(_)=>None,
                        }
                    }else{None};
                    let separator_result=if streaming_result.is_none()&&parallel_result.is_none(){
                        if let Some(policy)=self.separator_policy{
                            let budget=self.budget.hybrid.recursive;
                            let options=gf2::recursive::RecursiveOptions{
                                extra_cut_checks:budget.nodes.saturating_mul(16).min(65536),
                                memo_entries:budget.nodes.min(1024),memo_words:65536,
                            };
                            dynamic_recursive::try_parallel_separator(*width,&blocks,budget,options,policy)?
                        }else{None}
                    }else{None};
                    if let Some(result)=streaming_result{
                        self.stats.streamed_binary+=1;
                        result.value
                    }else if let Some(result)=parallel_result{
                        self.stats.parallel_binary+=1;
                        result.value
                    }else if let Some(result)=separator_result{
                        self.stats.parallel_separator+=1;
                        result.contraction.result.value
                    }else if *width<=128 {
                        let forms:Vec<Vec<u128>>=factors.iter().map(|f|f.forms.iter().map(|v|{
                            let lo=v.words().first().copied().unwrap_or(0) as u128;
                            let hi=v.words().get(1).copied().unwrap_or(0) as u128;
                            lo|(hi<<64)
                        }).collect()).collect();
                        let fixed:Vec<_>=factors.iter().zip(&forms).map(|(f,forms)|
                            BinaryWeight{forms,weights:&f.weights}).collect();
                        self.stats.fixed_binary+=1;
                        gf2::contract_hybrid_ranked(*width,&fixed,self.budget.hybrid,
                            self.budget.branching)?.value()
                    }else{
                        self.stats.dynamic_binary+=1;
                        match dynamic::contract_compressed(*width,&blocks,self.budget.hybrid){
                            Ok(Some(r))=>r.value,
                            Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
                            _=>match dynamic::contract(*width,&blocks,self.budget.dynamic_states){
                                Ok(r)=>r.value,
                                Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
                                Err(_)=>match dynamic::contract_blockwise(*width,&blocks,
                                    self.budget.dynamic_states){
                                    Ok(r)=>r.value,
                                    Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
                                    Err(_)=>gf2::dynamic_recursive::contract(*width,&blocks,
                                        self.budget.hybrid.recursive)?.value,
                                },
                            },
                        }
                    }
                }
                Node::AffineCount{base,forbidden}=>{
                    self.stats.affine+=1;
                    match branch::count_cover(base,forbidden,self.budget.branching){
                        Ok(Some(r))=>r.value,
                        Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
                        _=>mobius::count_excluding_propagated(base,forbidden,
                            self.budget.hybrid.mobius)?.value,
                    }
                }
                Node::PhaseCount{base,phases}=>{
                    self.stats.phase+=1;
                    phase::count_phases(base,phases,self.budget.hybrid.phase_sums)?.value
                }
                Node::FusedCount(expression)=>{
                    self.stats.fused+=1;
                    let budget=FusionBudget{preparation:self.budget.hybrid.spectral_products,
                        execution:AdaptiveParityBudget{
                            spectral:ParityBudget{work:self.budget.hybrid.spectral_products,
                                support:self.budget.dynamic_states},
                            primal_states:self.budget.dynamic_states,
                            primal_work:self.budget.hybrid.spectral_products,
                        }};
                    let value=if let Some(policy)=&self.tensor_streaming_policy{
                        let r=expression.contract_memory_adaptive(budget,policy)?.contraction;
                        self.stats.streamed_tensor+=usize::from(r.route==MemoryRoute::DiskFourier);
                        self.stats.tensor_streaming_declined+=usize::from(r.streaming_declined);
                        r.result.value
                    }else{expression.contract(budget)?.result.value};
                    value.natural().ok_or(Gf2Error::NonIntegral)?
                }
                Node::TensorParityCount{width,tensor,axes}=>{
                    self.stats.tensor_parity+=1;
                    let budget=AdaptiveParityBudget{
                        spectral:ParityBudget{work:self.budget.hybrid.spectral_products,
                            support:self.budget.dynamic_states},
                        primal_states:self.budget.dynamic_states,
                        primal_work:self.budget.hybrid.spectral_products,
                    };
                    let value=if let Some(policy)=&self.tensor_streaming_policy{
                        let r=tensor.contract_parity_memory_adaptive(*width,axes,budget,policy)?;
                        self.stats.streamed_tensor+=usize::from(r.route==MemoryRoute::DiskFourier);
                        self.stats.tensor_streaming_declined+=usize::from(r.streaming_declined);
                        r.result.value
                    }else{tensor.contract_parity_adaptive(*width,axes,budget)?.result.value};
                    value.natural().ok_or(Gf2Error::NonIntegral)?
                }
            };
            self.cache.insert(id,value);
        }
        self.cache.get(&root).copied().ok_or(Gf2Error::NonIntegral)
    }
}

/// An append-only program and its persistent exact scalar cache.
/// Node identities remain stable when new expressions are constructed.
/// No mutable Program reference is exposed, preventing stale identities
/// from being reused for unrelated expressions.
pub struct Session {
    program:Program,
    budget:IrBudget,
    parallel_policy:Option<ParallelPolicy>,
    separator_policy:Option<SeparatorParallelOptions>,
    streaming_policy:Option<StreamingPolicy>,
    tensor_streaming_policy:Option<TensorStreamingPolicy>,
    cache:BTreeMap<NodeId,u128>,
    stats:IrStats,
}

impl Session {
    pub fn new(budget:IrBudget)->Self{
        Self::with_normalization_budget(budget,65_536)
    }

    pub fn with_normalization_budget(budget:IrBudget,normalization_work:usize)->Self{
        Self{program:Program::with_normalization_budget(normalization_work),
            budget,parallel_policy:None,separator_policy:None,streaming_policy:None,tensor_streaming_policy:None,cache:BTreeMap::new(),stats:IrStats::default()}
    }

    pub fn program(&self)->&Program{&self.program}
    pub fn stats(&self)->IrStats{self.stats}
    pub fn cached_nodes(&self)->usize{self.cache.len()}

    /// Budget changes do not invalidate exact cached results. The node
    /// allowance applies cumulatively to newly attempted nodes.
    pub fn set_budget(&mut self,budget:IrBudget){self.budget=budget;}
    /// Explicit opt-in; previously cached exact values remain valid.
    pub fn set_parallel_policy(&mut self,policy:Option<ParallelPolicy>){self.parallel_policy=policy;}
    pub fn set_separator_policy(&mut self,policy:Option<SeparatorParallelOptions>){self.separator_policy=policy;}
    /// Best-effort opt-in route. Its budgets constrain only streaming,
    /// not subsequent serial or parallel fallback attempts.
    pub fn set_streaming_policy(&mut self,policy:Option<StreamingPolicy>){self.streaming_policy=policy;}
    /// Allow tensor spill after the exact in-memory path declines.
    pub fn set_tensor_streaming_policy(&mut self,policy:Option<TensorStreamingPolicy>){self.tensor_streaming_policy=policy;}

    pub fn constant(&mut self,value:u128)->NodeId{self.program.constant(value)}
    pub fn sum(&mut self,children:&[NodeId])->Result<NodeId,Gf2Error>{
        self.program.sum(children)
    }
    pub fn product(&mut self,children:&[NodeId])->Result<NodeId,Gf2Error>{
        self.program.product(children)
    }
    pub fn binary_count(&mut self,width:usize,blocks:&[DynamicWeight<'_>])
        ->Result<NodeId,Gf2Error>
    {
        self.program.binary_count(width,blocks)
    }
    pub fn affine_count(&mut self,base:AffineSpace,forbidden:Vec<AffineSpace>)
        ->Result<NodeId,Gf2Error>
    {
        self.program.affine_count(base,forbidden)
    }
    pub fn phase_count(&mut self,base:AffineSpace,phases:Vec<QuadraticPhase>)
        ->Result<NodeId,Gf2Error>
    {
        self.program.phase_count(base,phases)
    }
    pub fn tensor_parity_count(&mut self,width:usize,tensor:TensorTrain,axes:Vec<AxisBinding>)
        ->Result<NodeId,Gf2Error>
    {
        self.program.tensor_parity_count(width,tensor,axes)
    }
    pub fn fused_count(&mut self,expression:FusedExpression)->NodeId{
        self.program.fused_count(expression)
    }

    /// Keep completed exact subresults even if a later node declines.
    /// No approximate, failed, or unfinished computation enters the cache.
    pub fn evaluate(&mut self,root:NodeId)->Result<u128,Gf2Error>{
        let mut eval=Evaluator{
            program:&self.program,budget:self.budget,parallel_policy:self.parallel_policy,
            separator_policy:self.separator_policy,streaming_policy:self.streaming_policy.clone(),
            tensor_streaming_policy:self.tensor_streaming_policy.clone(),
            cache:std::mem::take(&mut self.cache),stats:self.stats,
        };
        let value=eval.evaluate(root);
        self.cache=eval.cache;
        self.stats=eval.stats;
        value
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(width:usize,indices:&[usize])->BitVector{
        BitVector::from_indices(width,indices).unwrap()
    }
    fn budget()->IrBudget{
        IrBudget{nodes:1024,dynamic_states:1024,
            hybrid:HybridBudget{states:1024,spectral_products:1024,phase_sums:1024,
                mobius:mobius::MobiusBudget{intersections:1024,terms:128},
                recursive:gf2::recursive::RecursiveBudget{nodes:1024,interfaces:1024}},
            branching:BranchBudget{nodes:1024,intersections:1024}}
    }

    #[test]
    fn canonical_local_factor_ignores_port_order_and_redundant_forms(){
        let a=v(4,&[0]);
        let b=v(4,&[1]);
        let c=v(4,&[0,1]);
        let f=LocalFactor::new(4,&[a.clone(),b.clone()],&[1,2,3,4]).unwrap();
        let g=LocalFactor::new(4,&[b.clone(),a.clone()],&[1,3,2,4]).unwrap();
        assert_eq!(f,g);
        let h=LocalFactor::new(4,&[a,b],&[5,7,7,5]).unwrap();
        let j=LocalFactor::new(4,&[c],&[5,7]).unwrap();
        assert_eq!(h,j);
    }

    #[test]
    fn fused_indicator_is_idempotent_and_interned(){
        let forms=[v(3,&[0]),v(3,&[1])];
        let f=DynamicWeight{forms:&forms,weights:&[1,1,1,0]};
        let mut p=Program::with_normalization_budget(0);
        let a=p.binary_count(3,&[f.clone()]).unwrap();
        let b=p.binary_count(3,&[f.clone(),f]).unwrap();
        assert_eq!(a,b);
        let sum=p.sum(&[a,b]).unwrap();
        let mut e=Evaluator::new(&p,budget());
        assert_eq!(e.evaluate(sum),Ok(12));
        assert_eq!(e.stats().fixed_binary,1);
        assert!(e.stats().reused>=1);
        assert_eq!(e.evaluate(a),Ok(6));
        assert_eq!(e.stats().fixed_binary,1);
    }

    #[test]
    fn mixed_representations_and_arithmetic_share_exact_results(){
        let mut p=Program::with_normalization_budget(0);
        let base=AffineSpace::full(3).unwrap();
        let defect=AffineSpace::from_equations(3,&[(1,true),(2,true)]).unwrap().unwrap();
        let a=p.affine_count(base.clone(),vec![defect.clone(),defect]).unwrap();
        let mut q=QuadraticPhase::new(3).unwrap();
        q.add_product(1,false,2,false).unwrap();
        let b=p.phase_count(base,vec![q.clone(),q]).unwrap();
        let c=p.product(&[a,b]).unwrap();
        assert_eq!(p.product(&[b,a]).unwrap(),c);
        let mut e=Evaluator::new(&p,budget());
        assert_eq!(e.evaluate(c),Ok(36));
        assert_eq!(e.stats().affine,1);
        assert_eq!(e.stats().phase,1);
    }

    #[test]
    fn large_dynamic_program_reuses_the_existing_kernel(){
        let forms:Vec<_>=(0..256).map(|i|[v(256,&[i])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,0]}).collect();
        let mut p=Program::new();
        let root=p.binary_count(256,&blocks).unwrap();
        let mut e=Evaluator::new(&p,budget());
        assert_eq!(e.evaluate(root),Ok(1));
        assert_eq!(e.stats().dynamic_binary,1);
    }

    #[test]
    fn zero_annihilation_precedes_scalar_overflow(){
        let mut p=Program::new();
        let zero=p.constant(0);
        let large=p.constant(u128::MAX);
        assert_eq!(p.product(&[large,large,zero]),Ok(zero));
        assert_eq!(p.sum(&[large,large]),Err(Gf2Error::Overflow));
    }

    #[test]
    fn budget_declines_without_caching_a_false_answer(){
        let mut p=Program::new();
        let forms=[v(2,&[0])];
        let root=p.binary_count(2,&[DynamicWeight{forms:&forms,weights:&[1,0]}]).unwrap();
        let mut b=budget();b.nodes=0;
        let mut e=Evaluator::new(&p,b);
        assert_eq!(e.evaluate(root),Err(Gf2Error::StateBudget));
        assert_eq!(e.stats().evaluated,0);
    }

    #[test]
    fn fusion_reduces_again_until_effective_scopes_stabilize(){
        let ab=[v(2,&[0]),v(2,&[1])];
        let parity=[v(2,&[0,1])];
        let mut p=Program::new();
        let expanded=p.binary_count(2,&[
            DynamicWeight{forms:&ab,weights:&[1,1,3,2]},
            DynamicWeight{forms:&ab,weights:&[2,3,1,1]},
            DynamicWeight{forms:&parity,weights:&[5,7]},
        ]).unwrap();
        let compact=p.binary_count(2,&[
            DynamicWeight{forms:&parity,weights:&[10,21]},
        ]).unwrap();
        assert_eq!(expanded,compact);
        let mut e=Evaluator::new(&p,budget());
        assert_eq!(e.evaluate(expanded),Ok(62));
    }

    #[test]
    fn session_retains_exact_subresults_across_new_roots(){
        let mut session=Session::with_normalization_budget(budget(),0);
        let forms=[v(3,&[0]),v(3,&[1])];
        let a=session.binary_count(3,&[DynamicWeight{forms:&forms,weights:&[1,1,1,0]}]).unwrap();
        assert_eq!(session.evaluate(a),Ok(6));
        let b=session.binary_count(3,&[DynamicWeight{forms:&forms,weights:&[1,0,0,0]}]).unwrap();
        let root=session.sum(&[a,b]).unwrap();
        assert_eq!(session.evaluate(root),Ok(8));
        assert_eq!(session.stats().fixed_binary,2);
        let same=session.sum(&[b,a]).unwrap();
        assert_eq!(same,root);
        assert_eq!(session.evaluate(same),Ok(8));
        assert_eq!(session.stats().fixed_binary,2);
        assert_eq!(session.cached_nodes(),3);
    }

    #[test]
    fn session_retains_only_completed_nodes_on_budget_exhaustion(){
        let mut b=budget();b.nodes=1;
        let mut session=Session::with_normalization_budget(b,0);
        let forms=[v(2,&[0])];
        let a=session.binary_count(2,&[DynamicWeight{forms:&forms,weights:&[1,0]}]).unwrap();
        let root=session.sum(&[a,a]).unwrap();
        assert_eq!(session.evaluate(root),Err(Gf2Error::StateBudget));
        assert_eq!(session.cached_nodes(),1);
        assert_eq!(session.evaluate(a),Ok(2));
        b.nodes=2;
        session.set_budget(b);
        assert_eq!(session.evaluate(root),Ok(4));
        assert_eq!(session.stats().fixed_binary,1);
    }

    #[test]
    fn tensor_parity_nodes_share_exact_results_with_scalar_dag(){
        let t=TensorTrain::from_separable_sum(&[1],
            &[vec![vec![2,3],vec![1,2]]],&mut 1000).unwrap();
        let a=AxisBinding::new(vec![v(2,&[0])],vec![1,1],1).unwrap();
        let b=AxisBinding::new(vec![v(2,&[0])],vec![1,1],1).unwrap();
        let mut session=Session::new(budget());
        let root=session.tensor_parity_count(2,t.clone(),vec![a.clone(),b.clone()]).unwrap();
        assert_eq!(session.tensor_parity_count(2,t,vec![a,b]),Ok(root));
        assert_eq!(session.evaluate(root),Ok(16));
        let sum=session.sum(&[root,root]).unwrap();
        assert_eq!(session.evaluate(sum),Ok(32));
        assert_eq!(session.stats().tensor_parity,1);
    }

    #[test]
    fn fractional_tensor_results_never_enter_natural_cache(){
        let t=TensorTrain::from_separable_sum(&[1],
            &[vec![vec![1,1],vec![1,1]]],&mut 1000).unwrap();
        let a=AxisBinding::new(vec![v(1,&[0])],vec![1,1],3).unwrap();
        let b=AxisBinding::new(vec![v(1,&[0])],vec![1,1],1).unwrap();
        let mut session=Session::new(budget());
        let root=session.tensor_parity_count(1,t,vec![a,b]).unwrap();
        assert_eq!(session.evaluate(root),Err(Gf2Error::NonIntegral));
        assert_eq!(session.cached_nodes(),0);
    }

    #[test]
    fn fused_pointwise_counts_are_interned_without_scalar_multiplication(){
        use crate::tensor::parity::fusion::TensorOperand;
        let t=TensorTrain::from_separable_sum(&[1],
            &[vec![vec![2,3],vec![1,2]]],&mut 1000).unwrap();
        let a=AxisBinding::new(vec![v(2,&[0])],vec![1,1],1).unwrap();
        let b=AxisBinding::new(vec![v(2,&[1])],vec![1,1],1).unwrap();
        let operand=TensorOperand::new(t,vec![a,b]).unwrap();
        let f=AxisBinding::new(vec![v(2,&[0])],vec![1,0],1).unwrap();
        let g=AxisBinding::new(vec![v(2,&[1])],vec![1,2],1).unwrap();
        let expr=FusedExpression::new(2,vec![operand.clone()],vec![f.clone(),g.clone()],None).unwrap();
        let same=FusedExpression::new(2,vec![operand],vec![g,f],None).unwrap();
        let mut session=Session::new(budget());
        let root=session.fused_count(expr);
        assert_eq!(session.fused_count(same),root);
        assert_eq!(session.evaluate(root),Ok(10));
        let sum=session.sum(&[root,root]).unwrap();
        assert_eq!(session.evaluate(sum),Ok(20));
        assert_eq!(session.stats().fused,1);
    }

    #[test]
    fn exact_cross_representation_normalization_reuses_one_node(){
        let mut session=Session::new(budget());
        let forms=[v(3,&[0,2]),v(3,&[1,2])];
        let binary=session.binary_count(3,&[DynamicWeight{forms:&forms,weights:&[1,0,1,1]}]).unwrap();
        let base=AffineSpace::full(3).unwrap();
        let defect=AffineSpace::from_equations(3,&[(1,true),(2,true)]).unwrap().unwrap();
        let affine=session.affine_count(base.clone(),vec![defect]).unwrap();
        let mut q=QuadraticPhase::new(3).unwrap();
        q.add_product(1,false,2,false).unwrap();
        let phase=session.phase_count(base,vec![q]).unwrap();
        assert_eq!(binary,affine);
        assert_eq!(affine,phase);
        let root=session.sum(&[binary,affine,phase]).unwrap();
        assert_eq!(session.evaluate(root),Ok(18));
        assert_eq!(session.stats().canonical,1);
        assert_eq!(session.cached_nodes(),2);
    }

    #[test]
    fn canonical_cache_preserves_free_multiplicity_and_weights(){
        let mut p=Program::new();
        let a=[v(2,&[0])];
        let b=[v(1,&[0])];
        let x=p.binary_count(2,&[DynamicWeight{forms:&a,weights:&[3,5]}]).unwrap();
        let y=p.binary_count(1,&[DynamicWeight{forms:&b,weights:&[10,6]}]).unwrap();
        assert_eq!(x,y);
        let other=p.binary_count(1,&[DynamicWeight{forms:&b,weights:&[9,7]}]).unwrap();
        assert_ne!(x,other);
        let mut e=Evaluator::new(&p,budget());
        assert_eq!(e.evaluate(x),Ok(16));
        assert_eq!(e.evaluate(other),Ok(16));
    }

    #[test]
    fn scalar_associativity_and_commutativity_share_graphs(){
        let mut p=Program::new();
        let forms=[v(1,&[0])];
        let a=p.binary_count(1,&[DynamicWeight{forms:&forms,weights:&[1,2]}]).unwrap();
        let b=p.binary_count(1,&[DynamicWeight{forms:&forms,weights:&[1,3]}]).unwrap();
        let c=p.binary_count(1,&[DynamicWeight{forms:&forms,weights:&[1,4]}]).unwrap();
        let ab=p.sum(&[a,b]).unwrap();
        let bc=p.sum(&[b,c]).unwrap();
        let x=p.sum(&[ab,c]).unwrap();
        let y=p.sum(&[a,bc]).unwrap();
        assert_eq!(x,y);
        let ab=p.product(&[a,b]).unwrap();
        let bc=p.product(&[b,c]).unwrap();
        let x=p.product(&[ab,c]).unwrap();
        let y=p.product(&[a,bc]).unwrap();
        assert_eq!(x,y);
        let mut e=Evaluator::new(&p,budget());
        assert_eq!(e.evaluate(x),Ok(60));
    }

    #[test]
    fn associative_normalization_does_not_expand_shared_dags_without_bound(){
        let mut p=Program::with_normalization_budget(8);
        let forms=[v(1,&[0])];
        let a=p.binary_count(1,&[DynamicWeight{forms:&forms,weights:&[1,0]}]).unwrap();
        let mut root=a;
        for _ in 0..20{root=p.sum(&[root,root]).unwrap();}
        assert!(p.len()<=21);
        if let Node::Sum(children)=&p.nodes[root.0]{assert!(children.len()<=8);}
        else{panic!("expected a compact sum");}
        let mut e=Evaluator::new(&p,budget());
        assert_eq!(e.evaluate(root),Ok(1<<20));
    }

    #[test]
    fn dynamic_ir_uses_separators_above_fixed_rank_limit(){
        let n=130usize;
        let forms:Vec<_>=(0..n-1).map(|i|[v(n,&[i]),v(n,&[i+1])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let mut p=Program::with_normalization_budget(0);
        let root=p.binary_count(n,&blocks).unwrap();
        let mut b=budget();b.dynamic_states=4;
        b.hybrid.recursive=gf2::recursive::RecursiveBudget{nodes:20000,interfaces:20000};
        let expected=(0..n).fold((1u128,1u128),|(a,b),_|(a+b,a)).0;
        let mut e=Evaluator::new(&p,b);
        assert_eq!(e.evaluate(root),Ok(expected));
    }

    #[test]
    fn ir_parallel_policy_is_explicit_and_cache_preserving(){
        use crate::gf2::{parallel::{ParallelBudget,ParallelPolicy},
            incremental::{PrepareBudget,CostProfile}};
        let mut session=Session::with_normalization_budget(budget(),0);
        let forms:Vec<_>=(0..8).map(|i|[v(8,&[i])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,2]}).collect();
        let root=session.binary_count(8,&blocks).unwrap();
        session.set_parallel_policy(Some(ParallelPolicy{
            execution:ParallelBudget{workers:4,states:16,scratch_words:64},
            preparation:PrepareBudget{basis_words:128,states_per_block:16},
            profile:CostProfile::default(),minimum_jobs:2,minimum_estimated_work:0,
        }));
        assert_eq!(session.evaluate(root),Ok(3u128.pow(8)));
        assert_eq!(session.stats().parallel_binary,1);
        session.set_parallel_policy(None);
        assert_eq!(session.evaluate(root),Ok(3u128.pow(8)));
        assert_eq!(session.stats().parallel_binary,1);
    }

    #[test]
    fn ir_coupled_parallel_route_is_opt_in_and_preserves_cache(){
        use crate::gf2::{parallel::ParallelBudget,dynamic_recursive::SeparatorParallelOptions};
        let mut session=Session::with_normalization_budget(budget(),0);
        let f=[v(3,&[0]),v(3,&[1])];
        let g=[v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,5]},DynamicWeight{forms:&g,weights:&[1,2,3,5]}];
        let root=session.binary_count(3,&blocks).unwrap();
        session.set_separator_policy(Some(SeparatorParallelOptions{
            execution:ParallelBudget{workers:4,states:64,scratch_words:1024},
            minimum_factors:2,minimum_interface_states:2,max_chunks:8,
        }));
        let expected=dynamic::contract(3,&blocks,32).unwrap().value;
        assert_eq!(session.evaluate(root),Ok(expected));
        assert_eq!(session.stats().parallel_separator,1);
        session.set_separator_policy(None);
        assert_eq!(session.evaluate(root),Ok(expected));
        assert_eq!(session.stats().parallel_separator,1);
    }

    #[test]
    fn ir_streaming_policy_is_explicit_and_cache_preserving(){
        use crate::gf2::streaming::{StreamingBudget,StreamingPolicy};
        let mut session=Session::with_normalization_budget(budget(),0);
        let f=[v(3,&[0]),v(3,&[1])];let g=[v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,5]},DynamicWeight{forms:&g,weights:&[1,2,3,5]}];
        let root=session.binary_count(3,&blocks).unwrap();
        session.set_streaming_policy(Some(StreamingPolicy{directory:std::env::temp_dir(),
            budget:StreamingBudget{products:1024,buffer_terms:1,disk_bytes:65536,io_records:1024}}));
        let expected=dynamic::contract(3,&blocks,32).unwrap().value;
        assert_eq!(session.evaluate(root),Ok(expected));
        assert_eq!(session.stats().streamed_binary,1);
        session.set_streaming_policy(None);
        assert_eq!(session.evaluate(root),Ok(expected));
        assert_eq!(session.stats().streamed_binary,1);
    }

    #[test]
    fn ir_streaming_budget_decline_keeps_exact_fallback(){
        use crate::gf2::streaming::{StreamingBudget,StreamingPolicy};
        let mut session=Session::with_normalization_budget(budget(),0);
        let f=[v(3,&[0]),v(3,&[1])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,5]}];
        let root=session.binary_count(3,&blocks).unwrap();
        session.set_streaming_policy(Some(StreamingPolicy{directory:std::env::temp_dir(),
            budget:StreamingBudget{products:0,buffer_terms:1,disk_bytes:0,io_records:0}}));
        assert_eq!(session.evaluate(root),Ok(22));
        assert_eq!(session.stats().streaming_declined,1);
        assert_eq!(session.stats().streamed_binary,0);
    }

    #[test]
    fn ir_tensor_spill_is_automatic_after_ram_support_decline(){
        use crate::gf2::streaming::StreamingBudget;
        let t=TensorTrain::from_separable_sum(&[1],
            &[vec![vec![2,3],vec![1,2]]],&mut 1000).unwrap();
        let a=AxisBinding::new(vec![v(2,&[0])],vec![1,1],1).unwrap();
        let mut b=budget();b.dynamic_states=0;
        let mut session=Session::with_normalization_budget(b,0);
        let root=session.tensor_parity_count(2,t,vec![a.clone(),a]).unwrap();
        session.set_tensor_streaming_policy(Some(TensorStreamingPolicy{
            directory:std::env::temp_dir(),
            budget:StreamingBudget{products:1024,buffer_terms:1,disk_bytes:65536,io_records:1024},
            work:10000,
        }));
        assert_eq!(session.evaluate(root),Ok(16));
        assert_eq!(session.stats().streamed_tensor,1);
        session.set_tensor_streaming_policy(None);
        assert_eq!(session.evaluate(root),Ok(16));
        assert_eq!(session.stats().streamed_tensor,1);
    }

    #[test]
    fn ir_fused_tensor_spill_preserves_pointwise_product(){
        use crate::tensor::parity::fusion::TensorOperand;
        use crate::gf2::streaming::StreamingBudget;
        let t=TensorTrain::from_separable_sum(&[1],
            &[vec![vec![2,3],vec![1,2]]],&mut 1000).unwrap();
        let a=AxisBinding::new(vec![v(2,&[0])],vec![1,1],1).unwrap();
        let operand=TensorOperand::new(t,vec![a.clone(),a]).unwrap();
        let expr=FusedExpression::new(2,vec![operand],vec![],None).unwrap();
        let mut b=budget();b.dynamic_states=0;
        let mut session=Session::with_normalization_budget(b,0);
        let root=session.fused_count(expr);
        session.set_tensor_streaming_policy(Some(TensorStreamingPolicy{
            directory:std::env::temp_dir(),
            budget:StreamingBudget{products:1024,buffer_terms:1,disk_bytes:65536,io_records:1024},
            work:10000,
        }));
        assert_eq!(session.evaluate(root),Ok(16));
        assert_eq!(session.stats().streamed_tensor,1);
    }

    #[test]
    fn tensor_ir_admits_only_storage_reducing_rank_normalization(){
        let term=vec![vec![2,3],vec![1,2]];
        let tensor=TensorTrain::from_separable_sum(&[1,2,3],
            &[term.clone(),term.clone(),term],&mut 10000).unwrap();
        let a=AxisBinding::new(vec![v(2,&[0])],vec![1,1],1).unwrap();
        let axes=vec![a.clone(),a];
        let mut p=Program::with_normalization_budget(100000);
        let id=p.tensor_parity_count(2,tensor.clone(),axes.clone()).unwrap();
        match &p.nodes[id.0]{
            Node::TensorParityCount{tensor:stored,..}=>{
                assert_eq!(stored.ranks(),vec![1,1,1]);
                assert!(stored.coefficient_count()<tensor.coefficient_count());
            }
            _=>panic!("expected tensor node"),
        }
        let mut original=Program::with_normalization_budget(0);
        let raw=original.tensor_parity_count(2,tensor.clone(),axes).unwrap();
        match &original.nodes[raw.0]{
            Node::TensorParityCount{tensor:stored,..}=>assert_eq!(stored,&tensor),
            _=>panic!("expected tensor node"),
        }
        assert_eq!(Evaluator::new(&p,budget()).evaluate(id),Ok(96));
        assert_eq!(Evaluator::new(&original,budget()).evaluate(raw),Ok(96));
    }
}
