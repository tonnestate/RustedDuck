//! Transactional evolution of weighted GF(2) factor graphs.
//! Local effective supports are recertified on edit. Weight-only changes
//! reuse the partition; structural changes recheck global rank additivity.
//! Unchanged component plans share immutable packed basis geometry.
use super::{Gf2Error, scale, canonical::{self,CanonicalCount},
    dynamic::{self,BitVector,DynamicBasis,DynamicWeight},
    incremental::{CostProfile,PrepareBudget,PreparedNetwork},
    ir::LocalFactor};
use std::collections::{BTreeMap,BTreeSet,VecDeque};
use super::parallel::{self,ParallelBudget,ParallelStats};

pub type FactorId=u64;

#[derive(Clone,Debug)]
pub enum Edit {
    Upsert{ id:FactorId, forms:Vec<BitVector>, weights:Vec<u128> },
    Remove{ id:FactorId },
}

impl Edit{
    fn id(&self)->FactorId{
        match self{Self::Upsert{id,..}|Self::Remove{id}=>*id}
    }
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct EvolutionBudget{
    pub max_width:usize,
    pub max_factors:usize,
    /// Structural repartition allowance. This is a packed-operation proxy,
    /// not a bound on elapsed time or temporary allocation bytes.
    pub partition_work:usize,
    pub preparation:PrepareBudget,
    /// Optional per-component affine-orbit normalization allowance.
    pub canonical_work:usize,
    pub cache_entries:usize,
    /// Per-entry approximate key words; metadata is not included.
    pub cache_key_words:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct EvolutionStats{
    pub changed_factors:usize,
    pub partition_recomputed:bool,
    pub global_partition_recomputed:bool,
    pub repartitioned_factors:usize,
    pub retained_plans:usize,
    pub rebuilt_plans:usize,
    pub retired_plans:usize,
    pub retained_results:usize,
    pub rank:usize,
    pub components:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct EvaluationStats{
    pub retained_results:usize,
    pub historical_hits:usize,
    pub evaluated_components:usize,
    pub states:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ParallelEvolutionStats{
    pub evaluation:EvaluationStats,
    pub parallel:ParallelStats,
    /// Identical exact keys among uncached components in this batch.
    pub coalesced_components:usize,
}

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct Geometry{
    rank:usize,
    forms:Vec<Vec<BitVector>>,
}

/// Coordinates in the first-independent-original-row basis. Unlike
/// pivot-coordinate labels, these masks are invariant under a common
/// invertible linear change of ambient coordinates, for fixed port order.
fn geometry(width:usize,ids:&[FactorId],factors:&BTreeMap<FactorId,LocalFactor>,
    rank:usize)->Result<Geometry,Gf2Error>
{
    let mut pivots=BTreeMap::<usize,(BitVector,BitVector)>::new();
    let mut forms=Vec::with_capacity(ids.len());
    let mut count=0usize;
    for id in ids{
        let factor=factors.get(id).ok_or(Gf2Error::NonIntegral)?;
        let mut local=Vec::new();
        for original in factor.forms(){
            if original.width()!=width{return Err(Gf2Error::NonIntegral);}
            let mut row=original.clone();
            let mut coordinates=BitVector::zero(rank);
            loop{
                let Some(p)=row.highest() else{
                    local.push(coordinates);
                    break;
                };
                if let Some((old,witness))=pivots.get(&p){
                    row.xor_assign(old)?;
                    coordinates.xor_assign(witness)?;
                }else{
                    // residual = original XOR combination of prior rows.
                    // Give this original a new basis coordinate, and carry
                    // the combination in the stored pivot's witness.
                    let unit=BitVector::from_indices(rank,&[count])?;
                    coordinates.xor_assign(&unit)?;
                    pivots.insert(p,(row,coordinates));
                    count+=1;
                    local.push(unit);
                    break;
                }
            }
        }
        forms.push(local);
    }
    if count!=rank{return Err(Gf2Error::NonIntegral);}
    Ok(Geometry{rank,forms})
}

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
enum ResultKey{
    Canonical(CanonicalCount),
    Ordered{geometry:Geometry,weights:Vec<Vec<u128>>},
}
impl ResultKey{
    fn words(&self)->usize{
        match self{
            Self::Canonical(c)=>c.components().iter().fold(4usize,|s,k|
                s.saturating_add(1+k.weights().len().saturating_mul(2))),
            Self::Ordered{geometry,weights}=>{
                let forms=geometry.forms.iter().flatten().fold(0usize,|s,r|
                    s.saturating_add(r.words().len()+1));
                weights.iter().fold(forms.saturating_add(1),|s,w|
                    s.saturating_add(1+w.len().saturating_mul(2)))
            }
        }
    }
}

#[derive(Clone)]
struct History{
    items:VecDeque<(ResultKey,u128)>,
    entries:usize,
    key_words:usize,
}
impl History{
    fn new(entries:usize,key_words:usize)->Self{
        Self{items:VecDeque::new(),entries,key_words}
    }
    fn get(&mut self,key:&ResultKey)->Option<u128>{
        let i=self.items.iter().position(|(k,_)|k==key)?;
        let item=self.items.remove(i)?;
        let value=item.1;
        self.items.push_back(item);
        Some(value)
    }
    fn insert(&mut self,key:ResultKey,value:u128){
        if self.entries==0||key.words()>self.key_words{return;}
        if let Some(i)=self.items.iter().position(|(k,_)|*k==key){
            self.items.remove(i);
        }
        while self.items.len()>=self.entries{self.items.pop_front();}
        self.items.push_back((key,value));
    }
}

#[derive(Clone)]
struct Component{
    geometry:Geometry,
    weights:Vec<Vec<u128>>,
    plan:PreparedNetwork,
    key:ResultKey,
    value:Option<u128>,
}
impl Component{
    fn basis_words(&self)->Result<usize,Gf2Error>{
        self.plan.plans().try_fold(0usize,|s,p|
            s.checked_add(p.basis_words).ok_or(Gf2Error::Overflow))
    }

    fn result_key(geometry:&Geometry,weights:&[Vec<u128>],work:usize)
        ->Result<ResultKey,Gf2Error>
    {
        if work!=0{
            let blocks:Vec<_>=geometry.forms.iter().zip(weights).map(|(f,w)|
                DynamicWeight{forms:f,weights:w}).collect();
            if let Some(c)=canonical::canonicalize(geometry.rank,&blocks,work)?{
                return Ok(ResultKey::Canonical(c));
            }
        }
        Ok(ResultKey::Ordered{geometry:geometry.clone(),weights:weights.to_vec()})
    }

    fn prepare(geometry:Geometry,weights:Vec<Vec<u128>>,profile:CostProfile,
        budget:PrepareBudget,canonical_work:usize)->Result<Self,Gf2Error>
    {
        let blocks:Vec<_>=geometry.forms.iter().zip(&weights).map(|(forms,w)|
            DynamicWeight{forms,weights:w}).collect();
        let plan=PreparedNetwork::prepare(geometry.rank,&blocks,profile,budget)?;
        if plan.rank()!=geometry.rank{return Err(Gf2Error::NonIntegral);}
        let key=Self::result_key(&geometry,&weights,canonical_work)?;
        Ok(Self{geometry,weights,plan,key,value:None})
    }

    fn update(&mut self,weights:Vec<Vec<u128>>,canonical_work:usize)
        ->Result<(),Gf2Error>
    {
        if weights==self.weights{return Ok(());}
        if weights.len()!=self.weights.len(){return Err(Gf2Error::NonIntegral);}
        let key=Self::result_key(&self.geometry,&weights,canonical_work)?;
        let changes:Vec<_>=weights.iter().enumerate().filter(|(i,w)|**w!=self.weights[*i])
            .map(|(i,w)|(i,w.as_slice())).collect();
        self.plan.update(&changes)?;
        // A certified affine orbit may preserve the result even when
        // the weights change. No approximate equality is used.
        if key!=self.key{self.value=None;}
        self.key=key;
        self.weights=weights;
        Ok(())
    }
}

/// Versioned factor graph with fixed ambient domain and stable caller IDs.
/// Every edit batch is all-or-nothing, including component preparation.
/// A budget decline leaves the old graph and exact cache intact.
pub struct EvolvingNetwork{
    width:usize,
    factors:BTreeMap<FactorId,LocalFactor>,
    components:BTreeMap<Vec<FactorId>,Component>,
    profile:CostProfile,
    budget:EvolutionBudget,
    rank:usize,
    history:History,
}

impl EvolvingNetwork{
    pub fn new(width:usize,profile:CostProfile,budget:EvolutionBudget)
        ->Result<Self,Gf2Error>
    {
        if width>budget.max_width{return Err(Gf2Error::StateBudget);}
        Ok(Self{width,factors:BTreeMap::new(),components:BTreeMap::new(),profile,
            budget,rank:0,history:History::new(budget.cache_entries,budget.cache_key_words)})
    }

    pub fn width(&self)->usize{self.width}
    pub fn rank(&self)->usize{self.rank}
    pub fn factor_count(&self)->usize{self.factors.len()}
    pub fn component_count(&self)->usize{self.components.len()}
    pub fn history_count(&self)->usize{self.history.items.len()}

    fn partition_subset(&self,ids:&[FactorId],factors:&BTreeMap<FactorId,LocalFactor>,
        remaining:&mut usize)->Result<Vec<(Vec<FactorId>,usize)>,Gf2Error>
    {
        let active:Vec<_>=ids.iter().filter_map(|id|factors.get(id)
            .filter(|f|!f.forms().is_empty()).map(|f|(*id,f))).collect();
        let coordinates=active.iter().try_fold(0usize,|s,(_,f)|
            s.checked_add(f.forms().len()).ok_or(Gf2Error::Overflow))?;
        let words=self.width/64+usize::from(self.width%64!=0);
        let work=coordinates.saturating_mul(coordinates.saturating_add(1))
            .saturating_mul(words.max(1));
        *remaining=remaining.checked_sub(work).ok_or(Gf2Error::StateBudget)?;
        let blocks:Vec<_>=active.iter().map(|(_,f)|
            DynamicWeight{forms:f.forms(),weights:f.weights()}).collect();
        let partition=dynamic::independent_blocks(self.width,&blocks)?;
        Ok(partition.into_iter().map(|g|
            (g.factors.into_iter().map(|i|active[i].0).collect(),g.rank)).collect())
    }

    /// The previous component row spans form a direct sum. Replacing
    /// any factor's span by a subspace or deleting it cannot introduce
    /// cross-component dependencies. Only touched old blocks can split.
    /// Expanding or adding a nonconstant span requires a global check.
    fn partition_after_edits(&self,factors:&BTreeMap<FactorId,LocalFactor>,
        changed_geometry:&BTreeSet<FactorId>,localized:bool)
        ->Result<(Vec<(Vec<FactorId>,usize)>,usize),Gf2Error>
    {
        let mut work=self.budget.partition_work;
        if !localized{
            let ids:Vec<_>=factors.keys().copied().collect();
            let count=ids.iter().filter(|id|!factors[*id].forms().is_empty()).count();
            return Ok((self.partition_subset(&ids,factors,&mut work)?,count));
        }
        let mut partition=Vec::new();
        let mut count=0usize;
        for (ids,old) in &self.components{
            if ids.iter().any(|id|changed_geometry.contains(id)){
                let local=self.partition_subset(ids,factors,&mut work)?;
                let rank=local.iter().map(|(_,r)|*r).sum::<usize>();
                if rank>old.geometry.rank{return Err(Gf2Error::NonIntegral);}
                count=count.checked_add(ids.iter().filter(|id|factors.get(*id)
                    .map_or(false,|f|!f.forms().is_empty())).count()).ok_or(Gf2Error::Overflow)?;
                partition.extend(local);
            }else{
                partition.push((ids.clone(),old.geometry.rank));
            }
        }
        Ok((partition,count))
    }

    pub fn apply(&mut self,edits:&[Edit])->Result<EvolutionStats,Gf2Error>{
        let mut candidate=self.factors.clone();
        let mut seen=BTreeSet::new();
        let mut changed=0usize;
        let mut changed_geometry=BTreeSet::new();
        let mut localized=true;
        for edit in edits{
            let id=edit.id();
            if !seen.insert(id){return Err(Gf2Error::InvalidShape);}
            match edit{
                Edit::Remove{..}=>{
                    let old=candidate.remove(&id).ok_or(Gf2Error::InvalidShape)?;
                    if !old.forms().is_empty(){changed_geometry.insert(id);}
                    changed+=1;
                }
                Edit::Upsert{forms,weights,..}=>{
                    let next=LocalFactor::new(self.width,forms,weights)?;
                    if let Some(old)=candidate.get(&id){
                        if old==&next{continue;}
                        if old.forms()!=next.forms(){
                            changed_geometry.insert(id);
                            if localized && !next.forms().is_empty(){
                                let span=DynamicBasis::from_rows(self.width,old.forms())?;
                                for row in next.forms(){
                                    if !span.contains(row.clone())?{localized=false;break;}
                                }
                            }
                        }
                    }else if !next.forms().is_empty(){
                        changed_geometry.insert(id);
                        localized=false;
                    }
                    candidate.insert(id,next);
                    changed+=1;
                }
            }
        }
        if candidate.len()>self.budget.max_factors{return Err(Gf2Error::StateBudget);}
        if changed==0{
            return Ok(EvolutionStats{retained_plans:self.components.len(),
                retained_results:self.components.values().filter(|c|c.value.is_some()).count(),
                rank:self.rank,components:self.components.len(),..Default::default()});
        }
        let structural=!changed_geometry.is_empty();
        let (partition,repartitioned_factors)=if structural{
            self.partition_after_edits(&candidate,&changed_geometry,localized)?
        }else{(self.components.iter().map(|(ids,c)|(ids.clone(),c.geometry.rank)).collect(),0)};
        let mut pending=BTreeMap::new();
        let mut stats=EvolutionStats{changed_factors:changed,partition_recomputed:structural,
            global_partition_recomputed:structural&&!localized,repartitioned_factors,
            ..Default::default()};
        let mut available=self.budget.preparation.basis_words;
        for (ids,rank) in partition{
            stats.rank=stats.rank.checked_add(rank).ok_or(Gf2Error::Overflow)?;
            let previous=self.components.get(&ids);
            let unchanged_forms=previous.is_some() && ids.iter().all(|id|
                self.factors.get(id).map(LocalFactor::forms)==candidate.get(id).map(LocalFactor::forms));
            let g=if unchanged_forms{
                previous.ok_or(Gf2Error::NonIntegral)?.geometry.clone()
            }else{geometry(self.width,&ids,&candidate,rank)?};
            if g.rank!=rank{return Err(Gf2Error::NonIntegral);}
            let weights:Vec<_>=ids.iter().map(|id|candidate[id].weights().to_vec()).collect();
            let component=if let Some(old)=previous.filter(|c|c.geometry==g){
                let mut next=old.clone();
                next.update(weights,self.budget.canonical_work)?;
                stats.retained_plans+=1;
                if next.value.is_some(){stats.retained_results+=1;}
                next
            }else{
                stats.rebuilt_plans+=1;
                Component::prepare(g,weights,self.profile,
                    PrepareBudget{basis_words:available,..self.budget.preparation},
                    self.budget.canonical_work)?
            };
            available=available.checked_sub(component.basis_words()?)
                .ok_or(Gf2Error::StateBudget)?;
            pending.insert(ids,component);
        }
        if stats.rank>self.width{return Err(Gf2Error::NonIntegral);}
        stats.retired_plans=self.components.len()-stats.retained_plans;
        stats.components=pending.len();
        // Commit only after every validation and allocation admission.
        self.factors=candidate;
        self.components=pending;
        self.rank=stats.rank;
        Ok(stats)
    }

    /// The budget charges new enumerated states only. Completed exact
    /// component results may survive a later budget or root overflow
    /// failure; no partial root value is returned or cached.
    pub fn evaluate(&mut self,max_states:usize)->Result<(u128,EvaluationStats),Gf2Error>{
        let mut stats=EvaluationStats::default();
        let constants:Vec<_>=self.factors.values().filter(|f|f.forms().is_empty())
            .map(|f|f.weights()[0]).collect();
        if constants.contains(&0){return Ok((0,stats));}
        let mut values=constants;
        for component in self.components.values_mut(){
            let value=if let Some(value)=component.value{
                stats.retained_results+=1;
                value
            }else if let Some(value)=self.history.get(&component.key){
                stats.historical_hits+=1;
                component.value=Some(value);
                value
            }else{
                let remaining=max_states.checked_sub(stats.states).ok_or(Gf2Error::StateBudget)?;
                let (value,used)=component.plan.evaluate(remaining)?;
                stats.states=stats.states.checked_add(used.states).ok_or(Gf2Error::Overflow)?;
                stats.evaluated_components+=1;
                component.value=Some(value);
                self.history.insert(component.key.clone(),value);
                value
            };
            if value==0{return Ok((0,stats));}
            values.push(value);
        }
        let product=values.into_iter().try_fold(1u128,|a,b|
            a.checked_mul(b).ok_or(Gf2Error::Overflow))?;
        Ok((scale(product,self.width-self.rank)?,stats))
    }

    /// Parallel version evaluation. Coalesce identical exact component
    /// keys before scheduling. Historical cache updates and new component
    /// results are published only after successful root arithmetic.
    /// No worker changes graph structure or starts nested workers.
    pub fn evaluate_parallel(&mut self,budget:ParallelBudget)
        ->Result<(u128,ParallelEvolutionStats),Gf2Error>
    {
        let constants:Vec<_>=self.factors.values().filter(|f|f.forms().is_empty())
            .map(|f|f.weights()[0]).collect();
        if constants.contains(&0){return Ok((0,ParallelEvolutionStats::default()));}
        let mut history=self.history.clone();
        let mut stats=ParallelEvolutionStats::default();
        let mut pending=BTreeMap::<Vec<FactorId>,u128>::new();
        let mut groups=BTreeMap::<ResultKey,Vec<Vec<FactorId>>>::new();
        for (ids,c) in &self.components{
            if let Some(value)=c.value{
                stats.evaluation.retained_results+=1;
                pending.insert(ids.clone(),value);
            }else if let Some(value)=history.get(&c.key){
                stats.evaluation.historical_hits+=1;
                pending.insert(ids.clone(),value);
            }else{
                groups.entry(c.key.clone()).or_default().push(ids.clone());
            }
        }
        let groups:Vec<_>=groups.into_iter().collect();
        let representatives:Vec<_>=groups.iter().map(|(_,ids)|&self.components[&ids[0]]).collect();
        let jobs=representatives.iter().map(|c|c.plan.pending_job()).collect::<Result<Vec<_>,_>>()?;
        let (values,execution)=parallel::execute(&jobs,budget,|i|
            representatives[i].plan.evaluate_readonly(jobs[i].states))?;
        stats.parallel=execution;
        stats.evaluation.states=execution.states;
        stats.evaluation.evaluated_components=groups.len();
        for ((key,ids),value) in groups.into_iter().zip(values){
            stats.coalesced_components=stats.coalesced_components.saturating_add(ids.len()-1);
            history.insert(key,value);
            for id in ids{pending.insert(id,value);}
        }
        if pending.len()!=self.components.len(){return Err(Gf2Error::NonIntegral);}
        let value=if pending.values().any(|&v|v==0){0}else{
            let product=constants.into_iter().chain(pending.values().copied())
                .try_fold(1u128,|a,b|a.checked_mul(b).ok_or(Gf2Error::Overflow))?;
            scale(product,self.width-self.rank)?
        };
        for (id,value) in pending{
            self.components.get_mut(&id).ok_or(Gf2Error::NonIntegral)?.value=Some(value);
        }
        self.history=history;
        Ok((value,stats))
    }

}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(w:usize,i:&[usize])->BitVector{BitVector::from_indices(w,i).unwrap()}
    fn put(id:FactorId,forms:Vec<BitVector>,weights:&[u128])->Edit{
        Edit::Upsert{id,forms,weights:weights.to_vec()}
    }
    fn budget()->EvolutionBudget{
        EvolutionBudget{max_width:4096,max_factors:256,partition_work:1_000_000,
            preparation:PrepareBudget{basis_words:4096,states_per_block:256},
            canonical_work:65536,cache_entries:64,cache_key_words:1024}
    }
    fn network(width:usize)->EvolvingNetwork{
        EvolvingNetwork::new(width,CostProfile::default(),budget()).unwrap()
    }

    #[test]
    fn weight_only_updates_retain_partition_and_unaffected_results(){
        let mut n=network(3);
        n.apply(&[put(1,vec![v(3,&[0])],&[1,2]),
            put(2,vec![v(3,&[1])],&[1,4])]).unwrap();
        assert_eq!(n.evaluate(16).unwrap().0,30);
        let s=n.apply(&[put(1,vec![v(3,&[0])],&[2,3])]).unwrap();
        assert!(!s.partition_recomputed);
        assert_eq!((s.retained_plans,s.rebuilt_plans,s.retained_results),(2,0,1));
        let (value,stats)=n.evaluate(16).unwrap();
        assert_eq!(value,50);
        assert_eq!((stats.retained_results,stats.evaluated_components),(1,1));
    }

    #[test]
    fn insertion_merges_and_removal_splits_only_coupled_plans(){
        let mut n=network(3);
        n.apply(&[put(1,vec![v(3,&[0])],&[1,2]),
            put(2,vec![v(3,&[1])],&[2,3]),
            put(3,vec![v(3,&[2])],&[1,3])]).unwrap();
        assert_eq!(n.evaluate(16).unwrap().0,60);
        let stats=n.apply(&[put(4,vec![v(3,&[0,1])],&[1,0])]).unwrap();
        assert_eq!((stats.components,stats.retained_plans,stats.rebuilt_plans),(2,1,1));
        assert!(stats.global_partition_recomputed);
        assert_eq!(n.evaluate(32).unwrap().0,32);
        let stats=n.apply(&[Edit::Remove{id:4}]).unwrap();
        assert_eq!((stats.components,stats.retained_plans,stats.rebuilt_plans),(3,1,2));
        assert!(!stats.global_partition_recomputed);
        assert_eq!(stats.repartitioned_factors,2);
        let (value,stats)=n.evaluate(0).unwrap();
        assert_eq!(value,60);
        assert_eq!(stats.historical_hits,2);
        assert_eq!(stats.retained_results,1);
    }

    #[test]
    fn support_quotient_can_remove_an_edge_and_free_a_dimension(){
        let mut n=network(2);
        n.apply(&[put(1,vec![v(2,&[0])],&[1,2]),
            put(2,vec![v(2,&[0,1])],&[1,3])]).unwrap();
        assert_eq!(n.rank(),2);
        assert_eq!(n.evaluate(16).unwrap().0,12);
        let stats=n.apply(&[put(2,vec![v(2,&[0,1])],&[2,2])]).unwrap();
        assert!(stats.partition_recomputed);
        assert_eq!(n.rank(),1);
        assert_eq!(n.evaluate(0).unwrap().0,12);
    }

    #[test]
    fn equivalent_relabeling_reuses_geometry_and_result(){
        let mut n=network(4);
        n.apply(&[put(1,vec![v(4,&[0])],&[1,2]),
            put(2,vec![v(4,&[0,1])],&[2,3]),
            put(3,vec![v(4,&[1])],&[1,0])]).unwrap();
        let original=n.evaluate(32).unwrap().0;
        let stats=n.apply(&[put(1,vec![v(4,&[2])],&[1,2]),
            put(2,vec![v(4,&[2,3])],&[2,3]),
            put(3,vec![v(4,&[3])],&[1,0])]).unwrap();
        assert!(stats.partition_recomputed);
        assert_eq!((stats.retained_plans,stats.retained_results),(1,1));
        assert_eq!(n.evaluate(0).unwrap().0,original);
    }

    #[test]
    fn canonical_history_recognizes_new_ids_and_affine_table_permutations(){
        let mut n=network(2);
        n.apply(&[put(1,vec![v(2,&[0])],&[1,3])]).unwrap();
        assert_eq!(n.evaluate(16).unwrap().0,8);
        n.apply(&[Edit::Remove{id:1},put(2,vec![v(2,&[1])],&[3,1])]).unwrap();
        let (value,stats)=n.evaluate(0).unwrap();
        assert_eq!(value,8);
        assert_eq!(stats.historical_hits,1);
    }

    #[test]
    fn invalid_or_over_budget_edit_keeps_old_version(){
        let mut b=budget();b.partition_work=2;
        let mut n=EvolvingNetwork::new(3,CostProfile::default(),b).unwrap();
        n.apply(&[put(1,vec![v(3,&[0])],&[1,2])]).unwrap();
        assert_eq!(n.evaluate(16).unwrap().0,12);
        assert_eq!(n.apply(&[put(2,vec![v(3,&[1])],&[1,2])]),Err(Gf2Error::StateBudget));
        assert_eq!(n.apply(&[Edit::Remove{id:1},Edit::Remove{id:1}]),Err(Gf2Error::InvalidShape));
        assert_eq!(n.apply(&[put(1,vec![v(2,&[0])],&[2,3])]),Err(Gf2Error::InvalidShape));
        assert_eq!(n.factor_count(),1);
        assert_eq!(n.evaluate(0).unwrap().0,12);
    }

    #[test]
    fn repeated_small_edits_match_direct_reference(){
        let mut n=network(3);
        let a=v(3,&[0]);let b=v(3,&[1]);let c=v(3,&[2]);
        n.apply(&[put(1,vec![a.clone(),b.clone()],&[1,2,0,3])]).unwrap();
        for mask in 0..8u64{
            let row=BitVector::from_words(3,vec![mask]).unwrap();
            let w=[1+(mask%3) as u128,2,3,mask as u128%2];
            n.apply(&[put(2,vec![row.clone(),c.clone()],&w)]).unwrap();
            let forms1=[a.clone(),b.clone()];let forms2=[row,c.clone()];
            let blocks=[DynamicWeight{forms:&forms1,weights:&[1,2,0,3]},
                DynamicWeight{forms:&forms2,weights:&w}];
            let expected=dynamic::contract(3,&blocks,32).unwrap().value;
            assert_eq!(n.evaluate(32).unwrap().0,expected);
        }
    }

    #[test]
    fn large_independent_graph_restricts_only_one_component(){
        let mut n=network(64);
        let edits:Vec<_>=(0..64).map(|i|put(i as u64,vec![v(64,&[i])],&[1,0])).collect();
        let initial=n.apply(&edits).unwrap();
        assert_eq!(initial.components,64);
        assert!(initial.global_partition_recomputed);
        assert_eq!(n.evaluate(64).unwrap().0,1);
        let stats=n.apply(&[put(17,vec![v(64,&[17])],&[1,1])]).unwrap();
        assert!(stats.partition_recomputed);
        assert!(!stats.global_partition_recomputed);
        assert_eq!(stats.repartitioned_factors,0);
        assert_eq!(stats.retained_plans,63);
        assert_eq!(stats.rank,63);
        assert_eq!(n.evaluate(0).unwrap().0,2);
    }

    #[test]
    fn narrowing_a_multiform_factor_repartitions_its_old_block_only(){
        let mut n=network(4);
        let a=v(4,&[0]);let b=v(4,&[1]);
        n.apply(&[put(1,vec![a.clone(),b.clone()],&[1,2,3,4]),
            put(2,vec![v(4,&[2])],&[1,0]),put(3,vec![v(4,&[3])],&[1,0])]).unwrap();
        assert_eq!(n.evaluate(32).unwrap().0,10);
        let stats=n.apply(&[put(1,vec![a,b],&[1,2,1,2])]).unwrap();
        assert!(!stats.global_partition_recomputed);
        assert_eq!(stats.repartitioned_factors,1);
        assert_eq!(stats.retained_plans,2);
        assert_eq!(n.evaluate(32).unwrap().0,6);
    }

    #[test]
    fn parallel_evolution_coalesces_equivalent_components(){
        let mut n=network(64);
        let edits:Vec<_>=(0..64).map(|i|put(i as u64,vec![v(64,&[i])],&[1,0])).collect();
        n.apply(&edits).unwrap();
        let b=ParallelBudget{workers:4,states:1,scratch_words:8};
        let (value,stats)=n.evaluate_parallel(b).unwrap();
        assert_eq!(value,1);
        assert_eq!(stats.parallel.jobs,1);
        assert_eq!(stats.coalesced_components,63);
        n.apply(&[put(17,vec![v(64,&[17])],&[2,0])]).unwrap();
        let (value,stats)=n.evaluate_parallel(b).unwrap();
        assert_eq!(value,2);
        assert_eq!(stats.evaluation.retained_results,63);
        assert_eq!(stats.parallel.jobs,1);
    }

    #[test]
    fn parallel_evolution_cache_is_transactional_and_matches_serial(){
        let edits=[put(1,vec![v(3,&[0])],&[1,2]),put(2,vec![v(3,&[1])],&[2,3]),
            put(3,vec![v(3,&[2])],&[1,4])];
        let mut n=network(3);let mut serial=network(3);
        n.apply(&edits).unwrap();serial.apply(&edits).unwrap();
        let b=ParallelBudget{workers:3,states:0,scratch_words:64};
        assert_eq!(n.evaluate_parallel(b),Err(Gf2Error::StateBudget));
        assert_eq!(n.history_count(),0);
        let (value,stats)=n.evaluate_parallel(ParallelBudget{states:16,..b}).unwrap();
        assert_eq!(value,serial.evaluate(16).unwrap().0);
        assert_eq!(stats.evaluation.retained_results,0);
        assert_eq!(stats.parallel.jobs,3);
        assert_eq!(n.evaluate_parallel(b).unwrap().0,value);
    }
}
