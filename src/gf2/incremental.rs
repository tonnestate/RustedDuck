//! Reusable geometry and incremental weighted GF(2) execution.
//! The plan depends only on forms, never on a sampled or stale weight.
//! Updates invalidate exactly the independent algebraic block they touch.
use super::{Gf2Error, ContractionSide, scale, state_count, walsh, normalize};
use super::dynamic::{self, BitVector, DynamicBasis, DynamicWeight};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CostProfile {
    /// Relative cost of processing one packed u64 word.
    pub word: u64,
    /// Relative cost of one table lookup and product.
    pub factor: u64,
    /// Relative cost of one signed Walsh butterfly.
    pub butterfly: u64,
}

impl Default for CostProfile {
    fn default() -> Self { Self {word:1,factor:4,butterfly:4} }
}

/// Measured local primitive costs. Calibration is explicit, never invoked
/// from a SQL query or a kernel evaluation. The result is a scheduling
/// heuristic for the current host, not a measured end-to-end speedup.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Calibration {
    pub profile:CostProfile,
    pub word_ns:u128,
    pub factor_ns:u128,
    pub butterfly_ns:u128,
    pub operations_per_sample:usize,
}

fn profile_from_times(word:u128,factor:u128,butterfly:u128)->CostProfile{
    let base=word.max(1);
    let units=|n:u128| n.max(1).saturating_mul(64).checked_div(base)
        .unwrap_or(u128::MAX).max(1).min(u64::MAX as u128) as u64;
    CostProfile{word:64,factor:units(factor),butterfly:units(butterfly)}
}

/// Seven samples per primitive with a warmup. Each sample performs the
/// same number of operations. Medians reduce sensitivity to interruptions.
/// A bounded explicit rounds parameter prevents accidental long calibration.
pub fn calibrate(rounds:usize)->Result<Calibration,Gf2Error>{
    use std::hint::black_box;
    use std::time::Instant;
    if !(1..=8192).contains(&rounds){return Err(Gf2Error::InvalidShape);}
    const N:usize=256;
    let operations=rounds*N;
    let mut word_times=[0u128;7];
    let mut factor_times=[0u128;7];
    let mut butterfly_times=[0u128;7];
    for sample in 0..8{
        let mut lhs=[0xa5a5a5a5a5a5a5a5u64;N];
        let rhs=[0x123456789abcdef0u64;N];
        let start=Instant::now();
        for _ in 0..rounds{
            #[cfg(feature="explicit-simd")]
            if crate::simd::xor_packed(black_box(&mut lhs[..]),black_box(&rhs[..])){
                continue;
            }
            for (a,b) in black_box(&mut lhs).iter_mut().zip(black_box(&rhs)){
                *a^=*b;
            }
        }
        let word_time=start.elapsed().as_nanos();
        black_box(lhs);

        let table=[1u128,2,3,4,1,2,3,4];
        let mut accumulator=0u128;
        let start=Instant::now();
        for j in 0..operations{
            let value=black_box(&table)[black_box(j)&7];
            let product=black_box(value).checked_mul(black_box(3)).ok_or(Gf2Error::Overflow)?;
            accumulator=accumulator.wrapping_add(product);
        }
        let factor_time=start.elapsed().as_nanos();
        black_box(accumulator);

        let mut accumulator=0i128;
        let start=Instant::now();
        for j in 0..operations{
            let a=black_box((j&31) as i128);
            let b=black_box(7i128);
            let sum=a.checked_add(b).ok_or(Gf2Error::Overflow)?;
            let difference=a.checked_sub(b).ok_or(Gf2Error::Overflow)?;
            accumulator=accumulator.wrapping_add(black_box(sum^difference));
        }
        let butterfly_time=start.elapsed().as_nanos();
        black_box(accumulator);

        if sample!=0{
            word_times[sample-1]=word_time;
            factor_times[sample-1]=factor_time;
            butterfly_times[sample-1]=butterfly_time;
        }
    }
    word_times.sort_unstable();
    factor_times.sort_unstable();
    butterfly_times.sort_unstable();
    let (word_ns,factor_ns,butterfly_ns)=(word_times[3],factor_times[3],butterfly_times[3]);
    Ok(Calibration{profile:profile_from_times(word_ns,factor_ns,butterfly_ns),
        word_ns,factor_ns,butterfly_ns,operations_per_sample:operations})
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrepareBudget {
    /// Upper bound on packed words in the selected output bases.
    /// Input storage, maps and temporary elimination are not included.
    pub basis_words: usize,
    /// Maximum states for any prepared component.
    pub states_per_block: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BlockPlan {
    pub side: ContractionSide,
    pub rank: usize,
    pub coordinates: usize,
    pub states: usize,
    pub basis_words: usize,
    pub estimated_cost: u128,
}

fn estimate(rank:usize, coordinates:usize, arities:&[usize], side:ContractionSide,
    profile:CostProfile, budget:PrepareBudget) -> Option<BlockPlan>
{
    let dimension=match side {
        ContractionSide::Primal=>rank,
        ContractionSide::Dual=>coordinates.checked_sub(rank)?,
    };
    let states=state_count(dimension,budget.states_per_block).ok()?;
    let words=coordinates/64+usize::from(coordinates%64!=0);
    let basis_words=dimension.checked_mul(words)?;
    if basis_words>budget.basis_words{return None;}
    let state_cost=(words as u128).saturating_mul(profile.word as u128)
        .saturating_add((arities.len() as u128).saturating_mul(profile.factor as u128));
    let butterflies=if side==ContractionSide::Dual {
        arities.iter().map(|&n|(n as u128)*(1u128<<(n-1))).sum::<u128>()
    }else{0};
    let estimated_cost=(states as u128).saturating_mul(state_cost)
        .saturating_add(butterflies.saturating_mul(profile.butterfly as u128));
    Some(BlockPlan{side,rank,coordinates,states,basis_words,estimated_cost})
}

#[derive(Clone)]
struct PreparedBlock {
    factors:Vec<usize>,
    arities:Vec<usize>,
    plan:BlockPlan,
    basis:std::sync::Arc<Vec<BitVector>>,
    cached:Option<u128>,
}

fn table_index(state:&BitVector,offset:usize,n:usize)->usize {
    (0..n).fold(0usize,|x,i| x | (usize::from(state.get(offset+i)==Some(true))<<i))
}

impl PreparedBlock {
    // Count concurrently live numeric scratch payload: packed state,
    // selected coefficients and (for dual evaluation) local spectra.
    // The immutable basis and vector/container metadata are excluded.
    fn job(&self)->Result<super::parallel::Job,Gf2Error>{
        let words=self.plan.coordinates/64+usize::from(self.plan.coordinates%64!=0);
        let selected=self.factors.len().checked_mul(2).ok_or(Gf2Error::Overflow)?;
        let spectra=if self.plan.side==ContractionSide::Dual{
            self.arities.iter().try_fold(0usize,|s,&n|
                s.checked_add(2usize<<n).ok_or(Gf2Error::Overflow))?
        }else{0};
        let scratch_words=words.checked_add(selected).and_then(|v|v.checked_add(spectra))
            .ok_or(Gf2Error::Overflow)?;
        Ok(super::parallel::Job{states:self.plan.states,scratch_words,
            estimated_cost:self.plan.estimated_cost})
    }
    fn evaluate(&self,weights:&[Vec<u128>])->Result<u128,Gf2Error>{
        let mut state=BitVector::zero(self.plan.coordinates);
        // Detect an annihilating factor before checked multiplication.
        if self.factors.iter().any(|&i|weights[i].iter().all(|&w|w==0)){return Ok(0);}
        match self.plan.side{
            ContractionSide::Primal=>{
                let mut total=0u128;
                let mut selected=Vec::with_capacity(self.factors.len());
                for i in 0..self.plan.states{
                    if i!=0{state.xor_assign(&self.basis[i.trailing_zeros() as usize])?;}
                    let mut offset=0;
                    let mut product=1u128;
                    selected.clear();
                    for (&f,&n) in self.factors.iter().zip(&self.arities){
                        selected.push(weights[f][table_index(&state,offset,n)]);
                        offset+=n;
                    }
                    if selected.contains(&0){continue;}
                    for &w in &selected{product=product.checked_mul(w).ok_or(Gf2Error::Overflow)?;}
                    total=total.checked_add(product).ok_or(Gf2Error::Overflow)?;
                }
                Ok(total)
            }
            ContractionSide::Dual=>{
                let mut spectra=Vec::new();
                let mut extracted=0usize;
                for &f in &self.factors{
                    let mut spectrum=walsh(&weights[f])?;
                    let shift=spectrum.iter().filter(|&&w|w!=0)
                        .map(|w|w.unsigned_abs().trailing_zeros()).min().unwrap_or(0);
                    extracted=extracted.checked_add(shift as usize).ok_or(Gf2Error::Overflow)?;
                    for w in &mut spectrum{*w >>= shift;}
                    spectra.push(spectrum);
                }
                let mut total=0i128;
                let mut selected=Vec::with_capacity(self.factors.len());
                for i in 0..self.plan.states{
                    if i!=0{state.xor_assign(&self.basis[i.trailing_zeros() as usize])?;}
                    let mut offset=0;
                    selected.clear();
                    for (s,&n) in spectra.iter().zip(&self.arities){
                        selected.push(s[table_index(&state,offset,n)]);
                        offset+=n;
                    }
                    if selected.contains(&0){continue;}
                    let product=selected.iter().copied().try_fold(1i128,|a,b|
                        a.checked_mul(b).ok_or(Gf2Error::Overflow))?;
                    total=total.checked_add(product).ok_or(Gf2Error::Overflow)?;
                }
                normalize(total,self.plan.rank.checked_add(extracted).ok_or(Gf2Error::Overflow)?,
                    self.plan.coordinates)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct IncrementalStats {
    pub evaluated_blocks:usize,
    pub reused_blocks:usize,
    pub states:usize,
    pub invalidated_blocks:usize,
}

/// An exact prepared plan with immutable geometry and mutable weight
/// tables. Cache entries are only committed after successful evaluation.
/// An update batch is validated in full before any mutation.
#[derive(Clone)]
pub struct PreparedNetwork {
    width:usize,
    rank:usize,
    weights:Vec<Vec<u128>>,
    owner:Vec<usize>,
    blocks:Vec<PreparedBlock>,
    invalidated:usize,
}

impl PreparedNetwork {
    pub fn prepare(width:usize,factors:&[DynamicWeight<'_>],profile:CostProfile,
        budget:PrepareBudget)->Result<Self,Gf2Error>
    {
        let partition=dynamic::independent_blocks(width,factors)?;
        let mut blocks=Vec::new();
        let mut owner=vec![usize::MAX;factors.len()];
        let mut rank=0usize;
        let mut available=budget.basis_words;
        for g in partition{
            rank=rank.checked_add(g.rank).ok_or(Gf2Error::Overflow)?;
            let arities:Vec<_>=g.factors.iter().map(|&i|factors[i].forms.len()).collect();
            let local_budget=PrepareBudget{basis_words:available,..budget};
            let mut candidates=[ContractionSide::Primal,ContractionSide::Dual].into_iter()
                .filter_map(|side|estimate(g.rank,g.coordinates,&arities,side,profile,local_budget));
            let first=candidates.next().ok_or(Gf2Error::StateBudget)?;
            let plan=candidates.fold(first,|a,b|
                if (b.estimated_cost,b.basis_words,b.states)<(a.estimated_cost,a.basis_words,a.states)
                {b}else{a});
            // Quotient the input geometry once for this component.
            let rows:Vec<_>=g.factors.iter().flat_map(|&i|factors[i].forms.iter().cloned()).collect();
            let basis:Vec<BitVector>=match plan.side{
                ContractionSide::Primal=>dynamic::image_basis(width,&rows)?.vectors().cloned().collect(),
                ContractionSide::Dual=>{
                    if g.rank==g.coordinates{Vec::new()}else{dynamic::left_kernel(width,&rows)?}
                }
            };
            let expected=match plan.side{
                ContractionSide::Primal=>g.rank,
                ContractionSide::Dual=>g.coordinates-g.rank,
            };
            if basis.len()!=expected{return Err(Gf2Error::NonIntegral);}
            available-=plan.basis_words;
            for &i in &g.factors{owner[i]=blocks.len();}
            blocks.push(PreparedBlock{factors:g.factors,arities,plan,basis:std::sync::Arc::new(basis),cached:None});
        }
        if owner.contains(&usize::MAX)||rank>width{return Err(Gf2Error::NonIntegral);}
        Ok(Self{width,rank,owner,blocks,
            weights:factors.iter().map(|f|f.weights.to_vec()).collect(),invalidated:0})
    }

    pub fn rank(&self)->usize{self.rank}
    pub fn plans(&self)->impl Iterator<Item=BlockPlan>+'_{
        self.blocks.iter().map(|b|b.plan)
    }

    /// Reject duplicate factor IDs rather than imposing an implicit
    /// ordering on conflicting updates.
    pub fn update(&mut self,updates:&[(usize,&[u128])])->Result<usize,Gf2Error>{
        let mut seen=BTreeSet::new();
        for &(i,weights) in updates{
            if i>=self.weights.len()||weights.len()!=self.weights[i].len()||!seen.insert(i){
                return Err(Gf2Error::InvalidShape);
            }
        }
        let mut changed=BTreeSet::new();
        for &(i,weights) in updates{
            if self.weights[i].as_slice()!=weights{
                self.weights[i].copy_from_slice(weights);
                changed.insert(self.owner[i]);
            }
        }
        let mut invalidated=0usize;
        for i in changed{
            if self.blocks[i].cached.take().is_some(){invalidated+=1;}
        }
        self.invalidated=self.invalidated.saturating_add(invalidated);
        Ok(invalidated)
    }

    /// Budget counts newly enumerated states; unchanged blocks are free
    /// with respect to that budget. Cache writes are transactional across
    /// the complete evaluation, including the final checked multiplication.
    pub fn evaluate(&mut self,max_states:usize)->Result<(u128,IncrementalStats),Gf2Error>{
        let mut stats=IncrementalStats{invalidated_blocks:self.invalidated,..Default::default()};
        let mut pending=Vec::new();
        let mut values=Vec::with_capacity(self.blocks.len());
        for (i,b) in self.blocks.iter().enumerate(){
            let value=if let Some(value)=b.cached{
                stats.reused_blocks+=1;
                value
            }else{
                stats.states=stats.states.checked_add(b.plan.states).ok_or(Gf2Error::StateBudget)?;
                if stats.states>max_states{return Err(Gf2Error::StateBudget);}
                let value=b.evaluate(&self.weights)?;
                pending.push((i,value));
                stats.evaluated_blocks+=1;
                value
            };
            values.push(value);
        }
        let value=if values.contains(&0){0}else{
            let product=values.into_iter().try_fold(1u128,|a,b|
                a.checked_mul(b).ok_or(Gf2Error::Overflow))?;
            scale(product,self.width-self.rank)?
        };
        for (i,value) in pending{self.blocks[i].cached=Some(value);}
        self.invalidated=0;
        Ok((value,stats))
    }

    /// Requirements for currently uncached blocks, aggregated for an
    /// outer scheduler that executes this network serially as one job.
    pub(crate) fn pending_job(&self)->Result<super::parallel::Job,Gf2Error>{
        let mut job=super::parallel::Job{states:0,scratch_words:0,estimated_cost:0};
        for block in self.blocks.iter().filter(|b|b.cached.is_none()){
            let local=block.job()?;
            job.states=job.states.checked_add(local.states).ok_or(Gf2Error::StateBudget)?;
            job.scratch_words=job.scratch_words.max(local.scratch_words);
            job.estimated_cost=job.estimated_cost.saturating_add(local.estimated_cost);
        }
        Ok(job)
    }

    /// Evaluate an admitted network without modifying its internal cache.
    /// Used by an outer component scheduler; never spawns nested workers.
    pub(crate) fn evaluate_readonly(&self,max_states:usize)->Result<u128,Gf2Error>{
        let job=self.pending_job()?;
        if job.states>max_states{return Err(Gf2Error::StateBudget);}
        let mut values=Vec::with_capacity(self.blocks.len());
        for block in &self.blocks{
            let value=match block.cached{
                Some(v)=>v,None=>block.evaluate(&self.weights)?,
            };
            if value==0{return Ok(0);}
            values.push(value);
        }
        let product=values.into_iter().try_fold(1u128,|a,b|
            a.checked_mul(b).ok_or(Gf2Error::Overflow))?;
        scale(product,self.width-self.rank)
    }

    /// Explicit parallel execution of independent, uncached blocks.
    /// Admission covers all pending states and concurrent scratch words.
    /// No new cache entries are published unless the entire root value
    /// (including its free-variable multiplicity) is representable.
    pub fn evaluate_parallel(&mut self,budget:super::parallel::ParallelBudget)
        ->Result<(u128,IncrementalStats,super::parallel::ParallelStats),Gf2Error>
    {
        let ids:Vec<_>=self.blocks.iter().enumerate().filter_map(|(i,b)|
            b.cached.is_none().then_some(i)).collect();
        let jobs=ids.iter().map(|&i|self.blocks[i].job()).collect::<Result<Vec<_>,_>>()?;
        let (values,parallel)=super::parallel::execute(&jobs,budget,|i|
            self.blocks[ids[i]].evaluate(&self.weights))?;
        let pending:std::collections::BTreeMap<_,_>=ids.iter().copied().zip(values).collect();
        let all:Vec<_>=self.blocks.iter().enumerate().map(|(i,b)|
            b.cached.or_else(||pending.get(&i).copied()).ok_or(Gf2Error::NonIntegral))
            .collect::<Result<Vec<_>,_>>()?;
        let value=if all.contains(&0){0}else{
            let product=all.into_iter().try_fold(1u128,|a,b|
                a.checked_mul(b).ok_or(Gf2Error::Overflow))?;
            scale(product,self.width-self.rank)?
        };
        let stats=IncrementalStats{evaluated_blocks:ids.len(),
            reused_blocks:self.blocks.len()-ids.len(),states:parallel.states,
            invalidated_blocks:self.invalidated};
        for (i,value) in pending{self.blocks[i].cached=Some(value);}
        self.invalidated=0;
        Ok((value,stats,parallel))
    }

}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(n:usize,bits:&[usize])->BitVector{BitVector::from_indices(n,bits).unwrap()}
    fn budget()->PrepareBudget{PrepareBudget{basis_words:4096,states_per_block:256}}

    #[test]
    fn only_changed_independent_block_is_recomputed(){
        let forms:Vec<_>=(0..64).map(|i|[v(64,&[i])]).collect();
        let factors:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,0]}).collect();
        let mut plan=PreparedNetwork::prepare(64,&factors,CostProfile::default(),budget()).unwrap();
        let (value,stats)=plan.evaluate(64).unwrap();
        assert_eq!((value,stats.evaluated_blocks,stats.states),(1,64,64));
        assert_eq!(plan.update(&[(17,&[2,0])]),Ok(1));
        let (value,stats)=plan.evaluate(1).unwrap();
        assert_eq!((value,stats.evaluated_blocks,stats.reused_blocks,stats.states),(2,1,63,1));
        let (value,stats)=plan.evaluate(0).unwrap();
        assert_eq!((value,stats.reused_blocks),(2,64));
    }

    #[test]
    fn validation_and_failed_evaluation_are_transactional(){
        let a=[v(2,&[0])];
        let b=[v(2,&[1])];
        let factors=[DynamicWeight{forms:&a,weights:&[1,0]},DynamicWeight{forms:&b,weights:&[1,0]}];
        let mut p=PreparedNetwork::prepare(2,&factors,CostProfile::default(),budget()).unwrap();
        assert_eq!(p.evaluate(1),Err(Gf2Error::StateBudget));
        assert_eq!(p.evaluate(2).unwrap().1.evaluated_blocks,2);
        assert_eq!(p.update(&[(0,&[2,0]),(1,&[3])]),Err(Gf2Error::InvalidShape));
        assert_eq!(p.evaluate(0).unwrap().0,1);
        assert_eq!(p.update(&[(0,&[2,0]),(0,&[3,0])]),Err(Gf2Error::InvalidShape));
        assert_eq!(p.update(&[(0,&[1,0])]),Ok(0));
    }

    #[test]
    fn profile_selects_between_equivalent_routes(){
        let a=[v(2,&[0]),v(2,&[0])];
        let factors=[DynamicWeight{forms:&a,weights:&[1,2,3,4]}];
        let primal=CostProfile{word:1,factor:1,butterfly:100};
        let p=PreparedNetwork::prepare(2,&factors,primal,budget()).unwrap();
        assert_eq!(p.plans().next().unwrap().side,ContractionSide::Primal);
        let b=[v(2,&[0]),v(2,&[1])];
        let factors=[DynamicWeight{forms:&b,weights:&[1,2,3,4]}];
        let dual=CostProfile{word:1,factor:10,butterfly:0};
        let mut p=PreparedNetwork::prepare(2,&factors,dual,budget()).unwrap();
        assert_eq!(p.plans().next().unwrap().side,ContractionSide::Dual);
        assert_eq!(p.evaluate(1).unwrap().0,10);
    }

    #[test]
    fn prepared_small_weighted_maps_match_dynamic_reference(){
        for a in 0..8u64{
            for b in 0..8u64{
                for c in 0..8u64{
                    let forms=[BitVector::from_words(3,vec![a]).unwrap(),
                        BitVector::from_words(3,vec![b]).unwrap()];
                    let last=[BitVector::from_words(3,vec![c]).unwrap()];
                    let factors=[DynamicWeight{forms:&forms,weights:&[1,0,2,4]},
                        DynamicWeight{forms:&last,weights:&[3,1]}];
                    let mut p=PreparedNetwork::prepare(3,&factors,CostProfile::default(),budget()).unwrap();
                    assert_eq!(p.evaluate(32).unwrap().0,dynamic::contract(3,&factors,32).unwrap().value);
                    p.update(&[(1,&[0,2])]).unwrap();
                    let changed=[factors[0].clone(),DynamicWeight{forms:&last,weights:&[0,2]}];
                    assert_eq!(p.evaluate(32).unwrap().0,dynamic::contract(3,&changed,32).unwrap().value);
                }
            }
        }
    }

    #[test]
    fn preparation_basis_budget_is_explicit(){
        let a=[v(2,&[0]),v(2,&[0])];
        let factors=[DynamicWeight{forms:&a,weights:&[1,2,3,4]}];
        assert!(matches!(PreparedNetwork::prepare(2,&factors,CostProfile::default(),
            PrepareBudget{basis_words:0,states_per_block:8}),Err(Gf2Error::StateBudget)));
    }

    #[test]
    fn calibration_weights_are_positive_and_bounded(){
        assert_eq!(profile_from_times(10,20,30),CostProfile{word:64,factor:128,butterfly:192});
        assert_eq!(profile_from_times(0,0,0),CostProfile{word:64,factor:64,butterfly:64});
        assert_eq!(calibrate(0),Err(Gf2Error::InvalidShape));
        assert_eq!(calibrate(8193),Err(Gf2Error::InvalidShape));
    }

    #[test]
    fn parallel_prepared_network_reuses_unchanged_blocks(){
        use crate::gf2::parallel::ParallelBudget;
        let forms:Vec<_>=(0..32).map(|i|[v(32,&[i])]).collect();
        let factors:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,0]}).collect();
        let mut p=PreparedNetwork::prepare(32,&factors,CostProfile::default(),budget()).unwrap();
        let b=ParallelBudget{workers:4,states:32,scratch_words:20};
        let (value,stats,parallel)=p.evaluate_parallel(b).unwrap();
        assert_eq!(value,1);
        assert_eq!((stats.evaluated_blocks,parallel.jobs),(32,32));
        assert!(parallel.peak_scratch_words<=20);
        p.update(&[(4,&[2,0]),(9,&[3,0])]).unwrap();
        let (value,stats,parallel)=p.evaluate_parallel(ParallelBudget{states:2,..b}).unwrap();
        assert_eq!(value,6);
        assert_eq!((stats.evaluated_blocks,stats.reused_blocks,parallel.states),(2,30,2));
        let (_,stats,parallel)=p.evaluate_parallel(ParallelBudget{states:0,scratch_words:0,..b}).unwrap();
        assert_eq!(stats.reused_blocks,32);
        assert_eq!(parallel.jobs,0);
    }

    #[test]
    fn parallel_admission_and_root_failure_do_not_publish_cache(){
        use crate::gf2::parallel::ParallelBudget;
        let a=[v(2,&[0])];let b=[v(2,&[1])];
        let factors=[DynamicWeight{forms:&a,weights:&[1,0]},DynamicWeight{forms:&b,weights:&[1,0]}];
        let mut p=PreparedNetwork::prepare(2,&factors,CostProfile::default(),budget()).unwrap();
        let allowance=ParallelBudget{workers:2,states:1,scratch_words:64};
        assert_eq!(p.evaluate_parallel(allowance),Err(Gf2Error::StateBudget));
        assert_eq!(p.pending_job().unwrap().states,2);
        let (_,stats,_)=p.evaluate_parallel(ParallelBudget{states:2,..allowance}).unwrap();
        assert_eq!(stats.evaluated_blocks,2);
        let primal=CostProfile{word:1,factor:1,butterfly:1000};
        let factors=[DynamicWeight{forms:&a,weights:&[u128::MAX,0]},
            DynamicWeight{forms:&b,weights:&[2,0]}];
        let mut p=PreparedNetwork::prepare(2,&factors,primal,budget()).unwrap();
        assert_eq!(p.evaluate_parallel(ParallelBudget{states:4,..allowance}),Err(Gf2Error::Overflow));
        assert_eq!(p.pending_job().unwrap().states,4);
    }
}
