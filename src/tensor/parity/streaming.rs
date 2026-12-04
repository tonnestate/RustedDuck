//! External-memory tensor Fourier transfer using the scalar run engine.
//! A record is (frequency, bond coordinate, signed coefficient).
//! Sparse bond entries share the same exact sorted-run cancellation.
use super::{AxisBinding,ExactRatio,ParityContraction,AdaptiveParityBudget,
    charge,checked_size,local_spectrum,extract_twos,finish,validate_axes};
use crate::tensor::{Core,TensorTrain};
use crate::gf2::{Gf2Error,dynamic::{BitVector,DynamicBasis},
    streaming::{self,Accumulator,Store,SuffixBasis,StreamingBudget,StreamingStats,StreamingError}};
use std::path::PathBuf;

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct TensorStreamingPolicy{
    pub directory:PathBuf,
    pub budget:StreamingBudget,
    /// Separate allowance for local transforms and transfer arithmetic.
    /// Merge I/O and candidate products have their own budgets.
    pub work:usize,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct TensorStreamingContraction{
    pub result:ParityContraction,
    pub stats:StreamingStats,
    pub record_bytes:usize,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum MemoryRoute{Independent,RamFourier,DiskFourier,Primal}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct MemoryAdaptiveContraction{
    pub route:MemoryRoute,
    pub result:ParityContraction,
    pub streaming:Option<StreamingStats>,
    pub streaming_declined:bool,
}

/// Fixed packed record layout for an entire contraction. A changing
/// bond dimension does not alter the meaning of any frequency bit.
struct Layout{
    rank:usize,
    width:usize,
    bond_bits:usize,
}
impl Layout{
    fn new(rank:usize,max_bond:usize)->Result<Self,Gf2Error>{
        if max_bond==0{return Err(Gf2Error::InvalidShape);}
        let bond_bits=usize::BITS as usize-(max_bond-1).leading_zeros() as usize;
        let width=rank.checked_add(bond_bits).ok_or(Gf2Error::Overflow)?;
        Ok(Self{rank,width,bond_bits})
    }
    fn bytes(&self)->Result<usize,Gf2Error>{
        let words=self.width/64+usize::from(self.width%64!=0);
        words.checked_mul(8).and_then(|n|n.checked_add(16)).ok_or(Gf2Error::Overflow)
    }
    fn pack(&self,f:&BitVector,bond:usize)->Result<BitVector,Gf2Error>{
        if f.width()!=self.rank || (self.bond_bits<usize::BITS as usize && bond>>self.bond_bits!=0){
            return Err(Gf2Error::InvalidShape);
        }
        let mut words=vec![0;self.width/64+usize::from(self.width%64!=0)];
        words[..f.words().len()].copy_from_slice(f.words());
        let mut key=BitVector::from_words(self.width,words)?;
        for i in 0..self.bond_bits{
            if bond>>i&1!=0{key.set(self.rank+i,true)?;}
        }
        Ok(key)
    }
    fn unpack(&self,key:&BitVector)->Result<(BitVector,usize),Gf2Error>{
        if key.width()!=self.width{return Err(Gf2Error::InvalidShape);}
        let n=self.rank/64+usize::from(self.rank%64!=0);
        let mut words=key.words()[..n].to_vec();
        let tail=self.rank%64;
        if tail!=0{words[n-1]&=(1u64<<tail)-1;}
        let f=BitVector::from_words(self.rank,words)?;
        let mut bond=0usize;
        for i in 0..self.bond_bits{
            if key.get(self.rank+i)==Some(true){bond|=1usize<<i;}
        }
        Ok((f,bond))
    }
}

/// One local spectrum is retained at a time. Suffix pruning uses the
/// span of remaining physical forms, a certified superset of the
/// actual remaining Fourier support. No impossible term is admitted
/// as a result, and no potentially contributing term is discarded.
pub(super) fn contract_stages_streamed(width:usize,stages:&[(&Core,&AxisBinding)],
    policy:&TensorStreamingPolicy)->streaming::Result<TensorStreamingContraction>
{
    let mut bond=1usize;
    let mut max_bond=1usize;
    let mut basis=DynamicBasis::new(width);
    let mut denominator=0usize;
    for &(core,axis) in stages{
        if core.left!=bond||core.right==0||core.axis!=axis.numerators().len()
            ||axis.forms().iter().any(|f|f.width()!=width){
            return Err(Gf2Error::InvalidShape.into());
        }
        bond=core.right;max_bond=max_bond.max(bond);
        for f in axis.forms(){basis.insert(f.clone())?;}
        denominator=denominator.checked_add(axis.forms().len()).ok_or(Gf2Error::Overflow)?;
    }
    if bond!=1{return Err(Gf2Error::InvalidShape.into());}
    let rank=basis.rank();
    let layout=Layout::new(rank,max_bond)?;
    let mut result=TensorStreamingContraction{
        result:ParityContraction{value:ExactRatio{numerator:0,denominator:1},
            rank,peak_support:0,charged_work:0},
        stats:StreamingStats::default(),record_bytes:layout.bytes()?,
    };
    if stages.iter().any(|(_,a)|a.numerators().iter().all(|&x|x==0)){return Ok(result);}
    if stages.is_empty(){
        result.result.value=finish(1,width,0,std::iter::empty::<&AxisBinding>())?;
        return Ok(result);
    }
    if policy.budget.buffer_terms==0{return Err(Gf2Error::StateBudget.into());}
    let mut work=policy.work;
    let mut axes=Vec::with_capacity(stages.len());
    let mut suffix=SuffixBasis::new();
    for &(_,axis) in stages{
        let forms=axis.forms().iter().map(|f|
            basis.coordinates(f.clone())?.ok_or(Gf2Error::NonIntegral))
            .collect::<Result<Vec<_>,_>>()?;
        axes.push(AxisBinding::new(forms,axis.numerators().to_vec(),axis.denominator())?);
    }
    for (i,a) in axes.iter().enumerate().rev(){
        for f in a.forms(){suffix.insert(i,f.clone())?;}
    }
    let mut store=Store::new(&policy.directory,layout.width,policy.budget)?;
    let mut first=Accumulator::new();
    first.add(&mut store,layout.pack(&BitVector::zero(rank),0)?,1)?;
    let mut live=first.finish(&mut store)?.ok_or(Gf2Error::NonIntegral)?;
    store.note_stage(live.count);
    let mut extracted=0usize;
    for (i,(&(core,_),axis)) in stages.iter().zip(&axes).enumerate(){
        let mut spectrum=local_spectrum(rank,core,axis,&mut work)?;
        if spectrum.is_empty(){
            store.remove(live)?;
            result.result.charged_work=policy.work-work;
            result.stats=store.complete()?;
            result.result.peak_support=result.stats.peak_stage_support;
            return Ok(result);
        }
        extracted=extracted.checked_add(extract_twos(&mut spectrum)).ok_or(Gf2Error::Overflow)?;
        let mut reader=store.reader(&live)?;
        let mut next=Accumulator::new();
        while let Some((key,value))=store.read(&mut reader)?{
            let (f,l)=layout.unpack(&key)?;
            if l>=core.left{return Err(Gf2Error::NonIntegral.into());}
            let value=value>>live.shift;
            for (g,matrix) in &spectrum{
                store.product()?;
                charge(&mut work,1)?;
                let mut frequency=f.clone();frequency.xor_assign(g)?;
                if !suffix.contains(i+1,frequency.clone())?{continue;}
                charge(&mut work,checked_size(core.right,2)?)?;
                for r in 0..core.right{
                    let weight=matrix[l*core.right+r];
                    if weight==0{continue;}
                    let term=value.checked_mul(weight).ok_or(Gf2Error::Overflow)?;
                    next.add(&mut store,layout.pack(&frequency,r)?,term)?;
                }
            }
        }
        drop(reader);store.remove(live)?;
        let Some(run)=next.finish(&mut store)? else{
            result.result.charged_work=policy.work-work;
            result.stats=store.complete()?;
            result.result.peak_support=result.stats.peak_stage_support;
            return Ok(result);
        };
        if run.count==0{
            store.remove(run)?;
            result.result.charged_work=policy.work-work;
            result.stats=store.complete()?;
            result.result.peak_support=result.stats.peak_stage_support;
            return Ok(result);
        }
        extracted=extracted.checked_add(run.shift as usize).ok_or(Gf2Error::Overflow)?;
        store.note_stage(run.count);
        live=run;
    }
    if live.count!=1{return Err(Gf2Error::NonIntegral.into());}
    let mut reader=store.reader(&live)?;
    let (key,value)=store.read(&mut reader)?.ok_or(Gf2Error::NonIntegral)?;
    if !key.is_zero(){return Err(Gf2Error::NonIntegral.into());}
    drop(reader);
    result.result.value=finish(value>>live.shift,width.checked_add(extracted)
        .ok_or(Gf2Error::Overflow)?,denominator,axes.iter())?;
    store.remove(live)?;
    result.result.charged_work=policy.work-work;
    result.stats=store.complete()?;
    // In this route support counts nonzero (frequency,bond) entries,
    // a conservative upper bound on the number of frequency vectors.
    result.result.peak_support=result.stats.peak_stage_support;
    Ok(result)
}

/// Independent, RAM, external-memory, and primal paths have separate
/// allowances. I/O or arithmetic admission failures of the optional
/// disk route permit the caller's exact primal fallback.
pub(super) fn adaptive_execute(
    independent:impl FnOnce()->Result<Option<ParityContraction>,Gf2Error>,
    ram:impl FnOnce()->Result<ParityContraction,Gf2Error>,
    disk:impl FnOnce()->streaming::Result<TensorStreamingContraction>,
    primal:impl FnOnce()->Result<ParityContraction,Gf2Error>,
)->Result<MemoryAdaptiveContraction,Gf2Error>{
    let result=|route,result|MemoryAdaptiveContraction{
        route,result,streaming:None,streaming_declined:false};
    match independent(){
        Ok(Some(v))=>return Ok(result(MemoryRoute::Independent,v)),
        Err(e @ (Gf2Error::InvalidShape|Gf2Error::NonIntegral))=>return Err(e),
        _=>{}
    }
    match ram(){
        Ok(v)=>return Ok(result(MemoryRoute::RamFourier,v)),
        Err(e @ (Gf2Error::InvalidShape|Gf2Error::NonIntegral))=>return Err(e),
        _=>{}
    }
    match disk(){
        Ok(v)=>return Ok(MemoryAdaptiveContraction{route:MemoryRoute::DiskFourier,
            result:v.result,streaming:Some(v.stats),streaming_declined:false}),
        Err(StreamingError::Math(e @ (Gf2Error::InvalidShape|Gf2Error::NonIntegral)))=>return Err(e),
        _=>{}
    }
    Ok(MemoryAdaptiveContraction{streaming_declined:true,
        ..result(MemoryRoute::Primal,primal()?)})
}

impl TensorTrain{
    pub fn contract_parity_streaming(&self,width:usize,axes:&[AxisBinding],
        policy:&TensorStreamingPolicy)->streaming::Result<TensorStreamingContraction>
    {
        validate_axes(self,width,axes)?;
        let stages:Vec<_>=self.cores.iter().zip(axes).collect();
        contract_stages_streamed(width,&stages,policy)
    }

    /// Keep a small contraction in memory; use scratch runs when the
    /// configured in-memory Fourier path declines, before rank enumeration.
    pub fn contract_parity_memory_adaptive(&self,width:usize,axes:&[AxisBinding],
        budget:AdaptiveParityBudget,policy:&TensorStreamingPolicy)
        ->Result<MemoryAdaptiveContraction,Gf2Error>
    {
        adaptive_execute(
            ||self.contract_parity_independent(width,axes,budget.primal_work),
            ||self.contract_parity(width,axes,budget.spectral),
            ||self.contract_parity_streaming(width,axes,policy),
            ||self.contract_parity_primal(width,axes,budget.primal_states,budget.primal_work))
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use super::super::ParityBudget;
    fn v(w:usize,i:&[usize])->BitVector{BitVector::from_indices(w,i).unwrap()}
    fn policy()->TensorStreamingPolicy{
        TensorStreamingPolicy{directory:std::env::temp_dir(),
            budget:StreamingBudget{products:100000,buffer_terms:1,disk_bytes:1_000_000,io_records:100000},
            work:100000}
    }
    fn tensor()->TensorTrain{
        TensorTrain::from_separable_sum(&[2,-1],&[
            vec![vec![1,2],vec![3,4],vec![2,-1]],
            vec![vec![2,1],vec![1,3],vec![1,2]]],&mut 100000).unwrap()
    }
    fn axes()->Vec<AxisBinding>{
        [vec![0,1],vec![1,2],vec![0,2]].into_iter().zip([vec![1,2],vec![3,-1],vec![2,4]])
            .map(|(i,w)|AxisBinding::new(vec![v(3,&i)],w,3).unwrap()).collect()
    }
    fn budget()->AdaptiveParityBudget{
        AdaptiveParityBudget{spectral:ParityBudget{work:100000,support:256},
            primal_states:16,primal_work:100000}
    }

    #[test]
    fn packed_layout_handles_word_boundaries(){
        for rank in [0,1,63,64,65,127,128,129]{
            let l=Layout::new(rank,17).unwrap();
            let f=if rank==0{v(0,&[])}else{v(rank,&[rank-1])};
            for b in 0..17{
                assert_eq!(l.unpack(&l.pack(&f,b).unwrap()).unwrap(),(f.clone(),b));
            }
        }
    }

    #[test]
    fn streamed_signed_rational_bond_contraction_matches_both_exact_routes(){
        let t=tensor();let axes=axes();
        let r=t.contract_parity_streaming(3,&axes,&policy()).unwrap();
        let direct=t.contract_parity_primal(3,&axes,16,100000).unwrap();
        let ram=t.contract_parity(3,&axes,budget().spectral).unwrap();
        assert_eq!(r.result.value,direct.value);
        assert_eq!(r.result.value,ram.value);
        assert_eq!(r.result.rank,2);
        assert!(r.stats.merges>0);
        assert!(r.stats.peak_buffer_terms<=1);
    }

    #[test]
    fn memory_route_uses_disk_only_after_ram_declines(){
        let t=tensor();let axes=axes();let mut b=budget();let mut p=policy();
        let ram=t.contract_parity_memory_adaptive(3,&axes,b,&p).unwrap();
        assert_eq!(ram.route,MemoryRoute::RamFourier);
        b.spectral.support=0;
        let disk=t.contract_parity_memory_adaptive(3,&axes,b,&p).unwrap();
        assert_eq!(disk.route,MemoryRoute::DiskFourier);
        assert_eq!(ram.result.value,disk.result.value);
        p.budget.disk_bytes=0;
        let fallback=t.contract_parity_memory_adaptive(3,&axes,b,&p).unwrap();
        assert_eq!(fallback.route,MemoryRoute::Primal);
        assert!(fallback.streaming_declined);
        assert_eq!(fallback.result.value,ram.result.value);
    }

    #[test]
    fn streamed_tensor_preserves_dynamic_free_multiplicity(){
        let t=TensorTrain::from_separable_sum(&[1],&[vec![vec![1,2],vec![3,4]]],
            &mut 1000).unwrap();
        let axes=[AxisBinding::new(vec![v(100,&[99])],vec![1,1],1).unwrap(),
            AxisBinding::new(vec![v(100,&[99])],vec![1,1],1).unwrap()];
        let r=t.contract_parity_streaming(100,&axes,&policy()).unwrap();
        assert_eq!(r.result.value.natural(),Some(11u128<<99));
        assert_eq!(r.record_bytes,24);
    }

    #[test]
    fn streamed_zero_and_budget_failures_are_distinct(){
        let t=tensor();let mut axes=axes();let mut p=policy();
        p.budget.io_records=0;
        assert!(matches!(t.contract_parity_streaming(3,&axes,&p),
            Err(StreamingError::Math(Gf2Error::StateBudget))));
        axes[0]=AxisBinding::new(vec![v(3,&[0])],vec![0,0],1).unwrap();
        assert_eq!(t.contract_parity_streaming(3,&axes,&p).unwrap().result.value.natural(),Some(0));
    }
}
