//! Exact tensor contraction on GF(2) linear images, with rational axis weights.
//! Fourier transfer uses the original linear-form frequencies, not a dense
//! assignment table. All arithmetic is checked; unsupported work declines.
pub mod fusion;
pub mod streaming;
pub mod frontier;

use super::{Core, TensorTrain, ExactLinearSolution};
use crate::gf2::{Gf2Error, dynamic::{BitVector, DynamicBasis}};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct AxisBinding {
    forms: Vec<BitVector>,
    numerators: Vec<i128>,
    denominator: i128,
}

impl AxisBinding {
    /// The physical index is the packed vector of parity values, with
    /// the first form as the least significant bit. Offsets can be
    /// folded into the core and local weights by permuting their slices.
    pub fn new(forms: Vec<BitVector>, numerators: Vec<i128>, denominator: i128)
        -> Result<Self,Gf2Error>
    {
        if forms.len()>3 || numerators.len()!=1usize<<forms.len() || denominator<=0
            || forms.windows(2).any(|p|p[0].width()!=p[1].width())
        {return Err(Gf2Error::InvalidShape);}
        let mut gcd=denominator as u128;
        for &n in &numerators{gcd=gcd_u(gcd,n.unsigned_abs());}
        let divisor=i128::try_from(gcd).map_err(|_|Gf2Error::Overflow)?;
        Ok(Self{forms,numerators:numerators.into_iter().map(|n|n/divisor).collect(),
            denominator:denominator/divisor})
    }

    /// Reuse a verified rational solution from the existing fraction-free
    /// basis solver as an exact local observation vector.
    pub fn from_solution(forms:Vec<BitVector>, solution:&ExactLinearSolution)
        ->Result<Self,Gf2Error>
    {
        Self::new(forms,solution.numerators().to_vec(),solution.denominator())
    }

    pub fn forms(&self)->&[BitVector]{&self.forms}
    pub fn numerators(&self)->&[i128]{&self.numerators}
    pub fn denominator(&self)->i128{self.denominator}
}

fn gcd_u(mut a:u128,mut b:u128)->u128{
    while b!=0{let r=a%b;a=b;b=r;}
    a
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ExactRatio{
    numerator:i128,
    denominator:i128,
}

impl ExactRatio{
    pub fn numerator(&self)->i128{self.numerator}
    pub fn denominator(&self)->i128{self.denominator}
    pub fn natural(&self)->Option<u128>{
        if self.denominator!=1{return None;}
        u128::try_from(self.numerator).ok()
    }
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ParityBudget{
    /// Charged local transforms, matrix cells and candidate products.
    /// Rank elimination and map bookkeeping are additional overhead.
    pub work:usize,
    /// Maximum live frequency vectors in each accumulator.
    pub support:usize,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ParityContraction{
    pub value:ExactRatio,
    pub rank:usize,
    pub peak_support:usize,
    pub charged_work:usize,
}

fn charge(work:&mut usize,n:usize)->Result<(),Gf2Error>{
    *work=work.checked_sub(n).ok_or(Gf2Error::StateBudget)?;
    Ok(())
}

fn checked_size(a:usize,b:usize)->Result<usize,Gf2Error>{
    a.checked_mul(b).ok_or(Gf2Error::Overflow)
}

fn signed(magnitude:u128,negative:bool)->Result<i128,Gf2Error>{
    if negative && magnitude==1u128<<127{return Ok(i128::MIN);}
    let n=i128::try_from(magnitude).map_err(|_|Gf2Error::Overflow)?;
    if negative{n.checked_neg().ok_or(Gf2Error::Overflow)}else{Ok(n)}
}

fn power_scale(value:u128,shift:usize)->Result<u128,Gf2Error>{
    if value==0{return Ok(0);}
    if shift>=128||value>u128::MAX>>shift{return Err(Gf2Error::Overflow);}
    Ok(value<<shift)
}

/// Normalize the Fourier denominator and rational local denominators
/// before multiplication. Cancel powers of two symbolically.
fn finish<'a>(n:i128,positive:usize,negative:usize,axes:impl IntoIterator<Item=&'a AxisBinding>)
    ->Result<ExactRatio,Gf2Error>
{
    if n==0{return Ok(ExactRatio{numerator:0,denominator:1});}
    let sign=n<0;
    let mut mag=n.unsigned_abs();
    let mut up=positive.saturating_sub(negative);
    let mut down=negative.saturating_sub(positive);
    let cancel=down.min(mag.trailing_zeros() as usize);
    mag>>=cancel;down-=cancel;
    let mut denom=1u128;
    for axis in axes{
        let mut d=axis.denominator as u128;
        let cancel=up.min(d.trailing_zeros() as usize);
        d>>=cancel;up-=cancel;
        let g=gcd_u(mag,d);
        mag/=g;d/=g;
        denom=denom.checked_mul(d).ok_or(Gf2Error::Overflow)?;
    }
    mag=power_scale(mag,up)?;
    denom=power_scale(denom,down)?;
    Ok(ExactRatio{numerator:signed(mag,sign)?,
        denominator:i128::try_from(denom).map_err(|_|Gf2Error::Overflow)?})
}

type Spectrum=BTreeMap<BitVector,Vec<i128>>;

fn local_spectrum(width:usize,core:&Core,axis:&AxisBinding,work:&mut usize)
    ->Result<Spectrum,Gf2Error>
{
    let cells=checked_size(core.left,core.right)?;
    let table_size=checked_size(cells,core.axis)?;
    // Local weighting, Walsh butterflies, frequency lifting and merging.
    charge(work,checked_size(table_size,axis.forms.len()+3)?)?;
    let mut values=vec![vec![0i128;cells];core.axis];
    for i in 0..core.axis{
        for l in 0..core.left{for r in 0..core.right{
            values[i][l*core.right+r]=core.at(l,i,r)
                .checked_mul(axis.numerators[i]).ok_or(Gf2Error::Overflow)?;
        }}
    }
    let mut h=1;
    while h<core.axis{
        for start in (0..core.axis).step_by(2*h){
            for j in start..start+h{
                for k in 0..cells{
                    let a=values[j][k];let b=values[j+h][k];
                    values[j][k]=a.checked_add(b).ok_or(Gf2Error::Overflow)?;
                    values[j+h][k]=a.checked_sub(b).ok_or(Gf2Error::Overflow)?;
                }
            }
        }
        h*=2;
    }
    let mut out=Spectrum::new();
    for (i,matrix) in values.into_iter().enumerate(){
        if matrix.iter().all(|&x|x==0){continue;}
        let mut f=BitVector::zero(width);
        for (j,form) in axis.forms.iter().enumerate(){
            if i>>j&1!=0{f.xor_assign(form)?;}
        }
        let entry=out.entry(f).or_insert_with(||vec![0;cells]);
        for (a,b) in entry.iter_mut().zip(matrix){
            *a=a.checked_add(b).ok_or(Gf2Error::Overflow)?;
        }
    }
    out.retain(|_,v|v.iter().any(|&x|x!=0));
    Ok(out)
}

fn extract_twos(values:&mut Spectrum)->usize{
    let shift=values.values().flatten().filter(|&&v|v!=0)
        .map(|v|v.unsigned_abs().trailing_zeros()).min().unwrap_or(0);
    if shift!=0{
        for v in values.values_mut().flatten(){*v >>= shift;}
    }
    shift as usize
}

impl TensorTrain{
    /// Evaluate sum_z T(L_1 z,...,L_m z) prod_j w_j(L_j z).
    /// Every core is transformed locally. A prefix frequency outside
    /// the span of remaining frequencies cannot contribute to zero and
    /// is discarded. The final zero mode is multiplied by 2^width.
    ///
    /// Ambient GF(2) width is dynamic; each physical axis has at most
    /// eight entries. Tensor-train and i128 rational limits still apply.
    pub fn contract_parity(&self,width:usize,axes:&[AxisBinding],budget:ParityBudget)
        ->Result<ParityContraction,Gf2Error>
    {
        if axes.len()!=self.shape.len() || axes.iter().zip(&self.shape).any(|(a,&n)|
            a.numerators.len()!=n || a.forms.iter().any(|f|f.width()!=width))
        {return Err(Gf2Error::InvalidShape);}
        let stages:Vec<_>=self.cores.iter().zip(axes).collect();
        contract_stages(width,&stages,budget)
    }
}

/// A common transfer engine for complete trains and scalar stages.
/// Every adjacent bond is checked before performing arithmetic.
/// Optional rank discovery is charged to the same arithmetic budget.
/// The default allowance is deliberately small; explicit callers can
/// disable it or request separate rank telemetry.
fn contract_stages(width:usize,stages:&[(&Core,&AxisBinding)],budget:ParityBudget)
    ->Result<ParityContraction,Gf2Error>
{
    let policy=frontier::FrontierRankPolicy{
        max_rows:128,scratch_cells:16_384,discovery_work:(budget.work/8).min(65_536),
    };
    contract_stages_ranked(width,stages,budget,policy,&mut frontier::FrontierRankStats::default())
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct RankedParityContraction{
    pub result:ParityContraction,
    pub rank_stats:frontier::FrontierRankStats,
}

impl TensorTrain{
    /// Exact Fourier execution with explicit runtime rank policy and
    /// telemetry. The original observation and bond geometry are immutable.
    pub fn contract_parity_ranked(&self,width:usize,axes:&[AxisBinding],
        budget:ParityBudget,policy:frontier::FrontierRankPolicy)
        ->Result<RankedParityContraction,Gf2Error>
    {
        validate_axes(self,width,axes)?;
        let stages:Vec<_>=self.cores.iter().zip(axes).collect();
        let mut rank_stats=frontier::FrontierRankStats::default();
        let result=contract_stages_ranked(width,&stages,budget,policy,&mut rank_stats)?;
        Ok(RankedParityContraction{result,rank_stats})
    }
}

fn transfer_frontier(live:&Spectrum,spectrum:&Spectrum,left:usize,right:usize,
    suffix:&crate::gf2::streaming::SuffixBasis,first:usize,support:usize,work:&mut usize,
    peak:&mut usize)->Result<Spectrum,Gf2Error>
{
    let mut next=Spectrum::new();
    let cells=checked_size(left,right)?;
    for (f,state) in live{
        if state.len()!=left{return Err(Gf2Error::NonIntegral);}
        for (g,matrix) in spectrum{
            if matrix.len()!=cells{return Err(Gf2Error::NonIntegral);}
            charge(work,1)?;
            let mut frequency=f.clone();
            frequency.xor_assign(g)?;
            if !suffix.contains(first,frequency.clone()).map_err(|e|match e{
                crate::gf2::streaming::StreamingError::Math(e)=>e,
                _=>Gf2Error::NonIntegral,
            })?{continue;}
            charge(work,checked_size(cells,2)?)?;
            let mut contribution=vec![0i128;right];
            for l in 0..left{for r in 0..right{
                let term=state[l].checked_mul(matrix[l*right+r]).ok_or(Gf2Error::Overflow)?;
                contribution[r]=contribution[r].checked_add(term).ok_or(Gf2Error::Overflow)?;
            }}
            if contribution.iter().all(|&v|v==0){continue;}
            if !next.contains_key(&frequency)&&next.len()>=support{
                return Err(Gf2Error::StateBudget);
            }
            let entry=next.entry(frequency.clone()).or_insert_with(||vec![0;right]);
            charge(work,right)?;
            for (a,b) in entry.iter_mut().zip(contribution){
                *a=a.checked_add(b).ok_or(Gf2Error::Overflow)?;
            }
            if entry.iter().all(|&v|v==0){next.remove(&frequency);}
            *peak=(*peak).max(next.len());
        }
    }
    Ok(next)
}

/// Candidate-pair count is an extra rank-planning pass. It must fit the
/// optional allowance and leave the complete original stage funded.
fn count_admitted(live:&Spectrum,spectrum:&Spectrum,left:usize,right:usize,
    suffix:&crate::gf2::streaming::SuffixBasis,first:usize,remaining:&mut usize,work:&mut usize)
    ->Option<usize>
{
    let pairs=live.len().checked_mul(spectrum.len())?;
    let unit=left.checked_mul(right)?.checked_mul(2)?.checked_add(right)?.checked_add(1)?;
    let reserve=pairs.checked_mul(unit)?;
    if pairs>*remaining||pairs>work.checked_sub(reserve)?{return None;}
    charge(work,pairs).ok()?;
    *remaining=remaining.checked_sub(pairs)?;
    let mut accepted=0usize;
    for f in live.keys(){for g in spectrum.keys(){
        let mut key=f.clone();key.xor_assign(g).ok()?;
        if suffix.contains(first,key).ok()?{accepted=accepted.checked_add(1)?;}
    }}
    Some(accepted)
}

fn contract_stages_ranked(width:usize,stages:&[(&Core,&AxisBinding)],budget:ParityBudget,
    policy:frontier::FrontierRankPolicy,stats:&mut frontier::FrontierRankStats)
    ->Result<ParityContraction,Gf2Error>
{
    let mut bond=1;
    for &(core,axis) in stages{
        if core.left!=bond||core.axis!=axis.numerators.len()
            ||axis.forms.iter().any(|f|f.width()!=width){
            return Err(Gf2Error::InvalidShape);
        }
        bond=core.right;
    }
    if bond!=1{return Err(Gf2Error::InvalidShape);}
    let mut work=budget.work;
    let mut rank=DynamicBasis::new(width);
    for &(_,axis) in stages{for f in &axis.forms{rank.insert(f.clone())?;}}
    let mut result=ParityContraction{value:ExactRatio{numerator:0,denominator:1},
        rank:rank.rank(),peak_support:0,charged_work:0};
    if stages.iter().any(|(_,a)|a.numerators.iter().all(|&x|x==0)){return Ok(result);}
    if budget.support==0{return Err(Gf2Error::StateBudget);}
    let mut spectra=Vec::with_capacity(stages.len());
    let mut denominator_power=0usize;
    let mut extracted=0usize;
    for &(core,axis) in stages{
        let mut s=local_spectrum(width,core,axis,&mut work)?;
        if s.is_empty(){result.charged_work=budget.work-work;return Ok(result);}
        denominator_power=denominator_power.checked_add(axis.forms.len()).ok_or(Gf2Error::Overflow)?;
        extracted=extracted.checked_add(extract_twos(&mut s)).ok_or(Gf2Error::Overflow)?;
        spectra.push(s);
    }
    // One stamped suffix basis replaces cloned bases. The pivots
    // inserted at or after a cut span that suffix exactly.
    let mut suffix=crate::gf2::streaming::SuffixBasis::new();
    for i in (0..spectra.len()).rev(){
        for f in spectra[i].keys(){suffix.insert(i,f.clone()).map_err(|e|match e{
            crate::gf2::streaming::StreamingError::Math(e)=>e,
            _=>Gf2Error::NonIntegral,
        })?;}
    }
    let mut live=Spectrum::new();
    live.insert(BitVector::zero(width),vec![1]);
    result.peak_support=1;
    let mut remaining=policy.discovery_work;
    for (i,(&(core,_),spectrum)) in stages.iter().zip(&spectra).enumerate(){
        let mut optimized=None;
        if core.left>1&&live.len()>=8&&live.len()<=policy.max_rows&&remaining!=0{
            let before=remaining;
            let accepted=count_admitted(&live,spectrum,core.left,core.right,&suffix,i+1,
                &mut remaining,&mut work);
            stats.discovery_work=stats.discovery_work.checked_add(before-remaining)
                .ok_or(Gf2Error::Overflow)?;
            if let Some(accepted)=accepted{
                if let Some(reduced)=frontier::attempt(&live,spectrum,core.left,core.right,
                    accepted,policy,&mut remaining,&mut work,stats){
                    // Reserve enough arithmetic for the unchanged transfer
                    // before trying a representation with different overflow.
                    let pairs=checked_size(live.len(),spectrum.len())?;
                    let baseline=pairs.checked_add(checked_size(accepted,
                        checked_size(checked_size(core.left,core.right)?,2)?
                            .checked_add(core.right).ok_or(Gf2Error::Overflow)?)?)
                        .ok_or(Gf2Error::Overflow)?;
                    let reduced_cost=checked_size(reduced.states.len(),reduced.matrices.len())?
                        .checked_add(checked_size(accepted,
                            checked_size(checked_size(reduced.rank,core.right)?,2)?
                                .checked_add(core.right).ok_or(Gf2Error::Overflow)?)?)
                        .ok_or(Gf2Error::Overflow)?;
                    let mut peak=result.peak_support;
                    if baseline.checked_add(reduced_cost).map_or(false,|n|n<=work){
                        match transfer_frontier(&reduced.states,&reduced.matrices,reduced.rank,core.right,
                            &suffix,i+1,budget.support,&mut work,&mut peak){
                            Ok(next)=>{result.peak_support=peak;optimized=Some(next);}
                            Err(Gf2Error::Overflow|Gf2Error::StateBudget)=>{}
                            Err(e)=>return Err(e),
                        }
                    }
                    if optimized.is_none(){
                        stats.compressed-=1;
                        stats.removed_dimensions-=core.left-reduced.rank;
                    }
                }
            }
        }
        let mut next=match optimized{
            Some(next)=>next,
            None=>transfer_frontier(&live,spectrum,core.left,core.right,&suffix,i+1,
                budget.support,&mut work,&mut result.peak_support)?,
        };
        extracted=extracted.checked_add(extract_twos(&mut next)).ok_or(Gf2Error::Overflow)?;
        live=next;
        if live.is_empty(){result.charged_work=budget.work-work;return Ok(result);}
    }
    let n=live.get(&BitVector::zero(width)).ok_or(Gf2Error::NonIntegral)?;
    if n.len()!=1||live.len()!=1{return Err(Gf2Error::NonIntegral);}
    result.value=finish(n[0],width.checked_add(extracted).ok_or(Gf2Error::Overflow)?,
        denominator_power,stages.iter().map(|&(_,a)|a))?;
    result.charged_work=budget.work-work;
    Ok(result)
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum ParityRoute{Independent,Primal,Fourier}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct AdaptiveParityBudget{
    /// Separate allowances for each strategy, including failed attempts.
    pub spectral:ParityBudget,
    pub primal_states:usize,
    pub primal_work:usize,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct AdaptiveParityContraction{
    pub route:ParityRoute,
    pub result:ParityContraction,
}

fn validate_axes(train:&TensorTrain,width:usize,axes:&[AxisBinding])->Result<(),Gf2Error>{
    if axes.len()!=train.shape.len() || axes.iter().zip(&train.shape).any(|(a,&n)|
        a.numerators.len()!=n || a.forms.iter().any(|f|f.width()!=width))
    {return Err(Gf2Error::InvalidShape);}
    Ok(())
}

fn count_rank(width:usize,axes:&[AxisBinding])->Result<(usize,Vec<BitVector>),Gf2Error>{
    let forms:Vec<_>=axes.iter().flat_map(|a|a.forms.iter().cloned()).collect();
    let rank=DynamicBasis::from_rows(width,&forms)?.rank();
    Ok((rank,forms))
}

fn entry_cost(train:&TensorTrain)->Result<usize,Gf2Error>{
    train.cores.iter().try_fold(0usize,|s,c|
        s.checked_add(checked_size(checked_size(c.left,c.right)?,2)?)
            .and_then(|v|v.checked_add(c.right)).ok_or(Gf2Error::Overflow))
}

impl TensorTrain{
    /// For independent physical forms the GF(2) image is the full
    /// Cartesian product. Reuse the ordinary tensor contraction directly.
    /// No exponential rank enumeration or Fourier support is needed.
    pub fn contract_parity_independent(&self,width:usize,axes:&[AxisBinding],max_work:usize)
        ->Result<Option<ParityContraction>,Gf2Error>
    {
        validate_axes(self,width,axes)?;
        let (rank,forms)=count_rank(width,axes)?;
        if rank!=forms.len(){return Ok(None);}
        let cost=self.cores.iter().try_fold(0usize,|s,c|{
            let cells=checked_size(c.left,c.right)?;
            let units=checked_size(c.axis,2)?.checked_add(2).ok_or(Gf2Error::Overflow)?;
            s.checked_add(checked_size(cells,units)?).ok_or(Gf2Error::Overflow)
        })?;
        let mut work=max_work;
        charge(&mut work,cost)?;
        let obs:Vec<&[i128]>=axes.iter().map(|a|a.numerators.as_slice()).collect();
        let value=if obs.iter().any(|a|a.iter().all(|&x|x==0)){0}
            else{self.contract(&obs).ok_or(Gf2Error::Overflow)?};
        Ok(Some(ParityContraction{value:finish(value,width-rank,0,axes)?,
            rank,peak_support:0,charged_work:cost}))
    }

    /// Enumerate the image rather than the ambient input domain.
    /// The physical output state is a dynamic bitvector; Gray-code
    /// increments update only one basis direction at a time.
    pub fn contract_parity_primal(&self,width:usize,axes:&[AxisBinding],
        max_states:usize,max_work:usize)->Result<ParityContraction,Gf2Error>
    {
        validate_axes(self,width,axes)?;
        let (rank,forms)=count_rank(width,axes)?;
        let states=crate::gf2::state_count(rank,max_states)?;
        let per=entry_cost(self)?.checked_add(axes.len().checked_mul(2)
            .ok_or(Gf2Error::Overflow)?).and_then(|n|n.checked_add(forms.len()))
            .ok_or(Gf2Error::Overflow)?;
        let cost=checked_size(states,per)?;
        let mut work=max_work;
        charge(&mut work,cost)?;
        let basis=crate::gf2::dynamic::image_basis(width,&forms)?;
        let vectors:Vec<_>=basis.vectors().collect();
        let mut point=BitVector::zero(forms.len());
        let mut index=vec![0usize;axes.len()];
        let mut total=0i128;
        for i in 0..states{
            if i!=0{point.xor_assign(vectors[i.trailing_zeros() as usize])?;}
            let mut offset=0;
            let mut zero=false;
            for (j,a) in axes.iter().enumerate(){
                let n=a.forms.len();
                index[j]=(0..n).fold(0usize,|v,k|
                    v | (usize::from(point.get(offset+k)==Some(true))<<k));
                offset+=n;
                zero|=a.numerators[index[j]]==0;
            }
            if zero{continue;}
            let entry=self.entry(&index).ok_or(Gf2Error::Overflow)?;
            if entry==0{continue;}
            let term=axes.iter().zip(&index).try_fold(entry,|v,(a,&k)|
                v.checked_mul(a.numerators[k]).ok_or(Gf2Error::Overflow))?;
            total=total.checked_add(term).ok_or(Gf2Error::Overflow)?;
        }
        Ok(ParityContraction{value:finish(total,width-rank,0,axes)?,
            rank,peak_support:0,charged_work:cost})
    }

    /// Use the Cartesian shortcut whenever certified. Otherwise admit
    /// sparse Fourier transfer before rank enumeration. All failed paths
    /// retain exact error semantics; the allowances are per route.
    pub fn contract_parity_adaptive(&self,width:usize,axes:&[AxisBinding],
        budget:AdaptiveParityBudget)->Result<AdaptiveParityContraction,Gf2Error>
    {
        match self.contract_parity_independent(width,axes,budget.primal_work){
            Ok(Some(result))=>return Ok(AdaptiveParityContraction{route:ParityRoute::Independent,result}),
            Err(Gf2Error::InvalidShape)=>return Err(Gf2Error::InvalidShape),
            Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
            _=>{}
        }
        match self.contract_parity(width,axes,budget.spectral){
            Ok(result)=>return Ok(AdaptiveParityContraction{route:ParityRoute::Fourier,result}),
            Err(Gf2Error::InvalidShape)=>return Err(Gf2Error::InvalidShape),
            Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
            _=>{}
        }
        let result=self.contract_parity_primal(width,axes,budget.primal_states,budget.primal_work)?;
        Ok(AdaptiveParityContraction{route:ParityRoute::Primal,result})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(w:usize,i:&[usize])->BitVector{BitVector::from_indices(w,i).unwrap()}
    fn budget()->ParityBudget{ParityBudget{work:100_000,support:256}}
    fn train()->TensorTrain{
        TensorTrain::from_separable_sum(&[2,-1],&[
            vec![vec![1,2],vec![3,4],vec![2,-1]],
            vec![vec![2,1],vec![1,3],vec![1,2]]],&mut 100_000).unwrap()
    }
    #[test]
    fn coupled_parity_tensor_matches_dense_signed_sum(){
        let t=train();
        let axes=[
            AxisBinding::new(vec![v(3,&[0,1])],vec![1,2],1).unwrap(),
            AxisBinding::new(vec![v(3,&[1,2])],vec![3,-1],1).unwrap(),
            AxisBinding::new(vec![v(3,&[0,2])],vec![2,4],1).unwrap(),
        ];
        let expected:i128=(0..8u64).map(|z|{
            let p=BitVector::from_words(3,vec![z]).unwrap();
            let index:Vec<_>=axes.iter().map(|a|usize::from(a.forms[0].dot(&p).unwrap())).collect();
            t.entry(&index).unwrap()*axes.iter().zip(&index).map(|(a,&i)|a.numerators[i]).product::<i128>()
        }).sum();
        let r=t.contract_parity(3,&axes,budget()).unwrap();
        assert_eq!(r.value,ExactRatio{numerator:expected,denominator:1});
        assert_eq!(r.rank,2);
        assert!(r.peak_support<=2);
    }
    #[test]
    fn rational_basis_solution_is_used_without_rounding(){
        let t=TensorTrain::from_separable_sum(&[1],&[vec![vec![1,2],vec![1,1]]],&mut 1000).unwrap();
        let solution=super::super::solve_exact_linear(&[vec![2,0],vec![0,3]],&[1,1],&mut 1000).unwrap();
        let a=AxisBinding::from_solution(vec![v(1,&[0])],&solution).unwrap();
        let b=AxisBinding::new(vec![v(1,&[0])],vec![1,1],1).unwrap();
        assert_eq!(t.contract_parity(1,&[a,b],budget()).unwrap().value,
            ExactRatio{numerator:7,denominator:6});
    }
    #[test]
    fn repeated_physical_forms_merge_fourier_frequencies(){
        let t=TensorTrain::from_separable_sum(&[1],&[vec![vec![2,99,77,3],vec![1,1]]],
            &mut 1000).unwrap();
        let axes=[AxisBinding::new(vec![v(1,&[0]),v(1,&[0])],vec![1;4],1).unwrap(),
            AxisBinding::new(vec![v(1,&[0])],vec![1;2],1).unwrap()];
        assert_eq!(t.contract_parity(1,&axes,budget()).unwrap().value.natural(),Some(5));
    }
    #[test]
    fn large_ambient_width_and_zero_support_are_exact(){
        let t=TensorTrain::from_separable_sum(&[1],&[vec![vec![1,1],vec![1,1]]],&mut 1000).unwrap();
        let a=AxisBinding::new(vec![v(130,&[129])],vec![1,1],1).unwrap();
        let b=AxisBinding::new(vec![v(130,&[0])],vec![0,0],1).unwrap();
        assert_eq!(t.contract_parity(130,&[a.clone(),b],budget()).unwrap().value.natural(),Some(0));
        assert_eq!(t.contract_parity(130,&[a.clone(),a],budget()),Err(Gf2Error::Overflow));
    }
    #[test]
    fn support_and_work_limits_decline(){
        let t=train();
        let a=AxisBinding::new(vec![v(2,&[0])],vec![1,1],1).unwrap();
        let axes=[a.clone(),a.clone(),a];
        assert_eq!(t.contract_parity(2,&axes,ParityBudget{work:0,support:8}),Err(Gf2Error::StateBudget));
        assert_eq!(t.contract_parity(2,&axes,ParityBudget{work:1000,support:0}),Err(Gf2Error::StateBudget));
    }
    #[test]
    fn signed_normalization_cancels_denominators_before_scaling(){
        let a=AxisBinding::new(vec![],vec![1],12).unwrap();
        let b=AxisBinding::new(vec![],vec![1],10).unwrap();
        assert_eq!(finish(-15,5,0,&[a,b]),Ok(ExactRatio{numerator:-4,denominator:1}));
        assert_eq!(finish(-1,127,0,&[]),Ok(ExactRatio{numerator:i128::MIN,denominator:1}));
    }

    #[test]
    fn three_exact_routes_agree_and_independent_avoids_enumeration(){
        let t=train();
        let axes=[
            AxisBinding::new(vec![v(4,&[0])],vec![1,2],3).unwrap(),
            AxisBinding::new(vec![v(4,&[1])],vec![3,4],5).unwrap(),
            AxisBinding::new(vec![v(4,&[2])],vec![2,-1],7).unwrap(),
        ];
        let independent=t.contract_parity_independent(4,&axes,10000).unwrap().unwrap();
        let primal=t.contract_parity_primal(4,&axes,8,10000).unwrap();
        let spectral=t.contract_parity(4,&axes,budget()).unwrap();
        assert_eq!(independent.value,primal.value);
        assert_eq!(primal.value,spectral.value);
        let adaptive=t.contract_parity_adaptive(4,&axes,AdaptiveParityBudget{
            spectral:ParityBudget{work:0,support:0},primal_states:0,primal_work:10000}).unwrap();
        assert_eq!(adaptive.route,ParityRoute::Independent);
    }
    #[test]
    fn adaptive_uses_rank_enumeration_if_fourier_is_disabled(){
        let t=train();
        let a=AxisBinding::new(vec![v(3,&[0,2])],vec![1,2],1).unwrap();
        let axes=[a.clone(),a.clone(),a];
        assert_eq!(t.contract_parity_independent(3,&axes,10000),Ok(None));
        let result=t.contract_parity_adaptive(3,&axes,AdaptiveParityBudget{
            spectral:ParityBudget{work:0,support:0},primal_states:2,primal_work:10000}).unwrap();
        assert_eq!(result.route,ParityRoute::Primal);
        assert_eq!(result.result.value,t.contract_parity(3,&axes,budget()).unwrap().value);
    }

    #[test]
    fn runtime_fourier_rank_reduction_preserves_exact_zero_frequency(){
        let term=vec![vec![1,0,0,0,0,0,0,0];4];
        let terms=vec![term;12];
        let t=TensorTrain::from_separable_sum(&[1;12],&terms,&mut 100000).unwrap();
        let left=AxisBinding::new((0..3).map(|i|v(6,&[i])).collect(),vec![1;8],1).unwrap();
        let right=AxisBinding::new((3..6).map(|i|v(6,&[i])).collect(),vec![1;8],1).unwrap();
        let axes=[left.clone(),right.clone(),left,right];
        let budget=ParityBudget{work:2_000_000,support:128};
        let policy=frontier::FrontierRankPolicy{max_rows:128,scratch_cells:16384,discovery_work:100000};
        let ranked=t.contract_parity_ranked(6,&axes,budget,policy).unwrap();
        let ordinary=t.contract_parity_ranked(6,&axes,budget,
            frontier::FrontierRankPolicy{discovery_work:0,..policy}).unwrap();
        assert_eq!(ranked.result.value.natural(),Some(12));
        assert_eq!(ranked.result.value,ordinary.result.value);
        assert!(ranked.rank_stats.compressed>0);
        assert_eq!(ordinary.rank_stats.compressed,0);
        assert!(ranked.result.charged_work<=budget.work);
    }
}
