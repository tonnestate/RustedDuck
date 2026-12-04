//! Exact tensor contraction on GF(2) linear images, with rational axis weights.
//! Fourier transfer uses the original linear-form frequencies, not a dense
//! assignment table. All arithmetic is checked; unsupported work declines.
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
fn finish(n:i128,positive:usize,negative:usize,axes:&[AxisBinding])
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
        let mut work=budget.work;
        let mut rank=DynamicBasis::new(width);
        for axis in axes{for f in &axis.forms{rank.insert(f.clone())?;}}
        let mut result=ParityContraction{value:ExactRatio{numerator:0,denominator:1},
            rank:rank.rank(),peak_support:0,charged_work:0};
        if axes.iter().any(|a|a.numerators.iter().all(|&x|x==0)){return Ok(result);}
        if budget.support==0{return Err(Gf2Error::StateBudget);}
        let mut spectra=Vec::with_capacity(axes.len());
        let mut denominator_power=0usize;
        let mut extracted=0usize;
        for (core,axis) in self.cores.iter().zip(axes){
            let mut s=local_spectrum(width,core,axis,&mut work)?;
            if s.is_empty(){result.charged_work=budget.work-work;return Ok(result);}
            denominator_power=denominator_power.checked_add(axis.forms.len()).ok_or(Gf2Error::Overflow)?;
            extracted=extracted.checked_add(extract_twos(&mut s)).ok_or(Gf2Error::Overflow)?;
            spectra.push(s);
        }
        let mut suffix=vec![DynamicBasis::new(width);spectra.len()+1];
        for i in (0..spectra.len()).rev(){
            let mut basis=suffix[i+1].clone();
            for f in spectra[i].keys(){basis.insert(f.clone())?;}
            suffix[i]=basis;
        }
        let mut live=Spectrum::new();
        live.insert(BitVector::zero(width),vec![1]);
        result.peak_support=1;
        for (i,(core,spectrum)) in self.cores.iter().zip(&spectra).enumerate(){
            let mut next=Spectrum::new();
            for (f,state) in &live{
                if state.len()!=core.left{return Err(Gf2Error::NonIntegral);}
                for (g,matrix) in spectrum{
                    charge(&mut work,1)?;
                    let mut frequency=f.clone();
                    frequency.xor_assign(g)?;
                    if !suffix[i+1].contains(frequency.clone())?{continue;}
                    charge(&mut work,checked_size(checked_size(core.left,core.right)?,2)?)?;
                    let mut contribution=vec![0i128;core.right];
                    for l in 0..core.left{for r in 0..core.right{
                        let term=state[l].checked_mul(matrix[l*core.right+r]).ok_or(Gf2Error::Overflow)?;
                        contribution[r]=contribution[r].checked_add(term).ok_or(Gf2Error::Overflow)?;
                    }}
                    if contribution.iter().all(|&v|v==0){continue;}
                    if !next.contains_key(&frequency)&&next.len()>=budget.support{
                        return Err(Gf2Error::StateBudget);
                    }
                    let entry=next.entry(frequency.clone()).or_insert_with(||vec![0;core.right]);
                    charge(&mut work,core.right)?;
                    for (a,b) in entry.iter_mut().zip(contribution){
                        *a=a.checked_add(b).ok_or(Gf2Error::Overflow)?;
                    }
                    if entry.iter().all(|&v|v==0){next.remove(&frequency);}
                    result.peak_support=result.peak_support.max(next.len());
                }
            }
            extracted=extracted.checked_add(extract_twos(&mut next)).ok_or(Gf2Error::Overflow)?;
            live=next;
            if live.is_empty(){result.charged_work=budget.work-work;return Ok(result);}
        }
        let n=live.get(&BitVector::zero(width)).ok_or(Gf2Error::NonIntegral)?;
        if n.len()!=1||live.len()!=1{return Err(Gf2Error::NonIntegral);}
        result.value=finish(n[0],width.checked_add(extracted).ok_or(Gf2Error::Overflow)?,
            denominator_power,axes)?;
        result.charged_work=budget.work-work;
        Ok(result)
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
}
