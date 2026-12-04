//! Pointwise operator fusion over a common GF(2) domain.
//! Unlike multiplication of scalar counts, this sums the product before
//! marginalization. Tensor operands may share any linear forms.
use super::{AxisBinding, ParityContraction, ParityRoute,
    AdaptiveParityBudget, contract_stages, finish, charge, checked_size};
use crate::tensor::{Core,TensorTrain};
use crate::gf2::{Gf2Error, state_count, mobius::AffineSpace,
    dynamic::{self,BitVector,DynamicBasis}};

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
pub struct TensorOperand{
    tensor:TensorTrain,
    axes:Vec<AxisBinding>,
}
impl TensorOperand{
    pub fn new(tensor:TensorTrain,axes:Vec<AxisBinding>)->Result<Self,Gf2Error>{
        if tensor.shape().len()!=axes.len()||tensor.shape().iter().zip(&axes)
            .any(|(&n,a)|n!=a.numerators().len()){
            return Err(Gf2Error::InvalidShape);
        }
        Ok(Self{tensor,axes})
    }
}

/// Immutable product of tensor functions and signed rational local tables.
/// An optional affine base restricts the summation domain, not the result.
/// Sorting provides structural interning, not arbitrary functional equality.
#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
pub struct FusedExpression{
    width:usize,
    tensors:Vec<TensorOperand>,
    factors:Vec<AxisBinding>,
    base:Option<AffineSpace>,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct FusionBudget{
    /// Preparation charges coefficient cells and packed-form substitution.
    /// Rank elimination and allocation metadata are additional overhead.
    pub preparation:usize,
    pub execution:AdaptiveParityBudget,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct FusedContraction{
    pub route:ParityRoute,
    pub result:ParityContraction,
    pub original_width:usize,
    pub restricted_width:usize,
    pub absorbed_factors:usize,
    pub removed_local_coordinates:usize,
    pub preparation_work:usize,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct FusedMemoryContraction{
    pub contraction:super::streaming::MemoryAdaptiveContraction,
    pub original_width:usize,
    pub restricted_width:usize,
    pub absorbed_factors:usize,
    pub removed_local_coordinates:usize,
    pub preparation_work:usize,
}

struct AffineMap{
    offset:u128,
    directions:Vec<u128>,
}
impl AffineMap{
    fn new(base:&AffineSpace)->Self{
        let mut pivots=0u128;
        let mut offset=0u128;
        for &(row,rhs) in base.equations(){
            let p=1u128<<(127-row.leading_zeros());
            pivots|=p;
            if rhs{offset|=p;}
        }
        let mut directions=Vec::new();
        for j in 0..base.width(){
            let bit=1u128<<j;
            if pivots&bit!=0{continue;}
            let mut direction=bit;
            for &(row,_) in base.equations(){
                if row&bit!=0{direction|=1u128<<(127-row.leading_zeros());}
            }
            directions.push(direction);
        }
        Self{offset,directions}
    }
    fn substitute(&self,a:&AxisBinding,work:&mut usize)
        ->Result<(AxisBinding,usize),Gf2Error>
    {
        let d=self.directions.len();
        charge(work,checked_size(a.forms().len(),d.checked_add(1)
            .ok_or(Gf2Error::Overflow)?)?)?;
        let mut shift=0usize;
        let mut forms=Vec::new();
        for (i,f) in a.forms().iter().enumerate(){
            let lo=f.words().first().copied().unwrap_or(0) as u128;
            let hi=f.words().get(1).copied().unwrap_or(0) as u128;
            let row=lo|(hi<<64);
            if (row&self.offset).count_ones()&1!=0{shift|=1usize<<i;}
            let indices:Vec<_>=self.directions.iter().enumerate().filter_map(|(j,&v)|
                ((row&v).count_ones()&1!=0).then_some(j)).collect();
            forms.push(BitVector::from_indices(d,&indices)?);
        }
        let weights=(0..a.numerators().len()).map(|i|a.numerators()[i^shift]).collect();
        Ok((AxisBinding::new(forms,weights,a.denominator())?,shift))
    }
}

fn conditioned_core(core:&Core,shift:usize)->Core{
    let mut next=core.clone();
    if shift!=0{
        for l in 0..core.left{for i in 0..core.axis{for r in 0..core.right{
            next.values[(l*core.axis+i)*core.right+r]=core.at(l,i^shift,r);
        }}}
    }
    next
}

fn fuse_weights(a:&AxisBinding,b:&AxisBinding)->Option<AxisBinding>{
    if a.forms()!=b.forms(){return None;}
    let numerator=a.numerators().iter().zip(b.numerators())
        .map(|(&x,&y)|x.checked_mul(y)).collect::<Option<Vec<_>>>()?;
    let denominator=a.denominator().checked_mul(b.denominator())?;
    AxisBinding::new(a.forms().to_vec(),numerator,denominator).ok()
}

/// Reduce a matrix-valued local table to its reachable image and then
/// quotient its complete translation stabilizer. Every matrix entry is
/// checked: support equivalence is pointwise, not an equality of sums.
/// An optional reduction declines on overflow or insufficient work.
fn quotient_stage(core:&Core,axis:&AxisBinding,width:usize,work:&mut usize)
    ->Result<Option<(Core,AxisBinding)>,Gf2Error>
{
    let n=axis.forms().len();
    if n==0{return Ok(None);}
    let basis=DynamicBasis::from_rows(width,axis.forms())?;
    let r=basis.rank();
    let directions:Vec<_>=basis.vectors().cloned().collect();
    let size=1usize<<r;
    let cells=checked_size(core.left,core.right)?;
    let cost=checked_size(checked_size(size,cells)?,size.checked_add(5)
        .ok_or(Gf2Error::Overflow)?)?;
    if cost>*work{return Ok(None);}
    charge(work,cost)?;
    let forms:Vec<u64>=axis.forms().iter().map(|f|
        basis.coordinates(f.clone())?.ok_or(Gf2Error::NonIntegral)
            .map(|c|c.words().first().copied().unwrap_or(0)))
        .collect::<Result<_,_>>()?;
    let parity=|rows:&[u64],z:usize|rows.iter().enumerate().fold(0usize,|v,(j,&f)|
        v | ((((f & z as u64).count_ones()&1) as usize)<<j));
    let mut reachable=Vec::with_capacity(size);
    for z in 0..size{
        let i=parity(&forms,z);
        let mut matrix=Vec::with_capacity(cells);
        for l in 0..core.left{for b in 0..core.right{
            let Some(v)=core.at(l,i,b).checked_mul(axis.numerators()[i])
                else{return Ok(None);};
            matrix.push(v);
        }}
        reachable.push(matrix);
    }
    let periods:Vec<_>=(0..size).filter(|&t|
        (0..size).all(|z|reachable[z]==reachable[z^t])).collect();
    let mut chars=DynamicBasis::new(r);
    let mut selected=Vec::<u64>::new();
    for v in 1..size{
        if periods.iter().any(|&t|(v&t).count_ones()&1!=0){continue;}
        let indices:Vec<_>=(0..r).filter(|&j|v>>j&1!=0).collect();
        if chars.insert(BitVector::from_indices(r,&indices)?)?{selected.push(v as u64);}
    }
    let k=selected.len();
    if k==n{return Ok(None);}
    let out_size=1usize<<k;
    let mut table=vec![None;out_size];
    for (z,matrix) in reachable.iter().enumerate(){
        let i=parity(&selected,z);
        if let Some(old)=table[i]{
            if old!=matrix{return Err(Gf2Error::NonIntegral);}
        }else{table[i]=Some(matrix);}
    }
    let mut values=vec![0i128;checked_size(cells,out_size)?];
    for (i,matrix) in table.into_iter().enumerate(){
        let matrix=matrix.ok_or(Gf2Error::NonIntegral)?;
        for l in 0..core.left{for b in 0..core.right{
            values[(l*out_size+i)*core.right+b]=matrix[l*core.right+b];
        }}
    }
    let mut output_forms=Vec::new();
    for v in selected{
        let mut f=BitVector::zero(width);
        for (i,b) in directions.iter().enumerate(){if v>>i&1!=0{f.xor_assign(b)?;}}
        output_forms.push(f);
    }
    let axis=AxisBinding::new(output_forms,vec![1;out_size],axis.denominator())?;
    Ok(Some((Core{left:core.left,axis:out_size,right:core.right,values},axis)))
}

struct Prepared{
    width:usize,
    stages:Vec<(Core,AxisBinding)>,
    absorbed:usize,
    removed:usize,
    work:usize,
}

impl FusedExpression{
    pub fn new(width:usize,mut tensors:Vec<TensorOperand>,mut factors:Vec<AxisBinding>,
        base:Option<AffineSpace>)->Result<Self,Gf2Error>
    {
        if base.as_ref().map_or(false,|b|b.width()!=width)
            ||tensors.iter().flat_map(|t|t.axes.iter()).chain(&factors)
                .flat_map(|a|a.forms()).any(|f|f.width()!=width){
            return Err(Gf2Error::InvalidShape);
        }
        tensors.sort();factors.sort();
        // Full affine space and unrestricted domain are the same key.
        let base=base.filter(|b|b.rank()!=0);
        Ok(Self{width,tensors,factors,base})
    }

    pub fn width(&self)->usize{self.width}

    /// Compact each stored operand without changing its observation
    /// bindings. The work allowance is shared across the expression.
    /// Resort after an exact change to preserve structural interning.
    pub(crate) fn compact_storage(mut self,max_scratch_cells:usize,work:&mut usize)->Self{
        for operand in &mut self.tensors{
            if operand.tensor.ranks().iter().all(|&r|r==1){continue;}
            if let Some(tensor)=operand.tensor.compact_for_storage(max_scratch_cells,work){
                operand.tensor=tensor;
            }
        }
        self.tensors.sort();
        self
    }

    fn prepare(&self,budget:usize)->Result<Prepared,Gf2Error>{
        let mut work=budget;
        let map=if let Some(base)=&self.base{
            charge(&mut work,checked_size(base.width(),base.rank().checked_add(1)
                .ok_or(Gf2Error::Overflow)?)?)?;
            Some(AffineMap::new(base))
        }else{None};
        let width=map.as_ref().map_or(self.width,|m|m.directions.len());
        let mut stages=Vec::<(Core,AxisBinding)>::new();
        for tensor in &self.tensors{
            for (core,axis) in tensor.tensor.cores.iter().zip(&tensor.axes){
                charge(&mut work,core.values.len().checked_add(axis.numerators().len())
                    .ok_or(Gf2Error::Overflow)?)?;
                let (axis,shift)=match &map{
                    Some(m)=>m.substitute(axis,&mut work)?,
                    None=>(axis.clone(),0),
                };
                stages.push((conditioned_core(core,shift),axis));
            }
        }
        let mut absorbed=0usize;
        for factor in &self.factors{
            charge(&mut work,factor.numerators().len())?;
            let factor=match &map{
                Some(m)=>m.substitute(factor,&mut work)?.0,
                None=>factor.clone(),
            };
            let mut fused=false;
            // Absorb into a matching tensor axis or existing scalar
            // stage. Checked overflow simply leaves the factor separate.
            for (_,axis) in &mut stages{
                charge(&mut work,1)?;
                if axis.forms()!=factor.forms(){continue;}
                charge(&mut work,factor.numerators().len())?;
                if let Some(next)=fuse_weights(axis,&factor){
                    *axis=next;absorbed+=1;fused=true;break;
                }
            }
            if !fused{
                let axis=factor.numerators().len();
                stages.push((Core{left:1,axis,right:1,values:vec![1;axis]},factor));
            }
        }
        let mut removed=0usize;
        for (core,axis) in &mut stages{
            if let Some((next_core,next_axis))=quotient_stage(core,axis,width,&mut work)?{
                removed=removed.checked_add(axis.forms().len()-next_axis.forms().len())
                    .ok_or(Gf2Error::Overflow)?;
                *core=next_core;*axis=next_axis;
            }
        }
        Ok(Prepared{width,stages,absorbed,removed,work:budget-work})
    }

    pub fn contract(&self,budget:FusionBudget)->Result<FusedContraction,Gf2Error>{
        let p=self.prepare(budget.preparation)?;
        let refs:Vec<_>=p.stages.iter().map(|(c,a)|(c,a)).collect();
        let forms:Vec<_>=refs.iter().flat_map(|(_,a)|a.forms().iter().cloned()).collect();
        let rank=DynamicBasis::from_rows(p.width,&forms)?.rank();
        let wrap=|route,result|FusedContraction{route,result,original_width:self.width,
            restricted_width:p.width,absorbed_factors:p.absorbed,
            removed_local_coordinates:p.removed,preparation_work:p.work};
        // The entire fused image, not each tensor separately, must
        // be Cartesian before the independent shortcut is admitted.
        if rank==forms.len(){
            match direct(&p,&forms,rank,true,budget.execution.primal_states,budget.execution.primal_work){
                Ok(result)=>return Ok(wrap(ParityRoute::Independent,result)),
                Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
                Err(_)=>{}
            }
        }
        match contract_stages(p.width,&refs,budget.execution.spectral){
            Ok(result)=>return Ok(wrap(ParityRoute::Fourier,result)),
            Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
            Err(Gf2Error::InvalidShape)=>return Err(Gf2Error::InvalidShape),
            Err(_)=>{}
        }
        let result=direct(&p,&forms,rank,false,budget.execution.primal_states,
            budget.execution.primal_work)?;
        Ok(wrap(ParityRoute::Primal,result))
    }

    /// Prepare the affine quotient and absorbed scalar factors once,
    /// then try memory-adaptive execution on those exact same stages.
    pub fn contract_memory_adaptive(&self,budget:FusionBudget,
        policy:&super::streaming::TensorStreamingPolicy)
        ->Result<FusedMemoryContraction,Gf2Error>
    {
        let p=self.prepare(budget.preparation)?;
        let refs:Vec<_>=p.stages.iter().map(|(c,a)|(c,a)).collect();
        let forms:Vec<_>=refs.iter().flat_map(|(_,a)|a.forms().iter().cloned()).collect();
        let rank=DynamicBasis::from_rows(p.width,&forms)?.rank();
        let contraction=super::streaming::adaptive_execute(
            ||if rank==forms.len(){
                direct(&p,&forms,rank,true,budget.execution.primal_states,
                    budget.execution.primal_work).map(Some)
            }else{Ok(None)},
            ||contract_stages(p.width,&refs,budget.execution.spectral),
            ||super::streaming::contract_stages_streamed(p.width,&refs,policy),
            ||direct(&p,&forms,rank,false,budget.execution.primal_states,
                budget.execution.primal_work))?;
        Ok(FusedMemoryContraction{contraction,original_width:self.width,
            restricted_width:p.width,absorbed_factors:p.absorbed,
            removed_local_coordinates:p.removed,preparation_work:p.work})
    }

}

fn direct(p:&Prepared,forms:&[BitVector],rank:usize,independent:bool,
    max_states:usize,max_work:usize)->Result<ParityContraction,Gf2Error>
{
    let states=if independent{1}else{state_count(rank,max_states)?};
    let per=p.stages.iter().try_fold(0usize,|sum,(c,a)|{
        let axis=if independent{c.axis}else{1};
        let cells=checked_size(checked_size(c.left,c.right)?,axis)?;
        let cost=checked_size(cells,3)?.checked_add(c.right)
            .and_then(|v|v.checked_add(a.forms().len())).ok_or(Gf2Error::Overflow)?;
        sum.checked_add(cost).ok_or(Gf2Error::Overflow)
    })?;
    let cost=checked_size(states,per)?;
    let mut work=max_work;
    charge(&mut work,cost)?;
    let basis=if independent{Vec::new()}else{
        dynamic::image_basis(p.width,forms)?.vectors().cloned().collect()
    };
    let mut point=BitVector::zero(forms.len());
    let mut total=0i128;
    for z in 0..states{
        if z!=0{point.xor_assign(&basis[z.trailing_zeros() as usize])?;}
        let mut state=vec![1i128];
        let mut offset=0usize;
        for (core,axis) in &p.stages{
            if state.len()!=core.left{return Err(Gf2Error::NonIntegral);}
            let index=(0..axis.forms().len()).fold(0usize,|v,i|
                v | (usize::from(point.get(offset+i)==Some(true))<<i));
            offset+=axis.forms().len();
            let mut next=vec![0i128;core.right];
            let range=if independent{0..core.axis}else{index..index+1};
            for i in range{
                let w=axis.numerators()[i];
                if w==0{continue;}
                for l in 0..core.left{
                    if state[l]==0{continue;}
                    for r in 0..core.right{
                        let c=core.at(l,i,r);
                        if c==0{continue;}
                        let term=state[l].checked_mul(c).and_then(|v|v.checked_mul(w))
                            .ok_or(Gf2Error::Overflow)?;
                        next[r]=next[r].checked_add(term).ok_or(Gf2Error::Overflow)?;
                    }
                }
            }
            state=next;
        }
        if state.len()!=1{return Err(Gf2Error::NonIntegral);}
        total=total.checked_add(state[0]).ok_or(Gf2Error::Overflow)?;
    }
    Ok(ParityContraction{value:finish(total,p.width-rank,0,p.stages.iter().map(|(_,a)|a))?,
        rank,peak_support:0,charged_work:cost})
}

#[cfg(test)]
mod tests{
    use super::*;
    use super::super::ParityBudget;
    fn v(w:usize,i:&[usize])->BitVector{BitVector::from_indices(w,i).unwrap()}
    fn a(w:usize,i:&[usize],weights:&[i128],d:i128)->AxisBinding{
        AxisBinding::new(vec![v(w,i)],weights.to_vec(),d).unwrap()
    }
    fn train(a:&[i128],b:&[i128])->TensorTrain{
        TensorTrain::from_separable_sum(&[1],&[vec![a.to_vec(),b.to_vec()]],&mut 1000).unwrap()
    }
    fn budget()->FusionBudget{
        FusionBudget{preparation:10000,execution:AdaptiveParityBudget{
            spectral:ParityBudget{work:100000,support:256},primal_states:256,primal_work:100000}}
    }

    #[test]
    fn pointwise_tensor_product_is_not_product_of_counts(){
        let x=a(2,&[0],&[1,1],1);
        let y=a(2,&[1],&[1,1],1);
        let left=TensorOperand::new(train(&[2,3],&[1,2]),vec![x.clone(),y.clone()]).unwrap();
        let right=TensorOperand::new(train(&[1,4],&[3,1]),vec![x,y]).unwrap();
        let expr=FusedExpression::new(2,vec![left,right],vec![],None).unwrap();
        let result=expr.contract(budget()).unwrap();
        assert_eq!(result.result.value.natural(),Some(70));
        assert_eq!(result.result.rank,2);
        let mut b=budget();b.execution.spectral.work=0;
        let primal=expr.contract(b).unwrap();
        assert_eq!(primal.route,ParityRoute::Primal);
        assert_eq!(primal.result.value,result.result.value);
    }

    #[test]
    fn affine_substitution_shifts_both_tensor_and_weight_tables(){
        let x=a(3,&[0],&[1,2],1);
        let y=a(3,&[1],&[1,1],1);
        let t=TensorOperand::new(train(&[2,3],&[4,5]),vec![x,y]).unwrap();
        let f=a(3,&[0],&[3,7],1);
        let base=AffineSpace::from_equations(3,&[(3,true),(4,true)]).unwrap().unwrap();
        let expr=FusedExpression::new(3,vec![t],vec![f],Some(base)).unwrap();
        let result=expr.contract(budget()).unwrap();
        // (x,y)=(0,1) and (1,0); the third coordinate is fixed.
        assert_eq!(result.result.value.natural(),Some(198));
        assert_eq!(result.restricted_width,1);
        assert_eq!(result.absorbed_factors,1);
    }

    #[test]
    fn disjoint_fused_forms_use_cartesian_transfer_without_states(){
        let t=TensorOperand::new(train(&[2,3],&[1,2]),
            vec![a(3,&[0],&[1,1],1),a(3,&[1],&[1,1],1)]).unwrap();
        let f=a(3,&[2],&[1,3],2);
        let expr=FusedExpression::new(3,vec![t],vec![f],None).unwrap();
        let mut b=budget();b.execution.primal_states=0;b.execution.spectral.work=0;
        let result=expr.contract(b).unwrap();
        assert_eq!(result.route,ParityRoute::Independent);
        assert_eq!(result.result.value.natural(),Some(30));
    }

    #[test]
    fn scalar_fusion_retains_fractional_result_and_canonical_order(){
        let x=a(1,&[0],&[2,4],3);
        let y=a(1,&[0],&[1,2],5);
        let first=FusedExpression::new(1,vec![],vec![x.clone(),y.clone()],None).unwrap();
        let second=FusedExpression::new(1,vec![],vec![y,x],Some(AffineSpace::full(1).unwrap())).unwrap();
        assert_eq!(first,second);
        let result=first.contract(budget()).unwrap();
        assert_eq!(result.absorbed_factors,1);
        assert_eq!(result.result.value.numerator(),2);
        assert_eq!(result.result.value.denominator(),3);
    }

    #[test]
    fn empty_product_and_preparation_budget_are_explicit(){
        let e=FusedExpression::new(5,vec![],vec![],None).unwrap();
        assert_eq!(e.contract(budget()).unwrap().result.value.natural(),Some(32));
        let f=FusedExpression::new(1,vec![],vec![a(1,&[0],&[1,2],1)],None).unwrap();
        let mut b=budget();b.preparation=0;
        assert_eq!(f.contract(b),Err(Gf2Error::StateBudget));
    }

    #[test]
    fn matrix_slice_quotient_discards_unreachable_and_constant_coordinates(){
        let t=train(&[2,99,77,3],&[4,4]);
        let x=AxisBinding::new(vec![v(3,&[0]),v(3,&[0])],vec![1;4],1).unwrap();
        let y=a(3,&[1],&[1,1],1);
        let operand=TensorOperand::new(t,vec![x,y]).unwrap();
        let e=FusedExpression::new(3,vec![operand],vec![],None).unwrap();
        let result=e.contract(budget()).unwrap();
        assert_eq!(result.removed_local_coordinates,2);
        assert_eq!(result.result.rank,1);
        assert_eq!(result.route,ParityRoute::Independent);
        assert_eq!(result.result.value.natural(),Some(80));
    }

    #[test]
    fn matrix_slice_quotient_respects_each_bond_coefficient(){
        // Two independent internal states; equal scalar row sums
        // alone would be insufficient to remove the first coordinate.
        let core=Core{left:1,axis:2,right:2,values:vec![1,0,0,1]};
        let axis=a(1,&[0],&[1,1],1);
        assert!(quotient_stage(&core,&axis,1,&mut 1000).unwrap().is_none());
        let constant=Core{left:1,axis:2,right:2,values:vec![1,-2,1,-2]};
        let (c,b)=quotient_stage(&constant,&axis,1,&mut 1000).unwrap().unwrap();
        assert_eq!(c.values,vec![1,-2]);
        assert_eq!(b.forms().len(),0);
    }

    #[test]
    fn fused_affine_restrictions_and_weights_survive_disk_transfer(){
        use super::super::streaming::{TensorStreamingPolicy,MemoryRoute};
        use crate::gf2::streaming::StreamingBudget;
        let x=a(3,&[0],&[1,2],1);
        let y=a(3,&[1],&[1,1],1);
        let t=TensorOperand::new(train(&[2,3],&[4,5]),vec![x,y]).unwrap();
        let f=a(3,&[0],&[3,7],1);
        let base=AffineSpace::from_equations(3,&[(3,true),(4,true)]).unwrap().unwrap();
        let expr=FusedExpression::new(3,vec![t],vec![f],Some(base)).unwrap();
        let mut b=budget();b.execution.spectral.support=0;
        let mut policy=TensorStreamingPolicy{directory:std::env::temp_dir(),
            budget:StreamingBudget{products:1024,buffer_terms:1,disk_bytes:65536,io_records:1024},
            work:10000};
        let r=expr.contract_memory_adaptive(b,&policy).unwrap();
        assert_eq!(r.contraction.route,MemoryRoute::DiskFourier);
        assert_eq!(r.contraction.result.value.natural(),Some(198));
        assert_eq!(r.restricted_width,1);
        assert_eq!(r.absorbed_factors,1);
        policy.budget.disk_bytes=0;
        let fallback=expr.contract_memory_adaptive(b,&policy).unwrap();
        assert_eq!(fallback.contraction.route,MemoryRoute::Primal);
        assert_eq!(fallback.contraction.result.value,r.contraction.result.value);
        assert!(fallback.contraction.streaming_declined);
    }

    #[test]
    fn fused_storage_compacts_operands_without_changing_shared_bindings(){
        let term=vec![vec![2,3],vec![1,2]];
        let tensor=TensorTrain::from_separable_sum(&[1,2,3],
            &[term.clone(),term.clone(),term],&mut 10000).unwrap();
        let x=a(2,&[0],&[1,1],1);
        let operand=TensorOperand::new(tensor,vec![x.clone(),x]).unwrap();
        let original=FusedExpression::new(2,vec![operand],vec![],None).unwrap();
        let compact=original.clone().compact_storage(65536,&mut 100000);
        assert_eq!(compact.tensors[0].tensor.ranks(),vec![1,1,1]);
        assert_eq!(compact.tensors[0].axes,original.tensors[0].axes);
        assert_eq!(compact.contract(budget()).unwrap().result.value,
            original.contract(budget()).unwrap().result.value);
    }
}
