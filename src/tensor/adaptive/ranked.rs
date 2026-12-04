//! Runtime rank reduction of exact paired-bond environments.
//! S = U V gives A_i^T S B_i = (A_i^T U)(V B_i).
//! The integer factorization certifies every entry of S. Neither the
//! original tensor nor its physical observation space is reconstructed.
use super::{plan,transfer,TransferPlan};
use crate::tensor::{Core,TensorTrain,rank_certificate::factor_runtime,kernel_charge,MAX_DIM};

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct RankTransferPolicy{
    /// Maximum numeric scratch cells for a rank trial, excluding
    /// immutable inputs and existing environment. Includes factorization
    /// matrices, replacement factors, and the output environment.
    pub scratch_cells:usize,
    /// Total arithmetic allowance for optional rank discovery in one
    /// contraction. Failed trials are charged and never cached.
    pub discovery_work:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct RankTransferStats{
    pub attempted:usize,
    pub compressed:usize,
    pub removed_dimensions:usize,
    pub discovery_work:usize,
    pub transfer_work:usize,
    pub peak_rank_scratch:usize,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct RankedGridContraction{
    pub value:i128,
    pub stats:RankTransferStats,
    pub charged_work:usize,
}

fn scratch(al:usize,bl:usize,ar:usize,br:usize,k:usize)->Option<usize>{
    // Factorization holds the input matrix, a mutable copy, a square
    // unimodular matrix, and its truncated factors. Be conservative
    // about the lifetime of those allocations across the transfer.
    al.checked_mul(bl)?.checked_mul(2)?
        .checked_add(al.checked_mul(al)?)?
        .checked_add(al.checked_mul(k)?)?
        .checked_add(k.checked_mul(bl)?)?
        .checked_add(ar.checked_mul(k)?)?
        .checked_add(k.checked_mul(br)?)?
        .checked_add(ar.checked_mul(br)?)
}

fn cost(a:&Core,b:&Core,k:usize,active:usize)->Option<usize>{
    let left=a.right.checked_mul(k)?;
    let right=k.checked_mul(b.right)?;
    let out=a.right.checked_mul(b.right)?;
    let arithmetic=left.checked_mul(a.left)?.checked_mul(2)?
        .checked_add(right.checked_mul(b.left)?.checked_mul(2)?)?
        .checked_add(out.checked_mul(k.checked_mul(2)?.checked_add(2)?)?)?;
    // Include the support scan already performed by the ordinary planner.
    let scan=a.left.checked_mul(a.right)?.checked_add(b.left.checked_mul(b.right)?)?;
    active.checked_mul(arithmetic.checked_add(left)?.checked_add(right)?.checked_add(scan)?)?
        .checked_add(out)?.checked_add(a.axis)
}

struct Factored{
    u:Vec<Vec<i128>>,
    v:Vec<Vec<i128>>,
    rank:usize,
    work:usize,
    scratch:usize,
}

fn try_factor(a:&Core,b:&Core,state:&[i128],baseline:TransferPlan,
    policy:RankTransferPolicy,allowance:&mut usize)->Option<Factored>
{
    let (al,bl,ar,br)=(a.left,b.left,a.right,b.right);
    let maximum=al.min(bl);
    if maximum<=1||al>MAX_DIM||bl>MAX_DIM||baseline.active_observations==0{return None;}
    if state.len()!=al.checked_mul(bl)?{return None;}
    // No factorization when even an ideal rank-one transfer cannot
    // improve the selected baseline. Scratch admission uses full rank.
    if cost(a,b,1,baseline.active_observations)?>=baseline.work{return None;}
    let scratch=scratch(al,bl,ar,br,maximum)?;
    if scratch>policy.scratch_cells{return None;}
    kernel_charge(allowance,state.len())?;
    let matrix:Vec<Vec<i128>>=state.chunks_exact(bl).map(|row|row.to_vec()).collect();
    let (u,v)=factor_runtime(&matrix,policy.scratch_cells,allowance)?;
    let rank=v.len();
    if rank>=maximum{return None;}
    let work=cost(a,b,rank,baseline.active_observations)?;
    Some(Factored{u,v,rank,work,scratch})
}

fn factored_transfer(a:&Core,b:&Core,f:&Factored,weights:&[u64])->Option<Vec<i128>>{
    let k=f.rank;
    let mut result=vec![0i128;a.right.checked_mul(b.right)?];
    if k==0{return Some(result);}
    let mut left=vec![0i128;a.right.checked_mul(k)?];
    let mut right=vec![0i128;k.checked_mul(b.right)?];
    for (i,&w) in weights.iter().enumerate(){
        if w==0{continue;}
        left.fill(0);right.fill(0);
        for r in 0..a.right{for h in 0..k{
            let mut sum=0i128;
            for l in 0..a.left{
                sum=sum.checked_add(a.at(l,i,r).checked_mul(f.u[l][h])?)?;
            }
            left[r*k+h]=sum;
        }}
        for h in 0..k{for n in 0..b.right{
            let mut sum=0i128;
            for m in 0..b.left{
                sum=sum.checked_add(f.v[h][m].checked_mul(b.at(m,i,n))?)?;
            }
            right[h*b.right+n]=sum;
        }}
        for r in 0..a.right{for n in 0..b.right{
            let mut sum=0i128;
            for h in 0..k{
                sum=sum.checked_add(left[r*k+h].checked_mul(right[h*b.right+n])?)?;
            }
            let p=r*b.right+n;
            result[p]=result[p].checked_add(sum.checked_mul(i128::from(w))?)?;
        }}
    }
    Some(result)
}

/// The caller reserves the entire baseline transfer budget (including
/// later stages). Optional discovery may use only the surplus. If a
/// factored transfer overflows, the original exact route remains funded.
pub(super) fn step(a:&Core,b:&Core,state:&[i128],weights:&[u64],
    baseline:TransferPlan,reserved:usize,policy:RankTransferPolicy,
    discovery:&mut usize,stats:&mut RankTransferStats,work:&mut usize)->Option<Vec<i128>>
{
    let spare=work.checked_sub(reserved)?;
    // Reserve room for a failed rank transfer as well as discovery.
    let available=spare.min(*discovery).min(policy.discovery_work);
    let trial_cap=available.min(baseline.work/2);
    if trial_cap>0{
        let mut trial=trial_cap;
        let f=try_factor(a,b,state,baseline,policy,&mut trial);
        let spent=trial_cap-trial;
        kernel_charge(work,spent)?;
        *discovery=discovery.checked_sub(spent)?;
        stats.discovery_work=stats.discovery_work.checked_add(spent)?;
        if spent>0{stats.attempted+=1;}
        if let Some(f)=f{
            stats.peak_rank_scratch=stats.peak_rank_scratch.max(f.scratch);
            let favorable=spent.checked_add(f.work)?<baseline.work;
            if favorable && f.work<=work.checked_sub(reserved)?{
                kernel_charge(work,f.work)?;
                stats.transfer_work=stats.transfer_work.checked_add(f.work)?;
                if let Some(next)=factored_transfer(a,b,&f,weights){
                    stats.compressed+=1;
                    stats.removed_dimensions=stats.removed_dimensions.checked_add(
                        a.left.min(b.left)-f.rank)?;
                    return Some(next);
                }
            }
        }
    }
    kernel_charge(work,baseline.work)?;
    stats.transfer_work=stats.transfer_work.checked_add(baseline.work)?;
    transfer(a,b,state,weights,baseline)
}

impl TensorTrain{
    /// Select ordinary transfer orders first, then use measured exact
    /// environment rank when the costed reassociation is profitable.
    /// No extra work is admitted if the baseline already consumes the
    /// complete budget. All failures leave the input trains unchanged.
    pub fn weighted_grid_inner_ranked(&self,rhs:&Self,weights:&[Vec<u64>],
        max_scratch:usize,policy:RankTransferPolicy,work:&mut usize)
        ->Option<RankedGridContraction>
    {
        if self.shape!=rhs.shape||weights.len()!=self.shape.len()
            ||weights.iter().zip(&self.shape).any(|(w,&n)|w.len()!=n){return None;}
        let before=*work;
        let plans:Vec<_>=self.cores.iter().zip(&rhs.cores).zip(weights)
            .map(|((a,b),w)|plan(a,b,w,max_scratch)).collect::<Option<_>>()?;
        let mut reserved=plans.iter().try_fold(0usize,|s,p|s.checked_add(p.work))?;
        if reserved>*work{return None;}
        if weights.iter().any(|w|w.iter().all(|&x|x==0)){
            kernel_charge(work,reserved)?;
            return Some(RankedGridContraction{value:0,
                stats:RankTransferStats{transfer_work:reserved,..Default::default()},
                charged_work:before-*work});
        }
        let mut discovery=policy.discovery_work;
        let mut stats=RankTransferStats::default();
        let mut state=vec![1i128];
        for (((a,b),w),&p) in self.cores.iter().zip(&rhs.cores).zip(weights).zip(&plans){
            state=step(a,b,&state,w,p,reserved,policy,&mut discovery,&mut stats,work)?;
            reserved=reserved.checked_sub(p.work)?;
        }
        if state.len()!=1||reserved!=0{return None;}
        Some(RankedGridContraction{value:state[0],stats,charged_work:before-*work})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::tensor::adaptive::{TransferOrder,TransferPlan};
    fn policy()->RankTransferPolicy{RankTransferPolicy{scratch_cells:8192,discovery_work:100000}}

    #[test]
    fn exact_rank_one_dense_environment_reduces_transfer_arithmetic(){
        let n=12usize;
        let a=Core{left:n,axis:3,right:n,values:(0..3*n*n).map(|i|1+(i%3) as i128).collect()};
        let b=Core{left:n,axis:3,right:n,values:(0..3*n*n).map(|i|2-(i%2) as i128).collect()};
        let state:Vec<_>=(0..n).flat_map(|i|(0..n).map(move|j|(i as i128+1)*(j as i128+2))).collect();
        let w=[1,2,3];
        let baseline=plan(&a,&b,&w,1024).unwrap();
        let expected=transfer(&a,&b,&state,&w,baseline).unwrap();
        let mut stats=RankTransferStats::default();
        let mut discovery=100000;
        let mut work=1000000;
        let next=step(&a,&b,&state,&w,baseline,baseline.work,policy(),
            &mut discovery,&mut stats,&mut work).unwrap();
        assert_eq!(next,expected);
        assert_eq!(stats.compressed,1);
        assert_eq!(stats.removed_dimensions,n-1);
        assert!(stats.discovery_work+stats.transfer_work<baseline.work);
    }

    #[test]
    fn signed_rectangular_factorization_matches_all_transfer_orders(){
        let a=Core{left:3,axis:2,right:4,values:(0..24).map(|i|i%5-2).collect()};
        let b=Core{left:5,axis:2,right:2,values:(0..20).map(|i|i%7-3).collect()};
        let state:Vec<_>=(0..3).flat_map(|i|(0..5).map(move|j|(i-1)*(j-2))).collect();
        let w=[2,3];
        let baseline=TransferPlan{order:TransferOrder::Direct,work:100000,scratch_cells:0,active_observations:2};
        let f=try_factor(&a,&b,&state,baseline,policy(),&mut 100000).unwrap();
        assert_eq!(f.rank,1);
        assert_eq!(factored_transfer(&a,&b,&f,&w),transfer(&a,&b,&state,&w,baseline));
    }

    #[test]
    fn zero_scratch_and_no_surplus_leave_baseline_funded(){
        let a=Core{left:3,axis:2,right:3,values:vec![1;18]};
        let b=a.clone();let state=vec![1;9];let w=[1,2];
        let baseline=plan(&a,&b,&w,64).unwrap();
        let expected=transfer(&a,&b,&state,&w,baseline).unwrap();
        let mut stats=RankTransferStats::default();
        let mut discovery=100000;let mut work=baseline.work;
        assert_eq!(step(&a,&b,&state,&w,baseline,baseline.work,policy(),
            &mut discovery,&mut stats,&mut work),Some(expected));
        assert_eq!(work,0);assert_eq!(stats.attempted,0);
    }

    #[test]
    fn complete_ranked_grid_matches_reference_contraction(){
        let terms:Vec<_>=(0..5).map(|r|(0..4).map(|j|
            vec![1+(r+j) as i128,2,3-r as i128]).collect()).collect();
        let t=TensorTrain::from_separable_sum(&[1,2,-1,1,2],&terms,&mut 100000).unwrap();
        let weights=vec![vec![1,0,2];4];
        let r=t.weighted_grid_inner_ranked(&t,&weights,1024,policy(),&mut 1000000).unwrap();
        let reference=t.weighted_grid_inner_adaptive(&t,&weights,1024,&mut 1000000).unwrap();
        assert_eq!(r.value,reference.value);
        assert_eq!(r.charged_work,r.stats.discovery_work+r.stats.transfer_work);
    }
}
