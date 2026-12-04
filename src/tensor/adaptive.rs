//! Costed exact tensor-train contraction.
//! Reassociate each paired-bond transfer as A_i^T S B_i, avoiding the
//! four-bond Cartesian intermediate. Signed arithmetic remains checked.
use super::{Core, TensorTrain};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TransferOrder { Direct, LeftFirst, RightFirst, SparsePairs }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TransferPlan {
    pub order: TransferOrder,
    pub work: usize,
    /// Number of temporary matrix cells or sparse edge entries (excluding output).
    pub scratch_cells: usize,
    pub active_observations: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GridContraction {
    pub value: i128,
    pub plans: Vec<TransferPlan>,
    pub charged_work: usize,
}

/// These costs upper-bound loop iterations and checked arithmetic, not
/// latency or allocation bytes. The cap applies to each temporary matrix.
fn plan(a:&Core,b:&Core,weights:&[u64],max_scratch:usize)->Option<TransferPlan>{
    let al=a.left;let ar=a.right;let bl=b.left;let br=b.right;
    let input=al.checked_mul(bl)?;
    let output=ar.checked_mul(br)?;
    let pairs=input.checked_mul(output)?;
    let active=weights.iter().filter(|&&w|w!=0).count();
    let a_cells=al.checked_mul(ar)?;
    let b_cells=bl.checked_mul(br)?;
    // Planning scans only active physical slices. Account for this exact
    // support discovery in every candidate, including the dense routes.
    let scan=active.checked_mul(a_cells.checked_add(b_cells)?)?;
    let base=a.axis.checked_add(output)?.checked_add(scan)?;
    let direct=base.checked_add(pairs.checked_mul(active.checked_mul(4)?.checked_add(4)?)?)?;
    let mut best=TransferPlan{order:TransferOrder::Direct,work:direct,scratch_cells:0,active_observations:active};
    let left_cells=ar.checked_mul(bl)?;
    let right_cells=al.checked_mul(br)?;
    let left=left_cells.checked_mul(al)?.checked_mul(2)?
        .checked_add(left_cells.checked_mul(br)?.checked_mul(3)?)?.checked_add(left_cells)?;
    let right=right_cells.checked_mul(bl)?.checked_mul(2)?
        .checked_add(right_cells.checked_mul(ar)?.checked_mul(3)?)?.checked_add(right_cells)?;
    for (order,cells,cost) in [(TransferOrder::LeftFirst,left_cells,left),
        (TransferOrder::RightFirst,right_cells,right)]{
        if cells>max_scratch{continue;}
        let work=base.checked_add(active.checked_mul(cost)?)?;
        if work<best.work{best=TransferPlan{order,work,scratch_cells:cells,active_observations:active};}
    }
    let mut edge_pairs=0usize;
    let mut peak_edges=0usize;
    for (i,&w) in weights.iter().enumerate(){
        if w==0{continue;}
        let mut ac=0usize;
        let mut bc=0usize;
        for l in 0..al{for r in 0..ar{ac+=usize::from(a.at(l,i,r)!=0);}}
        for m in 0..bl{for n in 0..br{bc+=usize::from(b.at(m,i,n)!=0);}}
        peak_edges=peak_edges.max(ac.checked_add(bc)?);
        edge_pairs=edge_pairs.checked_add(ac.checked_mul(bc)?)?;
    }
    // One further support scan builds sparse edges at execution time.
    // Per edge pair: three checked products and one checked addition.
    let sparse=base.checked_add(scan)?.checked_add(edge_pairs.checked_mul(4)?)?;
    if peak_edges<=max_scratch && sparse<best.work{
        best=TransferPlan{order:TransferOrder::SparsePairs,work:sparse,
            scratch_cells:peak_edges,active_observations:active};
    }
    Some(best)
}

fn accumulate(dst:&mut i128,a:i128,b:i128)->Option<()>{
    if a!=0&&b!=0{*dst=dst.checked_add(a.checked_mul(b)?)?;}
    Some(())
}
fn weighted(dst:&mut i128,a:i128,b:i128,w:i128)->Option<()>{
    if a!=0&&b!=0&&w!=0{*dst=dst.checked_add(a.checked_mul(b)?.checked_mul(w)?)?;}
    Some(())
}

fn transfer(a:&Core,b:&Core,state:&[i128],weights:&[u64],plan:TransferPlan)->Option<Vec<i128>>{
    let (al,ar,bl,br)=(a.left,a.right,b.left,b.right);
    if state.len()!=al.checked_mul(bl)?||a.axis!=b.axis||weights.len()!=a.axis{return None;}
    let mut next=vec![0i128;ar.checked_mul(br)?];
    let active:Vec<_>=weights.iter().enumerate().filter(|&(_,w)|*w!=0).collect();
    if active.len()!=plan.active_observations{return None;}
    match plan.order{
        TransferOrder::Direct=>{
            for l in 0..al{for m in 0..bl{
                let old=state[l*bl+m];
                if old==0{continue;}
                for r in 0..ar{for n in 0..br{
                    let mut local=0i128;
                    for &(i,&w) in &active{
                        weighted(&mut local,a.at(l,i,r),b.at(m,i,n),i128::from(w))?;
                    }
                    accumulate(&mut next[r*br+n],old,local)?;
                }}
            }}
        }
        TransferOrder::LeftFirst=>{
            // tmp[r,m] = sum_l A[l,i,r] S[l,m].
            let mut tmp=vec![0i128;plan.scratch_cells];
            for &(i,&w) in &active{
                tmp.fill(0);
                for l in 0..al{for r in 0..ar{
                    let x=a.at(l,i,r);
                    if x==0{continue;}
                    for m in 0..bl{accumulate(&mut tmp[r*bl+m],x,state[l*bl+m])?;}
                }}
                for r in 0..ar{for m in 0..bl{
                    let x=tmp[r*bl+m];
                    if x==0{continue;}
                    for n in 0..br{
                        weighted(&mut next[r*br+n],x,b.at(m,i,n),i128::from(w))?;
                    }
                }}
            }
        }
        TransferOrder::SparsePairs=>{
            // A and B have exact stored support. Only pairs of nonzero
            // edges can contribute to S'[r,n]. This is especially useful
            // for diagonal bonds from separable sums.
            let mut ae=Vec::new();
            let mut be=Vec::new();
            for &(i,&w) in &active{
                ae.clear();be.clear();
                for l in 0..al{for r in 0..ar{
                    let x=a.at(l,i,r);
                    if x!=0{ae.push((l,r,x));}
                }}
                for m in 0..bl{for n in 0..br{
                    let y=b.at(m,i,n);
                    if y!=0{be.push((m,n,y));}
                }}
                if ae.len().checked_add(be.len())?>plan.scratch_cells{return None;}
                for &(l,r,x) in &ae{
                    for &(m,n,y) in &be{
                        let old=state[l*bl+m];
                        if old!=0{
                            let term=old.checked_mul(x)?.checked_mul(y)?.checked_mul(i128::from(w))?;
                            let k=r*br+n;
                            next[k]=next[k].checked_add(term)?;
                        }
                    }
                }
            }
        }
        TransferOrder::RightFirst=>{
            // tmp[l,n] = sum_m S[l,m] B[m,i,n].
            let mut tmp=vec![0i128;plan.scratch_cells];
            for &(i,&w) in &active{
                tmp.fill(0);
                for l in 0..al{for m in 0..bl{
                    let x=state[l*bl+m];
                    if x==0{continue;}
                    for n in 0..br{accumulate(&mut tmp[l*br+n],x,b.at(m,i,n))?;}
                }}
                for l in 0..al{for r in 0..ar{
                    let x=a.at(l,i,r);
                    if x==0{continue;}
                    for n in 0..br{
                        weighted(&mut next[r*br+n],x,tmp[l*br+n],i128::from(w))?;
                    }
                }}
            }
        }
    }
    Some(next)
}

impl TensorTrain{
    /// Exact weighted inner product using independently selected transfer
    /// order per physical axis. Charge the complete plan before arithmetic;
    /// a failed attempt is not refunded and never returns an approximation.
    pub fn weighted_grid_inner_adaptive(&self,rhs:&Self,weights:&[Vec<u64>],
        max_scratch:usize,work:&mut usize)->Option<GridContraction>
    {
        if self.shape!=rhs.shape||weights.len()!=self.shape.len()
            ||weights.iter().zip(&self.shape).any(|(w,&n)|w.len()!=n){return None;}
        let mut plans=Vec::with_capacity(self.cores.len());
        let mut charged=0usize;
        for ((a,b),w) in self.cores.iter().zip(&rhs.cores).zip(weights){
            let p=plan(a,b,w,max_scratch)?;
            charged=charged.checked_add(p.work)?;
            plans.push(p);
        }
        super::kernel_charge(work,charged)?;
        if weights.iter().any(|w|w.iter().all(|&x|x==0)){
            return Some(GridContraction{value:0,plans,charged_work:charged});
        }
        let mut state=vec![1i128];
        for (((a,b),w),&p) in self.cores.iter().zip(&rhs.cores).zip(weights).zip(&plans){
            state=transfer(a,b,&state,w,p)?;
        }
        if state.len()!=1{return None;}
        Some(GridContraction{value:state[0],plans,charged_work:charged})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn train(rank:usize,axes:usize)->TensorTrain{
        let coefficients=vec![1i128;rank];
        let terms:Vec<_>=(0..rank).map(|r|(0..axes).map(|j|
            vec![((r+j)%3) as i128-1,((2*r+j)%5) as i128-2,1]).collect()).collect();
        TensorTrain::from_separable_sum(&coefficients,&terms,&mut 1_000_000).unwrap()
    }
    fn dense(a:&TensorTrain,b:&TensorTrain,w:&[Vec<u64>])->i128{
        let size=a.shape().iter().product::<usize>();
        (0..size).map(|mut i|{
            let mut coordinates=vec![0;a.shape().len()];
            for (j,&n) in a.shape().iter().enumerate().rev(){coordinates[j]=i%n;i/=n;}
            let weight=coordinates.iter().enumerate().map(|(j,&k)|i128::from(w[j][k])).product::<i128>();
            a.entry(&coordinates).unwrap()*b.entry(&coordinates).unwrap()*weight
        }).sum()
    }
    #[test]
    fn asymmetric_signed_trains_match_dense_and_choose_staged_transfer(){
        let a=train(3,4);let b=train(7,4);
        let weights=vec![vec![1,0,2],vec![2,3,1],vec![0,4,1],vec![1,2,3]];
        let expected=dense(&a,&b,&weights);
        let staged=a.weighted_grid_inner_adaptive(&b,&weights,1024,&mut 1_000_000).unwrap();
        let direct=a.weighted_grid_inner_adaptive(&b,&weights,0,&mut 1_000_000).unwrap();
        assert_eq!(staged.value,expected);
        assert_eq!(direct.value,expected);
        assert!(staged.plans.iter().any(|p|p.order!=TransferOrder::Direct));
        assert!(direct.plans.iter().all(|p|p.order==TransferOrder::Direct || p.order==TransferOrder::SparsePairs && p.scratch_cells==0));
        assert!(staged.charged_work<direct.charged_work);
        assert_eq!(b.weighted_grid_inner_adaptive(&a,&weights,1024,&mut 1_000_000).unwrap().value,expected);
    }
    #[test]
    fn every_transfer_order_agrees_on_rectangular_bonds(){
        let a=Core{left:2,axis:3,right:4,values:(0..24).map(|i|i%5-2).collect()};
        let b=Core{left:3,axis:3,right:2,values:(0..18).map(|i|i%7-3).collect()};
        let state=[1,-1,2,3,0,-2];
        let weights=[2,0,3];
        let run=|order,scratch_cells|transfer(&a,&b,&state,&weights,
            TransferPlan{order,work:0,scratch_cells,active_observations:2}).unwrap();
        assert_eq!(run(TransferOrder::Direct,0),run(TransferOrder::LeftFirst,12));
        assert_eq!(run(TransferOrder::Direct,0),run(TransferOrder::RightFirst,4));
        assert_eq!(run(TransferOrder::Direct,0),run(TransferOrder::SparsePairs,24));
    }
    #[test]
    fn budgets_zero_axis_and_shape_are_explicit(){
        let a=train(2,3);
        let w=vec![vec![1,1,1];3];
        let r=a.weighted_grid_inner_adaptive(&a,&w,64,&mut 1_000_000).unwrap();
        let mut insufficient=r.charged_work-1;
        assert!(a.weighted_grid_inner_adaptive(&a,&w,64,&mut insufficient).is_none());
        assert_eq!(insufficient,r.charged_work-1);
        let mut zero=w.clone();zero[1].fill(0);
        assert_eq!(a.weighted_grid_inner_adaptive(&a,&zero,64,&mut 1_000_000).unwrap().value,0);
        assert!(a.weighted_grid_inner_adaptive(&a,&w[..2],64,&mut 1_000_000).is_none());
    }

    #[test]
    fn sparse_separable_bonds_reduce_candidate_pairs(){
        let a=train(12,5);let b=train(12,5);
        let w=vec![vec![1,2,3];5];
        let adaptive=a.weighted_grid_inner_adaptive(&b,&w,1024,&mut 10_000_000).unwrap();
        let direct=a.weighted_grid_inner_adaptive(&b,&w,0,&mut 10_000_000).unwrap();
        assert_eq!(adaptive.value,dense(&a,&b,&w));
        assert_eq!(adaptive.value,direct.value);
        assert!(adaptive.plans.iter().any(|p|p.order==TransferOrder::SparsePairs));
        assert!(adaptive.charged_work*4<direct.charged_work);
    }
}
