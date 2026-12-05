//! Exact integer bond minimization without reconstructing the dense tensor.
//! A right-to-left sweep makes suffix maps surjective onto their bond
//! coordinates over Q. A subsequent left-to-right sweep removes every
//! remaining prefix dependency. Successful nonzero results have the
//! unfolding ranks of the represented tensor at every internal bond.
use super::{Core,TensorTrain,Matrix,MAX_DIM,MAX_AXES,MAX_CELLS,
    factor_uncached,kernel_charge};

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct BondCompression{
    pub tensor:TensorTrain,
    pub original_ranks:Vec<usize>,
    pub minimal_ranks:Vec<usize>,
    pub original_cells:usize,
    pub stored_cells:usize,
    pub charged_work:usize,
    pub zero_tensor:bool,
}

fn valid(t:&TensorTrain)->Option<()>{
    if !(2..=MAX_AXES).contains(&t.shape.len())||t.cores.len()!=t.shape.len(){return None;}
    let mut bond=1;
    let mut cells=0usize;
    for (c,&axis) in t.cores.iter().zip(&t.shape){
        if c.left!=bond||c.right==0||c.right>MAX_DIM||axis==0||axis>MAX_DIM||c.axis!=axis
            ||c.values.len()!=c.left.checked_mul(axis)?.checked_mul(c.right)?{return None;}
        cells=cells.checked_add(c.values.len())?;
        bond=c.right;
    }
    if bond!=1||cells>MAX_CELLS{return None;}
    Some(())
}

fn zero(shape:&[usize])->TensorTrain{
    TensorTrain{shape:shape.to_vec(),cores:shape.iter().enumerate().map(|(i,&axis)|
        Core{left:1,axis,right:1,values:vec![if i==0{0}else{1};axis]}).collect()}
}

/// Scratch bound in i128 coefficient cells, excluding the existing
/// train, its transactional working copy, vector headers and allocator
/// overhead. Includes input unfolding, elimination matrices and the
/// two replacement core arrays at their original maximum dimensions.
fn admit(m:usize,n:usize,adjacent:usize,limit:usize,work:&mut usize)->Option<()>{
    let matrix=m.checked_mul(n)?;
    let scratch=matrix.checked_mul(3)?.checked_add(m.checked_mul(m)?)?
        .checked_add(adjacent)?.checked_add(m)?;
    if scratch>limit{return None;}
    kernel_charge(work,matrix)
}

/// A nonzero coefficient can use only a path reachable from the
/// initial bond and capable of reaching the terminal bond. Dropping
/// all other states is exact even when signed terms cancel.
fn prune_paths(t:&TensorTrain,work:&mut usize)->Option<TensorTrain>{
    let n=t.cores.len();
    kernel_charge(work,t.coefficient_count().checked_mul(3)?.checked_add(n)?)?;
    let mut forward=vec![vec![true]];
    for c in &t.cores{
        let mut next=vec![false;c.right];
        let previous=forward.last()?;
        for l in 0..c.left{
            if !previous[l]{continue;}
            for i in 0..c.axis{for r in 0..c.right{
                next[r]|=c.at(l,i,r)!=0;
            }}
        }
        forward.push(next);
    }
    if !forward[n][0]{return Some(zero(&t.shape));}
    let mut backward=vec![Vec::<bool>::new();n+1];
    backward[n]=vec![true];
    for j in (0..n).rev(){
        let c=&t.cores[j];
        let mut previous=vec![false;c.left];
        for l in 0..c.left{for i in 0..c.axis{for r in 0..c.right{
            previous[l]|=backward[j+1][r]&&c.at(l,i,r)!=0;
        }}}
        backward[j]=previous;
    }
    let keep:Vec<Vec<usize>>=forward.iter().zip(&backward).map(|(a,b)|
        a.iter().zip(b).enumerate().filter_map(|(i,(&x,&y))|(x&&y).then_some(i)).collect()).collect();
    let mut cores=Vec::with_capacity(n);
    for (j,c) in t.cores.iter().enumerate(){
        let l=&keep[j];let r=&keep[j+1];
        if l.is_empty()||r.is_empty(){return None;}
        let mut values=Vec::with_capacity(l.len().checked_mul(c.axis)?.checked_mul(r.len())?);
        for &a in l{for i in 0..c.axis{for &b in r{values.push(c.at(a,i,b));}}}
        cores.push(Core{left:l.len(),axis:c.axis,right:r.len(),values});
    }
    Some(TensorTrain{shape:t.shape.clone(),cores})
}

enum Step{Unchanged,Reduced,Zero}

/// Right unfolding A[left,(physical,right)] = U V. Replace the
/// current core by V and absorb U into its left neighbor.
fn right_step(prev:&mut Core,current:&mut Core,scratch:usize,work:&mut usize)->Option<Step>{
    let m=current.left;
    let n=current.axis.checked_mul(current.right)?;
    if m==1{
        kernel_charge(work,current.values.len())?;
        return Some(if current.values.iter().all(|&x|x==0){Step::Zero}else{Step::Unchanged});
    }
    admit(m,n,prev.values.len(),scratch,work)?;
    let matrix:Matrix=current.values.chunks_exact(n).map(|row|row.to_vec()).collect();
    let (u,v,_)=factor_uncached(&matrix,m,n,Some(work))?;
    let rank=v.len();
    if rank==0{return Some(Step::Zero);}
    if rank==m{return Some(Step::Unchanged);}
    let rows=prev.left.checked_mul(prev.axis)?;
    kernel_charge(work,rows.checked_mul(rank)?.checked_mul(m)?.checked_mul(2)?
        .checked_add(rank.checked_mul(n)?)?)?;
    let mut values=vec![0i128;rows.checked_mul(rank)?];
    for i in 0..rows{for j in 0..rank{
        let mut sum=0i128;
        for k in 0..m{sum=sum.checked_add(prev.values[i*m+k].checked_mul(u[k][j])?)?;}
        values[i*rank+j]=sum;
    }}
    let reduced=v.into_iter().flatten().collect();
    prev.right=rank;prev.values=values;
    current.left=rank;current.values=reduced;
    Some(Step::Reduced)
}

/// Left unfolding A[(left,physical),right]^T = U V. Replace the
/// current core by V^T and absorb U^T into its right neighbor.
fn left_step(current:&mut Core,next:&mut Core,scratch:usize,work:&mut usize)->Option<Step>{
    let m=current.right;
    let n=current.left.checked_mul(current.axis)?;
    if m==1{
        kernel_charge(work,current.values.len())?;
        return Some(if current.values.iter().all(|&x|x==0){Step::Zero}else{Step::Unchanged});
    }
    admit(m,n,next.values.len(),scratch,work)?;
    let matrix:Matrix=(0..m).map(|r|(0..n).map(|i|current.values[i*m+r]).collect()).collect();
    let (u,v,_)=factor_uncached(&matrix,m,n,Some(work))?;
    let rank=v.len();
    if rank==0{return Some(Step::Zero);}
    if rank==m{return Some(Step::Unchanged);}
    let cols=next.axis.checked_mul(next.right)?;
    kernel_charge(work,cols.checked_mul(rank)?.checked_mul(m)?.checked_mul(2)?
        .checked_add(n.checked_mul(rank)?)?)?;
    let mut values=vec![0i128;rank.checked_mul(cols)?];
    for i in 0..rank{for j in 0..cols{
        let mut sum=0i128;
        for k in 0..m{sum=sum.checked_add(u[k][i].checked_mul(next.values[k*cols+j])?)?;}
        values[i*cols+j]=sum;
    }}
    let mut reduced=vec![0i128;n.checked_mul(rank)?];
    for i in 0..n{for j in 0..rank{reduced[i*rank+j]=v[j][i];}}
    current.right=rank;current.values=reduced;
    next.left=rank;next.values=values;
    Some(Step::Reduced)
}

impl TensorTrain{
    /// Certify the smallest possible internal bond dimensions over Q
    /// with an integer-valued representation. Every local factorization
    /// independently verifies its original matrix by reconstruction.
    /// No approximate truncation, dense tensor, or division of an
    /// observation is used. Zero tensors use unit bonds for storage.
    ///
    /// If either sweep declines (overflow, scratch, or work), return None
    /// without changing the source. Work already performed is charged.
    pub fn compact_bonds(&self,max_scratch_cells:usize,work:&mut usize)->Option<BondCompression>{
        valid(self)?;
        let before=*work;
        let original_cells=self.coefficient_count();
        kernel_charge(work,original_cells.checked_add(self.shape.len())?)?;
        let original_ranks=self.ranks();
        let mut tensor=prune_paths(self,work)?;
        let mut is_zero=tensor.cores.iter().any(|c|c.values.iter().all(|&x|x==0));
        if !is_zero{
            for i in (1..tensor.cores.len()).rev(){
                let (left,right)=tensor.cores.split_at_mut(i);
                if matches!(right_step(&mut left[i-1],&mut right[0],max_scratch_cells,work)?,Step::Zero){
                    is_zero=true;break;
                }
            }
        }
        if !is_zero{
            for i in 0..tensor.cores.len()-1{
                let (left,right)=tensor.cores.split_at_mut(i+1);
                if matches!(left_step(&mut left[i],&mut right[0],max_scratch_cells,work)?,Step::Zero){
                    is_zero=true;break;
                }
            }
            // Cancellation can become explicit in the final unit-bond
            // core after absorption. Check every core of the result.
            kernel_charge(work,tensor.coefficient_count())?;
            is_zero|=tensor.cores.iter().any(|c|c.values.iter().all(|&x|x==0));
        }
        if is_zero{tensor=zero(&self.shape);}
        valid(&tensor)?;
        let stored_cells=tensor.coefficient_count();
        if stored_cells>original_cells{return None;}
        let minimal_ranks=if is_zero{
            let mut r=vec![0;original_ranks.len()];
            r[0]=1;*r.last_mut()?=1;r
        }else{tensor.ranks()};
        Some(BondCompression{tensor,original_ranks,minimal_ranks,original_cells,
            stored_cells,charged_work:before-*work,zero_tensor:is_zero})
    }

    /// Cheap structural path pruning; may leave algebraically dependent
    /// states. Does not claim minimal rank. Useful even if a full sweep
    /// would overflow or exceed its scratch allowance.
    pub fn prune_inactive_bonds(&self,work:&mut usize)->Option<Self>{
        valid(self)?;
        prune_paths(self,work)
    }

    /// Optional storage optimization. Preserve the input on a decline;
    /// try structural pruning within a separate portion of the budget
    /// if full rank minimization fails. No intermediate is published.
    pub fn compact_for_storage(&self,max_scratch_cells:usize,work:&mut usize)->Option<Self>{
        let allowance=*work/2;
        let mut trial=allowance;
        let result=self.compact_bonds(max_scratch_cells,&mut trial);
        *work-=allowance-trial;
        if let Some(result)=result{
            return (result.stored_cells<result.original_cells).then_some(result.tensor);
        }
        let candidate=self.prune_inactive_bonds(work)?;
        (candidate.coefficient_count()<self.coefficient_count()).then_some(candidate)
    }

    /// Build a separable train and automatically admit exact compression
    /// only when it reduces coefficient storage. Keep the uncompressed
    /// train on any decline; both representations encode the same tensor.
    /// Reserve part of the caller's remaining allowance for later work.
    pub fn from_separable_sum_compact(coefficients:&[i128],terms:&[Vec<Vec<i128>>],
        max_scratch_cells:usize,work:&mut usize)->Option<Self>
    {
        let train=Self::from_separable_sum(coefficients,terms,work)?;
        let allowance=*work/2;
        let mut trial=allowance;
        let compressed=train.compact_for_storage(max_scratch_cells,&mut trial);
        *work-=allowance-trial;
        Some(compressed.unwrap_or(train))
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn build(coefficients:&[i128],terms:&[Vec<Vec<i128>>])->TensorTrain{
        TensorTrain::from_separable_sum(coefficients,terms,&mut 10_000_000).unwrap()
    }
    fn check(a:&TensorTrain,b:&TensorTrain){
        assert_eq!(a.shape(),b.shape());
        for flat in 0..a.shape().iter().product::<usize>(){
            let mut z=flat;let mut index=vec![0;a.shape().len()];
            for (j,&n) in a.shape().iter().enumerate().rev(){index[j]=z%n;z/=n;}
            assert_eq!(a.entry(&index),b.entry(&index));
        }
    }
    #[test]
    fn redundant_separable_terms_have_minimal_integer_bonds(){
        let term=vec![vec![2,3,5],vec![1,-2,3],vec![4,1,2],vec![2,5,1]];
        let original=build(&[1,2,-1,3],&[term.clone(),term.clone(),term.clone(),term]);
        let result=original.compact_bonds(65536,&mut 10_000_000).unwrap();
        assert_eq!(result.original_ranks,vec![1,4,4,4,1]);
        assert_eq!(result.minimal_ranks,vec![1,1,1,1,1]);
        assert_eq!((result.original_cells,result.stored_cells),(120,12));
        check(&original,&result.tensor);
    }

    #[test]
    fn both_sweeps_are_required_for_nonlocal_dependencies(){
        let a=vec![vec![1,2],vec![1,3],vec![2,5]];
        let b=vec![vec![1,2],vec![2,1],vec![2,5]];
        let c=vec![vec![1,2],vec![3,4],vec![2,5]];
        let original=build(&[1,1,-1],&[a,b,c]);
        let result=original.compact_bonds(65536,&mut 10_000_000).unwrap();
        assert!(result.zero_tensor);
        assert_eq!(result.tensor.ranks(),vec![1,1,1,1]);
        assert_eq!(result.minimal_ranks,vec![1,0,0,1]);
        check(&original,&result.tensor);
    }

    #[test]
    fn large_implicit_tensor_does_not_need_dense_materialization(){
        let term=vec![vec![1;16];8];
        let original=build(&[1,2,3],&[term.clone(),term.clone(),term]);
        let result=original.compact_bonds(65536,&mut 10_000_000).unwrap();
        assert_eq!(result.stored_cells,128);
        assert_eq!(result.tensor.entry(&[15;8]),Some(6));
        let obs=[1i128;16];
        assert_eq!(result.tensor.contract(&[obs.as_slice();8]),Some(6i128*16i128.pow(8)));
    }

    #[test]
    fn minimal_unfolding_ranks_match_independent_dense_factorization(){
        for seed in 0..12usize{
            let terms:Vec<_>=(0..4).map(|r|(0..4).map(|j|(0..2)
                .map(|x|((seed+r*(j+1)+x*(r+2))%5) as i128-2).collect()).collect()).collect();
            let original=build(&[1,-1,2,3],&terms);
            let result=original.compact_bonds(65536,&mut 10_000_000).unwrap();
            check(&original,&result.tensor);
            let dense:Vec<_>=(0..16).map(|i|original.entry(&[i>>3&1,i>>2&1,i>>1&1,i&1]).unwrap()).collect();
            for cut in 1..4{
                let n=1usize<<(4-cut);
                let matrix:Matrix=dense.chunks_exact(n).map(|r|r.to_vec()).collect();
                let (_,v,_)=factor_uncached(&matrix,1<<cut,n,None).unwrap();
                assert_eq!(result.minimal_ranks[cut],v.len());
            }
        }
    }

    #[test]
    fn compression_admission_preserves_original_and_remaining_budget(){
        let term=vec![vec![1,2];3];
        let terms=[term.clone(),term.clone(),term];
        let original=build(&[1,2,3],&terms);
        assert!(original.compact_bonds(0,&mut 100000).is_none());
        assert!(original.compact_bonds(65536,&mut 0).is_none());
        let fallback=TensorTrain::from_separable_sum_compact(&[1,2,3],&terms,0,&mut 100000).unwrap();
        assert_eq!(original,fallback);
        let reduced=TensorTrain::from_separable_sum_compact(&[1,2,3],&terms,65536,&mut 100000).unwrap();
        assert!(reduced.coefficient_count()<original.coefficient_count());
        check(&original,&reduced);
    }

    #[test]
    fn integer_lattice_factorization_handles_nonintegral_naive_basis_coordinates(){
        let original=build(&[2,3],&[
            vec![vec![1,2],vec![1,2]],vec![vec![1,2],vec![1,2]]]);
        let result=original.compact_bonds(65536,&mut 100000).unwrap();
        assert_eq!(result.minimal_ranks,vec![1,1,1]);
        check(&original,&result.tensor);
    }

    #[test]
    fn dead_paths_are_removed_without_matrix_factorization(){
        let term=vec![vec![1,2],vec![3,4],vec![5,6]];
        let original=build(&[1,0,2],&[term.clone(),term.clone(),term]);
        let result=original.prune_inactive_bonds(&mut 10000).unwrap();
        assert_eq!(result.ranks(),vec![1,2,2,1]);
        check(&original,&result);
        let fallback=original.compact_for_storage(0,&mut 100000).unwrap();
        assert_eq!(fallback,result);
    }

    #[test]
    fn structurally_zero_tensor_has_unit_storage_bonds(){
        let term=vec![vec![1,2];3];
        let original=build(&[0,0],&[term.clone(),term]);
        let result=original.compact_bonds(0,&mut 100000).unwrap();
        assert!(result.zero_tensor);
        assert_eq!(result.stored_cells,6);
        check(&original,&result.tensor);
    }
}
