//! Exact bounded integer matrix factorization by unimodular row operations.
//! No division of SQL values and no floating point. Failed arithmetic,
//! work limits or reconstruction leave the original plan untouched.
pub(crate) const MAX_DIM:usize=32;
const MAX_WORK:usize=131_072;
type Matrix=Vec<Vec<i128>>;
use crate::execution_cache::{ExecutionCache,ExecutionCacheStats};

// Full signed coefficient keys, not fingerprints. Thread-local scope
// bounds cache contention and avoids global sharing across workers.
const MATRIX_CACHE_ENTRIES:usize=8;
const MATRIX_CACHE_WEIGHT:usize=512*1024;
const TRAIN_CACHE_ENTRIES:usize=4;
const TRAIN_CACHE_WEIGHT:usize=1024*1024;
#[derive(Clone,Debug,PartialEq,Eq)]
struct CoefficientKey{shape:Vec<usize>,values:Vec<i128>}
#[derive(Clone,Debug)]
struct MatrixCertificate{u:Matrix,v:Matrix}
std::thread_local!{
    static MATRIX_CERTIFICATES:ExecutionCache<CoefficientKey,MatrixCertificate,MATRIX_CACHE_ENTRIES,MATRIX_CACHE_WEIGHT>=ExecutionCache::default();
    static TRAIN_CERTIFICATES:ExecutionCache<CoefficientKey,TensorTrain,TRAIN_CACHE_ENTRIES,TRAIN_CACHE_WEIGHT>=ExecutionCache::default();
}
/// Cache counters for the current worker thread, not database-wide RSS.
pub fn matrix_certificate_cache_stats()->ExecutionCacheStats{
    MATRIX_CERTIFICATES.try_with(|c|c.stats()).unwrap_or_default()
}
pub fn tensor_certificate_cache_stats()->ExecutionCacheStats{
    TRAIN_CERTIFICATES.try_with(|c|c.stats()).unwrap_or_default()
}
fn certificate_weight(key:&CoefficientKey,cells:usize,headers:usize)->usize{
    256usize.saturating_add(16usize.saturating_mul(key.values.len().saturating_add(cells)))
        .saturating_add(64usize.saturating_mul(key.shape.len().saturating_add(headers)))
}

pub(crate) fn factor(matrix:&[Vec<i128>])->Option<(Matrix,Matrix)>{
    factor_costed(matrix).map(|(u,v,_)|(u,v))
}

// Return a structural arithmetic-work estimate for adaptive callers.
// Count elimination updates, pivot scans, reconstruction and matrix
// traversal. This is not a wall-clock cost or a bit-complexity bound.
pub(crate) fn factor_costed(matrix:&[Vec<i128>])->Option<(Matrix,Matrix,usize)>{
    let m=matrix.len();let n=matrix.first()?.len();
    if m==0||n==0||m>MAX_DIM||n>MAX_DIM||matrix.iter().any(|r|r.len()!=n){return None;}
    let key=CoefficientKey{shape:vec![m,n],values:matrix.iter().flatten().copied().collect()};
    // Charge complete-key construction and a conservative bounded
    // linear scan. Retain the previous arithmetic estimate on a miss.
    let lookup=m.checked_mul(n)?.checked_add(2)?.checked_mul(MATRIX_CACHE_ENTRIES+1)?;
    if let Some(c)=MATRIX_CERTIFICATES.try_with(|cache|cache.get(&key)).ok().flatten(){
        let r=c.v.len();
        let work=lookup.checked_add((m+n).checked_mul(r)?)?;
        return Some((c.u.clone(),c.v.clone(),work));
    }
    let (u,v,work)=factor_uncached(matrix,m,n,None)?;
    let rank=v.len();
    // Only successful, independently reconstructed, low-rank
    // certificates are retained. Full-rank factorization still works.
    if rank<m.min(n){
        let weight=certificate_weight(&key,(m+n)*rank,m+rank);
        let _=MATRIX_CERTIFICATES.try_with(|cache|cache.insert(key,MatrixCertificate{u:u.clone(),v:v.clone()},weight));
    }
    Some((u,v,work.checked_add(lookup)?))
}
fn meter(work:&mut Option<&mut usize>,n:usize)->Option<()>{
    if let Some(left)=work.as_deref_mut(){*left=left.checked_sub(n)?;}
    Some(())
}
fn factor_uncached(matrix:&[Vec<i128>],m:usize,n:usize,mut remaining:Option<&mut usize>)->Option<(Matrix,Matrix,usize)>{
    meter(&mut remaining,m*n+m*m)?;
    let mut v=matrix.to_vec();
    let mut u=vec![vec![0i128;m];m];
    for i in 0..m{u[i][i]=1;}
    // Invariant: matrix = u*v. Elementary integer row operations on v
    // are compensated by inverse column operations on u.
    let mut rank=0usize;let mut work=0usize;
    for col in 0..n{
        if rank==m{break;}
        meter(&mut remaining,m-rank)?;
        let Some(p)=(rank..m).find(|&i|v[i][col]!=0)else{continue;};
        meter(&mut remaining,m+1)?;
        v.swap(rank,p);for row in &mut u{row.swap(rank,p);}
        for i in rank+1..m{
            while v[i][col]!=0{
                work=work.checked_add(m+n)?;
                if work>MAX_WORK{return None;}
                meter(&mut remaining,3*m+2*n+2)?;
                let q=v[i][col].checked_div(v[rank][col])?;
                for k in 0..n{
                    let delta=q.checked_mul(v[rank][k])?;
                    v[i][k]=v[i][k].checked_sub(delta)?;
                }
                for row in &mut u{
                    let delta=q.checked_mul(row[i])?;
                    row[rank]=row[rank].checked_add(delta)?;
                }
                // Euclidean remainder decreases in magnitude.
                if v[i][col]!=0{
                    v.swap(rank,i);for row in &mut u{row.swap(rank,i);}
                }
            }
        }
        rank+=1;
    }
    meter(&mut remaining,m*n*(2*rank+2))?;
    if v[rank..].iter().any(|r|r.iter().any(|&x|x!=0)){return None;}
    v.truncate(rank);for row in &mut u{row.truncate(rank);}
    // Independent checked reconstruction certificate, entry by entry.
    for i in 0..m{for j in 0..n{
        let mut sum=0i128;
        for k in 0..rank{sum=sum.checked_add(u[i][k].checked_mul(v[k][j])?)?;}
        if sum!=matrix[i][j]{return None;}
    }}
    let estimate=work.checked_add(m.checked_mul(n)?.checked_mul(rank+2)?)?
        .checked_add(m.checked_mul(m)?)?;
    Some((u,v,estimate))
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_rank_without_rational_coefficients(){
        for (m,r) in [
            (vec![vec![2,4],vec![3,6]],1),
            (vec![vec![2,1,3],vec![1,2,3],vec![3,3,6]],2),
            (vec![vec![0,-2],vec![0,3]],1),
            (vec![vec![0,0],vec![0,0]],0),
            (vec![vec![0,1],vec![1,0]],2),
            (vec![vec![1,-2,3,4]],1),
        ]{
            let (u,v)=factor(&m).unwrap();assert_eq!(v.len(),r);
            for i in 0..m.len(){for j in 0..m[0].len(){
                assert_eq!((0..r).map(|k|u[i][k]*v[k][j]).sum::<i128>(),m[i][j]);
            }}
        }
        assert!(factor(&[vec![-1],vec![i128::MIN]]).is_none());
        assert!(factor(&[vec![1;MAX_DIM+1]]).is_none());
    }
    #[test]
    fn exact_matrix_certificate_reuse_and_key_separation(){
        let m=vec![vec![2,4,6],vec![3,6,9],vec![5,10,15]];
        let before=matrix_certificate_cache_stats();
        let (u,v,_)=factor_costed(&m).unwrap();
        let first=matrix_certificate_cache_stats();
        assert_eq!(first.misses,before.misses+1);
        assert_eq!(first.inserts,before.inserts+1);
        let (a,b,_)=factor_costed(&m).unwrap();
        assert_eq!((a,b),(u,v));
        assert_eq!(matrix_certificate_cache_stats().hits,first.hits+1);
        let mut changed=m.clone();changed[0][0]=-2;
        let (a,b,_)=factor_costed(&changed).unwrap();
        for i in 0..3{for j in 0..3{
            assert_eq!((0..b.len()).map(|k|a[i][k]*b[k][j]).sum::<i128>(),changed[i][j]);
        }}
        assert_eq!(matrix_certificate_cache_stats().misses,first.misses+1);
        let before=matrix_certificate_cache_stats().inserts;
        assert!(factor_costed(&[vec![-1],vec![i128::MIN]]).is_none());
        assert_eq!(matrix_certificate_cache_stats().inserts,before);
    }
    #[test]
    fn exact_train_certificate_reuse_across_observations(){
        let dense=(0..27).map(|i|((i/9+1)*(i/3%3+1)*(i%3+1)) as i128).collect::<Vec<_>>();
        let before=tensor_certificate_cache_stats();
        let a=TensorTrain::try_compress(&[3,3,3],&dense).unwrap();
        let first=tensor_certificate_cache_stats();
        assert_eq!(first.misses,before.misses+1);
        assert_eq!(first.inserts,before.inserts+1);
        let b=TensorTrain::try_compress(&[3,3,3],&dense).unwrap();
        assert_eq!(tensor_certificate_cache_stats().hits,first.hits+1);
        for values in [[1,2,3],[3,0,-1]]{
            let v=values.map(|x|x as i128);
            let observations=[v.as_slice(),v.as_slice(),v.as_slice()];
            assert_eq!(a.contract(&observations),b.contract(&observations));
            let expected=(0..27).map(|i|dense[i]*v[i/9]*v[i/3%3]*v[i%3]).sum::<i128>();
            assert_eq!(b.contract(&observations),Some(expected));
        }
        let reshaped=TensorTrain::try_compress(&[9,3],&dense).unwrap();
        assert_eq!(reshaped.shape(),&[9,3]);
        assert_eq!(tensor_certificate_cache_stats().misses,first.misses+1);
    }
    #[test]
    fn generated_low_rank_matrices_reconstruct(){
        let mut seed=31u64;
        let mut value=||{seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);((seed>>32)%11) as i128-5};
        for r in 1..=4{
            for _ in 0..40{
                let a:Matrix=(0..6).map(|_|(0..r).map(|_|value()).collect()).collect();
                let b:Matrix=(0..r).map(|_|(0..5).map(|_|value()).collect()).collect();
                let m:Matrix=(0..6).map(|i|(0..5).map(|j|(0..r).map(|k|a[i][k]*b[k][j]).sum()).collect()).collect();
                let (u,v)=factor(&m).unwrap();
                assert!(v.len()<=r);
                for i in 0..6{for j in 0..5{
                    assert_eq!((0..v.len()).map(|k|u[i][k]*v[k][j]).sum::<i128>(),m[i][j]);
                }}
            }
        }
    }
}


/// Bounded, exact integer tensor train for dense coefficient tensors.
/// Axes are independent local observation coordinates, not SQL rows.
/// The caller remains responsible for SQL validity, types and error guards.
/// This kernel never approximates coefficients and never divides observations.
const MAX_AXES:usize=8;
const MAX_CELLS:usize=32_768;
const MAX_CERT_WORK:usize=2_000_000;

#[derive(Clone,Debug)]
struct Core{
    left:usize,
    axis:usize,
    right:usize,
    // Row-major [left bond, observation index, right bond].
    values:Vec<i128>,
}
impl Core{
    fn at(&self,l:usize,i:usize,r:usize)->i128{
        self.values[(l*self.axis+i)*self.right+r]
    }
}

#[derive(Clone,Debug)]
pub struct TensorTrain{
    shape:Vec<usize>,
    cores:Vec<Core>,
}

impl TensorTrain{
    /// Build a certified train only when it stores fewer coefficient cells
    /// than the dense tensor. None means retain the original representation.
    /// Input order is row-major, with the last axis varying fastest.
    pub fn try_compress(shape:&[usize],coefficients:&[i128])->Option<Self>{
        if !(2..=MAX_AXES).contains(&shape.len())||
            shape.iter().any(|&d|d==0||d>MAX_DIM){return None;}
        let total=shape.iter().try_fold(1usize,|n,&d|n.checked_mul(d))?;
        if total>MAX_CELLS||coefficients.len()!=total{return None;}
        let key=CoefficientKey{shape:shape.to_vec(),values:coefficients.to_vec()};
        if let Some(c)=TRAIN_CERTIFICATES.try_with(|cache|cache.get(&key)).ok().flatten(){
            return Some(c.as_ref().clone());
        }
        let candidate=Self::compress_uncached(shape,coefficients,total,None)?;
        let weight=certificate_weight(&key,candidate.coefficient_count(),candidate.cores.len());
        let _=TRAIN_CERTIFICATES.try_with(|cache|cache.insert(key,candidate.clone(),weight));
        Some(candidate)
    }
    /// Query-local, metered discovery. The caller can cache exact
    /// coefficient keys and retains its dense fallback on failure.
    pub(crate) fn try_compress_metered(shape:&[usize],coefficients:&[i128],work:&mut usize)->Option<Self>{
        if !(2..=MAX_AXES).contains(&shape.len())||
            shape.iter().any(|&d|d==0||d>MAX_DIM){return None;}
        let total=shape.iter().try_fold(1usize,|n,&d|n.checked_mul(d))?;
        if total>MAX_CELLS||coefficients.len()!=total{return None;}
        Self::compress_uncached(shape,coefficients,total,Some(work))
    }
    fn compress_uncached(shape:&[usize],coefficients:&[i128],total:usize,mut remaining:Option<&mut usize>)->Option<Self>{
        meter(&mut remaining,total*2+shape.len())?;
        // A zero tensor has an exact rank-one zero representation. Avoid
        // asking the next unfolding to handle a zero-sized bond.
        if coefficients.iter().all(|&x|x==0){
            let cores=shape.iter().enumerate().map(|(i,&axis)|Core{
                left:1,axis,right:1,values:vec![if i==0{0}else{1};axis],
            }).collect();
            let candidate=Self{shape:shape.to_vec(),cores};
            return if candidate.coefficient_count()<total{Some(candidate)}else{None};
        }

        let mut residual=coefficients.to_vec();
        let mut left=1usize;
        let mut suffix=total;
        let mut cores=Vec::with_capacity(shape.len());
        for &axis in &shape[..shape.len()-1]{
            suffix/=axis;
            let rows=left.checked_mul(axis)?;
            if rows>MAX_DIM||suffix>MAX_DIM||
                residual.len()!=rows.checked_mul(suffix)?{return None;}
            let matrix:Matrix=residual.chunks_exact(suffix).map(|row|row.to_vec()).collect();
            let (u,v)=if remaining.is_some(){
                meter(&mut remaining,rows*suffix)?;
                let (u,v,_)=factor_uncached(&matrix,rows,suffix,remaining.as_deref_mut())?;
                (u,v)
            }else{factor(&matrix)?};
            let right=v.len();
            if right==0{return None;}
            cores.push(Core{left,axis,right,values:u.into_iter().flatten().collect()});
            residual=v.into_iter().flatten().collect();
            left=right;
        }
        let axis=*shape.last()?;
        if residual.len()!=left.checked_mul(axis)?{return None;}
        cores.push(Core{left,axis,right:1,values:residual});
        let candidate=Self{shape:shape.to_vec(),cores};
        if candidate.coefficient_count()>=total{return None;}
        // Bound and independently certify the entire reconstructed tensor.
        // Each entry contracts only its selected slice of every core.
        let per_entry=candidate.cores.iter().try_fold(0usize,|n,c|
            n.checked_add(c.left.checked_mul(c.right)?))?;
        if total.checked_mul(per_entry)?>MAX_CERT_WORK{return None;}
        meter(&mut remaining,total.checked_mul(per_entry.checked_mul(2)?.checked_add(shape.len())?)?)?;
        let mut index=vec![0usize;shape.len()];
        for (flat,&expected) in coefficients.iter().enumerate(){
            let mut k=flat;
            for a in (0..shape.len()).rev(){index[a]=k%shape[a];k/=shape[a];}
            if candidate.entry(&index)?!=expected{return None;}
        }
        Some(candidate)
    }

    pub fn shape(&self)->&[usize]{&self.shape}
    /// Includes the leading and trailing unit bonds.
    pub fn ranks(&self)->Vec<usize>{
        std::iter::once(1).chain(self.cores.iter().map(|c|c.right)).collect()
    }
    pub fn coefficient_count(&self)->usize{
        self.cores.iter().map(|c|c.values.len()).sum()
    }

    /// Apply one 3x3 matrix to the physical index of each core.
    /// Bond dimensions stay unchanged; no dense tensor is built.
    pub(crate) fn transform_gram(&self,grams:&[[[i128;3];3]],work:&mut usize)->Option<Self>{
        if grams.len()!=self.cores.len()||self.shape.iter().any(|&n|n!=3){return None;}
        let units=self.coefficient_count().checked_mul(6)?;
        *work=work.checked_sub(units)?;
        let mut out=self.clone();
        for (c,h) in out.cores.iter_mut().zip(grams){
            for l in 0..c.left{for r in 0..c.right{
                let a=[c.at(l,0,r),c.at(l,1,r),c.at(l,2,r)];
                for j in 0..3{
                    let v=(0..3).try_fold(0i128,|s,i|s.checked_add(a[i].checked_mul(h[i][j])?))?;
                    let k=(l*3+j)*c.right+r;c.values[k]=v;
                }
            }}
        }
        Some(out)
    }
    /// Conservative operation proxy for pairwise train contraction.
    pub(crate) fn inner_work(&self,rhs:&Self)->Option<usize>{
        if self.shape!=rhs.shape{return None;}
        self.cores.iter().zip(&rhs.cores).try_fold(0usize,|s,(a,b)|{
            let n=a.left.checked_mul(b.left)?.checked_mul(a.right)?.checked_mul(b.right)?;
            s.checked_add(n.checked_mul(2*a.axis+2)?.checked_add(a.right*b.right)?)
        })
    }
    /// Exact inner product of two certified trains. At each mode
    /// only the pair of current bond indices is retained.
    pub(crate) fn inner_product(&self,rhs:&Self)->Option<i128>{
        if self.shape!=rhs.shape{return None;}
        let mut state=vec![1i128];
        for (a,b) in self.cores.iter().zip(&rhs.cores){
            let mut next=vec![0i128;a.right*b.right];
            for l in 0..a.left{for m in 0..b.left{
                let old=state[l*b.left+m];
                for r in 0..a.right{for n in 0..b.right{
                    let local=(0..a.axis).try_fold(0i128,|s,i|s.checked_add(a.at(l,i,r).checked_mul(b.at(m,i,n))?))?;
                    let k=r*b.right+n;next[k]=next[k].checked_add(old.checked_mul(local)?)?;
                }}
            }}
            state=next;
        }
        state.first().copied()
    }

    /// Reconstruct one tensor coefficient with checked integer arithmetic.
    pub fn entry(&self,index:&[usize])->Option<i128>{
        if index.len()!=self.shape.len()||
            index.iter().zip(&self.shape).any(|(&i,&d)|i>=d){return None;}
        let mut state=[0i128;MAX_DIM];state[0]=1;
        for (core,&i) in self.cores.iter().zip(index){
            let mut next=[0i128;MAX_DIM];
            for l in 0..core.left{for r in 0..core.right{
                next[r]=next[r].checked_add(state[l].checked_mul(core.at(l,i,r))?)?;
            }}
            state=next;
        }
        Some(state[0])
    }

    /// Contract the train against one vector of local sufficient statistics
    /// per axis. This computes sum C[i,j,...]*a[i]*b[j]*... without
    /// reconstructing the dense tensor or enumerating joined row tuples.
    /// Overflow returns None; callers must retain an exact fallback.
    pub fn contract(&self,observations:&[&[i128]])->Option<i128>{
        if observations.len()!=self.shape.len()||
            observations.iter().zip(&self.shape).any(|(v,&d)|v.len()!=d){return None;}
        let mut state=[0i128;MAX_DIM];state[0]=1;
        for (core,obs) in self.cores.iter().zip(observations){
            let mut next=[0i128;MAX_DIM];
            for l in 0..core.left{for r in 0..core.right{
                let mut local=0i128;
                for (i,&v) in obs.iter().enumerate(){
                    local=local.checked_add(core.at(l,i,r).checked_mul(v)?)?;
                }
                next[r]=next[r].checked_add(state[l].checked_mul(local)?)?;
            }}
            state=next;
        }
        Some(state[0])
    }
}

#[cfg(test)]
mod tensor_tests{
    use super::*;
    #[test]
    fn exact_three_axis_rank_two(){
        let a=[1i128,2,3,4];let b=[2i128,-1,0,3];let c=[1i128,0,2,1];
        let x=[0i128,1,1,2];let y=[1i128,2,-1,0];let z=[2i128,1,0,3];
        let mut dense=Vec::new();
        for i in 0..4{for j in 0..4{for k in 0..4{
            dense.push(a[i]*b[j]*c[k]+x[i]*y[j]*z[k]);
        }}}
        let train=TensorTrain::try_compress(&[4,4,4],&dense).unwrap();
        assert_eq!(train.ranks(),vec![1,2,2,1]);
        assert_eq!(train.coefficient_count(),32);
        let p=[2i128,0,-1,3];let q=[1i128,2,0,-1];let r=[0i128,1,3,2];
        let mut expected=0i128;
        for i in 0..4{for j in 0..4{for k in 0..4{
            let value=dense[(i*4+j)*4+k];
            assert_eq!(train.entry(&[i,j,k]),Some(value));
            expected+=value*p[i]*q[j]*r[k];
        }}}
        assert_eq!(train.contract(&[&p,&q,&r]),Some(expected));
        assert_eq!(train.entry(&[4,0,0]),None);
        assert_eq!(train.contract(&[&p,&q]),None);
    }
    #[test]
    fn rank_one_four_axes_and_zero(){
        let dense:Vec<i128>=(0..16).map(|n|
            (1+(n&1) as i128)*(2-((n>>1)&1) as i128)*
            (3+((n>>2)&1) as i128)*(1-2*((n>>3)&1) as i128)).collect();
        let train=TensorTrain::try_compress(&[2,2,2,2],&dense).unwrap();
        assert_eq!(train.ranks(),vec![1,1,1,1,1]);
        assert_eq!(train.coefficient_count(),8);
        let p=[1i128,1];
        assert_eq!(train.contract(&[&p,&p,&p,&p]),Some(dense.iter().sum()));
        let zero=TensorTrain::try_compress(&[3,3,3],&[0;27]).unwrap();
        assert_eq!(zero.entry(&[2,2,2]),Some(0));
        assert_eq!(zero.contract(&[&[1,2,3],&[4,5,6],&[7,8,9]]),Some(0));
    }
    #[test]
    fn exact_bilinear_train_with_shifted_gram_and_budget(){
        let a=(0..27).map(|i|(1+i as i128/9)*(2-i as i128/3%3)*(1+i as i128%3)).collect::<Vec<_>>();
        let b=(0..27).map(|i|(2-i as i128/9)*(1+i as i128/3%3)*(1-i as i128%3)).collect::<Vec<_>>();
        let h=[[[1,2,3],[4,5,6],[7,8,9]],[[2,0,1],[1,3,2],[4,1,1]],[[1,0,2],[3,1,2],[0,2,4]]];
        let mut work=100_000;
        let x=TensorTrain::try_compress_metered(&[3,3,3],&a,&mut work).unwrap();
        let y=TensorTrain::try_compress_metered(&[3,3,3],&b,&mut work).unwrap();
        let x=x.transform_gram(&h,&mut work).unwrap();
        let mut expected=0i128;
        for i in 0..27{for j in 0..27{
            expected+=a[i]*b[j]*h[0][i/9][j/9]*h[1][i/3%3][j/3%3]*h[2][i%3][j%3];
        }}
        assert_eq!(x.inner_product(&y),Some(expected));
        assert!(TensorTrain::try_compress_metered(&[3,3,3],&a,&mut 1).is_none());
        assert!(x.transform_gram(&h,&mut 0).is_none());
    }
    #[test]
    fn decline_invalid_nonprofitable_or_unrepresentable(){
        assert!(TensorTrain::try_compress(&[2,2],&[1,0,0,1]).is_none());
        assert!(TensorTrain::try_compress(&[2,2,2],&[1;7]).is_none());
        assert!(TensorTrain::try_compress(&[0,2],&[]).is_none());
        assert!(TensorTrain::try_compress(&[2,8,8],&[1;128]).is_none());
        let t=TensorTrain::try_compress(&[3,3,3],&[1;27]).unwrap();
        let big=[i128::MAX;3];
        assert_eq!(t.contract(&[&big,&[1;3],&[1;3]]),None);
    }
}


// Shared exact algebraic kernel. No SQL or JOIN state is required.
fn kernel_charge(work:&mut usize,n:usize)->Option<()>{
    *work=work.checked_sub(n)?;Some(())
}
fn kernel_div_exact(a:i128,b:i128)->Option<i128>{
    if b==0||a.checked_rem(b)?!=0{return None;}
    a.checked_div(b)
}

/// Exact Euclidean inner product of implicit separable coefficient tensors.
/// The empty tensor is a scalar unit. Equal axis shapes are required.
/// Cost is linear in the sum of axis widths, not their product.
pub(crate) fn separable_coefficient_inner<const W:usize>(
    a:&[[i128;W]],b:&[[i128;W]],work:&mut usize
)->Option<i128>{
    if a.len()!=b.len()||W==0{return None;}
    kernel_charge(work,a.len().checked_mul(W.checked_mul(2)?.checked_add(2)?)?.checked_add(2)?)?;
    a.iter().zip(b).try_fold(1i128,|s,(x,y)|{
        let d=x.iter().zip(y).try_fold(0i128,|v,(&p,&q)|v.checked_add(p.checked_mul(q)?))?;
        s.checked_mul(d)
    })
}

// One Bareiss elimination step shared by the subspace classifier
// and the general augmented linear system solver.
fn bareiss_step(g:&mut [Vec<i128>],k:usize,previous:i128,work:&mut usize)->Option<()>{
    let pivot=g[k][k];
    let cols=g[k].len();
    for i in k+1..g.len(){
        for j in k+1..cols{
            kernel_charge(work,6)?;
            let v=g[i][j].checked_mul(pivot)?.checked_sub(g[i][k].checked_mul(g[k][j])?)?;
            g[i][j]=kernel_div_exact(v,previous)?;
        }
        g[i][k]=0;
    }
    Some(())
}
/// Classification relative to independent real Gram pivots.
/// Only exact integer coordinates are returned for reconstruction.
/// The caller must supply a genuine Euclidean Gram matrix, with
/// independent leading vectors and the candidate vector last.
pub(crate) enum SubspaceRelation{
    Independent,
    NonIntegral,
    Exact(Vec<i128>),
}
// Fraction-free elimination of the augmented Gram matrix. Its upper
// left block is positive definite by the independent-pivot invariant.
// A zero final Schur numerator is equivalent to zero tensor residual.
pub(crate) fn subspace_relation(mut g:Vec<Vec<i128>>,work:&mut usize)->Option<SubspaceRelation>{
    let n=g.len().checked_sub(1)?;
    if n>=MAX_DIM||g.iter().any(|r|r.len()!=n+1){return None;}
    for i in 0..=n{for j in 0..i{kernel_charge(work,1)?;if g[i][j]!=g[j][i]{return None;}}}
    let mut previous=1i128;
    for k in 0..n{
        let pivot=g[k][k];
        if pivot<=0{return None;}
        bareiss_step(&mut g,k,previous,work)?;
        previous=pivot;
    }
    if g[n][n]>0{return Some(SubspaceRelation::Independent);}
    if g[n][n]!=0{return None;}
    let mut x=vec![0i128;n];
    for i in (0..n).rev(){
        let mut v=g[i][n];
        for j in i+1..n{
            kernel_charge(work,3)?;
            v=v.checked_sub(g[i][j].checked_mul(x[j])?)?;
        }
        kernel_charge(work,2)?;
        let Some(z)=kernel_div_exact(v,g[i][i])else{return Some(SubspaceRelation::NonIntegral);};
        x[i]=z;
    }
    Some(SubspaceRelation::Exact(x))
}

#[cfg(test)]
mod shared_algebra_tests{
    use super::*;
    #[test]
    fn implicit_tensor_inner_matches_dense_reference(){
        let a=[[1i128,2],[3,-1],[0,2],[2,1]];
        let b=[[2i128,0],[-2,1],[1,3],[4,-1]];
        let mut expected=0i128;
        for mask in 0..16usize{
            let mut x=1i128;let mut y=1i128;
            for k in 0..4{x*=a[k][(mask>>k)&1];y*=b[k][(mask>>k)&1];}
            expected+=x*y;
        }
        let mut work=1000;
        assert_eq!(separable_coefficient_inner(&a,&b,&mut work),Some(expected));
        assert_eq!(separable_coefficient_inner(&a,&b[..3],&mut work),None);
        assert_eq!(separable_coefficient_inner(&a,&b,&mut 0),None);
        assert_eq!(separable_coefficient_inner(&[[i128::MAX,0]],&[[2,0]],&mut work),None);
    }
    #[test]
    fn shared_gram_relation_exact_independent_and_fractional(){
        let mut work=1000;
        // v=2e1-3e2, both pivots orthonormal.
        assert!(matches!(subspace_relation(vec![vec![1,0,2],vec![0,1,-3],vec![2,-3,13]],&mut work),
            Some(SubspaceRelation::Exact(x)) if x==vec![2,-3]));
        assert!(matches!(subspace_relation(vec![vec![1,0],vec![0,1]],&mut work),Some(SubspaceRelation::Independent)));
        assert!(matches!(subspace_relation(vec![vec![2,0,1],vec![0,2,1],vec![1,1,1]],&mut work),Some(SubspaceRelation::NonIntegral)));
        assert!(subspace_relation(vec![vec![1,2],vec![3,4]],&mut work).is_none());
        assert!(subspace_relation(vec![vec![1,0],vec![0,1]],&mut 0).is_none());
    }
}


/// Exact common-denominator vector. The denominator is positive and
/// gcd(denominator, all numerators) is one. No floating conversion.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactLinearSolution{
    numerators:Vec<i128>,
    denominator:i128,
}
impl ExactLinearSolution{
    pub fn numerators(&self)->&[i128]{&self.numerators}
    pub fn denominator(&self)->i128{self.denominator}
    /// Exact dot product as numerator / common denominator.
    pub fn predict(&self,features:&[i128],work:&mut usize)->Option<(i128,i128)>{
        if features.len()!=self.numerators.len(){return None;}
        kernel_charge(work,features.len().checked_mul(2)?)?;
        let n=features.iter().zip(&self.numerators).try_fold(0i128,|s,(&x,&b)|s.checked_add(x.checked_mul(b)?))?;
        Some((n,self.denominator))
    }
}
fn kernel_gcd(mut a:u128,mut b:u128,work:&mut usize)->Option<u128>{
    while b!=0{kernel_charge(work,1)?;let r=a%b;a=b;b=r;}
    Some(a)
}

/// Solve a nonsingular integer system A*x=b exactly, using bounded
/// fraction-free elimination and row pivoting. Singular, malformed,
/// over-budget or overflowing systems decline without an approximation.
/// The returned solution is independently verified against original A,b.
pub fn solve_exact_linear(a:&[Vec<i128>],b:&[i128],work:&mut usize)->Option<ExactLinearSolution>{
    let n=a.len();
    if n==0||n>MAX_DIM||b.len()!=n||a.iter().any(|r|r.len()!=n){return None;}
    kernel_charge(work,n.checked_mul(n+1)?)?;
    let mut g=a.iter().zip(b).map(|(r,&v)|{
        let mut row=r.clone();row.push(v);row
    }).collect::<Vec<_>>();
    let mut previous=1i128;
    for k in 0..n-1{
        kernel_charge(work,n-k)?;
        let p=(k..n).find(|&i|g[i][k]!=0)?;
        g.swap(k,p);
        let pivot=g[k][k];
        bareiss_step(&mut g,k,previous,work)?;
        previous=pivot;
    }
    let mut denominator=g[n-1][n-1];
    if denominator==0{return None;}
    let mut numerators=vec![0i128;n];
    for i in (0..n).rev(){
        kernel_charge(work,4)?;
        let mut v=g[i][n].checked_mul(denominator)?;
        for j in i+1..n{
            kernel_charge(work,3)?;
            v=v.checked_sub(g[i][j].checked_mul(numerators[j])?)?;
        }
        numerators[i]=kernel_div_exact(v,g[i][i])?;
    }
    let mut gcd=denominator.unsigned_abs();
    for &v in &numerators{gcd=kernel_gcd(gcd,v.unsigned_abs(),work)?;}
    // i128::MIN magnitude is only representable as a negative divisor.
    // Choose the divisor sign so the reduced denominator is positive.
    let divisor=if denominator<0{
        if gcd==(1u128<<127){i128::MIN}else{i128::try_from(gcd).ok()?.checked_neg()?}
    }else{i128::try_from(gcd).ok()?};
    denominator=kernel_div_exact(denominator,divisor)?;
    for v in &mut numerators{*v=kernel_div_exact(*v,divisor)?;}
    if denominator<=0{return None;}
    for (row,&rhs) in a.iter().zip(b){
        kernel_charge(work,2*n+2)?;
        let lhs=row.iter().zip(&numerators).try_fold(0i128,|s,(&x,&y)|s.checked_add(x.checked_mul(y)?))?;
        if lhs!=rhs.checked_mul(denominator)?{return None;}
    }
    Some(ExactLinearSolution{numerators,denominator})
}

/// Bounded sufficient statistics for exact weighted least squares.
/// A row with integer multiplicity w contributes w*x*x^T and w*x*y.
/// Include a constant feature explicitly when fitting an intercept.
/// No input rows are retained; all updates are atomic on failure.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactRegression{
    gram:Vec<Vec<i128>>,
    rhs:Vec<i128>,
    weight:i128,
}
impl ExactRegression{
    pub fn new(features:usize)->Option<Self>{
        if features==0||features>MAX_DIM{return None;}
        Some(Self{gram:vec![vec![0;features];features],rhs:vec![0;features],weight:0})
    }
    pub fn total_weight(&self)->i128{self.weight}
    pub fn feature_count(&self)->usize{self.rhs.len()}
    pub fn observe(&mut self,x:&[i128],y:i128,weight:u64,work:&mut usize)->Option<()>{
        let n=self.feature_count();
        if x.len()!=n{return None;}
        if weight==0{return Some(());}
        kernel_charge(work,4*n*n+5*n+1)?;
        let w=i128::from(weight);
        let mut next=self.clone();
        next.weight=next.weight.checked_add(w)?;
        for i in 0..n{
            let wx=w.checked_mul(x[i])?;
            next.rhs[i]=next.rhs[i].checked_add(wx.checked_mul(y)?)?;
            for j in i..n{
                let v=next.gram[i][j].checked_add(wx.checked_mul(x[j])?)?;
                next.gram[i][j]=v;next.gram[j][i]=v;
            }
        }
        *self=next;Some(())
    }
    /// Combine disjoint partitions using sufficient statistics only.
    pub fn merge(&mut self,other:&Self,work:&mut usize)->Option<()>{
        let n=self.feature_count();
        if n!=other.feature_count(){return None;}
        kernel_charge(work,2*n*n+2*n+1)?;
        let mut next=self.clone();
        next.weight=next.weight.checked_add(other.weight)?;
        for i in 0..n{
            next.rhs[i]=next.rhs[i].checked_add(other.rhs[i])?;
            for j in 0..n{next.gram[i][j]=next.gram[i][j].checked_add(other.gram[i][j])?;}
        }
        *self=next;Some(())
    }
    /// Unique least-squares minimizer if the design has full column
    /// rank. Rank-deficient systems are declined, not pseudoinverted.
    pub fn fit(&self,work:&mut usize)->Option<ExactLinearSolution>{
        if self.weight==0{return None;}
        solve_exact_linear(&self.gram,&self.rhs,work)
    }
}

#[cfg(test)]
mod exact_regression_tests{
    use super::*;
    #[test]
    fn exact_rational_solution_with_row_pivot(){
        let a=vec![vec![0,2],vec![3,4]];
        let x=solve_exact_linear(&a,&[1,5],&mut 1000).unwrap();
        assert_eq!(x.numerators(),&[2,1]);
        assert_eq!(x.denominator(),2);
        assert!(solve_exact_linear(&[vec![1,2],vec![2,4]],&[1,2],&mut 1000).is_none());
        assert!(solve_exact_linear(&a,&[1,5],&mut 0).is_none());
        assert!(solve_exact_linear(&[vec![i128::MAX,0],vec![0,2]],&[1,1],&mut 1000).is_none());
    }
    #[test]
    fn exact_regression_partition_merge_and_fractional_prediction(){
        let mut work=100_000;
        let mut a=ExactRegression::new(2).unwrap();
        let mut b=ExactRegression::new(2).unwrap();
        let mut all=ExactRegression::new(2).unwrap();
        for (x,y) in [(0,0),(1,1),(2,1)]{
            all.observe(&[1,x],y,1,&mut work).unwrap();
            if x==0{a.observe(&[1,x],y,1,&mut work).unwrap();}
            else{b.observe(&[1,x],y,1,&mut work).unwrap();}
        }
        a.merge(&b,&mut work).unwrap();
        assert_eq!(a,all);
        let model=a.fit(&mut work).unwrap();
        assert_eq!(model.numerators(),&[1,3]);
        assert_eq!(model.denominator(),6);
        assert_eq!(model.predict(&[1,4],&mut work),Some((13,6)));
    }
    #[test]
    fn weighted_regression_and_atomic_rejection(){
        let mut work=100_000;
        let mut a=ExactRegression::new(2).unwrap();
        let mut b=ExactRegression::new(2).unwrap();
        a.observe(&[1,2],7,3,&mut work).unwrap();
        for _ in 0..3{b.observe(&[1,2],7,1,&mut work).unwrap();}
        assert_eq!(a,b);
        assert!(a.fit(&mut work).is_none());
        assert!(a.observe(&[1,i128::MAX],7,3,&mut work).is_none());
        assert_eq!(a,b);
        assert!(a.observe(&[1,3],9,1,&mut 0).is_none());
        assert_eq!(a,b);
        a.observe(&[1,3],9,1,&mut work).unwrap();
        let model=a.fit(&mut work).unwrap();
        assert_eq!(model.numerators(),&[3,2]);
        assert_eq!(model.denominator(),1);
    }
}


/// Select a deterministic independent principal basis of a genuine
/// positive semidefinite integer Gram matrix. Symmetric pivoting
/// preserves the correspondence between rows and feature columns.
/// One fraction-free pass, not one solve per candidate feature.
fn gram_feature_basis(gram:&[Vec<i128>],work:&mut usize)->Option<Vec<usize>>{
    let n=gram.len();
    if n==0||n>MAX_DIM||gram.iter().any(|r|r.len()!=n){return None;}
    kernel_charge(work,n.checked_mul(n)?)?;
    for i in 0..n{for j in 0..i{
        if gram[i][j]!=gram[j][i]{return None;}
    }}
    let mut g=gram.to_vec();
    let mut order=(0..n).collect::<Vec<_>>();
    let mut previous=1i128;
    for k in 0..n{
        kernel_charge(work,n-k)?;
        // All remaining diagonal entries of a PSD Schur complement
        // are nonnegative. A zero diagonal cannot hide a nonzero row.
        if (k..n).any(|i|g[i][i]<0){return None;}
        let Some(p)=(k..n).find(|&i|g[i][i]>0)else{
            for i in k..n{for j in k..n{
                kernel_charge(work,1)?;
                if g[i][j]!=0{return None;}
            }}
            order.truncate(k);
            return Some(order);
        };
        if p!=k{
            kernel_charge(work,n+2)?;
            g.swap(k,p);
            for row in &mut g{row.swap(k,p);}
            order.swap(k,p);
        }
        let pivot=g[k][k];
        bareiss_step(&mut g,k,previous,work)?;
        previous=pivot;
    }
    Some(order)
}

/// A deterministic basic least-squares solution: coefficients for
/// omitted features are zero. This is not a minimum-norm solution.
/// Equivalent fitted predictions are guaranteed on the observed
/// feature subspace, not for arbitrary out-of-subspace inputs.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactReducedRegression{
    feature_count:usize,
    basis:Vec<usize>,
    solution:ExactLinearSolution,
}
impl ExactReducedRegression{
    pub fn feature_count(&self)->usize{self.feature_count}
    pub fn rank(&self)->usize{self.basis.len()}
    pub fn basis_features(&self)->&[usize]{&self.basis}
    pub fn solution(&self)->&ExactLinearSolution{&self.solution}
    /// Predict directly from basis feature values in basis_features order.
    pub fn predict_basis(&self,x:&[i128],work:&mut usize)->Option<(i128,i128)>{
        self.solution.predict(x,work)
    }
    /// Predict from a full-width feature row without reconstructing
    /// any discarded feature or allocating a dense coefficient vector.
    pub fn predict(&self,x:&[i128],work:&mut usize)->Option<(i128,i128)>{
        if x.len()!=self.feature_count{return None;}
        kernel_charge(work,self.rank().checked_mul(2)?)?;
        let n=self.basis.iter().zip(self.solution.numerators()).try_fold(0i128,|s,(&i,&b)|{
            s.checked_add(x.get(i)?.checked_mul(b)?)
        })?;
        Some((n,self.solution.denominator()))
    }
}
impl ExactRegression{
    /// Fit over an independent feature basis derived solely from
    /// accumulated sufficient statistics. For nonnegative weights,
    /// rank(G)=rank(sqrt(W)X). A principal independent basis therefore
    /// spans every weighted training feature, including rational
    /// dependencies. Verify ALL original normal equations before
    /// returning the compact basic solution.
    pub fn fit_rank_reduced(&self,work:&mut usize)->Option<ExactReducedRegression>{
        if self.weight==0{return None;}
        let basis=gram_feature_basis(&self.gram,work)?;
        let r=basis.len();
        kernel_charge(work,r.checked_mul(r+1)?)?;
        let solution=if r==0{
            ExactLinearSolution{numerators:Vec::new(),denominator:1}
        }else{
            let a=basis.iter().map(|&i|basis.iter().map(|&j|self.gram[i][j]).collect()).collect::<Vec<Vec<i128>>>();
            let b=basis.iter().map(|&i|self.rhs[i]).collect::<Vec<_>>();
            solve_exact_linear(&a,&b,work)?
        };
        // Full certificate, including every omitted feature equation.
        for (row,&rhs) in self.gram.iter().zip(&self.rhs){
            kernel_charge(work,2*r+2)?;
            let lhs=basis.iter().zip(solution.numerators()).try_fold(0i128,|s,(&j,&v)|{
                s.checked_add(row[j].checked_mul(v)?)
            })?;
            if lhs!=rhs.checked_mul(solution.denominator())?{return None;}
        }
        Some(ExactReducedRegression{feature_count:self.feature_count(),basis,solution})
    }
}

#[cfg(test)]
mod reduced_regression_tests{
    use super::*;
    #[test]
    fn rational_feature_dependencies_reduce_without_replaying_rows(){
        let mut stats=ExactRegression::new(5).unwrap();
        let mut work=100_000;
        for x in -2i128..=2{
            // The fourth feature needs a fractional coefficient
            // relative to the second; the first feature is zero.
            stats.observe(&[0,2*x,1,x,2*x+3],3*x+4,2,&mut work).unwrap();
        }
        assert!(stats.fit(&mut work).is_none());
        let m=stats.fit_rank_reduced(&mut work).unwrap();
        assert_eq!(m.rank(),2);
        assert_eq!(m.basis_features(),&[1,2]);
        assert_eq!(m.solution().numerators(),&[3,8]);
        assert_eq!(m.solution().denominator(),2);
        for x in -3i128..=3{
            assert_eq!(m.predict(&[0,2*x,1,x,2*x+3],&mut work),Some((2*(3*x+4),2)));
            assert_eq!(m.predict_basis(&[2*x,1],&mut work),Some((2*(3*x+4),2)));
        }
        assert!(m.predict_basis(&[1],&mut work).is_none());
        assert!(stats.fit_rank_reduced(&mut 0).is_none());
    }
    #[test]
    fn rank_zero_and_full_rank_models(){
        let mut work=100_000;
        let mut zero=ExactRegression::new(3).unwrap();
        assert!(zero.fit_rank_reduced(&mut work).is_none());
        zero.observe(&[0,0,0],7,1,&mut work).unwrap();
        let m=zero.fit_rank_reduced(&mut work).unwrap();
        assert_eq!(m.rank(),0);
        assert_eq!(m.predict(&[0,0,0],&mut work),Some((0,1)));
        let mut stats=ExactRegression::new(2).unwrap();
        stats.observe(&[1,0],2,1,&mut work).unwrap();
        stats.observe(&[1,1],5,1,&mut work).unwrap();
        let m=stats.fit_rank_reduced(&mut work).unwrap();
        assert_eq!(m.rank(),2);
        assert_eq!(&stats.fit(&mut work).unwrap(),m.solution());
    }
    #[test]
    fn pivot_basis_checks_psd_and_all_normal_equations(){
        let mut work=100_000;
        assert_eq!(gram_feature_basis(&[vec![0,0,0],vec![0,1,1],vec![0,1,1]],&mut work),Some(vec![1]));
        assert!(gram_feature_basis(&[vec![0,1],vec![1,0]],&mut work).is_none());
        let corrupt=ExactRegression{gram:vec![vec![1,1],vec![1,1]],rhs:vec![1,2],weight:1};
        assert!(corrupt.fit_rank_reduced(&mut work).is_none());
    }
}
