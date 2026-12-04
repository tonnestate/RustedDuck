//! Exact bounded integer matrix factorization by unimodular row operations.
//! No division of SQL values and no floating point. Failed arithmetic,
//! work limits or reconstruction leave the original plan untouched.
pub mod adaptive;
pub mod parity;
pub mod compact;
pub mod rank_certificate;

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
/// Evolution counters on the current worker. A related-key candidate
/// is not an exact cache hit; only independently verified successors
/// are counted. Old certificate handles are never modified.
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct MatrixCertificateEvolutionStats{
    pub evolved:u64,
    pub reused_rows:u64,
    pub reconstructed_rows:u64,
    pub appended_directions:u64,
}
std::thread_local!{
    static MATRIX_EVOLUTION:std::cell::Cell<MatrixCertificateEvolutionStats>=
        std::cell::Cell::new(MatrixCertificateEvolutionStats::default());
}
pub fn matrix_certificate_evolution_stats()->MatrixCertificateEvolutionStats{
    MATRIX_EVOLUTION.try_with(|c|c.get()).unwrap_or_default()
}
fn record_matrix_evolution(delta:MatrixCertificateEvolutionStats){
    let _=MATRIX_EVOLUTION.try_with(|c|{
        let mut v=c.get();
        v.evolved=v.evolved.saturating_add(delta.evolved);
        v.reused_rows=v.reused_rows.saturating_add(delta.reused_rows);
        v.reconstructed_rows=v.reconstructed_rows.saturating_add(delta.reconstructed_rows);
        v.appended_directions=v.appended_directions.saturating_add(delta.appended_directions);
        c.set(v);
    });
}

// A retained basis must be triangular in its own pivot order.
// New residual directions vanish at every previous pivot; their
// pivot column need not be larger than the preceding pivot column.
fn certificate_pivots(b:&Matrix,n:usize,work:&mut usize)->Option<Vec<usize>>{
    let mut pivots=Vec::with_capacity(b.len());
    for (i,row) in b.iter().enumerate(){
        if row.len()!=n{return None;}
        kernel_charge(work,n+i)?;
        if pivots.iter().any(|&p|row[p]!=0){return None;}
        pivots.push(row.iter().position(|&x|x!=0)?);
    }
    Some(pivots)
}

// Evolve P=T*B using immutable predecessor rows and basis directions.
// A changed row is reduced against B, with checked exact division.
// An independent residual may extend B. The successor is published
// only after full reconstruction AND a rank certificate for T;
// otherwise a lost direction could inflate the reported true rank.
fn evolve_matrix_certificate(matrix:&[Vec<i128>],key:&CoefficientKey,old:&MatrixCertificate,
    work:&mut usize)->Option<(Matrix,Matrix,MatrixCertificateEvolutionStats)>{
    let m=matrix.len();let n=matrix.first()?.len();
    if key.shape.len()!=2||key.shape[1]!=n||key.shape[0]==0||
        key.values.len()!=key.shape[0].checked_mul(n)?||old.u.len()!=key.shape[0]||
        matrix.iter().any(|row|row.len()!=n){return None;}
    let rank=old.v.len();
    let max_rank=8usize.min(m.min(n).checked_sub(1)?);
    if rank==0||rank>max_rank||old.u.iter().any(|row|row.len()!=rank){return None;}
    kernel_charge(work,rank.checked_mul(n)?)?;
    let mut basis=old.v.clone();
    let mut pivots=certificate_pivots(&basis,n,work)?;
    // Index exact old rows; hashes never authorize reuse.
    let mut rows=std::collections::BTreeMap::<&[i128],usize>::new();
    for (i,row) in key.values.chunks_exact(n).enumerate(){
        kernel_charge(work,n.checked_mul(key.shape[0]+1)?)?;
        rows.insert(row,i);
    }
    let mut matches=Vec::with_capacity(m);
    for row in matrix{
        kernel_charge(work,n.checked_mul(key.shape[0]+1)?)?;
        matches.push(rows.get(row.as_slice()).copied());
    }
    let reused=matches.iter().filter(|v|v.is_some()).count();
    // Require meaningful overlap before attempting an evolution.
    if reused==0||reused*2<m{return None;}
    let mut coefficients=Vec::<Vec<i128>>::with_capacity(m);
    for (row,old_index) in matrix.iter().zip(matches){
        if let Some(i)=old_index{
            kernel_charge(work,basis.len())?;
            let mut t=old.u[i].clone();t.resize(basis.len(),0);
            coefficients.push(t);
            continue;
        }
        kernel_charge(work,n)?;
        let mut residual=row.clone();
        let mut t=Vec::with_capacity(max_rank);
        for (v,&p) in basis.iter().zip(&pivots){
            kernel_charge(work,3*n+2)?;
            let q=kernel_div_exact(residual[p],v[p])?;
            for j in 0..n{residual[j]=residual[j].checked_sub(q.checked_mul(v[j])?)?;}
            t.push(q);
        }
        kernel_charge(work,n)?;
        if let Some(p)=residual.iter().position(|&x|x!=0){
            if basis.len()>=max_rank{return None;}
            // The residual has zero entries at all previous pivots.
            basis.push(residual);pivots.push(p);t.push(1);
        }
        coefficients.push(t);
    }
    let r=basis.len();
    kernel_charge(work,m.checked_mul(r)?.checked_add(r*n)?)?;
    for row in &mut coefficients{row.resize(r,0);}
    // Full reconstruction against the NEW matrix, including reused rows.
    for i in 0..m{for j in 0..n{
        kernel_charge(work,2*r+1)?;
        let value=(0..r).try_fold(0i128,|s,k|s.checked_add(coefficients[i][k].checked_mul(basis[k][j])?))?;
        if value!=matrix[i][j]{return None;}
    }}
    let transpose=(0..r).map(|k|coefficients.iter().map(|row|row[k]).collect::<Vec<_>>()).collect::<Vec<_>>();
    factor_basis_columns(&transpose,work)?;
    let delta=MatrixCertificateEvolutionStats{evolved:1,reused_rows:reused as u64,
        reconstructed_rows:(m-reused) as u64,appended_directions:(r-rank) as u64};
    Some((coefficients,basis,delta))
}

// Reuse the same verified matrix certificates as the ordinary tensor
// path, but enforce the caller's remaining optimizer budget on both
// hits and misses. Only coefficients and shape are dependencies;
// observation weights, target values and other runtime inputs are not.
fn factor_metered_cached(matrix:&[Vec<i128>],work:&mut usize)->Option<(Matrix,Matrix)>{
    let m=matrix.len();let n=matrix.first()?.len();
    if m==0||n==0||m>MAX_DIM||n>MAX_DIM||matrix.iter().any(|r|r.len()!=n){return None;}
    let lookup=m.checked_mul(n)?.checked_add(2)?.checked_mul(MATRIX_CACHE_ENTRIES+1)?;
    kernel_charge(work,lookup)?;
    let key=CoefficientKey{shape:vec![m,n],values:matrix.iter().flatten().copied().collect()};
    if let Some(c)=MATRIX_CERTIFICATES.try_with(|cache|cache.get(&key)).ok().flatten(){
        kernel_charge(work,(m+n).checked_mul(c.v.len())?)?;
        return Some((c.u.clone(),c.v.clone()));
    }
    // Try at most two recent related certificates, reserving most
    // of the budget for ordinary exact factorization on failure.
    let mut evolved=None;
    let mut trial=*work/3;let allowance=trial;
    if kernel_charge(&mut trial,MATRIX_CACHE_ENTRIES).is_some(){
        let candidates=MATRIX_CERTIFICATES.try_with(|cache|cache.candidates()).unwrap_or_default();
        for (prior,certificate) in candidates.into_iter().rev().take(2){
            if prior.shape.get(1)!=Some(&n){continue;}
            if let Some(value)=evolve_matrix_certificate(matrix,&prior,&certificate,&mut trial){
                evolved=Some(value);break;
            }
        }
    }
    *work-=allowance-trial;
    let (u,v)=if let Some((u,v,delta))=evolved{
        record_matrix_evolution(delta);(u,v)
    }else{
        let (u,v,_)=factor_uncached(matrix,m,n,Some(work))?;(u,v)
    };
    let rank=v.len();
    if rank<m.min(n){
        let cells=(m+n).checked_mul(rank)?;
        // Cache insertion is optional. Do not spend unmetered copying
        // or comparison work merely to populate the shared catalog.
        if kernel_charge(work,lookup.checked_add(cells)?).is_some(){
            let weight=certificate_weight(&key,cells,m+rank);
            let _=MATRIX_CERTIFICATES.try_with(|cache|cache.insert(key,MatrixCertificate{u:u.clone(),v:v.clone()},weight));
        }
    }
    Some((u,v))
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

#[derive(Clone,Debug,PartialEq,Eq,PartialOrd,Ord)]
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

#[derive(Clone,Debug,PartialEq,Eq,PartialOrd,Ord)]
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
    // The caller owns membership validation for negative deltas.
    // These are sufficient statistics, not a row-membership index.
    fn apply_observation_delta(&mut self,x:&[i128],y:i128,w:i128,work:&mut usize)->Option<()>{
        let n=self.feature_count();
        if x.len()!=n{return None;}
        if w==0{return Some(());}
        kernel_charge(work,4*n*n+5*n+1)?;
        let weight=self.weight.checked_add(w)?;
        if weight<0{return None;}
        self.weight=weight;
        for i in 0..n{
            let wx=w.checked_mul(x[i])?;
            self.rhs[i]=self.rhs[i].checked_add(wx.checked_mul(y)?)?;
            for j in i..n{
                let v=self.gram[i][j].checked_add(wx.checked_mul(x[j])?)?;
                self.gram[i][j]=v;self.gram[j][i]=v;
            }
        }
        Some(())
    }
    fn valid_delta_state(&self,work:&mut usize)->Option<()>{
        let n=self.feature_count();
        kernel_charge(work,n)?;
        if self.weight<0||(0..n).any(|i|self.gram[i][i]<0){return None;}
        if self.weight==0{
            kernel_charge(work,n*n+n)?;
            if self.rhs.iter().chain(self.gram.iter().flatten()).any(|&v|v!=0){return None;}
        }
        Some(())
    }
    pub fn observe(&mut self,x:&[i128],y:i128,weight:u64,work:&mut usize)->Option<()>{
        if x.len()!=self.feature_count(){return None;}
        if weight==0{return Some(());}
        let mut next=self.clone();
        next.apply_observation_delta(x,y,i128::from(weight),work)?;
        *self=next;Some(())
    }
    /// Retract a known existing observation. The caller must guarantee
    /// that this row and weight belong to the current training relation.
    /// No row history is retained; aggregate checks cannot prove membership.
    /// On any arithmetic, dimension or budget failure, state is unchanged.
    pub fn retract_known(&mut self,x:&[i128],y:i128,weight:u64,work:&mut usize)->Option<()>{
        if x.len()!=self.feature_count(){return None;}
        if weight==0{return Some(());}
        let mut next=self.clone();
        next.apply_observation_delta(x,y,-i128::from(weight),work)?;
        next.valid_delta_state(work)?;
        *self=next;Some(())
    }
    /// Atomically replace a known observation with a new one, including
    /// a possible change in weight. The old row must be supplied by a
    /// trusted snapshot or transaction; this does not validate membership.
    pub fn replace_known(&mut self,old_x:&[i128],old_y:i128,old_weight:u64,
        new_x:&[i128],new_y:i128,new_weight:u64,work:&mut usize)->Option<()>{
        let n=self.feature_count();
        if old_x.len()!=n||new_x.len()!=n{return None;}
        if old_weight==0&&new_weight==0{return Some(());}
        let mut next=self.clone();
        next.apply_observation_delta(old_x,old_y,-i128::from(old_weight),work)?;
        next.valid_delta_state(work)?;
        next.apply_observation_delta(new_x,new_y,i128::from(new_weight),work)?;
        next.valid_delta_state(work)?;
        *self=next;Some(())
    }
    /// Retract a known disjoint subset represented by sufficient
    /// statistics. Subset membership is the caller's responsibility.
    pub fn subtract_known_partition(&mut self,other:&Self,work:&mut usize)->Option<()>{
        let n=self.feature_count();
        if n!=other.feature_count(){return None;}
        kernel_charge(work,2*n*n+2*n+1)?;
        let mut next=self.clone();
        next.weight=next.weight.checked_sub(other.weight)?;
        for i in 0..n{
            next.rhs[i]=next.rhs[i].checked_sub(other.rhs[i])?;
            for j in 0..n{next.gram[i][j]=next.gram[i][j].checked_sub(other.gram[i][j])?;}
        }
        next.valid_delta_state(work)?;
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


// Bound the factor dictionary independently of the latent dimension.
// The existing exact solver remains limited to MAX_DIM.
const MAX_FACTORIZED_FEATURES:usize=4096;

/// Select independent columns of a full-row-rank rectangular matrix.
/// Fraction-free elimination skips dependent columns without building
/// B^T B. The selected square submatrix is later checked by the solver.
fn factor_basis_columns(b:&[Vec<i128>],work:&mut usize)->Option<Vec<usize>>{
    let r=b.len();
    let d=b.first()?.len();
    if r==0||r>MAX_DIM||d<r||d>MAX_FACTORIZED_FEATURES||
        b.iter().any(|row|row.len()!=d){return None;}
    kernel_charge(work,r.checked_mul(d)?)?;
    let mut m=b.to_vec();
    let mut basis=Vec::with_capacity(r);
    let mut previous=1i128;
    for col in 0..d{
        let k=basis.len();
        if k==r{break;}
        kernel_charge(work,r-k)?;
        let Some(p)=(k..r).find(|&i|m[i][col]!=0)else{continue;};
        m.swap(k,p);
        let pivot=m[k][col];
        for i in k+1..r{
            for j in col+1..d{
                kernel_charge(work,6)?;
                let v=m[i][j].checked_mul(pivot)?.checked_sub(m[i][col].checked_mul(m[k][j])?)?;
                m[i][j]=kernel_div_exact(v,previous)?;
            }
            m[i][col]=0;
        }
        basis.push(col);
        previous=pivot;
    }
    if basis.len()!=r{return None;}
    Some(basis)
}

/// Fit X=U*B without materializing X or its d-by-d Gram matrix.
/// B is immutable, integer, and full row rank. The caller supplies
/// rows of U; observe_certified optionally checks a separate X row.
/// No claim is made about an external X that has not been checked.
/// A common B is required across merged partitions.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactFactorizedRegression{
    factors:Vec<Vec<i128>>,
    basis:Vec<usize>,
    latent:ExactRegression,
}
impl ExactFactorizedRegression{
    pub fn new(factors:Vec<Vec<i128>>,work:&mut usize)->Option<Self>{
        let basis=factor_basis_columns(&factors,work)?;
        let latent=ExactRegression::new(factors.len())?;
        Some(Self{factors,basis,latent})
    }
    pub fn feature_count(&self)->usize{self.factors[0].len()}
    pub fn latent_dimension(&self)->usize{self.factors.len()}
    pub fn total_weight(&self)->i128{self.latent.total_weight()}
    /// The logical feature row is defined as u*B.
    pub fn observe(&mut self,u:&[i128],y:i128,weight:u64,work:&mut usize)->Option<()>{
        self.latent.observe(u,y,weight,work)
    }
    /// Independently certify a supplied original feature row before
    /// adding the latent observation. Failure leaves statistics intact.
    pub fn observe_certified(&mut self,u:&[i128],x:&[i128],y:i128,weight:u64,
        work:&mut usize)->Option<()>{
        let r=self.latent_dimension();
        let d=self.feature_count();
        if u.len()!=r||x.len()!=d{return None;}
        kernel_charge(work,d.checked_mul(r.checked_mul(2)?.checked_add(1)?)?)?;
        for (j,&expected) in x.iter().enumerate(){
            let v=self.factors.iter().zip(u).try_fold(0i128,|s,(b,&a)|{
                s.checked_add(b[j].checked_mul(a)?)
            })?;
            if v!=expected{return None;}
        }
        self.observe(u,y,weight,work)
    }
    pub fn merge(&mut self,other:&Self,work:&mut usize)->Option<()>{
        if self.latent_dimension()!=other.latent_dimension()||self.feature_count()!=other.feature_count(){return None;}
        kernel_charge(work,self.latent_dimension().checked_mul(self.feature_count())?)?;
        if self.factors!=other.factors{return None;}
        self.latent.merge(&other.latent,work)
    }
    /// Retract a known latent row, with the same membership contract
    /// as ExactRegression::retract_known. B is unchanged.
    pub fn retract_known(&mut self,u:&[i128],y:i128,weight:u64,work:&mut usize)->Option<()>{
        self.latent.retract_known(u,y,weight,work)
    }
    /// Replace a known latent observation without reconstructing X.
    pub fn replace_known(&mut self,old_u:&[i128],old_y:i128,old_weight:u64,
        new_u:&[i128],new_y:i128,new_weight:u64,work:&mut usize)->Option<()>{
        self.latent.replace_known(old_u,old_y,old_weight,new_u,new_y,new_weight,work)
    }
    /// Retract a known partition with exactly the same factor basis.
    pub fn subtract_known_partition(&mut self,other:&Self,work:&mut usize)->Option<()>{
        if self.latent_dimension()!=other.latent_dimension()||self.feature_count()!=other.feature_count(){return None;}
        kernel_charge(work,self.latent_dimension().checked_mul(self.feature_count())?)?;
        if self.factors!=other.factors{return None;}
        self.latent.subtract_known_partition(&other.latent,work)
    }
    /// Since B has full row rank, col(U*B)=col(U). Fit the latent
    /// problem and map its basic solution back through independent
    /// columns of B. The returned original-space model is a basic
    /// least-squares solution, not the minimum-norm solution.
    pub fn fit(&self,work:&mut usize)->Option<ExactFactorizedModel>{
        let latent=self.latent.fit_rank_reduced(work)?;
        let r=self.latent_dimension();
        kernel_charge(work,r.checked_mul(r+3)?)?;
        let mut gamma=vec![0i128;r];
        for (&i,&v) in latent.basis_features().iter().zip(latent.solution().numerators()){
            gamma[i]=v;
        }
        let a=self.factors.iter().map(|row|{
            self.basis.iter().map(|&i|row[i]).collect::<Vec<_>>()
        }).collect::<Vec<_>>();
        let mut original=solve_exact_linear(&a,&gamma,work)?;
        // Cancel before multiplying denominators to reduce overflow.
        let mut common=latent.solution().denominator() as u128;
        for &v in &original.numerators{common=kernel_gcd(common,v.unsigned_abs(),work)?;}
        let common=i128::try_from(common).ok()?;
        for v in &mut original.numerators{*v=kernel_div_exact(*v,common)?;}
        original.denominator=original.denominator.checked_mul(
            kernel_div_exact(latent.solution().denominator(),common)?)?;
        Some(ExactFactorizedModel{latent,original:ExactReducedRegression{
            feature_count:self.feature_count(),basis:self.basis.clone(),solution:original,
        }})
    }
}

/// Both representations give identical predictions on x=u*B.
/// The original-space coefficients need not be unique. For unrelated
/// feature inputs, no equivalence to the latent representation is claimed.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactFactorizedModel{
    latent:ExactReducedRegression,
    original:ExactReducedRegression,
}
impl ExactFactorizedModel{
    pub fn latent_model(&self)->&ExactReducedRegression{&self.latent}
    pub fn original_model(&self)->&ExactReducedRegression{&self.original}
    pub fn predict_latent(&self,u:&[i128],work:&mut usize)->Option<(i128,i128)>{
        self.latent.predict(u,work)
    }
    pub fn predict(&self,x:&[i128],work:&mut usize)->Option<(i128,i128)>{
        self.original.predict(x,work)
    }
}

#[cfg(test)]
mod factorized_learning_tests{
    use super::*;
    #[test]
    fn exact_factorized_training_matches_dense_and_certified_merge(){
        let b=vec![vec![2,0,1,2],vec![0,1,3,1]];
        let mut work=100_000;
        let mut a=ExactFactorizedRegression::new(b.clone(),&mut work).unwrap();
        let mut part=ExactFactorizedRegression::new(b.clone(),&mut work).unwrap();
        let mut dense=ExactRegression::new(4).unwrap();
        for x in -2i128..=2{
            let u=[x,1];let row=[2*x,1,x+3,2*x+1];let y=3*x+4;
            if x<0{a.observe_certified(&u,&row,y,2,&mut work).unwrap();}
            else{part.observe(&u,y,2,&mut work).unwrap();}
            dense.observe(&row,y,2,&mut work).unwrap();
        }
        a.merge(&part,&mut work).unwrap();
        assert_eq!(a.total_weight(),10);
        let model=a.fit(&mut work).unwrap();
        let reference=dense.fit_rank_reduced(&mut work).unwrap();
        assert_eq!(model.original_model(),&reference);
        assert_eq!(model.original_model().solution().numerators(),&[3,8]);
        assert_eq!(model.original_model().solution().denominator(),2);
        for x in -3i128..=3{
            let (n,d)=model.predict_latent(&[x,1],&mut work).unwrap();
            let (p,q)=model.predict(&[2*x,1,x+3,2*x+1],&mut work).unwrap();
            assert_eq!(n*q,p*d);
        }
        let saved=a.clone();
        assert!(a.observe_certified(&[1,1],&[2,1,5,3],0,1,&mut work).is_none());
        assert_eq!(a,saved);
        let other=ExactFactorizedRegression::new(vec![vec![1,0,1,2],vec![0,1,3,1]],&mut work).unwrap();
        assert!(a.merge(&other,&mut work).is_none());
        assert_eq!(a,saved);
    }
    #[test]
    fn factorized_wide_features_and_rank_deficient_latent_data(){
        let mut work=1_000_000;
        let b=vec![(0..128).map(|j|if j==0{0}else{j as i128}).collect(),
            (0..128).map(|j|if j==0{0}else{1}).collect()];
        let mut stats=ExactFactorizedRegression::new(b,&mut work).unwrap();
        assert_eq!(stats.feature_count(),128);
        assert_eq!(stats.latent_dimension(),2);
        for x in 1i128..=3{stats.observe(&[x,2*x],5*x,1,&mut work).unwrap();}
        let m=stats.fit(&mut work).unwrap();
        assert_eq!(m.latent_model().rank(),1);
        assert_eq!(m.original_model().basis_features(),&[1,2]);
        let row=(0..128).map(|j|if j==0{0}else{3*j as i128+6}).collect::<Vec<_>>();
        let (p,q)=m.predict(&row,&mut work).unwrap();
        assert_eq!(p,15*q);
        assert!(ExactFactorizedRegression::new(vec![vec![1,2],vec![2,4]],&mut work).is_none());
        assert!(ExactFactorizedRegression::new(vec![vec![1,2]],&mut 0).is_none());
    }
}


#[cfg(test)]
mod incremental_regression_tests{
    use super::*;
    #[test]
    fn delta_updates_equal_complete_rebuild_and_change_rank(){
        let mut work=100_000;
        let mut a=ExactRegression::new(3).unwrap();
        for (x,y,w) in [([1,0,0],2,2),([1,1,0],5,1),([1,0,1],9,1)]{
            a.observe(&x,y,w,&mut work).unwrap();
        }
        assert_eq!(a.fit_rank_reduced(&mut work).unwrap().rank(),3);
        a.retract_known(&[1,0,1],9,1,&mut work).unwrap();
        a.replace_known(&[1,1,0],5,1,&[1,2,0],8,3,&mut work).unwrap();
        let mut fresh=ExactRegression::new(3).unwrap();
        fresh.observe(&[1,0,0],2,2,&mut work).unwrap();
        fresh.observe(&[1,2,0],8,3,&mut work).unwrap();
        assert_eq!(a,fresh);
        let model=a.fit_rank_reduced(&mut work).unwrap();
        assert_eq!(model.rank(),2);
        assert_eq!(model.predict(&[1,3,0],&mut work),Some((11,1)));
        assert_eq!(model,fresh.fit_rank_reduced(&mut work).unwrap());
    }
    #[test]
    fn delta_failure_is_atomic_and_empty_partition_resets(){
        let mut work=100_000;
        let mut a=ExactRegression::new(2).unwrap();
        a.observe(&[1,2],7,2,&mut work).unwrap();
        let original=a.clone();
        assert!(a.retract_known(&[1,2],7,3,&mut work).is_none());
        assert_eq!(a,original);
        assert!(a.retract_known(&[1,3],7,2,&mut work).is_none());
        assert_eq!(a,original);
        assert!(a.replace_known(&[1,2],7,2,&[1,i128::MAX],7,1,&mut work).is_none());
        assert_eq!(a,original);
        assert!(a.replace_known(&[1,2],7,2,&[1,3],9,1,&mut 40).is_none());
        assert_eq!(a,original);
        a.subtract_known_partition(&original,&mut work).unwrap();
        assert_eq!(a,ExactRegression::new(2).unwrap());
        assert!(a.fit_rank_reduced(&mut work).is_none());
    }
    #[test]
    fn factorized_delta_and_partition_match_rebuild(){
        let mut work=100_000;
        let b=vec![vec![2,0,1,2],vec![0,1,3,1]];
        let mut a=ExactFactorizedRegression::new(b.clone(),&mut work).unwrap();
        let mut part=ExactFactorizedRegression::new(b.clone(),&mut work).unwrap();
        part.observe(&[2,1],10,3,&mut work).unwrap();
        a.observe(&[0,1],4,1,&mut work).unwrap();
        a.observe(&[1,1],7,2,&mut work).unwrap();
        a.merge(&part,&mut work).unwrap();
        a.replace_known(&[1,1],7,2,&[3,1],13,4,&mut work).unwrap();
        a.subtract_known_partition(&part,&mut work).unwrap();
        let mut fresh=ExactFactorizedRegression::new(b,&mut work).unwrap();
        fresh.observe(&[0,1],4,1,&mut work).unwrap();
        fresh.observe(&[3,1],13,4,&mut work).unwrap();
        assert_eq!(a,fresh);
        assert_eq!(a.fit(&mut work),fresh.fit(&mut work));
        a.retract_known(&[3,1],13,4,&mut work).unwrap();
        assert_eq!(a.fit(&mut work).unwrap().latent_model().rank(),1);
    }
}


// A checked integer numerator matrix over one positive denominator.
// The inverse is private: it can only originate from a verified
// rebuild or an exact Sherman-Morrison update of that invariant.
#[derive(Clone,Debug,PartialEq,Eq)]
struct ExactGramInverse{
    numerator:Vec<Vec<i128>>,
    denominator:i128,
}
// Separate typed artifact namespace, same exact-key infrastructure.
// The inverse depends on G only, not X^T y or observation count.
// Changed coefficients cannot hit a stale certificate. Immutable
// handles may survive eviction, but only their original key authorizes
// reuse. This catalog is worker-local, not a persisted SQL object.
const GRAM_CACHE_ENTRIES:usize=4;
const GRAM_CACHE_WEIGHT:usize=256*1024;
std::thread_local!{
    static GRAM_CERTIFICATES:ExecutionCache<CoefficientKey,ExactGramInverse,GRAM_CACHE_ENTRIES,GRAM_CACHE_WEIGHT>=ExecutionCache::default();
}
pub fn gram_certificate_cache_stats()->ExecutionCacheStats{
    GRAM_CERTIFICATES.try_with(|c|c.stats()).unwrap_or_default()
}
fn gram_key(gram:&[Vec<i128>],work:&mut usize)->Option<CoefficientKey>{
    let n=gram.len();
    if n==0||n>MAX_DIM||gram.iter().any(|row|row.len()!=n){return None;}
    kernel_charge(work,(n*n+2)*(GRAM_CACHE_ENTRIES+1))?;
    Some(CoefficientKey{shape:vec![n,n],values:gram.iter().flatten().copied().collect()})
}
fn cached_gram_inverse(key:&CoefficientKey,work:&mut usize)->Option<ExactGramInverse>{
    let v=GRAM_CERTIFICATES.try_with(|c|c.get(key)).ok().flatten()?;
    let n=v.numerator.len();
    kernel_charge(work,n*n+1)?;
    Some(v.as_ref().clone())
}
fn remember_gram_inverse(key:CoefficientKey,inverse:&ExactGramInverse,work:&mut usize){
    let n=inverse.numerator.len();
    if kernel_charge(work,(n*n+2)*(GRAM_CACHE_ENTRIES+1)+n*n+1).is_none(){return;}
    let weight=certificate_weight(&key,n*n+1,n+1);
    let _=GRAM_CERTIFICATES.try_with(|c|c.insert(key,inverse.clone(),weight));
}
fn common_gcd<'a>(values:impl Iterator<Item=&'a i128>,denominator:i128,
    work:&mut usize)->Option<i128>{
    if denominator<=0{return None;}
    let mut gcd=denominator as u128;
    for v in values{gcd=kernel_gcd(gcd,v.unsigned_abs(),work)?;}
    i128::try_from(gcd).ok()
}
impl ExactGramInverse{
    fn rebuild(gram:&[Vec<i128>],work:&mut usize)->Option<Self>{
        let n=gram.len();
        if n==0||n>MAX_DIM||gram.iter().any(|r|r.len()!=n){return None;}
        kernel_charge(work,2*n*n)?;
        let mut g=gram.to_vec();
        for (i,row) in g.iter_mut().enumerate(){
            row.extend((0..n).map(|j|if i==j{1i128}else{0}));
        }
        let mut previous=1i128;
        for k in 0..n-1{
            let pivot=g[k][k];
            if pivot<=0{return None;}
            bareiss_step(&mut g,k,previous,work)?;
            previous=pivot;
        }
        let mut denominator=g[n-1][n-1];
        if denominator<=0{return None;}
        let mut numerator=vec![vec![0i128;n];n];
        for i in (0..n).rev(){
            if g[i][i]<=0{return None;}
            for j in 0..n{
                kernel_charge(work,3)?;
                let mut v=g[i][n+j].checked_mul(denominator)?;
                for k in i+1..n{
                    kernel_charge(work,3)?;
                    v=v.checked_sub(g[i][k].checked_mul(numerator[k][j])?)?;
                }
                numerator[i][j]=kernel_div_exact(v,g[i][i])?;
            }
        }
        let divisor=common_gcd(numerator.iter().flatten(),denominator,work)?;
        denominator=kernel_div_exact(denominator,divisor)?;
        for v in numerator.iter_mut().flatten(){*v=kernel_div_exact(*v,divisor)?;}
        // Independent, full inverse certificate, paid only on rebuild.
        for i in 0..n{for j in 0..n{
            kernel_charge(work,2*n+2)?;
            if numerator[i][j]!=numerator[j][i]{return None;}
            let v=(0..n).try_fold(0i128,|s,k|s.checked_add(gram[i][k].checked_mul(numerator[k][j])?))?;
            if v!=if i==j{denominator}else{0}{return None;}
        }}
        Some(Self{numerator,denominator})
    }
    // For G^-1=N/D, v=N*x and t=D+w*x^T*v:
    // G'^-1=(N*t-w*v*v^T)/(D*t).
    // For a genuine Gram update t>0 exactly when full rank survives.
    // The verified old inverse and the exact identity are the new
    // inverse certificate; the model is also checked independently.
    fn update(&self,x:&[i128],w:i128,work:&mut usize)->Option<Self>{
        let n=self.numerator.len();
        if x.len()!=n{return None;}
        kernel_charge(work,8*n*n+5*n+4)?;
        if w==0{return Some(self.clone());}
        let v=self.numerator.iter().map(|row|{
            row.iter().zip(x).try_fold(0i128,|s,(&a,&b)|s.checked_add(a.checked_mul(b)?))
        }).collect::<Option<Vec<_>>>()?;
        let q=x.iter().zip(&v).try_fold(0i128,|s,(&a,&b)|s.checked_add(a.checked_mul(b)?))?;
        let t=self.denominator.checked_add(w.checked_mul(q)?)?;
        if t<=0{return None;}
        let mut denominator=self.denominator.checked_mul(t)?;
        let mut numerator=vec![vec![0i128;n];n];
        for i in 0..n{
            let a=w.checked_mul(v[i])?;
            for j in i..n{
                let z=self.numerator[i][j].checked_mul(t)?.checked_sub(a.checked_mul(v[j])?)?;
                numerator[i][j]=z;numerator[j][i]=z;
            }
        }
        let divisor=common_gcd(numerator.iter().flatten(),denominator,work)?;
        denominator=kernel_div_exact(denominator,divisor)?;
        for v in numerator.iter_mut().flatten(){*v=kernel_div_exact(*v,divisor)?;}
        Some(Self{numerator,denominator})
    }
    // G'=G+U*C*U^T, G^-1=N/D. With V=N*U and
    // M=D*I+C*U^T*V, solve M*S=C on the small subspace.
    // C may be singular, indefinite or nondiagonal: only M needs
    // to be invertible. This avoids forming C^-1.
    fn update_batch(&self,dirs:&[(&[i128],i128)],work:&mut usize)->Option<Self>{
        let n=self.numerator.len();let k=dirs.len();
        if k==0{return Some(self.clone());}
        if k==1{return self.update(dirs[0].0,dirs[0].1,work);}
        if k>8||k>n/2||dirs.iter().any(|(x,w)|x.len()!=n||*w==0){return None;}
        kernel_charge(work,k*k)?;
        let mut core=vec![vec![0i128;k];k];
        for i in 0..k{core[i][i]=dirs[i].1;}
        let axes=dirs.iter().map(|(x,_)|*x).collect::<Vec<_>>();
        self.update_subspace(&axes,&core,work)
    }
    fn update_subspace(&self,axes:&[&[i128]],core:&[Vec<i128>],work:&mut usize)->Option<Self>{
        let n=self.numerator.len();let k=axes.len();
        if k==0{return Some(self.clone());}
        if k>8||k>n/2||axes.iter().any(|x|x.len()!=n)||core.len()!=k||
            core.iter().any(|row|row.len()!=k){return None;}
        if k==1{return self.update(axes[0],core[0][0],work);}
        kernel_charge(work,woodbury_work(n,k)?)?;
        for i in 0..k{for j in 0..i{if core[i][j]!=core[j][i]{return None;}}}
        let mut v=vec![vec![0i128;k];n];
        for i in 0..n{for j in 0..k{
            v[i][j]=self.numerator[i].iter().zip(axes[j])
                .try_fold(0i128,|s,(&a,&b)|s.checked_add(a.checked_mul(b)?))?;
        }}
        let mut h=vec![vec![0i128;k];k];
        for i in 0..k{for j in 0..k{
            h[i][j]=axes[i].iter().enumerate().try_fold(0i128,|s,(l,&x)|{
                s.checked_add(x.checked_mul(v[l][j])?)
            })?;
        }}
        let mut m=vec![vec![0i128;k];k];
        for i in 0..k{for j in 0..k{
            let z=(0..k).try_fold(0i128,|s,l|s.checked_add(core[i][l].checked_mul(h[l][j])?))?;
            m[i][j]=if i==j{z.checked_add(self.denominator)?}else{z};
        }}
        let (s,den)=solve_multiple_exact(&m,core,work)?;
        let mut vs=vec![vec![0i128;k];n];
        for i in 0..n{for j in 0..k{
            vs[i][j]=(0..k).try_fold(0i128,|z,l|z.checked_add(v[i][l].checked_mul(s[l][j])?))?;
        }}
        let mut numerator=vec![vec![0i128;n];n];
        for i in 0..n{for j in i..n{
            let z=vs[i].iter().zip(&v[j]).try_fold(0i128,|a,(&b,&c)|a.checked_add(b.checked_mul(c)?))?;
            let a=self.numerator[i][j].checked_mul(den)?.checked_sub(z)?;
            if i==j&&a<=0{return None;}
            numerator[i][j]=a;numerator[j][i]=a;
        }}
        let mut denominator=self.denominator.checked_mul(den)?;
        let gcd=common_gcd(numerator.iter().flatten(),denominator,work)?;
        denominator=kernel_div_exact(denominator,gcd)?;
        for v in numerator.iter_mut().flatten(){*v=kernel_div_exact(*v,gcd)?;}
        Some(Self{numerator,denominator})
    }
    fn update_reduced_batch(&self,dirs:&[(&[i128],i128)],work:&mut usize)->Option<Self>{
        let n=self.numerator.len();let k=dirs.len();
        if k<3||k>MAX_DIM{return self.update_batch(dirs,work);}
        let direct=k<=8&&k<=n/2;
        let mut trial=*work/3;
        let budget=trial;
        let candidate=reduced_delta_core(dirs,n,&mut trial);
        let spent=budget-trial;
        *work-=spent;
        if let Some((basis,core))=candidate{
            let rank=basis.len();
            // Count factorization and core construction in the trial.
            // Compare structural work proxies, not measured latency.
            let profitable=!direct||spent.checked_add(woodbury_work(n,rank)?)?<woodbury_work(n,k)?;
            if profitable{
                let axes=basis.iter().map(Vec::as_slice).collect::<Vec<_>>();
                let mut trial=*work/2;let budget=trial;
                let result=self.update_subspace(&axes,&core,&mut trial);
                *work-=budget-trial;
                if result.is_some(){return result;}
            }
        }
        self.update_batch(dirs,work)
    }
    fn model(&self,stats:&ExactRegression,work:&mut usize)->Option<ExactReducedRegression>{
        let n=stats.feature_count();
        if self.numerator.len()!=n||stats.weight==0{return None;}
        kernel_charge(work,4*n*n+4*n)?;
        let mut numerators=self.numerator.iter().map(|row|{
            row.iter().zip(&stats.rhs).try_fold(0i128,|s,(&a,&b)|s.checked_add(a.checked_mul(b)?))
        }).collect::<Option<Vec<_>>>()?;
        let mut denominator=self.denominator;
        let divisor=common_gcd(numerators.iter(),denominator,work)?;
        denominator=kernel_div_exact(denominator,divisor)?;
        for v in &mut numerators{*v=kernel_div_exact(*v,divisor)?;}
        for (row,&rhs) in stats.gram.iter().zip(&stats.rhs){
            let lhs=row.iter().zip(&numerators).try_fold(0i128,|s,(&a,&b)|s.checked_add(a.checked_mul(b)?))?;
            if lhs!=rhs.checked_mul(denominator)?{return None;}
        }
        Some(ExactReducedRegression{feature_count:n,basis:(0..n).collect(),
            solution:ExactLinearSolution{numerators,denominator}})
    }
}

// Structural estimate of the common Woodbury kernel, with dense
// core multiplication included. All actual solver work is metered too.
fn woodbury_work(n:usize,k:usize)->Option<usize>{
    if k==0{return Some(0);}
    if k==1{return n.checked_mul(n)?.checked_mul(8)?.checked_add(5*n+4);}
    n.checked_mul(n)?.checked_mul(k)?.checked_mul(4)?
        .checked_add(n.checked_mul(k)?.checked_mul(k)?.checked_mul(6)?)?
        .checked_add(k.checked_mul(k)?.checked_mul(k)?.checked_mul(2)?)?
        .checked_add(k.checked_mul(k)?.checked_mul(4)?)
}

// Rows of P are the distinct primitive delta directions. The
// independently certified integer factorization P=T*B yields
// P^T diag(w) P = B^T (T^T diag(w) T) B. No n-by-n delta is built.
fn reduced_delta_core(dirs:&[(&[i128],i128)],n:usize,work:&mut usize)
    ->Option<(Vec<Vec<i128>>,Vec<Vec<i128>>)>{
    let k=dirs.len();
    if k<3||k>MAX_DIM||n==0||n>MAX_DIM||
        dirs.iter().any(|(x,w)|x.len()!=n||*w==0){return None;}
    kernel_charge(work,k.checked_mul(n)?)?;
    let p=dirs.iter().map(|(x,_)|x.to_vec()).collect::<Vec<_>>();
    let (t,b)=factor_metered_cached(&p,work)?;
    let rank=b.len();
    if rank==0||rank>=k||rank>8||rank>n/2{return None;}
    kernel_charge(work,k.checked_mul(rank)?.checked_mul(rank)?.checked_mul(4)?)?;
    let mut core=vec![vec![0i128;rank];rank];
    for (row,&(_,w)) in t.iter().zip(dirs){
        for i in 0..rank{
            let v=w.checked_mul(row[i])?;
            for j in i..rank{
                let z=core[i][j].checked_add(v.checked_mul(row[j])?)?;
                core[i][j]=z;core[j][i]=z;
            }
        }
    }
    Some((b,core))
}

// Multi-RHS Bareiss solve with a shared denominator and a complete
// integer certificate. Shared by bounded Woodbury and multi-target fits.
fn solve_multiple_exact(a:&[Vec<i128>],b:&[Vec<i128>],work:&mut usize)->Option<(Vec<Vec<i128>>,i128)>{
    let n=a.len();let p=b.first()?.len();
    if n==0||n>MAX_DIM||p==0||p>MAX_MULTI_TARGETS||b.len()!=n||
        a.iter().any(|r|r.len()!=n)||b.iter().any(|r|r.len()!=p){return None;}
    kernel_charge(work,n*(n+p))?;
    let mut g=a.iter().zip(b).map(|(a,b)|{
        let mut row=a.clone();row.extend_from_slice(b);row
    }).collect::<Vec<_>>();
    let mut previous=1i128;
    for k in 0..n-1{
        kernel_charge(work,n-k)?;
        let i=(k..n).find(|&i|g[i][k]!=0)?;
        g.swap(k,i);
        let pivot=g[k][k];bareiss_step(&mut g,k,previous,work)?;previous=pivot;
    }
    let mut denominator=g[n-1][n-1];
    if denominator==0{return None;}
    let mut x=vec![vec![0i128;p];n];
    for i in (0..n).rev(){for j in 0..p{
        kernel_charge(work,4)?;
        let mut v=g[i][n+j].checked_mul(denominator)?;
        for k in i+1..n{
            kernel_charge(work,3)?;
            v=v.checked_sub(g[i][k].checked_mul(x[k][j])?)?;
        }
        x[i][j]=kernel_div_exact(v,g[i][i])?;
    }}
    if denominator<0{
        denominator=denominator.checked_neg()?;
        for v in x.iter_mut().flatten(){*v=v.checked_neg()?;}
    }
    let gcd=common_gcd(x.iter().flatten(),denominator,work)?;
    denominator=kernel_div_exact(denominator,gcd)?;
    for v in x.iter_mut().flatten(){*v=kernel_div_exact(*v,gcd)?;}
    for i in 0..n{for j in 0..p{
        kernel_charge(work,2*n+2)?;
        let z=(0..n).try_fold(0i128,|s,k|s.checked_add(a[i][k].checked_mul(x[k][j])?))?;
        if z!=b[i][j].checked_mul(denominator)?{return None;}
    }}
    Some((x,denominator))
}

// Structural delta quotient: x=s*p, with canonical primitive p.
// Sum w*s^2 for the Gram update and w*s*y for the target update.
// The two channels stay independent even if the Gram delta cancels.
type DeltaDirections=std::collections::BTreeMap<Vec<i128>,(i128,i128)>;
fn compressed_deltas(deltas:&[(&[i128],i128,i128)],n:usize,work:&mut usize)
    ->Option<(i128,DeltaDirections)>{
    let mut weight=0i128;
    let mut directions=DeltaDirections::new();
    for &(x,y,w) in deltas{
        kernel_charge(work,4*n+8)?;
        if x.len()!=n{return None;}
        if w==0{continue;}
        weight=weight.checked_add(w)?;
        let mut gcd=0u128;
        for &v in x{gcd=kernel_gcd(gcd,v.unsigned_abs(),work)?;}
        if gcd==0{continue;}
        let mut scale=i128::try_from(gcd).ok()?;
        if *x.iter().find(|&&v|v!=0)?<0{scale=scale.checked_neg()?;}
        let p=x.iter().map(|&v|kernel_div_exact(v,scale)).collect::<Option<Vec<_>>>()?;
        let ws=w.checked_mul(scale)?;
        let gram=ws.checked_mul(scale)?;
        let target=ws.checked_mul(y)?;
        if !directions.contains_key(&p)&&directions.len()>=256{return None;}
        let pair=directions.entry(p).or_default();
        pair.0=pair.0.checked_add(gram)?;
        pair.1=pair.1.checked_add(target)?;
    }
    directions.retain(|_,v|*v!=(0,0));
    Some((weight,directions))
}
fn apply_compressed_stats(stats:&ExactRegression,weight:i128,dirs:&DeltaDirections,work:&mut usize)
    ->Option<ExactRegression>{
    let n=stats.feature_count();
    kernel_charge(work,n*n+n+1)?;
    let mut next=stats.clone();
    next.weight=next.weight.checked_add(weight)?;
    if next.weight<0{return None;}
    for (p,&(w,y)) in dirs{
        kernel_charge(work,4*n*n+4*n)?;
        for i in 0..n{
            next.rhs[i]=next.rhs[i].checked_add(p[i].checked_mul(y)?)?;
            let wx=w.checked_mul(p[i])?;
            for j in i..n{
                let z=next.gram[i][j].checked_add(wx.checked_mul(p[j])?)?;
                next.gram[i][j]=z;next.gram[j][i]=z;
            }
        }
    }
    next.valid_delta_state(work)?;
    Some(next)
}
/// Indicates whether the cached full-rank inverse was updated or
/// a fresh rank-reduced model was computed.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum ExactModelUpdate{Unchanged,RankOne,Rebuilt,Batch}

/// Owns the statistics and their matching model, so callers cannot
/// accidentally pair a cached inverse with unrelated observations.
/// Retractions require trusted row membership, just as ExactRegression.
/// A failed update does not publish partially updated state.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactIncrementalRegression{
    stats:ExactRegression,
    model:Option<ExactReducedRegression>,
    inverse:Option<ExactGramInverse>,
}
impl ExactIncrementalRegression{
    pub fn from_statistics(stats:ExactRegression,work:&mut usize)->Option<Self>{
        // Cache probing is optional and bounded, with a reserved
        // fallback budget. Every hit must still certify the NEW rhs.
        let mut trial=*work/4;let budget=trial;
        let key=if stats.weight>0{gram_key(&stats.gram,&mut trial)}else{None};
        let candidate=key.as_ref().and_then(|key|{
            let inverse=cached_gram_inverse(key,&mut trial)?;
            let model=inverse.model(&stats,&mut trial)?;
            Some((inverse,model))
        });
        *work-=budget-trial;
        if let Some((inverse,model))=candidate{
            return Some(Self{stats,model:Some(model),inverse:Some(inverse)});
        }
        let model=if stats.weight==0{None}else{Some(stats.fit_rank_reduced(work)?)};
        let inverse=if model.as_ref().is_some_and(|m|m.rank()==stats.feature_count()){
            let mut trial=*work/2;let budget=trial;
            let v=ExactGramInverse::rebuild(&stats.gram,&mut trial);
            if let (Some(key),Some(inverse))=(key,v.as_ref()){
                remember_gram_inverse(key,inverse,&mut trial);
            }
            *work-=budget-trial;v
        }else{None};
        Some(Self{stats,model,inverse})
    }
    pub fn statistics(&self)->&ExactRegression{&self.stats}
    pub fn model(&self)->Option<&ExactReducedRegression>{self.model.as_ref()}
    pub fn has_cached_inverse(&self)->bool{self.inverse.is_some()}
    fn apply(&mut self,deltas:&[(&[i128],i128,i128)],work:&mut usize)->Option<ExactModelUpdate>{
        if deltas.iter().any(|(x,_,_)|x.len()!=self.stats.feature_count()){return None;}
        if deltas.iter().all(|(_,_,w)|*w==0){return Some(ExactModelUpdate::Unchanged);}
        let mut stats=self.stats.clone();
        for &(x,y,w) in deltas{
            stats.apply_observation_delta(x,y,w,work)?;
            stats.valid_delta_state(work)?;
        }
        if stats.weight!=0{
            if let Some(inverse)=&self.inverse{
                // Preserve budget for exact rebuild after a declined
                // rank-one trial (rank change, overflow, or no certificate).
                let mut trial=*work/2;let budget=trial;
                let candidate=(||{
                    let mut inverse=inverse.clone();
                    for &(x,_,w) in deltas{inverse=inverse.update(x,w,&mut trial)?;}
                    let model=inverse.model(&stats,&mut trial)?;
                    Some((inverse,model))
                })();
                *work-=budget-trial;
                if let Some((inverse,model))=candidate{
                    *self=Self{stats,model:Some(model),inverse:Some(inverse)};
                    return Some(ExactModelUpdate::RankOne);
                }
            }
        }
        let next=Self::from_statistics(stats,work)?;
        *self=next;Some(ExactModelUpdate::Rebuilt)
    }
    /// Atomic batch of known signed observation deltas. Negative
    /// weights must refer to existing multiplicities; the caller owns
    /// transaction/membership validation. All weights have u64 magnitude.
    /// Exact structural compression precedes a bounded Woodbury trial.
    pub fn apply_batch_known(&mut self,deltas:&[(&[i128],i128,i128)],work:&mut usize)
        ->Option<ExactModelUpdate>{
        let n=self.stats.feature_count();
        kernel_charge(work,deltas.len())?;
        if deltas.iter().any(|(x,_,w)|x.len()!=n||w.unsigned_abs()>u64::MAX as u128){return None;}
        if deltas.iter().all(|(_,_,w)|*w==0){return Some(ExactModelUpdate::Unchanged);}
        if deltas.len()<2{return self.apply(deltas,work);}
        let mut trial=*work/2;let budget=trial;
        let grouped=compressed_deltas(deltas,n,&mut trial)
            .and_then(|(w,d)|{
                let stats=apply_compressed_stats(&self.stats,w,&d,&mut trial)?;
                Some((stats,d))
            });
        *work-=budget-trial;
        let Some((stats,dirs))=grouped else{return self.apply(deltas,work);};
        if stats==self.stats{return Some(ExactModelUpdate::Unchanged);}
        if stats.weight!=0{
            if let Some(old)=&self.inverse{
                let active=dirs.iter().filter(|(_,v)|v.0!=0)
                    .map(|(p,v)|(p.as_slice(),v.0)).collect::<Vec<_>>();
                let mut trial=*work/2;let budget=trial;
                let candidate=(||{
                    let inverse=old.update_reduced_batch(&active,&mut trial)?;
                    let model=inverse.model(&stats,&mut trial)?;
                    Some((inverse,model))
                })();
                *work-=budget-trial;
                if let Some((inverse,model))=candidate{
                    *self=Self{stats,model:Some(model),inverse:Some(inverse)};
                    return Some(ExactModelUpdate::Batch);
                }
            }
        }
        let next=Self::from_statistics(stats,work)?;
        *self=next;Some(ExactModelUpdate::Rebuilt)
    }
    pub fn observe(&mut self,x:&[i128],y:i128,weight:u64,work:&mut usize)->Option<ExactModelUpdate>{
        self.apply(&[(x,y,i128::from(weight))],work)
    }
    pub fn retract_known(&mut self,x:&[i128],y:i128,weight:u64,work:&mut usize)->Option<ExactModelUpdate>{
        self.apply(&[(x,y,-i128::from(weight))],work)
    }
    pub fn replace_known(&mut self,old_x:&[i128],old_y:i128,old_weight:u64,
        new_x:&[i128],new_y:i128,new_weight:u64,work:&mut usize)->Option<ExactModelUpdate>{
        self.apply(&[(old_x,old_y,-i128::from(old_weight)),(new_x,new_y,i128::from(new_weight))],work)
    }
}

#[cfg(test)]
mod incremental_solution_tests{
    use super::*;
    #[test]
    fn exact_rank_one_updates_match_fresh_solution(){
        let mut work=1_000_000;
        let mut stats=ExactRegression::new(2).unwrap();
        stats.observe(&[1,0],2,2,&mut work).unwrap();
        stats.observe(&[1,1],5,2,&mut work).unwrap();
        let mut model=ExactIncrementalRegression::from_statistics(stats,&mut work).unwrap();
        assert!(model.has_cached_inverse());
        assert_eq!(model.observe(&[1,2],7,1,&mut work),Some(ExactModelUpdate::RankOne));
        assert_eq!(model.model().cloned(),model.statistics().fit_rank_reduced(&mut work));
        assert_eq!(model.replace_known(&[1,2],7,1,&[1,3],12,1,&mut work),Some(ExactModelUpdate::RankOne));
        assert_eq!(model.model().cloned(),model.statistics().fit_rank_reduced(&mut work));
        assert_eq!(model.retract_known(&[1,3],12,1,&mut work),Some(ExactModelUpdate::RankOne));
        assert_eq!(model.model().cloned(),model.statistics().fit_rank_reduced(&mut work));
        let saved=model.clone();
        assert!(model.observe(&[1,i128::MAX],7,1,&mut work).is_none());
        assert_eq!(model,saved);
        assert!(model.observe(&[1,3],7,1,&mut 0).is_none());
        assert_eq!(model,saved);
    }
    #[test]
    fn rank_loss_and_recovery_rebuild_instead_of_using_stale_inverse(){
        let mut work=1_000_000;
        let mut stats=ExactRegression::new(2).unwrap();
        stats.observe(&[1,0],2,1,&mut work).unwrap();
        stats.observe(&[1,1],5,1,&mut work).unwrap();
        let mut m=ExactIncrementalRegression::from_statistics(stats,&mut work).unwrap();
        assert_eq!(m.retract_known(&[1,1],5,1,&mut work),Some(ExactModelUpdate::Rebuilt));
        assert_eq!(m.model().unwrap().rank(),1);
        assert!(!m.has_cached_inverse());
        assert_eq!(m.observe(&[1,2],8,1,&mut work),Some(ExactModelUpdate::Rebuilt));
        assert_eq!(m.model().unwrap().rank(),2);
        assert!(m.has_cached_inverse());
        assert_eq!(m.model().cloned(),m.statistics().fit_rank_reduced(&mut work));
        m.retract_known(&[1,2],8,1,&mut work).unwrap();
        m.retract_known(&[1,0],2,1,&mut work).unwrap();
        assert!(m.model().is_none());
        assert!(!m.has_cached_inverse());
    }
}


#[cfg(test)]
mod batch_model_tests{
    use super::*;
    #[test]
    fn proportional_deltas_and_target_only_updates_are_exact(){
        let mut work=1_000_000;
        let mut stats=ExactRegression::new(2).unwrap();
        stats.observe(&[1,0],2,1,&mut work).unwrap();
        stats.observe(&[0,1],3,1,&mut work).unwrap();
        let mut model=ExactIncrementalRegression::from_statistics(stats,&mut work).unwrap();
        let a=[1,0];let b=[-2,0];
        let deltas:[(&[i128],i128,i128);3]=[(&a,2,-1),(&a,5,1),(&b,8,2)];
        let (_,groups)=compressed_deltas(&deltas,2,&mut work).unwrap();
        assert_eq!(groups.len(),1);
        assert_eq!(groups[&vec![1,0]],(8,-29));
        assert_eq!(model.apply_batch_known(&deltas,&mut work),Some(ExactModelUpdate::Batch));
        assert_eq!(model.model().cloned(),model.statistics().fit_rank_reduced(&mut work));
        let before=model.inverse.clone();
        let d:[(&[i128],i128,i128);2]=[(&a,5,-1),(&a,9,1)];
        assert_eq!(model.apply_batch_known(&d,&mut work),Some(ExactModelUpdate::Batch));
        assert_eq!(model.inverse,before);
        assert_eq!(model.model().cloned(),model.statistics().fit_rank_reduced(&mut work));
    }
    #[test]
    fn woodbury_two_directions_matches_rebuild_and_handles_transient_singularity(){
        let mut work=1_000_000;
        let mut stats=ExactRegression::new(4).unwrap();
        for i in 0..4{
            let mut row=[0i128;4];row[i]=1;
            stats.observe(&row,i as i128+1,1,&mut work).unwrap();
        }
        let mut m=ExactIncrementalRegression::from_statistics(stats.clone(),&mut work).unwrap();
        let a=[1,0,0,0];let b=[1,1,0,0];
        // Removing a first would make the intermediate Gram singular.
        let deltas:[(&[i128],i128,i128);2]=[(&a,1,-1),(&b,7,1)];
        assert_eq!(m.apply_batch_known(&deltas,&mut work),Some(ExactModelUpdate::Batch));
        stats.retract_known(&a,1,1,&mut work).unwrap();
        stats.observe(&b,7,1,&mut work).unwrap();
        assert_eq!(m.statistics(),&stats);
        assert_eq!(m.model().cloned(),stats.fit_rank_reduced(&mut work));
        assert_eq!(m.inverse,ExactGramInverse::rebuild(&stats.gram,&mut work));
        let before=m.clone();
        assert!(m.apply_batch_known(&[(&b,7,-2),(&a,1,1)],&mut 0).is_none());
        assert_eq!(m,before);
    }
    #[test]
    fn batch_rank_loss_falls_back_to_reduced_model(){
        let mut work=1_000_000;
        let mut stats=ExactRegression::new(4).unwrap();
        for i in 0..4{
            let mut row=[0i128;4];row[i]=1;
            stats.observe(&row,1,1,&mut work).unwrap();
        }
        let mut m=ExactIncrementalRegression::from_statistics(stats,&mut work).unwrap();
        let a=[1,0,0,0];let b=[0,1,0,0];
        assert_eq!(m.apply_batch_known(&[(&a,1,-1),(&b,1,-1)],&mut work),Some(ExactModelUpdate::Rebuilt));
        assert_eq!(m.model().unwrap().rank(),2);
        assert!(!m.has_cached_inverse());
    }
}


#[cfg(test)]
mod delta_subspace_tests{
    use super::*;
    #[test]
    fn nonproportional_directions_reduce_to_coupled_core(){
        let a=[1,0,0,0];let b=[0,1,0,0];let c=[1,1,0,0];
        let dirs:[(&[i128],i128);3]=[(&a,2),(&b,3),(&c,-1)];
        let mut work=100_000;
        let (basis,core)=reduced_delta_core(&dirs,4,&mut work).unwrap();
        assert_eq!(basis.len(),2);
        for i in 0..4{for j in 0..4{
            let expected=dirs.iter().map(|(x,w)|w*x[i]*x[j]).sum::<i128>();
            let mut actual=0i128;
            for l in 0..2{for m in 0..2{actual+=basis[l][i]*core[l][m]*basis[m][j];}}
            assert_eq!(actual,expected);
        }}
        assert!(reduced_delta_core(&dirs,4,&mut 0).is_none());
    }
    #[test]
    fn reduced_batch_admits_more_directions_than_direct_woodbury(){
        let mut work=1_000_000;
        let mut stats=ExactRegression::new(4).unwrap();
        for i in 0..4{
            let mut row=[0i128;4];row[i]=1;
            stats.observe(&row,i as i128+1,1,&mut work).unwrap();
        }
        let mut model=ExactIncrementalRegression::from_statistics(stats.clone(),&mut work).unwrap();
        let a=[1,0,0,0];let b=[0,1,0,0];let c=[1,1,0,0];
        let dirs:[(&[i128],i128);3]=[(&a,1),(&b,2),(&c,1)];
        assert!(model.inverse.as_ref().unwrap().update_batch(&dirs,&mut work).is_none());
        let deltas:[(&[i128],i128,i128);3]=[(&a,2,1),(&b,3,2),(&c,7,1)];
        assert_eq!(model.apply_batch_known(&deltas,&mut work),Some(ExactModelUpdate::Batch));
        for &(x,y,w) in &deltas{stats.observe(x,y,w as u64,&mut work).unwrap();}
        assert_eq!(model.statistics(),&stats);
        assert_eq!(model.model().cloned(),stats.fit_rank_reduced(&mut work));
        assert_eq!(model.inverse,ExactGramInverse::rebuild(&stats.gram,&mut work));
    }
    #[test]
    fn coupled_singular_core_does_not_require_core_inverse(){
        let mut work=100_000;
        let a=vec![vec![1,0,0,0],vec![0,1,0,0],vec![0,0,1,0],vec![0,0,0,1]];
        let inv=ExactGramInverse::rebuild(&a,&mut work).unwrap();
        let p=[1,0,0,0];let q=[0,1,0,0];
        let result=inv.update_subspace(&[&p,&q],&[vec![1,1],vec![1,1]],&mut work).unwrap();
        let mut expected=a;expected[0][0]=2;expected[1][1]=2;expected[0][1]=1;expected[1][0]=1;
        assert_eq!(Some(result),ExactGramInverse::rebuild(&expected,&mut work));
    }
}


#[cfg(test)]
mod mathematical_structure_catalog_tests{
    use super::*;
    #[test]
    fn delta_certificate_reuses_structure_not_weights(){
        let a=[1,0,0,0];let b=[0,1,0,0];let c=[1,1,0,0];
        let first:[(&[i128],i128);3]=[(&a,2),(&b,3),(&c,1)];
        let second:[(&[i128],i128);3]=[(&a,4),(&b,-1),(&c,2)];
        let mut work=100_000;
        let before=matrix_certificate_cache_stats();
        let (basis,g)=reduced_delta_core(&first,4,&mut work).unwrap();
        let after=matrix_certificate_cache_stats();
        assert_eq!(after.inserts,before.inserts+1);
        let (b2,h)=reduced_delta_core(&second,4,&mut work).unwrap();
        assert_eq!(matrix_certificate_cache_stats().hits,after.hits+1);
        assert_eq!(basis,b2);assert_ne!(g,h);
        for i in 0..4{for j in 0..4{
            let expected=second.iter().map(|(x,w)|w*x[i]*x[j]).sum::<i128>();
            let mut actual=0;
            for l in 0..b2.len(){for m in 0..b2.len(){actual+=b2[l][i]*h[l][m]*b2[m][j];}}
            assert_eq!(actual,expected);
        }}
        assert!(reduced_delta_core(&second,4,&mut 0).is_none());
        let changed=[1,1,1,0];
        let third:[(&[i128],i128);3]=[(&a,4),(&b,-1),(&changed,2)];
        let before=matrix_certificate_cache_stats();
        assert!(reduced_delta_core(&third,4,&mut work).is_none());
        assert_eq!(matrix_certificate_cache_stats().misses,before.misses+1);
    }
    #[test]
    fn gram_inverse_reused_across_targets_but_not_changed_features(){
        let mut work=1_000_000;
        let mut a=ExactRegression::new(2).unwrap();
        let mut b=ExactRegression::new(2).unwrap();
        for x in 0i128..3{
            a.observe(&[1,x],2+x,1,&mut work).unwrap();
            b.observe(&[1,x],4-2*x,1,&mut work).unwrap();
        }
        let before=gram_certificate_cache_stats();
        let first=ExactIncrementalRegression::from_statistics(a,&mut work).unwrap();
        let after=gram_certificate_cache_stats();
        assert_eq!(after.inserts,before.inserts+1);
        let second=ExactIncrementalRegression::from_statistics(b.clone(),&mut work).unwrap();
        assert_eq!(gram_certificate_cache_stats().hits,after.hits+1);
        assert_eq!(first.inverse,second.inverse);
        assert_ne!(first.model(),second.model());
        assert_eq!(second.model().cloned(),b.fit_rank_reduced(&mut work));
        b.observe(&[1,5],7,1,&mut work).unwrap();
        let before=gram_certificate_cache_stats();
        let third=ExactIncrementalRegression::from_statistics(b.clone(),&mut work).unwrap();
        assert_eq!(gram_certificate_cache_stats().misses,before.misses+1);
        assert_eq!(third.model().cloned(),b.fit_rank_reduced(&mut work));
        assert!(ExactIncrementalRegression::from_statistics(b,&mut 0).is_none());
    }
}


#[cfg(test)]
mod certificate_evolution_tests{
    use super::*;
    fn key(m:&Matrix)->CoefficientKey{
        CoefficientKey{shape:vec![m.len(),m[0].len()],values:m.iter().flatten().copied().collect()}
    }
    #[test]
    fn changed_rows_reuse_basis_and_extend_only_for_new_direction(){
        let old=vec![vec![1,0,0,0],vec![0,1,0,0],vec![1,1,0,0],vec![2,1,0,0]];
        let (u,v,_)=factor_uncached(&old,4,4,None).unwrap();
        let cert=MatrixCertificate{u,v};
        let mut work=100_000;
        let mut next=old.clone();next[2]=vec![3,2,0,0];
        let (t,b,s)=evolve_matrix_certificate(&next,&key(&old),&cert,&mut work).unwrap();
        assert_eq!(b,cert.v);
        assert_eq!((s.reused_rows,s.reconstructed_rows,s.appended_directions),(3,1,0));
        for i in 0..4{for j in 0..4{
            assert_eq!((0..b.len()).map(|k|t[i][k]*b[k][j]).sum::<i128>(),next[i][j]);
        }}
        next[2]=vec![3,2,1,0];
        let (_,b,s)=evolve_matrix_certificate(&next,&key(&old),&cert,&mut work).unwrap();
        assert_eq!(b.len(),3);
        assert_eq!(s.appended_directions,1);
        assert!(evolve_matrix_certificate(&next,&key(&old),&cert,&mut 0).is_none());
    }
    #[test]
    fn rank_loss_does_not_publish_an_overcomplete_basis(){
        let old=vec![vec![1,0,0,0],vec![2,0,0,0],vec![0,1,0,0],vec![1,1,0,0]];
        let (u,v,_)=factor_uncached(&old,4,4,None).unwrap();
        let cert=MatrixCertificate{u,v};
        let next=vec![old[0].clone(),old[1].clone(),vec![3,0,0,0],vec![4,0,0,0]];
        assert!(evolve_matrix_certificate(&next,&key(&old),&cert,&mut 100_000).is_none());
        let (_,b)=factor_metered_cached(&next,&mut 100_000).unwrap();
        assert_eq!(b.len(),1);
    }
    #[test]
    fn metered_catalog_evolves_and_reuses_the_successor(){
        let old=vec![vec![1,0,0,0],vec![0,1,0,0],vec![1,1,0,0],vec![2,1,0,0]];
        let mut work=100_000;
        factor_metered_cached(&old,&mut work).unwrap();
        let mut next=old.clone();next[3]=vec![5,3,0,0];
        let before=matrix_certificate_evolution_stats();
        let (u,v)=factor_metered_cached(&next,&mut work).unwrap();
        let after=matrix_certificate_evolution_stats();
        assert_eq!(after.evolved,before.evolved+1);
        assert_eq!(after.reused_rows,before.reused_rows+3);
        let before=matrix_certificate_cache_stats();
        assert_eq!(factor_metered_cached(&next,&mut work),Some((u,v)));
        assert_eq!(matrix_certificate_cache_stats().hits,before.hits+1);
    }
}


// One common feature design, one set of nonnegative observation
// weights, and multiple integer targets. All targets must be present
// for every observation; target-specific missingness is not imputed.
const MAX_MULTI_TARGETS:usize=32;

/// Shared sufficient statistics for multi-target weighted least squares.
/// H=X^T W Y is feature-major. G=X^T W X is accumulated only once.
/// No training rows are retained; updates are atomic on failure.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactMultiTargetRegression{
    gram:Matrix,
    rhs:Matrix,
    weight:i128,
}
impl ExactMultiTargetRegression{
    pub fn new(features:usize,targets:usize)->Option<Self>{
        if features==0||features>MAX_DIM||targets==0||targets>MAX_MULTI_TARGETS{return None;}
        Some(Self{gram:vec![vec![0;features];features],
            rhs:vec![vec![0;targets];features],weight:0})
    }
    pub fn feature_count(&self)->usize{self.gram.len()}
    pub fn target_count(&self)->usize{self.rhs[0].len()}
    pub fn total_weight(&self)->i128{self.weight}
    fn delta(&mut self,x:&[i128],y:&[i128],w:i128,work:&mut usize)->Option<()>{
        let n=self.feature_count();let p=self.target_count();
        if x.len()!=n||y.len()!=p{return None;}
        if w==0{return Some(());}
        kernel_charge(work,4*n*n+3*n*p+5*n+1)?;
        self.weight=self.weight.checked_add(w)?;
        if self.weight<0{return None;}
        for i in 0..n{
            let wx=w.checked_mul(x[i])?;
            for j in i..n{
                let z=self.gram[i][j].checked_add(wx.checked_mul(x[j])?)?;
                self.gram[i][j]=z;self.gram[j][i]=z;
            }
            for j in 0..p{
                self.rhs[i][j]=self.rhs[i][j].checked_add(wx.checked_mul(y[j])?)?;
            }
        }
        Some(())
    }
    fn valid(&self,work:&mut usize)->Option<()>{
        let n=self.feature_count();
        kernel_charge(work,n)?;
        if self.weight<0||(0..n).any(|i|self.gram[i][i]<0){return None;}
        if self.weight==0{
            kernel_charge(work,n*n+n*self.target_count())?;
            if self.gram.iter().chain(&self.rhs).flatten().any(|&v|v!=0){return None;}
        }
        Some(())
    }
    pub fn observe(&mut self,x:&[i128],y:&[i128],weight:u64,work:&mut usize)->Option<()>{
        if x.len()!=self.feature_count()||y.len()!=self.target_count(){return None;}
        if weight==0{return Some(());}
        let mut next=self.clone();next.delta(x,y,i128::from(weight),work)?;
        *self=next;Some(())
    }
    /// Retract a known row and multiplicity. Membership must be
    /// established by the caller's data snapshot, not by statistics.
    pub fn retract_known(&mut self,x:&[i128],y:&[i128],weight:u64,work:&mut usize)->Option<()>{
        if x.len()!=self.feature_count()||y.len()!=self.target_count(){return None;}
        if weight==0{return Some(());}
        let mut next=self.clone();next.delta(x,y,-i128::from(weight),work)?;
        next.valid(work)?;*self=next;Some(())
    }
    /// Replace a known row, keeping the Gram and all target channels
    /// in a single atomic state.
    pub fn replace_known(&mut self,old_x:&[i128],old_y:&[i128],old_weight:u64,
        new_x:&[i128],new_y:&[i128],new_weight:u64,work:&mut usize)->Option<()>{
        let n=self.feature_count();let p=self.target_count();
        if old_x.len()!=n||new_x.len()!=n||old_y.len()!=p||new_y.len()!=p{return None;}
        if old_x==new_x&&old_weight==new_weight{
            return self.replace_targets_known(old_x,old_y,new_y,old_weight,work);
        }
        let mut next=self.clone();
        next.delta(old_x,old_y,-i128::from(old_weight),work)?;next.valid(work)?;
        next.delta(new_x,new_y,i128::from(new_weight),work)?;next.valid(work)?;
        *self=next;Some(())
    }
    /// When X and W are unchanged, update H only, in O(n*p)
    /// arithmetic operations and without cloning or touching G.
    pub fn replace_targets_known(&mut self,x:&[i128],old:&[i128],new:&[i128],
        weight:u64,work:&mut usize)->Option<()>{
        let n=self.feature_count();let p=self.target_count();
        if x.len()!=n||old.len()!=p||new.len()!=p||i128::from(weight)>self.weight{return None;}
        if weight==0||old==new{return Some(());}
        kernel_charge(work,4*n*p+3*n+2*p)?;
        let dy=old.iter().zip(new).map(|(&a,&b)|b.checked_sub(a)).collect::<Option<Vec<_>>>()?;
        let mut rhs=self.rhs.clone();
        for i in 0..n{
            let wx=i128::from(weight).checked_mul(x[i])?;
            for j in 0..p{rhs[i][j]=rhs[i][j].checked_add(wx.checked_mul(dy[j])?)?;}
        }
        self.rhs=rhs;Some(())
    }
    /// Combine disjoint partitions without replaying observations.
    pub fn merge(&mut self,other:&Self,work:&mut usize)->Option<()>{
        let n=self.feature_count();let p=self.target_count();
        if n!=other.feature_count()||p!=other.target_count(){return None;}
        kernel_charge(work,2*n*n+2*n*p+1)?;
        let mut next=self.clone();
        next.weight=next.weight.checked_add(other.weight)?;
        for i in 0..n{
            for j in 0..n{next.gram[i][j]=next.gram[i][j].checked_add(other.gram[i][j])?;}
            for j in 0..p{next.rhs[i][j]=next.rhs[i][j].checked_add(other.rhs[i][j])?;}
        }
        *self=next;Some(())
    }
    /// One deterministic independent feature basis, one shared
    /// fraction-free elimination for all targets. Every original
    /// normal equation is certified, including omitted features.
    pub fn fit(&self,work:&mut usize)->Option<ExactMultiTargetModel>{
        if self.weight==0{return None;}
        let n=self.feature_count();let p=self.target_count();
        let basis=gram_feature_basis(&self.gram,work)?;
        let r=basis.len();
        kernel_charge(work,r*(r+p)+n*p*(2*r+2))?;
        let (numerators,denominator)=if r==0{(Vec::new(),1)}else{
            let a=basis.iter().map(|&i|basis.iter().map(|&j|self.gram[i][j]).collect()).collect::<Matrix>();
            let b=basis.iter().map(|&i|self.rhs[i].clone()).collect::<Matrix>();
            solve_multiple_exact(&a,&b,work)?
        };
        for i in 0..n{for j in 0..p{
            let z=basis.iter().enumerate().try_fold(0i128,|s,(k,&l)|{
                s.checked_add(self.gram[i][l].checked_mul(numerators[k][j])?)
            })?;
            if z!=self.rhs[i][j].checked_mul(denominator)?{return None;}
        }}
        Some(ExactMultiTargetModel{features:n,targets:p,basis,numerators,denominator})
    }
}

/// A basic solution on a common independent feature basis, not a
/// minimum-norm pseudoinverse. Coefficients are basis-major and share
/// a positive denominator; each single-target view is normalized.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactMultiTargetModel{
    features:usize,
    targets:usize,
    basis:Vec<usize>,
    numerators:Matrix,
    denominator:i128,
}
impl ExactMultiTargetModel{
    pub fn feature_count(&self)->usize{self.features}
    pub fn target_count(&self)->usize{self.targets}
    pub fn rank(&self)->usize{self.basis.len()}
    pub fn basis_features(&self)->&[usize]{&self.basis}
    pub fn denominator(&self)->i128{self.denominator}
    pub fn coefficient_numerators(&self)->&[Vec<i128>]{&self.numerators}
    pub fn target_model(&self,target:usize,work:&mut usize)->Option<ExactReducedRegression>{
        if target>=self.targets{return None;}
        kernel_charge(work,2*self.rank()+1)?;
        let mut numerators=self.numerators.iter().map(|row|row[target]).collect::<Vec<_>>();
        let gcd=common_gcd(numerators.iter(),self.denominator,work)?;
        let denominator=kernel_div_exact(self.denominator,gcd)?;
        for v in &mut numerators{*v=kernel_div_exact(*v,gcd)?;}
        Some(ExactReducedRegression{feature_count:self.features,basis:self.basis.clone(),
            solution:ExactLinearSolution{numerators,denominator}})
    }
    /// Evaluate all targets from the common reduced feature vector.
    pub fn predict_basis(&self,x:&[i128],work:&mut usize)->Option<(Vec<i128>,i128)>{
        if x.len()!=self.rank(){return None;}
        kernel_charge(work,self.targets*(2*self.rank()+1))?;
        let mut out=vec![0i128;self.targets];
        for (&v,row) in x.iter().zip(&self.numerators){
            for (s,&b) in out.iter_mut().zip(row){*s=s.checked_add(v.checked_mul(b)?)?;}
        }
        Some((out,self.denominator))
    }
    pub fn predict(&self,x:&[i128],work:&mut usize)->Option<(Vec<i128>,i128)>{
        if x.len()!=self.features{return None;}
        kernel_charge(work,self.rank())?;
        let basis=self.basis.iter().map(|&i|x[i]).collect::<Vec<_>>();
        self.predict_basis(&basis,work)
    }
}

#[cfg(test)]
mod multi_target_learning_tests{
    use super::*;
    #[test]
    fn shared_fit_matches_independent_rank_reduced_regressions(){
        let mut work=1_000_000;
        let mut multi=ExactMultiTargetRegression::new(4,3).unwrap();
        let mut single=(0..3).map(|_|ExactRegression::new(4).unwrap()).collect::<Vec<_>>();
        for x in -2i128..=2{
            let features=[0,1,2*x,x];
            let y=[2+3*x,x*x,7-x];
            multi.observe(&features,&y,2,&mut work).unwrap();
            for (s,&y) in single.iter_mut().zip(&y){s.observe(&features,y,2,&mut work).unwrap();}
        }
        let m=multi.fit(&mut work).unwrap();
        assert_eq!(m.basis_features(),&[1,2]);assert_eq!(m.rank(),2);
        for (i,s) in single.iter().enumerate(){
            assert_eq!(m.target_model(i,&mut work),s.fit_rank_reduced(&mut work));
        }
        let (y,d)=m.predict(&[0,1,8,4],&mut work).unwrap();
        assert_eq!(y,vec![14*d,2*d,3*d]);
    }
    #[test]
    fn target_only_delta_preserves_gram_and_matches_rebuild(){
        let mut work=100_000;
        let mut a=ExactMultiTargetRegression::new(2,2).unwrap();
        a.observe(&[1,0],&[2,3],2,&mut work).unwrap();
        a.observe(&[1,1],&[5,7],1,&mut work).unwrap();
        let gram=a.gram.clone();
        a.replace_known(&[1,1],&[5,7],1,&[1,1],&[8,9],1,&mut work).unwrap();
        assert_eq!(a.gram,gram);
        let mut part=ExactMultiTargetRegression::new(2,2).unwrap();
        part.observe(&[1,1],&[8,9],1,&mut work).unwrap();
        let mut fresh=ExactMultiTargetRegression::new(2,2).unwrap();
        fresh.observe(&[1,0],&[2,3],2,&mut work).unwrap();
        fresh.merge(&part,&mut work).unwrap();
        assert_eq!(a,fresh);assert_eq!(a.fit(&mut work),fresh.fit(&mut work));
        a.retract_known(&[1,1],&[8,9],1,&mut work).unwrap();
        assert_eq!(a.fit(&mut work).unwrap().rank(),1);
        let saved=a.clone();
        assert!(a.replace_targets_known(&[1,0],&[2,3],&[i128::MAX,9],2,&mut work).is_none());
        assert_eq!(a,saved);
        assert!(a.observe(&[1,1],&[1,2],1,&mut 0).is_none());
        assert_eq!(a,saved);
    }
    #[test]
    fn shared_solver_supports_more_than_eight_features_and_targets(){
        let mut work=2_000_000;
        let mut a=ExactMultiTargetRegression::new(10,12).unwrap();
        for i in 0..10{
            let mut x=[0i128;10];x[i]=1;
            let y=(0..12).map(|j|(i+j) as i128).collect::<Vec<_>>();
            a.observe(&x,&y,1,&mut work).unwrap();
        }
        let m=a.fit(&mut work).unwrap();
        assert_eq!(m.rank(),10);
        assert_eq!(m.predict(&[1;10],&mut work),Some(((0..12).map(|j|45+10*j).collect(),1)));
        let mut z=ExactMultiTargetRegression::new(2,2).unwrap();
        assert!(z.fit(&mut work).is_none());
        z.observe(&[0,0],&[1,2],1,&mut work).unwrap();
        let m=z.fit(&mut work).unwrap();
        assert_eq!(m.rank(),0);assert_eq!(m.predict(&[4,5],&mut work),Some((vec![0,0],1)));
    }
}


// Both input dictionaries are immutable and can be shared by
// training partitions and fitted models. No logical design matrix
// or logical target matrix is retained by the training engine.
const MAX_FACTORIZED_TARGETS:usize=4096;

/// Exact weighted least squares on X=U*F and Y=Z*T.
/// F and T are full-row-rank integer dictionaries; U and Z are
/// supplied as latent observations. This is a declared representation,
/// not an assumption about unrelated external rows.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactBilateralRegression{
    features:std::sync::Arc<Matrix>,
    targets:std::sync::Arc<Matrix>,
    feature_basis:Vec<usize>,
    latent:ExactMultiTargetRegression,
}
fn certify_factor_row(u:&[i128],f:&Matrix,x:&[i128],work:&mut usize)->Option<()>{
    let n=f.first()?.len();
    if u.len()!=f.len()||x.len()!=n{return None;}
    kernel_charge(work,n.checked_mul(2*f.len()+1)?)?;
    for (j,&expected) in x.iter().enumerate(){
        let actual=u.iter().zip(f).try_fold(0i128,|s,(&a,b)|s.checked_add(a.checked_mul(b[j])?))?;
        if actual!=expected{return None;}
    }
    Some(())
}
impl ExactBilateralRegression{
    pub fn new(features:Matrix,targets:Matrix,work:&mut usize)->Option<Self>{
        if targets.len()>MAX_MULTI_TARGETS||targets.first()?.len()>MAX_FACTORIZED_TARGETS{return None;}
        let feature_basis=factor_basis_columns(&features,work)?;
        // Certify that neither dictionary contains redundant latent
        // coordinates. Rank-deficient observed U is handled at fit.
        factor_basis_columns(&targets,work)?;
        let latent=ExactMultiTargetRegression::new(features.len(),targets.len())?;
        Some(Self{features:std::sync::Arc::new(features),targets:std::sync::Arc::new(targets),
            feature_basis,latent})
    }
    pub fn feature_count(&self)->usize{self.features[0].len()}
    pub fn target_count(&self)->usize{self.targets[0].len()}
    pub fn feature_dimension(&self)->usize{self.features.len()}
    pub fn target_dimension(&self)->usize{self.targets.len()}
    pub fn total_weight(&self)->i128{self.latent.total_weight()}
    /// Direct latent training: O(r^2+r*s) arithmetic per row.
    pub fn observe(&mut self,u:&[i128],z:&[i128],weight:u64,work:&mut usize)->Option<()>{
        self.latent.observe(u,z,weight,work)
    }
    /// Validate both logical rows against the declared dictionaries
    /// before touching any accumulated statistic.
    pub fn observe_certified(&mut self,u:&[i128],z:&[i128],x:&[i128],y:&[i128],
        weight:u64,work:&mut usize)->Option<()>{
        certify_factor_row(u,&self.features,x,work)?;
        certify_factor_row(z,&self.targets,y,work)?;
        self.observe(u,z,weight,work)
    }
    /// Membership of a retracted observation is the caller's duty.
    pub fn retract_known(&mut self,u:&[i128],z:&[i128],weight:u64,work:&mut usize)->Option<()>{
        self.latent.retract_known(u,z,weight,work)
    }
    pub fn replace_known(&mut self,old_u:&[i128],old_z:&[i128],old_weight:u64,
        new_u:&[i128],new_z:&[i128],new_weight:u64,work:&mut usize)->Option<()>{
        self.latent.replace_known(old_u,old_z,old_weight,new_u,new_z,new_weight,work)
    }
    pub fn merge(&mut self,other:&Self,work:&mut usize)->Option<()>{
        if self.feature_dimension()!=other.feature_dimension()||self.target_dimension()!=other.target_dimension()||
            self.feature_count()!=other.feature_count()||self.target_count()!=other.target_count(){return None;}
        kernel_charge(work,self.feature_dimension().checked_mul(self.feature_count())?
            .checked_add(self.target_dimension().checked_mul(self.target_count())?)?)?;
        if self.features!=other.features||self.targets!=other.targets{return None;}
        self.latent.merge(&other.latent,work)
    }
    /// Because F has full row rank, col(X)=col(U). The weighted
    /// projection of Y=Z*T is the weighted projection of Z times T.
    /// Solve on latent coordinates, then map only the s latent target
    /// models to independent original feature columns. Never build
    /// the d-by-p coefficient matrix.
    pub fn fit(&self,work:&mut usize)->Option<ExactBilateralModel>{
        let latent=self.latent.fit(work)?;
        let r=self.feature_dimension();let s=self.target_dimension();
        kernel_charge(work,r*(r+s)+r*s)?;
        let mut gamma=vec![vec![0i128;s];r];
        for (&i,row) in latent.basis_features().iter().zip(latent.coefficient_numerators()){
            gamma[i].copy_from_slice(row);
        }
        let a=self.features.iter().map(|row|{
            self.feature_basis.iter().map(|&i|row[i]).collect::<Vec<_>>()
        }).collect::<Matrix>();
        // F_selected * original = gamma / latent.denominator.
        // The multi-RHS solver certifies the numerator equations.
        let (mut original,mut denominator)=solve_multiple_exact(&a,&gamma,work)?;
        let divisor=common_gcd(original.iter().flatten(),latent.denominator(),work)?;
        for v in original.iter_mut().flatten(){*v=kernel_div_exact(*v,divisor)?;}
        denominator=denominator.checked_mul(kernel_div_exact(latent.denominator(),divisor)?)?;
        let original=ExactMultiTargetModel{features:self.feature_count(),targets:s,
            basis:self.feature_basis.clone(),numerators:original,denominator};
        Some(ExactBilateralModel{latent,original,targets:self.targets.clone()})
    }
}

/// A factored prediction map. The original feature representation
/// and the latent representation agree whenever x=u*F. For arbitrary
/// out-of-subspace x the original model is one basic solution, not
/// a minimum-norm solution.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct ExactBilateralModel{
    latent:ExactMultiTargetModel,
    original:ExactMultiTargetModel,
    targets:std::sync::Arc<Matrix>,
}
impl ExactBilateralModel{
    pub fn latent_model(&self)->&ExactMultiTargetModel{&self.latent}
    pub fn original_feature_model(&self)->&ExactMultiTargetModel{&self.original}
    pub fn target_count(&self)->usize{self.targets[0].len()}
    pub fn target_dimension(&self)->usize{self.targets.len()}
    /// Return all latent target predictions without expanding Y.
    pub fn predict_compressed(&self,u:&[i128],work:&mut usize)->Option<(Vec<i128>,i128)>{
        self.latent.predict(u,work)
    }
    fn expand(&self,z:&[i128],denominator:i128,work:&mut usize)->Option<(Vec<i128>,i128)>{
        if z.len()!=self.target_dimension(){return None;}
        kernel_charge(work,self.target_count().checked_mul(2*z.len()+1)?)?;
        let mut y=vec![0i128;self.target_count()];
        for (&v,row) in z.iter().zip(self.targets.iter()){
            for (s,&b) in y.iter_mut().zip(row){*s=s.checked_add(v.checked_mul(b)?)?;}
        }
        Some((y,denominator))
    }
    pub fn predict_latent(&self,u:&[i128],work:&mut usize)->Option<(Vec<i128>,i128)>{
        let (z,d)=self.predict_compressed(u,work)?;
        self.expand(&z,d,work)
    }
    pub fn predict(&self,x:&[i128],work:&mut usize)->Option<(Vec<i128>,i128)>{
        let (z,d)=self.original.predict(x,work)?;
        self.expand(&z,d,work)
    }
    /// Evaluate only one logical target; avoid all p target outputs.
    pub fn predict_target_latent(&self,u:&[i128],target:usize,work:&mut usize)->Option<(i128,i128)>{
        if target>=self.target_count(){return None;}
        let (z,d)=self.predict_compressed(u,work)?;
        kernel_charge(work,2*z.len())?;
        let y=z.iter().zip(self.targets.iter()).try_fold(0i128,|s,(&v,row)|{
            s.checked_add(v.checked_mul(row[target])?)
        })?;
        Some((y,d))
    }
}

#[cfg(test)]
mod bilateral_learning_tests{
    use super::*;
    #[test]
    fn both_spaces_compressed_predictions_match_dense_reference(){
        let mut work=2_000_000;
        let f=vec![vec![2,0,1,2],vec![0,3,1,3]];
        let t=vec![vec![2,0,1,1,0],vec![0,3,1,-1,0]];
        let mut model=ExactBilateralRegression::new(f,t,&mut work).unwrap();
        let mut dense=ExactMultiTargetRegression::new(4,5).unwrap();
        for x in -2i128..=2{
            let u=[1,x];let z=[2+3*x,x*x];
            let logical_x=[2,3*x,1+x,2+3*x];
            let logical_y=[2*z[0],3*z[1],z[0]+z[1],z[0]-z[1],0];
            model.observe_certified(&u,&z,&logical_x,&logical_y,2,&mut work).unwrap();
            dense.observe(&logical_x,&logical_y,2,&mut work).unwrap();
        }
        let compressed=model.fit(&mut work).unwrap();
        let reference=dense.fit(&mut work).unwrap();
        for x in -3i128..=3{
            let row=[2,3*x,1+x,2+3*x];
            let (a,d)=compressed.predict_latent(&[1,x],&mut work).unwrap();
            let (b,e)=compressed.predict(&row,&mut work).unwrap();
            let (c,f)=reference.predict(&row,&mut work).unwrap();
            for j in 0..a.len(){
                assert_eq!(a[j]*e,b[j]*d);assert_eq!(a[j]*f,c[j]*d);
                assert_eq!(compressed.predict_target_latent(&[1,x],j,&mut work),Some((a[j],d)));
            }
        }
        let saved=model.clone();
        assert!(model.observe_certified(&[1,0],&[2,0],&[2,0,1,2],&[5,0,2,2,0],1,&mut work).is_none());
        assert_eq!(model,saved);
        assert!(model.observe(&[1,1],&[1,2],1,&mut 0).is_none());
        assert_eq!(model,saved);
    }
    #[test]
    fn wide_dictionaries_and_latent_rank_loss(){
        let mut work=2_000_000;
        let f=vec![vec![1;128],(0..128).map(|j|j as i128).collect()];
        let t=vec![vec![1;256],(0..256).map(|j|j as i128).collect()];
        let mut a=ExactBilateralRegression::new(f.clone(),t.clone(),&mut work).unwrap();
        let mut b=ExactBilateralRegression::new(f,t,&mut work).unwrap();
        a.observe(&[1,2],&[3,4],1,&mut work).unwrap();
        b.observe(&[2,4],&[6,8],2,&mut work).unwrap();
        a.merge(&b,&mut work).unwrap();
        assert_eq!((a.feature_count(),a.target_count()),(128,256));
        let m=a.fit(&mut work).unwrap();
        assert_eq!(m.latent_model().rank(),1);
        let (y,d)=m.predict_latent(&[3,6],&mut work).unwrap();
        assert_eq!(y[255],(9+12*255)*d);
        a.replace_known(&[2,4],&[6,8],2,&[2,4],&[8,10],2,&mut work).unwrap();
        a.retract_known(&[1,2],&[3,4],1,&mut work).unwrap();
        let m=a.fit(&mut work).unwrap();
        let (y,d)=m.predict_latent(&[2,4],&mut work).unwrap();
        assert_eq!(y[255],(8+10*255)*d);
        assert!(ExactBilateralRegression::new(vec![vec![1]],vec![vec![1,2],vec![2,4]],&mut work).is_none());
    }
}


impl TensorTrain{
    /// Construct a train directly from a sum of separable terms:
    /// T(i)=sum_a coefficients[a]*prod_j terms[a][j][i_j].
    /// The diagonal internal bonds preserve this identity by
    /// construction. No Cartesian coefficient array is allocated.
    /// The bond count is a representation bound, not a rank claim.
    pub fn from_separable_sum(coefficients:&[i128],terms:&[Vec<Vec<i128>>],
        work:&mut usize)->Option<Self>{
        let rank=terms.len();
        if rank==0||rank>MAX_DIM||coefficients.len()!=rank{return None;}
        let shape=terms.first()?.iter().map(Vec::len).collect::<Vec<_>>();
        let axes=shape.len();
        if !(2..=MAX_AXES).contains(&axes)||shape.iter().any(|&n|n==0||n>MAX_DIM){return None;}
        kernel_charge(work,rank.checked_mul(axes)?)?;
        if terms.iter().any(|t|t.len()!=axes||t.iter().zip(&shape).any(|(v,&n)|v.len()!=n)){return None;}
        let cells=shape.iter().enumerate().try_fold(0usize,|s,(j,&n)|{
            let l=if j==0{1}else{rank};
            let r=if j+1==axes{1}else{rank};
            s.checked_add(l.checked_mul(n)?.checked_mul(r)?)
        })?;
        if cells>MAX_CELLS{return None;}
        kernel_charge(work,cells.checked_add(rank.checked_mul(shape.iter().sum::<usize>())?)?)?;
        let mut cores=Vec::with_capacity(axes);
        for (j,&axis) in shape.iter().enumerate(){
            let left=if j==0{1}else{rank};
            let right=if j+1==axes{1}else{rank};
            let mut values=vec![0i128;left*axis*right];
            for a in 0..rank{for i in 0..axis{
                let l=if j==0{0}else{a};
                let r=if j+1==axes{0}else{a};
                values[(l*axis+i)*right+r]=if j==0{
                    coefficients[a].checked_mul(terms[a][j][i])?
                }else{terms[a][j][i]};
            }}
            cores.push(Core{left,axis,right,values});
        }
        Some(Self{shape,cores})
    }

    /// Replace the coefficients of one core without changing its
    /// physical or bond dimensions. The result defines a new exact
    /// tensor, not a certificate for any external dense array.
    pub fn with_core_values(&self,axis:usize,values:Vec<i128>,work:&mut usize)->Option<Self>{
        if values.len()!=self.cores.get(axis)?.values.len(){return None;}
        kernel_charge(work,self.coefficient_count()+self.shape.len())?;
        let mut next=self.clone();
        next.cores[axis].values=values;
        Some(next)
    }

    /// Exact inner product on a product-weighted Cartesian grid.
    /// Sum_i W(i)*T(i)*S(i), W(i)=prod_j weights[j][i_j].
    /// Only paired bond states are retained between consecutive modes.
    /// The supplied trains define the grid values by construction.
    pub fn weighted_grid_inner(&self,rhs:&Self,weights:&[Vec<u64>],
        work:&mut usize)->Option<i128>{
        // Reserve the ordinary adaptive transfer budget before spending
        // optional work on exact environment-rank discovery.
        let policy=adaptive::ranked::RankTransferPolicy{
            scratch_cells:8*MAX_DIM*MAX_DIM,
            discovery_work:(*work/8).min(65_536),
        };
        if let Some(result)=self.weighted_grid_inner_ranked(rhs,weights,MAX_DIM*MAX_DIM,policy,work){
            return Some(result.value);
        }
        // Checked intermediate growth may differ by association. Retry
        // the original order only within the still-available allowance.
        self.weighted_grid_inner_direct(rhs,weights,work)
    }

    fn weighted_grid_inner_direct(&self,rhs:&Self,weights:&[Vec<u64>],
        work:&mut usize)->Option<i128>{
        if self.shape!=rhs.shape||weights.len()!=self.shape.len()||
            weights.iter().zip(&self.shape).any(|(w,&n)|w.len()!=n){return None;}
        let cost=self.cores.iter().zip(&rhs.cores).try_fold(0usize,|s,(a,b)|{
            let pairs=a.left.checked_mul(b.left)?.checked_mul(a.right)?.checked_mul(b.right)?;
            s.checked_add(pairs.checked_mul(4*a.axis+4)?.checked_add(a.right*b.right)?)
        })?;
        kernel_charge(work,cost)?;
        let mut state=vec![1i128];
        for ((a,b),weight) in self.cores.iter().zip(&rhs.cores).zip(weights){
            let mut next=vec![0i128;a.right*b.right];
            for l in 0..a.left{for m in 0..b.left{
                let old=state[l*b.left+m];
                if old==0{continue;}
                for r in 0..a.right{for n in 0..b.right{
                    let mut local=0i128;
                    for (i,&w) in weight.iter().enumerate(){
                        if w==0{continue;}
                        let x=a.at(l,i,r);let y=b.at(m,i,n);
                        if x==0||y==0{continue;}
                        let term=x.checked_mul(y)?.checked_mul(i128::from(w))?;
                        local=local.checked_add(term)?;
                    }
                    let k=r*b.right+n;
                    next[k]=next[k].checked_add(old.checked_mul(local)?)?;
                }}
            }}
            state=next;
        }
        state.first().copied()
    }
}

impl ExactMultiTargetRegression{
    /// Sufficient statistics for an entire product-weighted training
    /// grid. Each feature and target is an exact tensor train over the
    /// same observation axes. Weight at a coordinate is the product
    /// of its nonnegative local axis weights.
    ///
    /// G_ij=<X_i,X_j>_W, H_ik=<X_i,Y_k>_W. Each inner product
    /// contracts paired bonds, never enumerating the logical rows.
    /// The result is compatible with ordinary observations, partition
    /// merges and the existing exact rank-reduced multi-target solver.
    pub fn from_tensor_grid(features:&[TensorTrain],targets:&[TensorTrain],
        weights:&[Vec<u64>],work:&mut usize)->Option<Self>{
        let n=features.len();let p=targets.len();
        let mut stats=Self::new(n,p)?;
        let shape=features.first()?.shape();
        if weights.len()!=shape.len()||weights.iter().zip(shape).any(|(w,&d)|w.len()!=d)||
            features.iter().chain(targets).any(|t|t.shape()!=shape){return None;}
        kernel_charge(work,(n+p)*shape.len()+weights.iter().map(Vec::len).sum::<usize>())?;
        let totals=weights.iter().map(|w|{
            w.iter().try_fold(0i128,|s,&v|s.checked_add(i128::from(v)))
        }).collect::<Option<Vec<_>>>()?;
        if totals.contains(&0){return Some(stats);}
        stats.weight=totals.iter().try_fold(1i128,|s,&v|s.checked_mul(v))?;
        kernel_charge(work,n*n+n*p+shape.len())?;
        for i in 0..n{
            for j in i..n{
                let v=features[i].weighted_grid_inner(&features[j],weights,work)?;
                stats.gram[i][j]=v;stats.gram[j][i]=v;
            }
            for j in 0..p{
                stats.rhs[i][j]=features[i].weighted_grid_inner(&targets[j],weights,work)?;
            }
        }
        stats.valid(work)?;
        Some(stats)
    }
    /// Add the sufficient statistics of a disjoint declared grid.
    /// Failure leaves the existing training accumulator unchanged.
    pub fn merge_tensor_grid(&mut self,features:&[TensorTrain],targets:&[TensorTrain],
        weights:&[Vec<u64>],work:&mut usize)->Option<()>{
        if features.len()!=self.feature_count()||targets.len()!=self.target_count(){return None;}
        let part=Self::from_tensor_grid(features,targets,weights,work)?;
        self.merge(&part,work)
    }
}

#[cfg(test)]
mod recursive_tensor_learning_tests{
    use super::*;
    fn train(c:&[i128],t:Vec<Vec<Vec<i128>>>,work:&mut usize)->TensorTrain{
        TensorTrain::from_separable_sum(c,&t,work).unwrap()
    }
    #[test]
    fn weighted_tensor_grid_matches_every_expanded_training_row(){
        let mut work=2_000_000;
        let one=vec![vec![1,1,1],vec![1,1],vec![1,1,1]];
        let x=vec![vec![-1,0,2],vec![2,-1],vec![1,0,3]];
        let y=vec![vec![1,2,-1],vec![1,3],vec![0,1,2]];
        let features=vec![
            train(&[1],vec![one.clone()],&mut work),
            train(&[1],vec![x.clone()],&mut work),
            train(&[2,3],vec![one.clone(),x.clone()],&mut work),
        ];
        let targets=vec![
            train(&[2,3,-1],vec![one.clone(),x.clone(),y.clone()],&mut work),
            train(&[1,-2],vec![x.clone(),y.clone()],&mut work),
        ];
        let weights=vec![vec![2,0,3],vec![1,4],vec![2,1,3]];
        let stats=ExactMultiTargetRegression::from_tensor_grid(&features,&targets,&weights,&mut work).unwrap();
        let mut dense=ExactMultiTargetRegression::new(3,2).unwrap();
        for i in 0..3{for j in 0..2{for k in 0..3{
            let z=x[0][i]*x[1][j]*x[2][k];
            let t=y[0][i]*y[1][j]*y[2][k];
            let coord=[i,j,k];
            assert_eq!(features[2].entry(&coord),Some(2+3*z));
            assert_eq!(targets[0].entry(&coord),Some(2+3*z-t));
            dense.observe(&[1,z,2+3*z],&[2+3*z-t,z-2*t],
                weights[0][i]*weights[1][j]*weights[2][k],&mut work).unwrap();
        }}}
        assert_eq!(stats,dense);
        assert_eq!(stats.fit(&mut work),dense.fit(&mut work));
        assert_eq!(stats.fit(&mut work).unwrap().rank(),2);
        let mut merged=ExactMultiTargetRegression::new(3,2).unwrap();
        merged.merge_tensor_grid(&features,&targets,&weights,&mut work).unwrap();
        assert_eq!(merged,stats);
        let saved=merged.clone();
        assert!(merged.merge_tensor_grid(&features,&targets,&weights,&mut 0).is_none());
        assert_eq!(merged,saved);
        let mut empty=weights.clone();empty[1]=vec![0,0];
        let z=ExactMultiTargetRegression::from_tensor_grid(&features,&targets,&empty,&mut work).unwrap();
        assert_eq!(z.total_weight(),0);assert!(z.fit(&mut work).is_none());
    }
    #[test]
    fn large_logical_grid_without_dense_allocation(){
        let mut work=10_000;
        let a=train(&[1],vec![vec![vec![1;32];8]],&mut work);
        let b=train(&[3],vec![vec![vec![1;32];8]],&mut work);
        let weights=vec![vec![1u64;32];8];
        let stats=ExactMultiTargetRegression::from_tensor_grid(&[a],&[b],&weights,&mut work).unwrap();
        let rows=32i128.pow(8);
        assert_eq!(stats.total_weight(),rows);
        assert_eq!(stats.gram,vec![vec![rows]]);
        assert_eq!(stats.rhs,vec![vec![3*rows]]);
        assert_eq!(stats.fit(&mut work).unwrap().predict(&[2],&mut work),Some((vec![6],1)));
    }
    #[test]
    fn malformed_shapes_and_overflow_decline(){
        let mut work=100_000;
        assert!(TensorTrain::from_separable_sum(&[1],&[vec![vec![1],vec![]]],&mut work).is_none());
        assert!(TensorTrain::from_separable_sum(&[i128::MAX],&[vec![vec![2],vec![1]]],&mut work).is_none());
        let a=train(&[i128::MAX],vec![vec![vec![1],vec![1]]],&mut work);
        let weights=vec![vec![1],vec![1]];
        assert!(ExactMultiTargetRegression::from_tensor_grid(&[a.clone()],&[a.clone()],&weights,&mut work).is_none());
        assert!(a.weighted_grid_inner(&a,&[vec![1,2],vec![1]],&mut work).is_none());
    }
}


// Temporal reuse of exact tensor-grid contractions. Reuse the existing
// train cores, multi-target statistics and rank-reduced solver. The
// transfer storage cap is a per-snapshot coefficient bound, not RSS.
const MAX_GRID_TRANSFER_CELLS:usize=262_144;
type GridArc<T>=std::sync::Arc<T>;

#[derive(Clone,Debug,PartialEq,Eq)]
struct GridTransfer{
    left:usize,
    right:usize,
    values:Vec<i128>,
}
impl GridTransfer{
    fn dimensions(a:&Core,b:&Core)->Option<(usize,usize)>{
        if a.axis!=b.axis{return None;}
        Some((a.left.checked_mul(b.left)?,a.right.checked_mul(b.right)?))
    }
    fn new(a:&Core,b:&Core,weight:&[u64],work:&mut usize)->Option<Self>{
        let (left,right)=Self::dimensions(a,b)?;
        if weight.len()!=a.axis{return None;}
        let cells=left.checked_mul(right)?;
        kernel_charge(work,cells.checked_mul(4*a.axis+2)?)?;
        let mut values=vec![0i128;cells];
        for l in 0..a.left{for m in 0..b.left{
            for r in 0..a.right{for n in 0..b.right{
                let mut z=0i128;
                for (i,&w) in weight.iter().enumerate(){
                    if w==0{continue;}
                    let x=a.at(l,i,r);let y=b.at(m,i,n);
                    if x==0||y==0{continue;}
                    z=z.checked_add(x.checked_mul(y)?.checked_mul(i128::from(w))?)?;
                }
                values[(l*b.left+m)*right+r*b.right+n]=z;
            }}
        }}
        Some(Self{left,right,values})
    }
    // The local transfer is linear in its physical-axis weights.
    // Reuse the old exact matrix when the two train cores are equal.
    // Only changed coordinates contribute to the signed delta.
    fn with_weight_delta(&self,a:&Core,b:&Core,delta:&[(usize,i128)],work:&mut usize)->Option<Self>{
        let (left,right)=Self::dimensions(a,b)?;
        if left!=self.left||right!=self.right||delta.is_empty()||delta.len()>=a.axis||
            delta.iter().any(|&(i,w)|i>=a.axis||w==0){return None;}
        let cells=left.checked_mul(right)?;
        kernel_charge(work,cells.checked_mul(4*delta.len()+3)?)?;
        let mut next=self.clone();
        for l in 0..a.left{for m in 0..b.left{
            for r in 0..a.right{for n in 0..b.right{
                let k=(l*b.left+m)*right+r*b.right+n;
                let mut z=next.values[k];
                for &(i,w) in delta{
                    let x=a.at(l,i,r);let y=b.at(m,i,n);
                    if x==0||y==0{continue;}
                    z=z.checked_add(x.checked_mul(y)?.checked_mul(w)?)?;
                }
                next.values[k]=z;
            }}
        }}
        Some(next)
    }
    fn contract(&self,prefix:&[i128],work:&mut usize)->Option<Vec<i128>>{
        if prefix.len()!=self.left{return None;}
        kernel_charge(work,self.left.checked_mul(self.right)?.checked_mul(2)?.checked_add(self.right)?)?;
        let mut next=vec![0i128;self.right];
        for (l,&x) in prefix.iter().enumerate(){
            if x==0{continue;}
            for (r,z) in next.iter_mut().enumerate(){
                *z=z.checked_add(x.checked_mul(self.values[l*self.right+r])?)?;
            }
        }
        Some(next)
    }
}

// One temporary shared catalog for all pairs in a snapshot build.
// Reuse the existing typed bounded cache infrastructure. Keys retain
// full coefficient equality, shapes and ordered operands. No pointer
// address or fingerprint alone is ever accepted as a mathematical key.
// The temporary catalog is dropped before the new snapshot is returned;
// only shared immutable results referenced by pairs survive.
const GRID_MEMO_ENTRIES:usize=32;
const GRID_MEMO_WEIGHT:usize=256*1024;
#[derive(Clone,Debug,PartialEq,Eq)]
struct GridLocalKey{
    a:Core,
    b:Core,
    weights:Vec<u64>,
}
#[derive(Clone,Debug,PartialEq,Eq)]
struct GridProductKey{
    a:GridArc<GridTransfer>,
    b:GridArc<GridTransfer>,
}
#[derive(Clone,Debug,PartialEq,Eq)]
struct GridPrefixKey{
    prefix:GridArc<Vec<i128>>,
    transfer:GridArc<GridTransfer>,
}
#[derive(Default)]
struct GridExpressionMemo{
    local:ExecutionCache<GridLocalKey,GridTransfer,GRID_MEMO_ENTRIES,GRID_MEMO_WEIGHT>,
    products:ExecutionCache<GridProductKey,GridTransfer,GRID_MEMO_ENTRIES,GRID_MEMO_WEIGHT>,
    prefixes:ExecutionCache<GridPrefixKey,Vec<i128>,GRID_MEMO_ENTRIES,GRID_MEMO_WEIGHT>,
    local_hits:usize,
    product_hits:usize,
    prefix_hits:usize,
    executed_products:usize,
    executed_prefixes:usize,
}
impl GridExpressionMemo{
    // Account for full comparisons and copies conservatively. Decline
    // optional lookup or admission if its budget would be excessive.
    fn optional_charge(work:&mut usize,cost:usize)->bool{
        cost<=*work/8&&kernel_charge(work,cost).is_some()
    }
    fn local_key(&self,a:&Core,b:&Core,w:&[u64],work:&mut usize)->Option<GridLocalKey>{
        let cells=a.values.len().checked_add(b.values.len())?.checked_add(w.len())?.checked_add(8)?;
        let cost=cells.checked_mul(self.local.len()+2)?;
        if !Self::optional_charge(work,cost){return None;}
        Some(GridLocalKey{a:a.clone(),b:b.clone(),weights:w.to_vec()})
    }
    fn get_local(&mut self,key:&GridLocalKey)->Option<GridArc<GridTransfer>>{
        let hit=self.local.get(key)?;
        self.local_hits+=1;
        Some(hit)
    }
    fn remember_local(&self,key:GridLocalKey,value:GridTransfer,work:&mut usize)->GridArc<GridTransfer>{
        let cells=key.a.values.len()+key.b.values.len()+key.weights.len()+8;
        let cost=cells.saturating_mul(self.local.len()+2).saturating_add(value.values.len());
        let weight=256usize.saturating_add(16usize.saturating_mul(cells.saturating_add(value.values.len())));
        if weight<=GRID_MEMO_WEIGHT&&Self::optional_charge(work,cost){
            // Insert a cloned value; subsequent hits use the exact same
            // Arc as this first producer, not a separately cloned result.
            if self.local.insert(key.clone(),value.clone(),weight){
                if let Some(v)=self.local.get(&key){return v;}
            }
        }
        GridArc::new(value)
    }
    fn prefix(&mut self,a:&GridArc<Vec<i128>>,b:&GridArc<GridTransfer>,
        work:&mut usize)->Option<GridArc<Vec<i128>>>{
        let cells=a.len().checked_add(b.values.len())?.checked_add(2)?;
        let key=if Self::optional_charge(work,cells.checked_mul(self.prefixes.len()+2)?){
            Some(GridPrefixKey{prefix:a.clone(),transfer:b.clone()})
        }else{None};
        if let Some(key)=&key{
            if let Some(hit)=self.prefixes.get(key){
                self.prefix_hits+=1;return Some(hit);
            }
        }
        let value=b.contract(a.as_slice(),work)?;
        self.executed_prefixes+=1;
        if let Some(key)=key{
            let cost=cells.saturating_mul(self.prefixes.len()+2).saturating_add(value.len());
            let weight=256usize.saturating_add(16usize.saturating_mul(cells.saturating_add(value.len())));
            if weight<=GRID_MEMO_WEIGHT&&Self::optional_charge(work,cost){
                if self.prefixes.insert(key.clone(),value.clone(),weight){
                    if let Some(v)=self.prefixes.get(&key){return Some(v);}
                }
            }
        }
        Some(GridArc::new(value))
    }
    fn compose(&mut self,a:&GridArc<GridTransfer>,b:&GridArc<GridTransfer>,
        work:&mut usize)->Option<GridArc<GridTransfer>>{
        let cells=a.values.len().checked_add(b.values.len())?.checked_add(4)?;
        let key=if Self::optional_charge(work,cells.checked_mul(self.products.len()+2)?){
            Some(GridProductKey{a:a.clone(),b:b.clone()})
        }else{None};
        if let Some(key)=&key{
            if let Some(hit)=self.products.get(key){
                self.product_hits+=1;return Some(hit);
            }
        }
        let value=a.compose(b,work)?;
        self.executed_products+=1;
        if let Some(key)=key{
            let cost=cells.saturating_mul(self.products.len()+2).saturating_add(value.values.len());
            let weight=256usize.saturating_add(16usize.saturating_mul(cells.saturating_add(value.values.len())));
            if weight<=GRID_MEMO_WEIGHT&&Self::optional_charge(work,cost){
                if self.products.insert(key.clone(),value.clone(),weight){
                    if let Some(v)=self.products.get(&key){return Some(v);}
                }
            }
        }
        Some(GridArc::new(value))
    }
}

// Balanced associative composition of transfer matrices. Each
// internal node represents one contiguous interval. Leaves share
// their existing transfer payload, so only internal cells count
// against the alternative prefix representation's storage budget.
#[derive(Clone,Debug)]
struct GridContractionNode{
    product:GridArc<GridTransfer>,
    children:Option<(GridArc<GridContractionNode>,GridArc<GridContractionNode>)>,
}
fn grid_product_cost(l:usize,m:usize,r:usize)->Option<usize>{
    l.checked_mul(r)?.checked_mul(m.checked_mul(2)?.checked_add(1)?)
}
impl GridTransfer{
    fn compose(&self,rhs:&Self,work:&mut usize)->Option<Self>{
        if self.right!=rhs.left{return None;}
        kernel_charge(work,grid_product_cost(self.left,self.right,rhs.right)?)?;
        let mut values=vec![0i128;self.left.checked_mul(rhs.right)?];
        for i in 0..self.left{for k in 0..self.right{
            let a=self.values[i*self.right+k];
            if a==0{continue;}
            for j in 0..rhs.right{
                let b=rhs.values[k*rhs.right+j];
                if b==0{continue;}
                let z=&mut values[i*rhs.right+j];
                *z=z.checked_add(a.checked_mul(b)?)?;
            }
        }}
        Some(Self{left:self.left,right:rhs.right,values})
    }
}
#[derive(Clone,Copy,Debug,Default)]
struct GridTreeEstimate{
    cells:usize,
    build:usize,
    single_edit_sum:usize,
}
fn grid_tree_estimate(dims:&[usize],lo:usize,hi:usize)->Option<GridTreeEstimate>{
    if hi-lo==1{return Some(GridTreeEstimate::default());}
    let mid=lo+(hi-lo)/2;
    let a=grid_tree_estimate(dims,lo,mid)?;
    let b=grid_tree_estimate(dims,mid,hi)?;
    let cells=dims[lo].checked_mul(dims[hi])?;
    let cost=grid_product_cost(dims[lo],dims[mid],dims[hi])?;
    Some(GridTreeEstimate{
        cells:a.cells.checked_add(b.cells)?.checked_add(cells)?,
        build:a.build.checked_add(b.build)?.checked_add(cost)?,
        single_edit_sum:a.single_edit_sum.checked_add(b.single_edit_sum)?
            .checked_add(cost.checked_mul(hi-lo)?)?,
    })
}
fn grid_prefix_cost(dims:&[usize],first:usize)->Option<usize>{
    (first..dims.len().checked_sub(1)?).try_fold(0usize,|s,j|{
        s.checked_add(grid_product_cost(dims[j],1,dims[j+1])?)
    })
}
// At most eight observation axes: one exact bit per dependency.
// A subtree test is constant-time and does not rescan its leaves.
fn grid_interval_mask(lo:usize,hi:usize)->u16{
    ((1u16<<(hi-lo))-1)<<lo
}
fn grid_dirty_mask(dirty:&[bool])->u16{
    dirty.iter().enumerate().fold(0u16,|mask,(i,&v)|if v{mask|(1u16<<i)}else{mask})
}
fn grid_tree_dirty_cost(dims:&[usize],dirty:u16,lo:usize,hi:usize)->Option<usize>{
    if hi-lo==1||dirty&grid_interval_mask(lo,hi)==0{return Some(0);}
    let mid=lo+(hi-lo)/2;
    grid_tree_dirty_cost(dims,dirty,lo,mid)?
        .checked_add(grid_tree_dirty_cost(dims,dirty,mid,hi)?)?
        .checked_add(grid_product_cost(dims[lo],dims[mid],dims[hi])?)
}
fn grid_tree_admissible(dims:&[usize])->Option<bool>{
    let d=dims.len().checked_sub(1)?;
    if d<5{return Some(false);}
    let e=grid_tree_estimate(dims,0,d)?;
    let prefix_cells=dims.iter().try_fold(0usize,|s,&v|s.checked_add(v))?;
    let prefix_sum=(0..d).try_fold(0usize,|s,j|s.checked_add(grid_prefix_cost(dims,j)?))?;
    // Uniform single-axis edit proxy. Require a strict arithmetic
    // advantage and no additional retained coefficient cells.
    Some(e.cells<=prefix_cells&&e.single_edit_sum<prefix_sum)
}
impl GridContractionNode{
    fn evolve(transfers:&[GridArc<GridTransfer>],dirty:u16,old:Option<&GridArc<Self>>,
        lo:usize,hi:usize,stats:&mut TensorGridUpdateStats,memo:&mut GridExpressionMemo,work:&mut usize)->Option<GridArc<Self>>{
        kernel_charge(work,2)?;
        if let Some(old)=old{
            if dirty&grid_interval_mask(lo,hi)==0{
                stats.reused_tree_nodes+=2*(hi-lo)-1;
                return Some(old.clone());
            }
        }
        if hi-lo==1{
            return Some(GridArc::new(Self{product:transfers[lo].clone(),children:None}));
        }
        let mid=lo+(hi-lo)/2;
        let prior=old.and_then(|n|n.children.as_ref());
        let a=Self::evolve(transfers,dirty,prior.map(|p|&p.0),lo,mid,stats,memo,work)?;
        let b=Self::evolve(transfers,dirty,prior.map(|p|&p.1),mid,hi,stats,memo,work)?;
        // Descendants may change while their complete product does
        // not. Propagate product identity, but retain NEW children:
        // reverting to the old node would lose their dependencies.
        let product=if let Some(old)=old.filter(|_|prior.is_some_and(|p|
            GridArc::ptr_eq(&a.product,&p.0.product)&&GridArc::ptr_eq(&b.product,&p.1.product))){
            stats.cutoff_tree_products+=1;
            old.product.clone()
        }else{
            let value=memo.compose(&a.product,&b.product,work)?;
            stats.computed_tree_nodes+=1;
            if let Some(old)=old{
                kernel_charge(work,value.values.len()+2)?;
                if value.as_ref()==old.product.as_ref(){
                    stats.equal_tree_products+=1;
                    old.product.clone()
                }else{value}
            }else{value}
        };
        Some(GridArc::new(Self{product,children:Some((a,b))}))
    }
}

#[derive(Clone,Debug)]
struct GridPairCertificate{
    transfers:Vec<GridArc<GridTransfer>>,
    prefixes:Vec<GridArc<Vec<i128>>>,
    tree:Option<GridArc<GridContractionNode>>,
}
impl GridPairCertificate{
    fn cells(a:&TensorTrain,b:&TensorTrain)->Option<usize>{
        a.cores.iter().zip(&b.cores).try_fold(1usize,|s,(a,b)|{
            let (l,r)=GridTransfer::dimensions(a,b)?;
            s.checked_add(l.checked_mul(r)?)?.checked_add(r)
        })
    }
    fn evolve(a:&TensorTrain,b:&TensorTrain,weights:&[Vec<u64>],
        old:Option<&Self>,dirty:&[bool],weight_delta:&[Option<&[(usize,i128)]>],
        stats:&mut TensorGridUpdateStats,memo:&mut GridExpressionMemo,work:&mut usize)->Option<Self>{
        let axes=weights.len();
        kernel_charge(work,4*axes+1)?;
        let mut transfers=Vec::with_capacity(axes);
        for j in 0..axes{
            let transfer=if let Some(old)=old.filter(|_|!dirty[j]){
                stats.reused_transfers+=1;
                old.transfers[j].clone()
            }else{
                stats.computed_transfers+=1;
                let key=memo.local_key(&a.cores[j],&b.cores[j],&weights[j],work);
                let cached=key.as_ref().and_then(|k|memo.get_local(k));
                if let Some(hit)=cached{hit}else{
                let mut updated=None;
                if let (Some(old),Some(delta))=(old,weight_delta[j]){
                    if !delta.is_empty()&&delta.len()<a.cores[j].axis{
                        // Reserve enough budget for the full local
                        // contraction if checked delta arithmetic fails.
                        let mut trial=*work/2;let budget=trial;
                        updated=old.transfers[j].with_weight_delta(&a.cores[j],&b.cores[j],delta,&mut trial);
                        *work-=budget-trial;
                        if updated.is_some(){
                            stats.delta_transfers+=1;
                            stats.delta_coordinates+=delta.len();
                        }
                    }
                }
                let value=if let Some(t)=updated{t}else{
                    stats.full_transfers+=1;
                    GridTransfer::new(&a.cores[j],&b.cores[j],&weights[j],work)?
                };
                if let Some(key)=key{memo.remember_local(key,value,work)}else{GridArc::new(value)}
                }
            };
            transfers.push(transfer);
        }
        let mut dims=vec![transfers.first()?.left];
        dims.extend(transfers.iter().map(|t|t.right));
        let old_tree=old.and_then(|p|p.tree.as_ref());
        let mut effective_dirty=grid_dirty_mask(dirty);
        // Full dependency keys are still checked before local
        // transfer construction. Once computed, exact output equality
        // authorizes reusing its immutable mathematical value.
        if old_tree.is_some(){
            if let Some(old)=old{
                for j in 0..axes{
                    if dirty[j]{
                        kernel_charge(work,transfers[j].values.len()+2)?;
                        if transfers[j].as_ref()==old.transfers[j].as_ref(){
                            transfers[j]=old.transfers[j].clone();
                            effective_dirty&=!(1u16<<j);
                            stats.equal_transfers+=1;
                        }
                    }
                }
            }
        }
        // Prefix-only predecessors keep their existing representation.
        // On initial creation (or empty-grid recovery) and tree
        // evolution, compare admissibility against the prefix bound.
        if (old.is_none()||old_tree.is_some())&&axes>=5{
            let mut trial=*work/3;let budget=trial;
            let mut tree_stats=TensorGridUpdateStats::default();
            let candidate=(||{
                kernel_charge(&mut trial,axes*axes*4)?;
                if !grid_tree_admissible(&dims)?{return None;}
                if old_tree.is_some()&&grid_tree_dirty_cost(&dims,effective_dirty,0,axes)?>grid_prefix_cost(&dims,0)?{
                    return None;
                }
                GridContractionNode::evolve(&transfers,effective_dirty,old_tree,0,axes,&mut tree_stats,memo,&mut trial)
            })();
            *work-=budget-trial;
            if let Some(tree)=candidate{
                stats.tree_pairs+=1;
                stats.reused_tree_nodes+=tree_stats.reused_tree_nodes;
                stats.computed_tree_nodes+=tree_stats.computed_tree_nodes;
                stats.equal_tree_products+=tree_stats.equal_tree_products;
                stats.cutoff_tree_products+=tree_stats.cutoff_tree_products;
                return Some(Self{transfers,prefixes:Vec::new(),tree:Some(tree)});
            }
            stats.tree_fallbacks+=1;
        }
        let old_prefix=old.filter(|p|p.tree.is_none());
        let first=if old_prefix.is_some(){dirty.iter().position(|&x|x).unwrap_or(axes)}else{0};
        let mut prefixes=Vec::with_capacity(axes+1);
        if let Some(old)=old_prefix{
            prefixes.extend(old.prefixes[..=first].iter().cloned());
            stats.reused_prefixes+=first;
        }else{prefixes.push(GridArc::new(vec![1]));}
        for j in first..axes{
            let previous=prefixes.last()?;
            if let Some(old)=old_prefix{
                // Exact identity of both operands authorizes skipping
                // the operation, including after an equal-prefix cutoff.
                if !dirty[j]&&GridArc::ptr_eq(previous,&old.prefixes[j]){
                    prefixes.push(old.prefixes[j+1].clone());
                    stats.reused_prefixes+=1;stats.cutoff_prefixes+=1;
                    continue;
                }
            }
            let mut p=memo.prefix(previous,&transfers[j],work)?;
            stats.computed_prefixes+=1;
            if let Some(old)=old_prefix{
                kernel_charge(work,p.len()+1)?;
                if p.as_ref()==old.prefixes[j+1].as_ref(){
                    p=old.prefixes[j+1].clone();
                    stats.equal_prefixes+=1;
                }
            }
            prefixes.push(p);
        }
        Some(Self{transfers,prefixes,tree:None})
    }
    fn value(&self)->Option<i128>{
        if let Some(tree)=&self.tree{
            if tree.product.left!=1||tree.product.right!=1{return None;}
            return tree.product.values.first().copied();
        }
        let last=self.prefixes.last()?;
        if last.len()!=1{return None;}
        last.first().copied()
    }
}

#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct TensorGridUpdateStats{
    pub changed_axes:usize,
    pub changed_features:usize,
    pub changed_targets:usize,
    pub reused_pairs:usize,
    pub changed_gram_entries:usize,
    pub changed_rhs_entries:usize,
    pub reused_gram_basis:bool,
    pub solved_targets:usize,
    pub reused_targets:usize,
    pub reused_transfers:usize,
    pub computed_transfers:usize,
    pub delta_transfers:usize,
    pub full_transfers:usize,
    pub delta_coordinates:usize,
    pub reused_prefixes:usize,
    pub computed_prefixes:usize,
    pub tree_pairs:usize,
    pub computed_tree_nodes:usize,
    pub reused_tree_nodes:usize,
    pub tree_fallbacks:usize,
    pub equal_transfers:usize,
    pub equal_tree_products:usize,
    pub cutoff_tree_products:usize,
    pub shared_transfer_hits:usize,
    pub shared_product_hits:usize,
    pub executed_tree_products:usize,
    pub shared_prefix_hits:usize,
    pub executed_prefix_products:usize,
    pub cutoff_prefixes:usize,
    pub equal_prefixes:usize,
    pub reused_model:bool,
    pub work_units:usize,
}

/// Physical coefficient payload counts within one immutable grid
/// snapshot, excluding allocator headers, train inputs, model and
/// temporary caches. Pointer identity is used ONLY to measure shared
/// allocation handles; it does not certify mathematical equality.
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct TensorGridStorageStats{
    pub transfer_references:usize,
    pub unique_transfer_payloads:usize,
    pub logical_transfer_cells:usize,
    pub unique_transfer_cells:usize,
    pub prefix_references:usize,
    pub unique_prefix_payloads:usize,
    pub logical_prefix_cells:usize,
    pub unique_prefix_cells:usize,
}
impl TensorGridStorageStats{
    fn transfer(&mut self,t:&GridArc<GridTransfer>,seen:&mut std::collections::BTreeSet<usize>,
        work:&mut usize)->Option<()>{
        kernel_charge(work,1+seen.len().min(64))?;
        self.transfer_references+=1;
        self.logical_transfer_cells=self.logical_transfer_cells.checked_add(t.values.len())?;
        if seen.insert(GridArc::as_ptr(t) as usize){
            self.unique_transfer_payloads+=1;
            self.unique_transfer_cells=self.unique_transfer_cells.checked_add(t.values.len())?;
        }
        Some(())
    }
    fn tree(&mut self,node:&GridContractionNode,seen:&mut std::collections::BTreeSet<usize>,
        work:&mut usize)->Option<()>{
        if let Some((a,b))=&node.children{
            // Leaf values are already counted in the transfer list.
            self.transfer(&node.product,seen,work)?;
            self.tree(a,seen,work)?;self.tree(b,seen,work)?;
        }
        Some(())
    }
}

/// Immutable snapshot of a fixed-shape set of feature and target trains.
/// Individual trains and product-axis weights can be replaced atomically.
/// All edits are validated before constructing a new snapshot.
/// Unchanged transfer matrices and prefixes are Arc-shared, not
/// mutated. No logical Cartesian training rows are retained.
#[derive(Clone,Debug)]
pub struct ExactTensorGridLearning{
    features:GridArc<Vec<GridArc<TensorTrain>>>,
    targets:GridArc<Vec<GridArc<TensorTrain>>>,
    weights:GridArc<Vec<Vec<u64>>>,
    pairs:Vec<GridArc<GridPairCertificate>>,
    statistics:GridArc<ExactMultiTargetRegression>,
    model:Option<GridArc<ExactMultiTargetModel>>,
    version:u64,
}
// Compare exact core dependencies, including bond dimensions.
// No hash or approximate equality authorizes certificate reuse.
fn grid_train_dirty(old:&TensorTrain,new:&TensorTrain,work:&mut usize)->Option<Vec<bool>>{
    if old.shape()!=new.shape(){return None;}
    kernel_charge(work,old.coefficient_count().checked_add(new.coefficient_count())?
        .checked_add(old.shape.len())?)?;
    Some(old.cores.iter().zip(&new.cores).map(|(a,b)|a!=b).collect())
}
fn grid_edit_trains(old:&GridArc<Vec<GridArc<TensorTrain>>>,edits:&[(usize,TensorTrain)],
    axes:usize,work:&mut usize)->Option<(GridArc<Vec<GridArc<TensorTrain>>>,Vec<Vec<bool>>,usize)>{
    if edits.len()>old.len(){return None;}
    kernel_charge(work,old.len()*(axes+2)+edits.len())?;
    let mut dirty=vec![vec![false;axes];old.len()];
    let mut seen=vec![false;old.len()];
    let mut next=old.as_ref().clone();
    let mut changed=0;
    for (i,t) in edits{
        if *i>=old.len()||seen[*i]{return None;}
        seen[*i]=true;
        dirty[*i]=grid_train_dirty(&old[*i],t,work)?;
        if dirty[*i].iter().any(|&v|v){
            kernel_charge(work,t.coefficient_count()+axes)?;
            next[*i]=GridArc::new(t.clone());
            changed+=1;
        }
    }
    Some((if changed==0{old.clone()}else{GridArc::new(next)},dirty,changed))
}

// Same Gram => same deterministic independent feature basis. Refit
// only changed RHS columns, verify every original normal equation
// for those columns, and merge exact normalized denominators.
fn grid_refit_targets(stats:&ExactMultiTargetRegression,old_stats:&ExactMultiTargetRegression,
    old:&ExactMultiTargetModel,work:&mut usize)->Option<(ExactMultiTargetModel,usize)>{
    let n=stats.feature_count();let p=stats.target_count();
    if stats.gram!=old_stats.gram||stats.weight==0||old.features!=n||old.targets!=p{return None;}
    kernel_charge(work,n*n+n*p)?;
    let changed=(0..p).filter(|&j|(0..n).any(|i|stats.rhs[i][j]!=old_stats.rhs[i][j]))
        .collect::<Vec<_>>();
    let r=old.rank();
    let k=changed.len();
    if k==0{return Some((old.clone(),0));}
    kernel_charge(work,r*(r+k)+n*k*(2*r+2)+r*p+p)?;
    let (fresh,den)=if r==0{(Vec::new(),1)}else{
        let a=old.basis.iter().map(|&i|old.basis.iter().map(|&j|stats.gram[i][j]).collect()).collect::<Matrix>();
        let b=old.basis.iter().map(|&i|changed.iter().map(|&j|stats.rhs[i][j]).collect()).collect::<Matrix>();
        solve_multiple_exact(&a,&b,work)?
    };
    for i in 0..n{for (j,&target) in changed.iter().enumerate(){
        let z=old.basis.iter().enumerate().try_fold(0i128,|s,(l,&b)|{
            s.checked_add(stats.gram[i][b].checked_mul(fresh[l][j])?)
        })?;
        if z!=stats.rhs[i][target].checked_mul(den)?{return None;}
    }}
    let mut columns=Vec::with_capacity(p);
    let mut denominator=1i128;
    for j in 0..p{
        let (mut column,d)=if let Ok(k)=changed.binary_search(&j){
            (fresh.iter().map(|row|row[k]).collect::<Vec<_>>(),den)
        }else{
            (old.numerators.iter().map(|row|row[j]).collect::<Vec<_>>(),old.denominator)
        };
        let gcd=common_gcd(column.iter(),d,work)?;
        let d=kernel_div_exact(d,gcd)?;
        for v in &mut column{*v=kernel_div_exact(*v,gcd)?;}
        let gcd=i128::try_from(kernel_gcd(denominator as u128,d as u128,work)?).ok()?;
        denominator=kernel_div_exact(denominator,gcd)?.checked_mul(d)?;
        columns.push((column,d));
    }
    let mut numerators=vec![vec![0i128;p];r];
    for (j,(column,d)) in columns.into_iter().enumerate(){
        let scale=kernel_div_exact(denominator,d)?;
        for (i,v) in column.into_iter().enumerate(){
            numerators[i][j]=v.checked_mul(scale)?;
        }
    }
    Some((ExactMultiTargetModel{features:n,targets:p,basis:old.basis.clone(),numerators,denominator},k))
}

impl ExactTensorGridLearning{
    fn validate(features:&[GridArc<TensorTrain>],targets:&[GridArc<TensorTrain>],weights:&[Vec<u64>],
        work:&mut usize)->Option<()>{
        if features.is_empty()||features.len()>MAX_DIM||targets.is_empty()||targets.len()>MAX_MULTI_TARGETS{return None;}
        let shape=features.first()?.shape();
        if weights.len()!=shape.len()||weights.iter().zip(shape).any(|(w,&n)|w.len()!=n)||
            features.iter().chain(targets).any(|t|t.shape()!=shape){return None;}
        kernel_charge(work,(features.len()+targets.len())*shape.len()+weights.iter().map(Vec::len).sum::<usize>())?;
        let mut cells=0usize;
        for (i,a) in features.iter().enumerate(){
            for b in features[i..].iter().chain(targets){
                kernel_charge(work,shape.len())?;
                cells=cells.checked_add(GridPairCertificate::cells(a,b)?)?;
                if cells>MAX_GRID_TRANSFER_CELLS{return None;}
            }
        }
        Some(())
    }
    fn pair(a:&TensorTrain,b:&TensorTrain,weights:&[Vec<u64>],
        prior:Option<&GridArc<GridPairCertificate>>,weight_dirty:&[bool],
        weight_deltas:&[Vec<(usize,i128)>],a_dirty:&[bool],b_dirty:&[bool],report:&mut TensorGridUpdateStats,
        memo:&mut GridExpressionMemo,work:&mut usize)->Option<GridArc<GridPairCertificate>>{
        let axes=weights.len();
        kernel_charge(work,axes*2)?;
        let dirty=(0..axes).map(|j|weight_dirty[j]||a_dirty[j]||b_dirty[j]).collect::<Vec<_>>();
        if let Some(old)=prior{
            if !dirty.iter().any(|&v|v){
                report.reused_pairs+=1;report.reused_transfers+=axes;
                if old.tree.is_some(){report.tree_pairs+=1;report.reused_tree_nodes+=2*axes-1;}
                else{report.reused_prefixes+=axes;}
                return Some(old.clone());
            }
        }
        // A changed core (including its bond sizes) invalidates
        // the local matrix. A pure weight change can use its delta.
        let local=(0..axes).map(|j|{
            if weight_dirty[j]&&!a_dirty[j]&&!b_dirty[j]{Some(weight_deltas[j].as_slice())}else{None}
        }).collect::<Vec<_>>();
        Some(GridArc::new(GridPairCertificate::evolve(a,b,weights,prior.map(|p|p.as_ref()),&dirty,&local,report,memo,work)?))
    }
    fn compute(features:&[GridArc<TensorTrain>],targets:&[GridArc<TensorTrain>],weights:&[Vec<u64>],
        prior:&[GridArc<GridPairCertificate>],weight_dirty:&[bool],weight_deltas:&[Vec<(usize,i128)>],
        feature_dirty:&[Vec<bool>],target_dirty:&[Vec<bool>],report:&mut TensorGridUpdateStats,
        work:&mut usize)->Option<(ExactMultiTargetRegression,Vec<GridArc<GridPairCertificate>>)>{
        let n=features.len();let p=targets.len();
        let mut result=ExactMultiTargetRegression::new(n,p)?;
        kernel_charge(work,weights.iter().map(Vec::len).sum::<usize>()+weights.len()+n*n+n*p)?;
        let totals=weights.iter().map(|w|{
            w.iter().try_fold(0i128,|s,&v|s.checked_add(i128::from(v)))
        }).collect::<Option<Vec<_>>>()?;
        if totals.contains(&0){return Some((result,Vec::new()));}
        result.weight=totals.iter().try_fold(1i128,|s,&v|s.checked_mul(v))?;
        let mut pairs=Vec::with_capacity(n*(n+1)/2+n*p);
        let mut memo=GridExpressionMemo::default();
        for i in 0..n{
            for j in i..n{
                let pair=Self::pair(&features[i],&features[j],weights,prior.get(pairs.len()),
                    weight_dirty,weight_deltas,&feature_dirty[i],&feature_dirty[j],report,&mut memo,work)?;
                let v=pair.value()?;
                result.gram[i][j]=v;result.gram[j][i]=v;
                pairs.push(pair);
            }
            for j in 0..p{
                let pair=Self::pair(&features[i],&targets[j],weights,prior.get(pairs.len()),
                    weight_dirty,weight_deltas,&feature_dirty[i],&target_dirty[j],report,&mut memo,work)?;
                result.rhs[i][j]=pair.value()?;
                pairs.push(pair);
            }
        }
        result.valid(work)?;
        report.shared_transfer_hits=memo.local_hits;
        report.shared_product_hits=memo.product_hits;
        report.executed_tree_products=memo.executed_products;
        report.shared_prefix_hits=memo.prefix_hits;
        report.executed_prefix_products=memo.executed_prefixes;
        Some((result,pairs))
    }
    pub fn new(features:Vec<TensorTrain>,targets:Vec<TensorTrain>,weights:Vec<Vec<u64>>,
        work:&mut usize)->Option<Self>{
        let features=features.into_iter().map(GridArc::new).collect::<Vec<_>>();
        let targets=targets.into_iter().map(GridArc::new).collect::<Vec<_>>();
        Self::validate(&features,&targets,&weights,work)?;
        let dirty=vec![true;weights.len()];
        let fdirty=vec![dirty.clone();features.len()];
        let tdirty=vec![dirty.clone();targets.len()];
        let no_deltas=vec![Vec::new();weights.len()];
        let (statistics,pairs)=Self::compute(&features,&targets,&weights,&[],&dirty,&no_deltas,&fdirty,&tdirty,
            &mut TensorGridUpdateStats::default(),work)?;
        let model=if statistics.weight==0{None}else{Some(GridArc::new(statistics.fit(work)?))};
        Some(Self{features:GridArc::new(features),targets:GridArc::new(targets),
            weights:GridArc::new(weights),pairs,statistics:GridArc::new(statistics),model,version:0})
    }
    pub fn version(&self)->u64{self.version}
    pub fn weights(&self)->&[Vec<u64>]{self.weights.as_slice()}
    pub fn statistics(&self)->&ExactMultiTargetRegression{&self.statistics}
    pub fn shared_model(&self)->Option<GridArc<ExactMultiTargetModel>>{self.model.clone()}
    pub fn storage_stats(&self,work:&mut usize)->Option<TensorGridStorageStats>{
        let mut stats=TensorGridStorageStats::default();
        let mut transfers=std::collections::BTreeSet::new();
        let mut prefixes=std::collections::BTreeSet::new();
        for pair in &self.pairs{
            kernel_charge(work,1)?;
            for t in &pair.transfers{stats.transfer(t,&mut transfers,work)?;}
            if let Some(tree)=&pair.tree{stats.tree(tree,&mut transfers,work)?;}
            for p in &pair.prefixes{
                kernel_charge(work,1+prefixes.len().min(64))?;
                stats.prefix_references+=1;
                stats.logical_prefix_cells=stats.logical_prefix_cells.checked_add(p.len())?;
                if prefixes.insert(GridArc::as_ptr(p) as usize){
                    stats.unique_prefix_payloads+=1;
                    stats.unique_prefix_cells=stats.unique_prefix_cells.checked_add(p.len())?;
                }
            }
        }
        Some(stats)
    }
    pub fn shared_feature(&self,i:usize)->Option<GridArc<TensorTrain>>{self.features.get(i).cloned()}
    pub fn shared_target(&self,i:usize)->Option<GridArc<TensorTrain>>{self.targets.get(i).cloned()}
    pub fn update_weights(&self,edits:&[(usize,Vec<u64>)],work:&mut usize)
        ->Option<(Self,TensorGridUpdateStats)>{
        self.update_structure(edits,&[],&[],work)
    }
    /// Atomic mixed update of axis weights, features and targets.
    /// Train shape must remain fixed; bond dimensions may change.
    /// Each pair depends only on its two trains and the shared weights.
    /// Old snapshots and untouched trains/pairs remain Arc-shared.
    pub fn update_structure(&self,weight_edits:&[(usize,Vec<u64>)],
        feature_edits:&[(usize,TensorTrain)],target_edits:&[(usize,TensorTrain)],
        work:&mut usize)->Option<(Self,TensorGridUpdateStats)>{
        let start=*work;
        let axes=self.weights.len();
        if weight_edits.len()>axes{return None;}
        kernel_charge(work,axes+weight_edits.len())?;
        let mut seen=vec![false;axes];let mut dirty=vec![false;axes];
        let mut weight_deltas=vec![Vec::new();axes];
        let mut report=TensorGridUpdateStats::default();
        for (j,w) in weight_edits{
            if *j>=axes||seen[*j]||w.len()!=self.weights[*j].len(){return None;}
            seen[*j]=true;
            kernel_charge(work,w.len())?;
            if w!=&self.weights[*j]{
                dirty[*j]=true;report.changed_axes+=1;
                kernel_charge(work,3*w.len())?;
                weight_deltas[*j]=self.weights[*j].iter().zip(w).enumerate()
                    .filter(|(_, (a,b))|a!=b)
                    .map(|(i,(&a,&b))|(i,i128::from(b)-i128::from(a))).collect();
            }
        }
        let (features,fdirty,fcount)=grid_edit_trains(&self.features,feature_edits,axes,work)?;
        let (targets,tdirty,tcount)=grid_edit_trains(&self.targets,target_edits,axes,work)?;
        report.changed_features=fcount;report.changed_targets=tcount;
        if report.changed_axes+fcount+tcount==0{
            kernel_charge(work,self.pairs.len()+axes)?;
            report.reused_model=self.model.is_some();
            report.reused_targets=if report.reused_model{self.targets.len()}else{0};
            report.work_units=start-*work;
            return Some((self.clone(),report));
        }
        let weights=if report.changed_axes==0{self.weights.clone()}else{
            kernel_charge(work,self.weights.iter().map(Vec::len).sum::<usize>()+axes)?;
            let mut weights=self.weights.as_ref().clone();
            for (j,w) in weight_edits{
                if dirty[*j]{kernel_charge(work,w.len())?;weights[*j]=w.clone();}
            }
            GridArc::new(weights)
        };
        // Rank changes alter the paired bond dimensions and storage
        // footprint. Revalidate the shared transfer cap before allocating.
        if fcount+tcount>0{Self::validate(&features,&targets,&weights,work)?;}
        let (statistics,pairs)=Self::compute(&features,&targets,&weights,
            &self.pairs,&dirty,&weight_deltas,&fdirty,&tdirty,&mut report,work)?;
        let n=statistics.feature_count();let p=statistics.target_count();
        kernel_charge(work,2*(n*n+n*p)+1)?;
        report.changed_gram_entries=statistics.gram.iter().zip(&self.statistics.gram)
            .map(|(a,b)|a.iter().zip(b).filter(|(x,y)|x!=y).count()).sum();
        report.changed_rhs_entries=statistics.rhs.iter().zip(&self.statistics.rhs)
            .map(|(a,b)|a.iter().zip(b).filter(|(x,y)|x!=y).count()).sum();
        let statistics=if &statistics==self.statistics.as_ref(){self.statistics.clone()}
            else{GridArc::new(statistics)};
        let model=if statistics.weight==0{None}
        else if report.changed_gram_entries==0&&report.changed_rhs_entries==0&&self.model.is_some(){
            report.reused_model=true;report.reused_targets=p;self.model.clone()
        }else{
            let mut trial=*work/2;let budget=trial;
            let candidate=if report.changed_gram_entries==0{
                self.model.as_ref().and_then(|old|grid_refit_targets(&statistics,&self.statistics,old,&mut trial))
            }else{None};
            *work-=budget-trial;
            if let Some((model,k))=candidate{
                report.reused_gram_basis=true;report.solved_targets=k;report.reused_targets=p-k;
                Some(GridArc::new(model))
            }else{
                report.solved_targets=p;Some(GridArc::new(statistics.fit(work)?))
            }
        };
        let version=self.version.checked_add(1)?;
        report.work_units=start-*work;
        Some((Self{features,targets,weights,pairs,statistics,model,version},report))
    }
}

#[cfg(test)]
mod tensor_grid_delta_tests{
    use super::*;
    fn train(a:&[i128],b:&[i128],c:&[i128],work:&mut usize)->TensorTrain{
        TensorTrain::from_separable_sum(&[1],&[vec![a.to_vec(),b.to_vec(),c.to_vec()]],work).unwrap()
    }
    #[test]
    fn local_weights_reuse_transfers_and_prefixes_with_exact_results(){
        let mut work=2_000_000;
        let one=train(&[1,1],&[1,1,1],&[1,1],&mut work);
        let x=train(&[1,2],&[1,0,2],&[1,3],&mut work);
        let y=TensorTrain::from_separable_sum(&[2,3],&[
            vec![vec![1,1],vec![1,1,1],vec![1,1]],
            vec![vec![1,2],vec![1,0,2],vec![1,3]]],&mut work).unwrap();
        let features=vec![one,x];let targets=vec![y];
        let initial=vec![vec![1,2],vec![1,3,2],vec![2,1]];
        let grid=ExactTensorGridLearning::new(features.clone(),targets.clone(),initial,&mut work).unwrap();
        let previous=grid.shared_model().unwrap();
        // 3 feature pairs + 2 feature-target pairs = 5.
        let (next,s)=grid.update_weights(&[(2,vec![4,1])],&mut work).unwrap();
        assert_eq!((s.changed_axes,s.computed_transfers,s.reused_transfers),(1,5,10));
        assert_eq!((s.computed_prefixes,s.reused_prefixes),(5,10));
        assert_eq!(next.version(),1);assert_eq!(grid.version(),0);
        for (a,b) in grid.pairs.iter().zip(&next.pairs){
            assert!(GridArc::ptr_eq(&a.transfers[0],&b.transfers[0]));
            assert!(GridArc::ptr_eq(&a.prefixes[2],&b.prefixes[2]));
        }
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&features,&targets,next.weights(),&mut work).unwrap();
        assert_eq!(next.statistics(),&fresh);
        assert_eq!(next.shared_model().as_deref(),fresh.fit(&mut work).as_ref());
        assert_eq!(previous.predict(&[1,4],&mut work),Some((vec![14],1)));
        let (again,s)=next.update_weights(&[(0,vec![0,3]),(2,vec![2,3])],&mut work).unwrap();
        assert_eq!((s.computed_transfers,s.reused_transfers),(10,5));
        assert_eq!(s.computed_prefixes+s.reused_prefixes,15);
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&features,&targets,again.weights(),&mut work).unwrap();
        assert_eq!(again.statistics(),&fresh);
        assert_eq!(again.shared_model().as_deref(),fresh.fit(&mut work).as_ref());
    }
    #[test]
    fn unchanged_statistics_share_model_and_empty_grid_recovers(){
        let mut work=100_000;
        let x=train(&[1,1],&[1],&[1],&mut work);
        let y=train(&[2,2],&[1],&[1],&mut work);
        let grid=ExactTensorGridLearning::new(vec![x],vec![y],vec![vec![1,2],vec![1],vec![1]],&mut work).unwrap();
        let old=grid.shared_model().unwrap();
        let (next,s)=grid.update_weights(&[(0,vec![2,1])],&mut work).unwrap();
        assert!(s.reused_model);
        assert!(GridArc::ptr_eq(&old,&next.shared_model().unwrap()));
        let (same,s)=next.update_weights(&[(0,vec![2,1])],&mut work).unwrap();
        assert_eq!(same.version(),next.version());assert!(s.reused_model);
        let (empty,_)=same.update_weights(&[(0,vec![0,0])],&mut work).unwrap();
        assert_eq!(empty.statistics().total_weight(),0);assert!(empty.shared_model().is_none());
        let (recovered,s)=empty.update_weights(&[(0,vec![1,2])],&mut work).unwrap();
        assert_eq!(s.reused_transfers,0);
        assert_eq!(recovered.statistics(),grid.statistics());
        assert_eq!(recovered.shared_model().as_deref(),Some(old.as_ref()));
        assert!(grid.update_weights(&[(0,vec![1,1]),(0,vec![1,2])],&mut work).is_none());
        assert!(grid.update_weights(&[(1,vec![1,2])],&mut work).is_none());
        assert!(grid.update_weights(&[(0,vec![3,4])],&mut 0).is_none());
        assert_eq!(grid.version(),0);
        assert!(GridArc::ptr_eq(&old,&grid.shared_model().unwrap()));
    }
}


#[cfg(test)]
mod tensor_structural_mutation_tests{
    use super::*;
    fn t(a:i128,b:i128,work:&mut usize)->TensorTrain{
        TensorTrain::from_separable_sum(&[1],&[vec![vec![1,2],vec![a,b],vec![1,1]]],work).unwrap()
    }
    fn check(grid:&ExactTensorGridLearning,work:&mut usize){
        let features=grid.features.iter().map(|v|v.as_ref().clone()).collect::<Vec<_>>();
        let targets=grid.targets.iter().map(|v|v.as_ref().clone()).collect::<Vec<_>>();
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&features,&targets,grid.weights(),work).unwrap();
        assert_eq!(grid.statistics(),&fresh);
        assert_eq!(grid.shared_model().as_deref(),fresh.fit(work).as_ref());
    }
    #[test]
    fn target_mutation_shares_gram_pairs_and_refits_one_target(){
        let mut work=2_000_000;
        let x=t(1,2,&mut work);let z=t(3,1,&mut work);
        let y=t(2,5,&mut work);let q=t(4,3,&mut work);
        let grid=ExactTensorGridLearning::new(vec![x,z],vec![y,q],vec![vec![1,1];3],&mut work).unwrap();
        let changed=grid.shared_target(0).unwrap().with_core_values(1,vec![4,7],&mut work).unwrap();
        let (next,s)=grid.update_structure(&[],&[],&[(0,changed)],&mut work).unwrap();
        assert_eq!((s.changed_features,s.changed_targets,s.changed_gram_entries),(0,1,0));
        // 3 Gram + 2 untouched feature-target pairs. Two changed
        // pairs each have just one dirty transfer out of three.
        assert_eq!(s.reused_pairs,5);assert_eq!(s.computed_transfers,2);
        assert_eq!(s.reused_transfers,19);
        assert!(s.reused_gram_basis);assert_eq!((s.solved_targets,s.reused_targets),(1,1));
        assert!(GridArc::ptr_eq(&grid.pairs[0],&next.pairs[0]));
        assert!(GridArc::ptr_eq(&grid.shared_target(1).unwrap(),&next.shared_target(1).unwrap()));
        assert!(GridArc::ptr_eq(&grid.shared_feature(0).unwrap(),&next.shared_feature(0).unwrap()));
        assert_eq!(grid.shared_model().unwrap().target_model(1,&mut work),
            next.shared_model().unwrap().target_model(1,&mut work));
        check(&next,&mut work);
        assert_eq!((grid.version(),next.version()),(0,1));
    }
    #[test]
    fn mixed_mutation_rank_changes_and_invalid_updates_are_atomic(){
        let mut work=2_000_000;
        let x=t(1,2,&mut work);let z=t(3,1,&mut work);let y=t(2,5,&mut work);
        let grid=ExactTensorGridLearning::new(vec![x,z],vec![y],vec![vec![1,1];3],&mut work).unwrap();
        // Replacement has a different bond dimension and is defined
        // by a sum of two separable terms.
        let changed=TensorTrain::from_separable_sum(&[1,2],&[
            vec![vec![1,2],vec![1,2],vec![1,1]],
            vec![vec![1,0],vec![2,1],vec![0,1]]],&mut work).unwrap();
        let (next,s)=grid.update_structure(&[(2,vec![2,1])],&[(0,changed.clone())],&[],&mut work).unwrap();
        assert_eq!((s.changed_axes,s.changed_features,s.changed_targets),(1,1,0));
        assert!(!s.reused_gram_basis);check(&next,&mut work);
        let old=next.shared_model().unwrap();
        assert!(next.update_structure(&[],&[(0,changed.clone()),(0,changed.clone())],&[],&mut work).is_none());
        let wrong=TensorTrain::from_separable_sum(&[1],&[vec![vec![1],vec![1,2],vec![1,1]]],&mut work).unwrap();
        assert!(next.update_structure(&[],&[],&[(0,wrong)],&mut work).is_none());
        assert!(next.update_structure(&[],&[(0,changed)],&[],&mut 0).is_none());
        assert!(GridArc::ptr_eq(&old,&next.shared_model().unwrap()));
    }
    #[test]
    fn deterministic_mixed_edits_match_complete_rebuilds(){
        let mut work=10_000_000;
        let a=t(1,2,&mut work);let b=t(3,1,&mut work);
        let mut grid=ExactTensorGridLearning::new(vec![a.clone(),b.clone()],vec![a,b],vec![vec![1,1];3],&mut work).unwrap();
        let mut seed=91u64;
        for step in 0..48{
            seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let v=((seed>>32)%7) as i128-3;
            let u=((seed>>40)%7) as i128-3;
            let train=t(v,u,&mut work);
            let (next,_)=match step%3{
                0=>grid.update_structure(&[],&[(step%2,train)],&[],&mut work),
                1=>grid.update_structure(&[],&[],&[(step%2,train)],&mut work),
                _=>grid.update_weights(&[(step%2,vec![(seed%3) as u64,1])],&mut work),
            }.unwrap();
            check(&next,&mut work);
            grid=next;
        }
    }
}


#[cfg(test)]
mod tensor_transfer_sparse_delta_tests{
    use super::*;
    #[test]
    fn one_coordinate_delta_matches_full_local_transfer(){
        let mut work=100_000;
        let a=TensorTrain::from_separable_sum(&[1,2],&[
            vec![vec![1,2],vec![1,0,2,3],vec![1,2]],
            vec![vec![0,1],vec![2,-1,0,1],vec![2,1]]],&mut work).unwrap();
        let b=TensorTrain::from_separable_sum(&[1],&[
            vec![vec![1,2],vec![3,1,2,0],vec![1,3]]],&mut work).unwrap();
        let old=GridTransfer::new(&a.cores[1],&b.cores[1],&[1,3,2,4],&mut work).unwrap();
        let delta=old.with_weight_delta(&a.cores[1],&b.cores[1],&[(1,-2)],&mut work).unwrap();
        let fresh=GridTransfer::new(&a.cores[1],&b.cores[1],&[1,1,2,4],&mut work).unwrap();
        assert_eq!(delta.values,fresh.values);
        let plus=delta.with_weight_delta(&a.cores[1],&b.cores[1],&[(2,5)],&mut work).unwrap();
        let fresh=GridTransfer::new(&a.cores[1],&b.cores[1],&[1,1,7,4],&mut work).unwrap();
        assert_eq!(plus.values,fresh.values);
        assert!(old.with_weight_delta(&a.cores[1],&b.cores[1],&[(4,1)],&mut work).is_none());
        assert!(old.with_weight_delta(&a.cores[1],&b.cores[1],&[(1,-2)],&mut 0).is_none());
    }
    #[test]
    fn sparse_weight_edits_are_reused_but_changed_cores_are_rebuilt(){
        let mut work=1_000_000;
        let a=TensorTrain::from_separable_sum(&[1],&[
            vec![vec![1,2],vec![1,0,2,3],vec![1,2]]],&mut work).unwrap();
        let b=TensorTrain::from_separable_sum(&[1],&[
            vec![vec![1,2],vec![3,1,2,0],vec![1,3]]],&mut work).unwrap();
        let grid=ExactTensorGridLearning::new(vec![a.clone()],vec![b.clone()],
            vec![vec![1,1],vec![1,2,3,4],vec![1,1]],&mut work).unwrap();
        let (next,s)=grid.update_weights(&[(1,vec![1,2,7,4])],&mut work).unwrap();
        assert_eq!((s.computed_transfers,s.delta_transfers,s.full_transfers,s.delta_coordinates),(2,2,0,2));
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&[a.clone()],&[b.clone()],next.weights(),&mut work).unwrap();
        assert_eq!(next.statistics(),&fresh);
        let changed=b.with_core_values(1,vec![2,3,1,1],&mut work).unwrap();
        let (next,s)=next.update_structure(&[(1,vec![1,1,7,4])],&[],&[(0,changed.clone())],&mut work).unwrap();
        assert_eq!((s.computed_transfers,s.delta_transfers,s.full_transfers),(2,1,1));
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&[a],&[changed],next.weights(),&mut work).unwrap();
        assert_eq!(next.statistics(),&fresh);
        assert_eq!(next.shared_model().as_deref(),fresh.fit(&mut work).as_ref());
    }
}


#[cfg(test)]
mod balanced_grid_contraction_tests{
    use super::*;
    fn rank_one(axes:usize,scale:i128,work:&mut usize)->TensorTrain{
        TensorTrain::from_separable_sum(&[scale],&[vec![vec![1,2];axes]],work).unwrap()
    }
    #[test]
    fn eight_axes_update_only_the_three_ancestor_products(){
        let mut work=2_000_000;
        let a=rank_one(8,1,&mut work);let b=rank_one(8,3,&mut work);
        let grid=ExactTensorGridLearning::new(vec![a.clone()],vec![b.clone()],
            vec![vec![1,1];8],&mut work).unwrap();
        assert!(grid.pairs.iter().all(|p|p.tree.is_some()&&p.prefixes.is_empty()));
        let (next,s)=grid.update_weights(&[(0,vec![2,1])],&mut work).unwrap();
        assert_eq!((s.tree_pairs,s.computed_tree_nodes,s.reused_transfers),(2,6,14));
        assert_eq!(s.computed_prefixes,0);
        let before=grid.pairs[0].tree.as_ref().unwrap();
        let after=next.pairs[0].tree.as_ref().unwrap();
        assert!(GridArc::ptr_eq(&before.children.as_ref().unwrap().1,&after.children.as_ref().unwrap().1));
        assert!(!GridArc::ptr_eq(before,after));
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&[a],&[b],next.weights(),&mut work).unwrap();
        assert_eq!(next.statistics(),&fresh);
        assert_eq!(next.shared_model().as_deref(),fresh.fit(&mut work).as_ref());
        assert_eq!(grid.version(),0);
    }
    #[test]
    fn non_power_of_two_and_disjoint_edits_match_complete_contraction(){
        let mut work=5_000_000;
        let a=rank_one(7,1,&mut work);let b=rank_one(7,2,&mut work);
        let mut grid=ExactTensorGridLearning::new(vec![a.clone()],vec![b.clone()],
            vec![vec![1,1];7],&mut work).unwrap();
        assert!(grid.pairs[0].tree.is_some());
        for step in 0..24{
            let first=step%7;let second=(step+3)%7;
            let (next,_)=grid.update_weights(&[(first,vec![1+(step%3) as u64,1]),
                (second,vec![1,1+(step%2) as u64])],&mut work).unwrap();
            let fresh=ExactMultiTargetRegression::from_tensor_grid(&[a.clone()],&[b.clone()],
                next.weights(),&mut work).unwrap();
            assert_eq!(next.statistics(),&fresh);
            assert_eq!(next.shared_model().as_deref(),fresh.fit(&mut work).as_ref());
            grid=next;
        }
    }
    #[test]
    fn cost_and_storage_admission_preserve_prefix_fallback(){
        assert_eq!(grid_tree_admissible(&[1;9]),Some(true));
        assert_eq!(grid_tree_admissible(&[1,64,64,64,64,64,64,64,1]),Some(false));
        assert_eq!(grid_tree_admissible(&[1;4]),Some(false));
        let mut work=2_000_000;
        let a=rank_one(8,1,&mut work);let b=rank_one(8,2,&mut work);
        let grid=ExactTensorGridLearning::new(vec![a.clone()],vec![b.clone()],
            vec![vec![1,1];8],&mut work).unwrap();
        // Internal bond dimensions grow, making tree matrices
        // unattractive. Prefix fallback must still be exact.
        let mut terms=Vec::new();
        for j in 0..4{
            let mut term=vec![vec![1,2];8];term[j]=vec![2,1];terms.push(term);
        }
        let changed=TensorTrain::from_separable_sum(&[1,1,1,1],&terms,&mut work).unwrap();
        let (next,s)=grid.update_structure(&[],&[(0,changed.clone())],&[],&mut work).unwrap();
        assert!(s.tree_fallbacks>0);
        assert!(next.pairs[0].tree.is_none());
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&[changed],&[b],next.weights(),&mut work).unwrap();
        assert_eq!(next.statistics(),&fresh);
        assert_eq!(next.shared_model().as_deref(),fresh.fit(&mut work).as_ref());
    }
}


#[cfg(test)]
mod tree_semantic_cutoff_tests{
    use super::*;
    fn constant(scale:i128,work:&mut usize)->TensorTrain{
        TensorTrain::from_separable_sum(&[scale],&[vec![vec![1,1];8]],work).unwrap()
    }
    #[test]
    fn equal_local_transfer_does_not_recompute_any_ancestor(){
        let mut work=2_000_000;
        let x=constant(1,&mut work);let y=constant(3,&mut work);
        let grid=ExactTensorGridLearning::new(vec![x],vec![y],
            vec![vec![1,2];8],&mut work).unwrap();
        let (next,s)=grid.update_weights(&[(0,vec![2,1])],&mut work).unwrap();
        assert_eq!((s.computed_transfers,s.equal_transfers,s.computed_tree_nodes),(2,2,0));
        assert!(s.reused_model);
        assert!(GridArc::ptr_eq(grid.pairs[0].tree.as_ref().unwrap(),next.pairs[0].tree.as_ref().unwrap()));
        assert_eq!(next.version(),1);
    }
    #[test]
    fn equal_subproduct_cuts_off_ancestors_but_keeps_new_children(){
        let mut work=2_000_000;
        let x=constant(1,&mut work);let y=constant(2,&mut work);
        let grid=ExactTensorGridLearning::new(vec![x.clone()],vec![y.clone()],
            vec![vec![1,2];8],&mut work).unwrap();
        // 3*3 -> 1*9, so the first two-axis product is unchanged.
        let (next,s)=grid.update_weights(&[(0,vec![1,0]),(1,vec![4,5])],&mut work).unwrap();
        assert_eq!((s.computed_tree_nodes,s.equal_tree_products,s.cutoff_tree_products),(2,2,4));
        assert!(s.reused_model);
        let before=grid.pairs[0].tree.as_ref().unwrap();
        let after=next.pairs[0].tree.as_ref().unwrap();
        assert!(!GridArc::ptr_eq(before,after));
        assert!(GridArc::ptr_eq(&before.product,&after.product));
        // Subsequent edit must use the NEW 9-weight sibling, not
        // its old value 3, even though their parent output was equal.
        let (next,_)=next.update_weights(&[(0,vec![2,0])],&mut work).unwrap();
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&[x],&[y],next.weights(),&mut work).unwrap();
        assert_eq!(next.statistics(),&fresh);
        assert_eq!(next.statistics().total_weight(),2*9*3i128.pow(6));
    }
}


#[cfg(test)]
mod shared_grid_expression_tests{
    use super::*;
    fn constant(scale:i128,work:&mut usize)->TensorTrain{
        TensorTrain::from_separable_sum(&[scale],&[vec![vec![1,1];8]],work).unwrap()
    }
    #[test]
    fn exact_local_and_ordered_product_keys_share_payloads(){
        let mut work=1_000_000;
        let a=constant(1,&mut work);
        let mut memo=GridExpressionMemo::default();
        let k=memo.local_key(&a.cores[0],&a.cores[0],&[1,2],&mut work).unwrap();
        let t=GridTransfer::new(&a.cores[0],&a.cores[0],&[1,2],&mut work).unwrap();
        let first=memo.remember_local(k.clone(),t,&mut work);
        assert!(GridArc::ptr_eq(&first,&memo.get_local(&k).unwrap()));
        let changed=memo.local_key(&a.cores[0],&a.cores[0],&[2,2],&mut work).unwrap();
        assert!(memo.get_local(&changed).is_none());
        let l=GridArc::new(GridTransfer{left:2,right:2,values:vec![1,1,0,1]});
        let r=GridArc::new(GridTransfer{left:2,right:2,values:vec![1,0,1,1]});
        let lr=memo.compose(&l,&r,&mut work).unwrap();
        let rl=memo.compose(&r,&l,&mut work).unwrap();
        assert_ne!(lr,rl);
        assert!(GridArc::ptr_eq(&lr,&memo.compose(&l,&r,&mut work).unwrap()));
        assert_eq!((memo.product_hits,memo.executed_products),(1,2));
    }
    #[test]
    fn shared_products_across_pairs_preserve_independent_dependencies(){
        let mut work=5_000_000;
        let x=constant(1,&mut work);let y=constant(2,&mut work);
        let grid=ExactTensorGridLearning::new(vec![x.clone(),x.clone()],vec![y.clone()],
            vec![vec![1,2];8],&mut work).unwrap();
        // Gram pairs (0,0) and (0,1) share their exact transfer
        // and root product values, but keep distinct dependencies.
        assert!(GridArc::ptr_eq(&grid.pairs[0].transfers[0],&grid.pairs[1].transfers[0]));
        assert!(GridArc::ptr_eq(&grid.pairs[0].tree.as_ref().unwrap().product,
            &grid.pairs[1].tree.as_ref().unwrap().product));
        let (next,s)=grid.update_weights(&[(0,vec![2,2])],&mut work).unwrap();
        assert!(s.shared_transfer_hits>0);assert!(s.shared_product_hits>0);
        assert!(s.executed_tree_products<s.computed_tree_nodes);
        let changed=x.with_core_values(7,vec![1,3],&mut work).unwrap();
        let (next,_)=next.update_structure(&[],&[(0,changed.clone())],&[],&mut work).unwrap();
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&[changed,x],&[y],next.weights(),&mut work).unwrap();
        assert_eq!(next.statistics(),&fresh);
        assert_eq!(next.shared_model().as_deref(),fresh.fit(&mut work).as_ref());
        assert_eq!(grid.version(),0);
    }
}


#[cfg(test)]
mod shared_grid_prefix_tests{
    use super::*;
    fn constant(scale:i128,axes:usize,work:&mut usize)->TensorTrain{
        TensorTrain::from_separable_sum(&[scale],&[vec![vec![1,1];axes]],work).unwrap()
    }
    #[test]
    fn exact_prefix_cutoff_reuses_suffix_and_shared_payloads(){
        let mut work=2_000_000;
        let x=constant(1,4,&mut work);let y=constant(2,4,&mut work);
        let grid=ExactTensorGridLearning::new(vec![x.clone(),x.clone()],vec![y.clone()],
            vec![vec![1,2];4],&mut work).unwrap();
        assert!(grid.pairs.iter().all(|p|p.tree.is_none()));
        let before=grid.storage_stats(&mut work).unwrap();
        assert!(before.unique_transfer_cells<before.logical_transfer_cells);
        assert!(before.unique_prefix_cells<before.logical_prefix_cells);
        let (next,s)=grid.update_weights(&[(0,vec![2,1])],&mut work).unwrap();
        assert_eq!(s.equal_prefixes,5);assert_eq!(s.cutoff_prefixes,15);
        assert!(s.shared_prefix_hits>0);assert!(s.reused_model);
        assert_eq!(s.computed_prefixes,5);
        assert!(GridArc::ptr_eq(&grid.pairs[0].prefixes[4],&next.pairs[0].prefixes[4]));
        let (next,_)=next.update_weights(&[(0,vec![4,1])],&mut work).unwrap();
        let fresh=ExactMultiTargetRegression::from_tensor_grid(&[x.clone(),x],&[y],next.weights(),&mut work).unwrap();
        assert_eq!(next.statistics(),&fresh);
        assert_eq!(next.shared_model().as_deref(),fresh.fit(&mut work).as_ref());
        assert!(next.storage_stats(&mut 0).is_none());
    }
    #[test]
    fn tree_storage_counts_internal_products_once_per_unique_payload(){
        let mut work=2_000_000;
        let x=constant(1,8,&mut work);let y=constant(2,8,&mut work);
        let grid=ExactTensorGridLearning::new(vec![x.clone(),x],vec![y],vec![vec![1,1];8],&mut work).unwrap();
        let s=grid.storage_stats(&mut work).unwrap();
        assert_eq!(s.transfer_references,5*(8+7));
        assert_eq!(s.prefix_references,0);
        assert!(s.unique_transfer_payloads<s.transfer_references);
        assert!(s.unique_transfer_cells<s.logical_transfer_cells);
    }
}
