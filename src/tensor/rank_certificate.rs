//! Incremental exact rank certificates for runtime tensor environments.
//! An edit of s rows replaces A=UV by [U' E][V; R], where U' has
//! zero rows at the edit positions, E selects those rows, and R holds
//! their replacements. Factor only the augmented inner dimensions.
//! Column edits use the transposed identity. All arithmetic is checked.
use super::{Matrix,MAX_DIM,factor_uncached,kernel_charge,kernel_div_exact,certificate_pivots};
use crate::execution_cache::{ExecutionCache,ExecutionCacheStats};
use std::cell::Cell;

const CACHE_ENTRIES:usize=4;
const CACHE_BYTES:usize=512*1024;
const MAX_EDIT:usize=4;
const MAX_SIDE:usize=128;

#[derive(Clone,Debug)]
struct Factors{u:Matrix,v:Matrix}
impl Factors{
    fn rank(&self)->usize{self.v.len()}
    fn cells(&self)->Option<usize>{
        self.u.iter().chain(&self.v).try_fold(0usize,|s,r|s.checked_add(r.len()))
    }
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct RuntimeCertificateStats{
    pub evolved:u64,
    pub row_updates:u64,
    pub column_updates:u64,
    pub rank_increases:u64,
    pub rank_decreases:u64,
}

std::thread_local!{
    static CACHE:ExecutionCache<Matrix,Factors,CACHE_ENTRIES,CACHE_BYTES>=ExecutionCache::default();
    static EVOLUTION:Cell<RuntimeCertificateStats>=Cell::new(RuntimeCertificateStats::default());
}
pub fn runtime_certificate_cache_stats()->ExecutionCacheStats{
    CACHE.try_with(|c|c.stats()).unwrap_or_default()
}
pub fn runtime_certificate_stats()->RuntimeCertificateStats{
    EVOLUTION.try_with(|c|c.get()).unwrap_or_default()
}

fn shape(a:&Matrix)->Option<(usize,usize)>{
    let m=a.len();let n=a.first()?.len();
    if m==0||n==0||m>MAX_SIDE||n>MAX_SIDE||m.min(n)>MAX_DIM
        ||a.iter().any(|r|r.len()!=n){return None;}
    Some((m,n))
}
fn transpose(a:&Matrix,m:usize,n:usize,work:&mut usize)->Option<Matrix>{
    if a.len()!=m||a.iter().any(|r|r.len()!=n){return None;}
    kernel_charge(work,m.checked_mul(n)?)?;
    Some((0..n).map(|j|(0..m).map(|i|a[i][j]).collect()).collect())
}
fn multiply(a:&Matrix,b:&Matrix,n:usize,work:&mut usize)->Option<Matrix>{
    let k=b.len();
    if a.iter().any(|r|r.len()!=k)||b.iter().any(|r|r.len()!=n){return None;}
    kernel_charge(work,a.len().checked_mul(n)?.checked_mul(k.checked_mul(2)?.checked_add(1)?)?)?;
    let mut out=vec![vec![0i128;n];a.len()];
    for i in 0..a.len(){for j in 0..n{
        let mut sum=0i128;
        for h in 0..k{sum=sum.checked_add(a[i][h].checked_mul(b[h][j])?)?;}
        out[i][j]=sum;
    }}
    Some(out)
}

fn verify(a:&Matrix,f:&Factors,work:&mut usize)->Option<()>{
    let (m,n)=shape(a)?;
    let k=f.rank();
    if f.u.len()!=m||f.u.iter().any(|r|r.len()!=k)||f.v.iter().any(|r|r.len()!=n)
        ||k>m.min(n){return None;}
    kernel_charge(work,m.checked_mul(n)?.checked_mul(k.checked_mul(2)?.checked_add(1)?)?)?;
    for i in 0..m{for j in 0..n{
        let mut s=0i128;
        for h in 0..k{s=s.checked_add(f.u[i][h].checked_mul(f.v[h][j])?)?;}
        if s!=a[i][j]{return None;}
    }}
    Some(())
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
enum Direction{Rows,Columns}

fn changed(a:&Matrix,old:&Matrix,work:&mut usize)->Option<(Direction,Vec<usize>)>{
    let (m,n)=shape(a)?;
    if shape(old)?!=(m,n){return None;}
    kernel_charge(work,m.checked_mul(n)?)?;
    let mut rows=vec![false;m];let mut columns=vec![false;n];
    for i in 0..m{for j in 0..n{
        if a[i][j]!=old[i][j]{rows[i]=true;columns[j]=true;}
    }}
    let r:Vec<_>=rows.iter().enumerate().filter_map(|(i,&b)|b.then_some(i)).collect();
    let c:Vec<_>=columns.iter().enumerate().filter_map(|(i,&b)|b.then_some(i)).collect();
    if r.is_empty(){return None;}
    if r.len()<=c.len()&&r.len()<=MAX_EDIT{Some((Direction::Rows,r))}
    else if c.len()<=MAX_EDIT{Some((Direction::Columns,c))}
    else{None}
}

/// Conservative logical coefficient-cell bound for the complete edit
/// trial, including transposed copies, augmented factors, both small
/// eliminations and verification. Retained cache payload is separate.
fn evolution_scratch(m:usize,n:usize,k:usize,s:usize)->Option<usize>{
    let p=k.checked_add(s)?;
    let full=m.checked_mul(n)?;
    full.checked_mul(3)?
        .checked_add((m.checked_add(n)?).checked_mul(p)?.checked_mul(8)?)?
        .checked_add(p.checked_mul(p)?.checked_mul(8)?)
}

/// Reuse an existing triangular integer row basis when every edited
/// row has exact integer coordinates. The old certificate supplies
/// all unmodified coordinates. A factorization of the small transposed
/// coordinate matrix proves whether directions have disappeared.
fn reuse_span(a:&Matrix,old:&Factors,edits:&[usize],work:&mut usize)->Option<Factors>{
    let (m,n)=shape(a)?;
    let k=old.rank();
    if k==0||old.u.len()!=m||old.u.iter().any(|r|r.len()!=k){return None;}
    let pivots=certificate_pivots(&old.v,n,work)?;
    kernel_charge(work,m.checked_mul(k)?)?;
    let mut coordinates=old.u.clone();
    for &i in edits{
        kernel_charge(work,n)?;
        let mut residual=a.get(i)?.clone();
        for (h,(&p,b)) in pivots.iter().zip(&old.v).enumerate(){
            kernel_charge(work,n.checked_mul(3)?.checked_add(2)?)?;
            let coefficient=kernel_div_exact(residual[p],b[p])?;
            coordinates[i][h]=coefficient;
            for j in 0..n{
                residual[j]=residual[j].checked_sub(coefficient.checked_mul(b[j])?)?;
            }
        }
        kernel_charge(work,n)?;
        if residual.iter().any(|&v|v!=0){return None;}
    }
    let transposed=transpose(&coordinates,m,k,work)?;
    let (d,h,_)=factor_uncached(&transposed,k,m,Some(work))?;
    let rank=h.len();
    if rank==k{
        kernel_charge(work,k.checked_mul(n)?)?;
        return Some(Factors{u:coordinates,v:old.v.clone()});
    }
    if rank==0{return Some(Factors{u:vec![Vec::new();m],v:Vec::new()});}
    let u=transpose(&h,rank,m,work)?;
    let dt=transpose(&d,k,rank,work)?;
    let v=multiply(&dt,&old.v,n,work)?;
    Some(Factors{u,v})
}

/// A' = X Y. First Y=C W with independent rows W, then
/// P=X C, P^T=D H with independent rows H. Thus
/// A'=H^T (D^T W). W has full row rank, so rank(A')=rank(P).
/// This permits old directions to disappear without an inflated rank.
fn replace_rows(a:&Matrix,old:&Factors,edits:&[usize],work:&mut usize)->Option<Factors>{
    let (m,n)=shape(a)?;
    let k=old.rank();
    let p=k.checked_add(edits.len())?;
    if p==0||p>MAX_DIM+MAX_EDIT||old.u.len()!=m
        ||old.u.iter().any(|r|r.len()!=k)||old.v.iter().any(|r|r.len()!=n){return None;}
    // Prefer a small coordinate-space update; reserve the majority
    // of the evolution allowance for the augmented-basis path.
    let allowance=*work/3;
    let mut trial=allowance;
    let reused=reuse_span(a,old,edits,&mut trial);
    *work-=allowance-trial;
    if let Some(result)=reused{return Some(result);}
    kernel_charge(work,(m.checked_add(n)?).checked_mul(p)?)?;
    let mut x=old.u.clone();
    for row in &mut x{row.resize(p,0);}
    let mut y=old.v.clone();
    for (j,&i) in edits.iter().enumerate(){
        x.get_mut(i)?.fill(0);
        x[i][k+j]=1;
        y.push(a.get(i)?.clone());
    }
    let (c,w,_)=factor_uncached(&y,p,n,Some(work))?;
    let r=w.len();
    if r==0{return Some(Factors{u:vec![Vec::new();m],v:Vec::new()});}
    let coefficients=multiply(&x,&c,r,work)?;
    let transposed=transpose(&coefficients,m,r,work)?;
    let (d,h,_)=factor_uncached(&transposed,r,m,Some(work))?;
    let rank=h.len();
    if rank==0{return Some(Factors{u:vec![Vec::new();m],v:Vec::new()});}
    let u=transpose(&h,rank,m,work)?;
    let dt=transpose(&d,r,rank,work)?;
    let v=multiply(&dt,&w,n,work)?;
    Some(Factors{u,v})
}

fn evolve(a:&Matrix,prior:&Matrix,old:&Factors,scratch:usize,work:&mut usize)
    ->Option<(Factors,Direction,usize)>
{
    let (m,n)=shape(a)?;
    let (direction,edits)=changed(a,prior,work)?;
    if evolution_scratch(m,n,old.rank(),edits.len())?>scratch{return None;}
    let next=match direction{
        Direction::Rows=>replace_rows(a,old,&edits,work)?,
        Direction::Columns=>{
            let at=transpose(a,m,n,work)?;
            let previous=Factors{
                u:transpose(&old.v,old.rank(),n,work)?,
                v:transpose(&old.u,m,old.rank(),work)?,
            };
            let f=replace_rows(&at,&previous,&edits,work)?;
            let rank=f.rank();
            Factors{u:transpose(&f.v,rank,m,work)?,v:transpose(&f.u,n,rank,work)?}
        }
    };
    verify(a,&next,work)?;
    Some((next,direction,edits.len()))
}

fn record(direction:Direction,edits:usize,old:usize,new:usize){
    let _=EVOLUTION.try_with(|c|{
        let mut s=c.get();
        s.evolved=s.evolved.saturating_add(1);
        match direction{
            Direction::Rows=>s.row_updates=s.row_updates.saturating_add(edits as u64),
            Direction::Columns=>s.column_updates=s.column_updates.saturating_add(edits as u64),
        }
        if new>old{s.rank_increases=s.rank_increases.saturating_add(1);}
        if new<old{s.rank_decreases=s.rank_decreases.saturating_add(1);}
        c.set(s);
    });
}

fn remember(matrix:&Matrix,f:&Factors,work:&mut usize)->Option<()>{
    let (m,n)=shape(matrix)?;
    if f.rank()>=m.min(n){return Some(());}
    let key_cells=m.checked_mul(n)?;
    let cells=key_cells.checked_add(f.cells()?)?;
    // Meter complete-key comparison, copying and cache insertion.
    let effort=key_cells.checked_mul(CACHE_ENTRIES+1)?.checked_add(cells)?;
    let weight=cells.checked_mul(16)?.checked_add(
        (m.checked_mul(2)?.checked_add(f.rank())?).checked_mul(64)?)?.checked_add(256)?;
    if weight>CACHE_BYTES||effort>*work{return Some(());}
    kernel_charge(work,effort)?;
    let _=CACHE.try_with(|c|c.insert(matrix.clone(),f.clone(),weight));
    Some(())
}

/// Reuse exact full-key certificates, or try a related predecessor
/// within a bounded fraction of the discovery budget. On decline use
/// the original exact elimination. Cache entries are immutable and
/// worker-local; their retained bytes are not temporary scratch cells.
pub(crate) fn factor_runtime(matrix:&Matrix,scratch:usize,work:&mut usize)
    ->Option<(Matrix,Matrix)>
{
    let (m,n)=shape(matrix)?;
    let lookup=m.checked_mul(n)?.checked_mul(CACHE_ENTRIES+1)?;
    if lookup<=*work/4{
        kernel_charge(work,lookup)?;
        if let Some(f)=CACHE.try_with(|c|c.get(matrix)).ok().flatten(){
            kernel_charge(work,f.cells()?)?;
            return Some((f.u.clone(),f.v.clone()));
        }
        let allowance=*work/3;
        let mut trial=allowance;
        let mut evolved=None;
        // Exact keys only: related candidates never authorize a hit.
        if kernel_charge(&mut trial,CACHE_ENTRIES).is_some(){
            let candidates=CACHE.try_with(|c|c.candidates()).unwrap_or_default();
            for (prior,old) in candidates.into_iter().rev().take(2){
                if let Some((next,direction,edits))=evolve(matrix,&prior,&old,scratch,&mut trial){
                    evolved=Some((next,direction,edits,old.rank()));break;
                }
            }
        }
        *work-=allowance-trial;
        if let Some((next,direction,edits,old_rank))=evolved{
            record(direction,edits,old_rank,next.rank());
            remember(matrix,&next,work)?;
            return Some((next.u,next.v));
        }
    }
    let (u,v,_)=factor_uncached(matrix,m,n,Some(work))?;
    let f=Factors{u,v};
    remember(matrix,&f,work)?;
    Some((f.u,f.v))
}

#[cfg(test)]
mod tests{
    use super::*;
    fn factor(a:&Matrix)->Factors{
        let (m,n)=shape(a).unwrap();
        let (u,v,_)=factor_uncached(a,m,n,None).unwrap();
        Factors{u,v}
    }
    fn low_rank()->Matrix{
        (0..8).map(|i|(0..8).map(|j|(i as i128+1)*(j as i128+2)).collect()).collect()
    }
    #[test]
    fn row_update_grows_then_reduces_the_true_rank(){
        let a=low_rank();let prior=factor(&a);
        let mut b=a.clone();b[3][2]+=1;b[3][6]-=2;
        let (next,d,s)=evolve(&b,&a,&prior,65536,&mut 1000000).unwrap();
        assert_eq!((next.rank(),d,s),(2,Direction::Rows,1));
        let (back,_,_)=evolve(&a,&b,&next,65536,&mut 1000000).unwrap();
        assert_eq!(back.rank(),1);
        verify(&a,&back,&mut 100000).unwrap();
    }
    #[test]
    fn column_update_and_exact_rank_match_independent_elimination(){
        let a=low_rank();let prior=factor(&a);
        let mut b=a.clone();b[0][3]+=2;b[4][3]-=1;b[7][3]+=3;
        let (next,d,s)=evolve(&b,&a,&prior,65536,&mut 1000000).unwrap();
        assert_eq!((d,s),(Direction::Columns,1));
        assert_eq!(next.rank(),factor(&b).rank());
        verify(&b,&next,&mut 100000).unwrap();
    }
    #[test]
    fn deletion_of_last_nonzero_direction_is_exact_zero(){
        let a=vec![vec![0,0,0],vec![2,-3,4],vec![0,0,0]];
        let b=vec![vec![0;3];3];
        let (next,_,_)=evolve(&b,&a,&factor(&a),65536,&mut 100000).unwrap();
        assert_eq!(next.rank(),0);verify(&b,&next,&mut 100000).unwrap();
    }
    #[test]
    fn exact_hits_and_related_runtime_certificates_are_reused(){
        let a=low_rank();
        let _=factor_runtime(&a,65536,&mut 1000000).unwrap();
        let before=runtime_certificate_cache_stats();
        let _=factor_runtime(&a,65536,&mut 1000000).unwrap();
        assert_eq!(runtime_certificate_cache_stats().hits,before.hits+1);
        let before=runtime_certificate_stats();
        let mut b=a.clone();b[2][4]+=1;
        let (u,v)=factor_runtime(&b,65536,&mut 1000000).unwrap();
        assert_eq!(v.len(),2);
        verify(&b,&Factors{u,v},&mut 100000).unwrap();
        assert_eq!(runtime_certificate_stats().evolved,before.evolved+1);
    }
    #[test]
    fn rectangular_frontier_evolution_above_32_columns(){
        let a:Matrix=(0..4).map(|i|(0..64).map(|j|(i as i128+1)*(j as i128-20)).collect()).collect();
        let mut b=a.clone();b[2][5]+=3;b[2][11]-=7;
        let (next,_,_)=evolve(&b,&a,&factor(&a),65536,&mut 1000000).unwrap();
        assert_eq!(next.rank(),2);
        verify(&b,&next,&mut 100000).unwrap();
    }
    #[test]
    fn declined_updates_leave_the_prior_certificate_unchanged(){
        let a=low_rank();let prior=factor(&a);let mut b=a.clone();b[1][2]+=1;
        assert!(evolve(&b,&a,&prior,0,&mut 100000).is_none());
        assert!(evolve(&b,&a,&prior,65536,&mut 0).is_none());
        verify(&a,&prior,&mut 100000).unwrap();
    }
    #[test]
    fn zero_predecessor_supports_column_growth(){
        let a=vec![vec![0;5];4];let mut b=a.clone();
        b[0][2]=2;b[1][2]=3;b[3][2]=-1;
        let (next,d,_)=evolve(&b,&a,&factor(&a),65536,&mut 100000).unwrap();
        assert_eq!(d,Direction::Columns);assert_eq!(next.rank(),1);
        verify(&b,&next,&mut 100000).unwrap();
    }

    #[test]
    fn in_span_edits_preserve_basis_and_remove_lost_directions(){
        let a=vec![vec![2,4,0,0],vec![0,0,3,6],vec![4,8,0,0],vec![0,0,6,12]];
        let old=factor(&a);
        assert_eq!(old.rank(),2);
        let mut b=a.clone();b[0]=vec![6,12,3,6];
        let f=reuse_span(&b,&old,&[0],&mut 100000).unwrap();
        assert_eq!(f.rank(),2);
        assert_eq!(f.v,old.v);
        verify(&b,&f,&mut 100000).unwrap();
        let mut c=a.clone();c[1].fill(0);c[3].fill(0);
        let f=reuse_span(&c,&old,&[1,3],&mut 100000).unwrap();
        assert_eq!(f.rank(),1);
        verify(&c,&f,&mut 100000).unwrap();
        let mut outside=a.clone();outside[0][1]=5;
        assert!(reuse_span(&outside,&old,&[0],&mut 100000).is_none());
    }
}
