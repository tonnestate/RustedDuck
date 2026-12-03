//! Direct stationary PPR on certified reduced transition operators.
//! For the substochastic matrix P (zero rows at dangling vertices),
//! x=(I-alpha P^T)^-1 p, r=x/sum(x). The normalization is equivalent
//! to query-specific dangling redistribution in exact arithmetic.
//! This is a bounded numerical solve, not exact rational inversion.
use super::{PprOptions,PprResult,Rank,WeightedGraph};
use crate::execution_cache::{ExecutionCache,ExecutionCacheStats};

const MAX_DIRECT_DIM:usize=32;
pub(super) fn cost(dim:usize,n:usize,full:usize,extra:usize)->usize{
    4usize.saturating_mul(dim.saturating_pow(3))
        .saturating_add(8*n).saturating_add(3*full).saturating_add(extra)
}

// Four small factorizations per immutable graph snapshot. No result or
// seed cache: the right-hand side and dangling normalization are new
// for every request. Exact matrix bit keys prevent stale reuse.
const MAX_CACHED_FACTORS:usize=4;
const MAX_FACTOR_WEIGHT:usize=256*1024;
#[derive(Clone,Debug)]
struct Lu{
    matrix:Vec<Vec<f64>>,
    swaps:Vec<usize>,
}
impl Lu{
    fn factor(mut a:Vec<Vec<f64>>)->Option<Self>{
        let n=a.len();
        if n==0||n>MAX_DIRECT_DIM||a.iter().any(|r|r.len()!=n){return None;}
        if a.iter().flatten().any(|x|!x.is_finite()){return None;}
        let scale=a.iter().flatten().map(|x|x.abs()).fold(1.0f64,f64::max);
        let mut swaps=Vec::with_capacity(n);
        for k in 0..n{
            let pivot=(k..n).max_by(|&i,&j|a[i][k].abs().total_cmp(&a[j][k].abs()))?;
            if !a[pivot][k].is_finite()||a[pivot][k].abs()<=32.0*f64::EPSILON*scale{return None;}
            a.swap(k,pivot);swaps.push(pivot);
            let diagonal=a[k][k];
            for i in k+1..n{
                let f=a[i][k]/diagonal;
                a[i][k]=f;
                for j in k+1..n{
                    let old=a[k][j];
                    a[i][j]-=f*old;
                }
            }
        }
        if a.iter().flatten().any(|v|!v.is_finite()){return None;}
        Some(Self{matrix:a,swaps})
    }
    fn solve(&self,mut b:Vec<f64>)->Option<Vec<f64>>{
        let n=self.matrix.len();
        if b.len()!=n||b.iter().any(|v|!v.is_finite()){return None;}
        for (k,&pivot) in self.swaps.iter().enumerate(){b.swap(k,pivot);}
        for i in 0..n{
            let mut v=b[i];
            for j in 0..i{v-=self.matrix[i][j]*b[j];}
            b[i]=v;
        }
        for i in (0..n).rev(){
            let mut v=b[i];
            for j in i+1..n{v-=self.matrix[i][j]*b[j];}
            b[i]=v/self.matrix[i][i];
            if !b[i].is_finite(){return None;}
        }
        Some(b)
    }
}
#[derive(Clone,Debug,PartialEq,Eq)]
struct MatrixKey{dim:usize,bits:Vec<u64>}
impl MatrixKey{
    fn new(a:&[Vec<f64>])->Option<Self>{
        let dim=a.len();
        if dim==0||dim>MAX_DIRECT_DIM||a.iter().any(|r|r.len()!=dim){return None;}
        if a.iter().flatten().any(|v|!v.is_finite()){return None;}
        Some(Self{dim,bits:a.iter().flatten().map(|v|v.to_bits()).collect()})
    }
}
// A correction never references another correction. This bounds
// the number of triangular solves and prevents unbounded version chains.
const MAX_UPDATE_RANK:usize=2;
const MIN_UPDATE_DIM:usize=8;
#[derive(Clone,Debug)]
struct Woodbury{
    base:std::sync::Arc<Lu>,
    columns:Vec<usize>,
    w:Vec<Vec<f64>>,
    schur:Lu,
}
impl Woodbury{
    /// A' = A + D E^T where E selects changed columns.
    /// W = A^-1 D, S = I + E^T W.
    fn build(base:std::sync::Arc<Lu>,old:&MatrixKey,new:&MatrixKey,columns:Vec<usize>)->Option<Self>{
        let n=new.dim;
        let mut w=Vec::new();
        for &j in &columns{
            let d=(0..n).map(|i|f64::from_bits(new.bits[i*n+j])-f64::from_bits(old.bits[i*n+j])).collect();
            w.push(base.solve(d)?);
        }
        let k=columns.len();
        let mut s=vec![vec![0.0;k];k];
        for i in 0..k{for j in 0..k{s[i][j]=w[j][columns[i]]+if i==j{1.0}else{0.0};}}
        let schur=Lu::factor(s)?;
        Some(Self{base,columns,w,schur})
    }
    fn solve(&self,b:Vec<f64>)->Option<Vec<f64>>{
        let mut x=self.base.solve(b)?;
        let rhs=self.columns.iter().map(|&i|x[i]).collect();
        let y=self.schur.solve(rhs)?;
        for (w,&a) in self.w.iter().zip(&y){
            for (v,&b) in x.iter_mut().zip(w){*v-=a*b;}
        }
        x.iter().all(|v|v.is_finite()).then_some(x)
    }
}
#[derive(Clone,Debug)]
enum CachedFactor{
    Direct(std::sync::Arc<Lu>),
    Updated(std::sync::Arc<Woodbury>),
}
impl CachedFactor{
    fn solve(&self,b:Vec<f64>)->Option<Vec<f64>>{
        match self{Self::Direct(f)=>f.solve(b),Self::Updated(f)=>f.solve(b)}
    }
    fn rank(&self)->usize{match self{Self::Direct(_)=>0,Self::Updated(f)=>f.columns.len()}}
    // Charge shared bases again rather than undercount a retained LU.
    fn weight(&self,n:usize)->usize{
        let k=self.rank();
        256+8*(2*n*n+n*k+k*k)+64*(n+k+1)
    }
}
#[derive(Clone,Copy,Debug,Default)]
pub(super) struct FactorUse{
    pub reused:bool,
    pub rank:usize,
    /// Modeled factorization, search and substitution work.
    pub work:usize,
}
fn changed_columns(old:&MatrixKey,new:&MatrixKey)->Option<Vec<usize>>{
    if old.dim!=new.dim{return None;}
    let n=new.dim;
    let mut columns=Vec::new();
    for j in 0..n{
        if (0..n).any(|i|old.bits[i*n+j]!=new.bits[i*n+j]){
            columns.push(j);
            if columns.len()>MAX_UPDATE_RANK{return None;}
        }
    }
    (!columns.is_empty()).then_some(columns)
}
fn full_factor_cost(n:usize)->usize{4*n*n*n}
fn update_cost(n:usize,k:usize)->usize{4*n*n*(k+1)+4*k*k*k+4*n*k}
fn hit_cost(n:usize,k:usize)->usize{4*n*n+4*n*k+4*k*k}
#[derive(Clone,Debug,Default)]
pub(super) struct FactorCache{
    entries:ExecutionCache<MatrixKey,CachedFactor,MAX_CACHED_FACTORS,MAX_FACTOR_WEIGHT>,
}
impl FactorCache{
    pub(super) fn len(&self)->usize{self.entries.len()}
    pub(super) fn stats(&self)->ExecutionCacheStats{self.entries.stats()}
    #[cfg(test)]
    pub(super) fn solve(&self,a:Vec<Vec<f64>>,b:Vec<f64>)->(Option<Vec<f64>>,bool){
        let (x,u)=self.solve_ranked(a,b,usize::MAX);(x,u.reused)
    }
    pub(super) fn solve_ranked(&self,a:Vec<Vec<f64>>,b:Vec<f64>,budget:usize)->(Option<Vec<f64>>,FactorUse){
        let Some(key)=MatrixKey::new(&a)else{return (None,FactorUse::default());};
        let n=key.dim;let full=full_factor_cost(n);
        if let Some(factor)=self.entries.get(&key){
            let rank=factor.rank();let work=hit_cost(n,rank);
            if work>budget{return (None,FactorUse::default());}
            return (factor.solve(b),FactorUse{reused:true,rank,work});
        }
        let entries=self.entries.candidates();
        let mut spent=0usize;
        let mut best=None;
        // Search only uncorrected LU bases; reserve enough work to
        // refactor on failure whenever the allowance permits.
        if n>=MIN_UPDATE_DIM{
            for (old,factor) in entries.iter().rev(){
                let CachedFactor::Direct(base)=factor.as_ref() else{continue;};
                if old.dim!=n{continue;}
                let scan=n*n;
                if spent.saturating_add(scan)>budget{break;}
                spent+=scan;
                if let Some(columns)=changed_columns(old,&key){
                    if best.as_ref().is_none_or(|(_,_,c):&(MatrixKey,std::sync::Arc<Lu>,Vec<usize>)|columns.len()<c.len()){
                        best=Some((old.as_ref().clone(),base.clone(),columns));
                    }
                }
            }
        }
        if let Some((old,base,columns))=best{
            let rank=columns.len();let work=update_cost(n,rank);
            if spent.saturating_add(work)<full&&spent.saturating_add(work)<=budget{
                spent+=work;
                if let Some(update)=Woodbury::build(base,&old,&key,columns){
                    if let Some(x)=update.solve(b.clone()){
                        let factor=CachedFactor::Updated(std::sync::Arc::new(update));
                        let weight=factor.weight(n);
                        self.entries.insert(key,factor,weight);
                        return (Some(x),FactorUse{reused:true,rank,work:spent});
                    }
                }
            }
        }
        // Failed/singular update: refactor if budget permits, otherwise
        // return to the ordinary PPR fallback. No partial result escapes.
        if spent.saturating_add(full)>budget{return (None,FactorUse{work:spent,..FactorUse::default()});}
        spent+=full;
        let Some(factor)=Lu::factor(a)else{return (None,FactorUse{work:spent,..FactorUse::default()});};
        let factor=CachedFactor::Direct(std::sync::Arc::new(factor));
        let result=factor.solve(b);
        let weight=factor.weight(n);
        self.entries.insert(key,factor,weight);
        (result,FactorUse{work:spent,..FactorUse::default()})
    }
}
pub(super) fn solve(a:Vec<Vec<f64>>,b:Vec<f64>)->Option<Vec<f64>>{Lu::factor(a)?.solve(b)}

/// Keep all nonfactorization costs, and account for the actual
/// factorization path including unsuccessful candidate searches.
pub(super) fn nonfactor_cost(full:usize,dim:usize)->usize{full.saturating_sub(full_factor_cost(dim))}

/// Independently validate the lifted candidate under the original
/// admitted CSR transition operator. In exact arithmetic a contraction
/// with factor alpha implies ||r-r*||_1 <= residual/(1-alpha).
/// The binary64 estimate does not certify rounding error.
pub(super) fn finalize(g:&WeightedGraph,p:&[f64],o:PprOptions,mut score:Vec<f64>,work:usize,
    dim:usize,basis:bool,quotient:bool,reused:bool,update_rank:usize)->Option<PprResult>{
    if score.iter().any(|v|!v.is_finite()||*v<0.0){return None;}
    let sum=score.iter().sum::<f64>();
    if !sum.is_finite()||sum<=0.0{return None;}
    for v in &mut score{*v/=sum;}
    let probability_mass=score.iter().sum::<f64>();
    if (probability_mass-1.0).abs()>o.tolerance.max(1e-12){return None;}
    let mut check=vec![0.0;score.len()];
    let mut scratch=vec![0.0;g.profile_of.as_ref().map_or(0,|_|g.transition_profile_count())];
    g.transition_step(&score,p,o.damping,&mut check,&mut scratch);
    if check.iter().any(|v|!v.is_finite()||*v<0.0){return None;}
    let residual=score.iter().zip(&check).map(|(a,b)|(a-b).abs()).sum::<f64>();
    let estimate=residual/(1.0-o.damping);
    if !estimate.is_finite()||estimate>o.tolerance{return None;}
    Some(PprResult{scores:g.nodes.iter().zip(score).map(|(&node,score)|Rank{node,score}).collect(),
        iterations:0,converged:true,l1_step:residual,estimated_l1_error:estimate,probability_mass,
        work_units:work,state_dimension:dim,used_profile_quotient:quotient,used_linear_basis:basis,used_resolvent:true,reused_resolvent_factorization:reused,resolvent_update_rank:update_rank})
}

pub(super) fn try_profile(g:&WeightedGraph,p:&[f64],o:PprOptions)->(Option<PprResult>,usize){
    let (Some(mapping),Some(q))=(&g.profile_of,&g.quotient)else{return (None,0);};
    let dim=g.transition_profile_count();
    if dim>MAX_DIRECT_DIM{return (None,0);}
    let n=g.node_count();
    let full=match g.iteration_work_units(){Some(v)=>v,None=>return (None,0)};
    let cost=cost(dim,n,full,g.stored_edge_count()+q.targets.len());
    let baseline=(5*dim+q.targets.len()).saturating_mul(o.max_iterations)
        .saturating_add(7*n+2*g.stored_edge_count()+4*dim);
    if cost>o.max_work/2||cost>=baseline{return (None,0);}
    let mut spent=cost;
    let result=(||{
        let mut rhs=vec![0.0;dim];
        for (&id,&v) in mapping.iter().zip(p){rhs[id]+=v;}
        let mut a=vec![vec![0.0;dim];dim];
        for i in 0..dim{
            a[i][i]+=1.0;
            for k in q.offsets[i]..q.offsets[i+1]{
                a[q.targets[k]][i]-=o.damping*q.probabilities[k];
            }
        }
        let base=nonfactor_cost(cost,dim);
        let (z,usage)=g.resolvent_cache.solve_ranked(a,rhs,(o.max_work/2).saturating_sub(base));
        spent=base.saturating_add(usage.work);
        let z=z?;
        // Lift x = p + alpha B^T z, before dangling normalization.
        let mut score=p.to_vec();
        for (i,&v) in z.iter().enumerate(){
            for k in g.offsets[i]..g.offsets[i+1]{
                score[g.targets[k]]+=o.damping*v*g.probabilities[k];
            }
        }
        finalize(g,p,o,score,spent,dim,false,true,usage.reused,usage.rank)
    })();
    (result,spent)
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::graph::{Edge,Seed};
    #[test]
    fn pivoting_and_singularity(){
        let x=solve(vec![vec![0.0,2.0],vec![1.0,3.0]],vec![4.0,7.0]).unwrap();
        assert_eq!(x,vec![1.0,2.0]);
        assert!(solve(vec![vec![1.0,2.0],vec![2.0,4.0]],vec![1.0,2.0]).is_none());
    }
    #[test]
    fn cached_pivoted_factor_supports_multiple_rhs_and_exact_keys(){
        let c=FactorCache::default();
        let a=vec![vec![0.0,2.0,1.0],vec![1.0,3.0,2.0],vec![4.0,1.0,3.0]];
        for (i,x) in [vec![1.0,2.0,3.0],vec![-2.0,4.0,0.5]].into_iter().enumerate(){
            let b=a.iter().map(|row|row.iter().zip(&x).map(|(a,b)|a*b).sum()).collect();
            let (actual,hit)=c.solve(a.clone(),b);
            assert_eq!(hit,i>0);
            for (a,b) in actual.unwrap().iter().zip(x){assert!((a-b).abs()<1e-12);}
        }
        assert_eq!(c.len(),1);
        for i in 1..=5{
            let (x,hit)=c.solve(vec![vec![i as f64]],vec![1.0]);
            assert!(!hit&&x.is_some());
        }
        assert_eq!(c.len(),MAX_CACHED_FACTORS);
        assert!(!c.solve(a,vec![1.0,2.0,3.0]).1);
    }
    #[test]
    fn repeated_graph_queries_reuse_factor_not_seed_distribution(){
        let nodes=(0..128).collect::<Vec<i64>>();
        let mut edges=Vec::new();
        for src in 0..96{for target in 96..120{
            edges.push(Edge{source:src,target,weight:1.0});
        }}
        let mut g=WeightedGraph::new(&nodes,&edges).unwrap();g.linear_basis=None;
        let o=PprOptions{max_iterations:500,..PprOptions::default()};
        let a=g.personalized_pagerank(&[Seed{node:0,weight:1.0}],o).unwrap();
        let b=g.personalized_pagerank(&[Seed{node:127,weight:1.0}],o).unwrap();
        assert!(a.used_resolvent&&b.used_resolvent);
        assert!(!a.reused_resolvent_factorization&&b.reused_resolvent_factorization);
        assert_eq!(g.cached_resolvent_count(),1);
        assert!(b.work_units<a.work_units);
        assert_eq!(b.ranked(1)[0].node,127);
        assert!(a.scores[0].score>0.0&&b.scores[0].score==0.0);
        let d=g.personalized_pagerank(&[Seed{node:0,weight:1.0}],PprOptions{damping:0.75,..o}).unwrap();
        assert!(d.used_resolvent&&!d.reused_resolvent_factorization);
        assert_eq!(g.cached_resolvent_count(),2);
    }
    #[test]
    fn rank_two_update_and_repeat_rhs_match_fresh_lu(){
        let n=16;
        let a=(0..n).map(|i|(0..n).map(|j|if i==j{3.0}else{0.01*((i+j)%5) as f64}).collect::<Vec<_>>()).collect::<Vec<_>>();
        let mut next=a.clone();
        for i in 0..n{next[i][1]+=0.01*(i+1) as f64;next[i][7]-=0.005*i as f64;}
        let cache=FactorCache::default();
        let b=vec![1.0;n];
        let (_,u)=cache.solve_ranked(a,b.clone(),usize::MAX);
        assert!(!u.reused);
        let (x,u)=cache.solve_ranked(next.clone(),b.clone(),usize::MAX);
        assert_eq!(u.rank,2);assert!(u.reused&&u.work<full_factor_cost(n));
        let reference=solve(next.clone(),b).unwrap();
        for (x,y) in x.unwrap().iter().zip(reference){assert!((x-y).abs()<1e-12);}
        let rhs=(0..n).map(|i|i as f64).collect::<Vec<_>>();
        let (x,u)=cache.solve_ranked(next.clone(),rhs.clone(),usize::MAX);
        assert!(u.reused&&u.rank==2);
        for (x,y) in x.unwrap().iter().zip(solve(next,rhs).unwrap()){assert!((x-y).abs()<1e-12);}
    }
    #[test]
    fn singular_update_is_not_published(){
        let n=16;
        let a=(0..n).map(|i|(0..n).map(|j|if i==j{1.0}else{0.0}).collect::<Vec<_>>()).collect::<Vec<_>>();
        let mut next=a.clone();next[0][0]=0.0;
        let cache=FactorCache::default();
        cache.solve_ranked(a,vec![1.0;n],usize::MAX);
        let (x,_)=cache.solve_ranked(next,vec![1.0;n],usize::MAX);
        assert!(x.is_none());assert_eq!(cache.len(),1);
    }
    #[test]
    fn changed_graph_snapshot_reuses_reduced_resolvent(){
        // Eight distinct profiles, each shared by many vertices.
        // A change in one profile changes only one column of I-alpha Q^T.
        let nodes=(0..256).collect::<Vec<i64>>();
        let make=|changed:bool|{
            let mut edges=Vec::new();
            for src in 0..256{
                let group=src/32;
                for dst in ((group+1)%8)*32..((group+1)%8)*32+16{
                    edges.push(Edge{source:src,target:dst,weight:1.0});
                }
                // Entire profile is changed, without splitting the class.
                if changed&&group==3{edges.push(Edge{source:src,target:0,weight:1.0});}
            }
            edges
        };
        let mut old=WeightedGraph::new(&nodes,&make(false)).unwrap();old.linear_basis=None;
        let o=PprOptions{max_iterations:2000,..PprOptions::default()};
        let seed=[Seed{node:0,weight:1.0}];
        let first=old.personalized_pagerank(&seed,o).unwrap();
        assert!(first.used_resolvent&&first.state_dimension==8);
        let mut next=old.updated_snapshot(&nodes,&make(true)).unwrap();next.linear_basis=None;
        let a=next.personalized_pagerank(&seed,o).unwrap();
        assert!(a.used_resolvent&&a.resolvent_update_rank==1);
        let mut fresh=WeightedGraph::new(&nodes,&make(true)).unwrap();fresh.linear_basis=None;
        let b=fresh.personalized_pagerank(&seed,o).unwrap();
        assert!(b.used_resolvent&&!b.reused_resolvent_factorization);
        assert!(a.scores.iter().zip(&b.scores).map(|(a,b)|(a.score-b.score).abs()).sum::<f64>()<2e-10);
        assert!(a.work_units<b.work_units);
        assert_eq!(old.cached_resolvent_count(),2);
    }
    #[test]
    fn direct_rank_basis_matches_original_iteration(){
        let nodes=(0..64).collect::<Vec<i64>>();
        let mut edges=Vec::new();
        for src in 0..63{
            let w=(src+1) as f64;
            for (target,weight) in [(0,64.0),(1,w),(63,64.0-w)]{
                edges.push(Edge{source:src,target,weight});
            }
        }
        let g=WeightedGraph::new(&nodes,&edges).unwrap();
        let seeds=[Seed{node:17,weight:1.0},Seed{node:63,weight:3.0}];
        let o=PprOptions::default();
        let a=g.personalized_pagerank(&seeds,o).unwrap();
        assert!(a.used_resolvent&&a.used_linear_basis&&a.converged);
        assert_eq!(a.iterations,0);assert_eq!(a.state_dimension,2);
        let mut original=g.clone();original.linear_basis=None;original.quotient=None;
        let b=original.personalized_pagerank(&seeds,o).unwrap();
        assert!(b.converged);
        assert!(a.scores.iter().zip(&b.scores).map(|(a,b)|(a.score-b.score).abs()).sum::<f64>()<2e-10);
        assert!(a.work_units<b.work_units);
    }
    #[test]
    fn quotient_direct_preserves_dangling_seeds_and_budget(){
        let nodes=(0..128).collect::<Vec<i64>>();
        let mut edges=Vec::new();
        for src in 0..96{
            for target in 96..120{edges.push(Edge{source:src,target,weight:1.0});}
        }
        let mut g=WeightedGraph::new(&nodes,&edges).unwrap();
        g.linear_basis=None;
        let seeds=[Seed{node:0,weight:1.0},Seed{node:127,weight:1.0}];
        let p=g.restart(&seeds).unwrap();
        let o=PprOptions{max_iterations:500,..PprOptions::default()};
        let (a,cost)=try_profile(&g,&p,o);
        let a=a.unwrap();assert!(a.used_resolvent&&a.used_profile_quotient);
        assert_eq!(a.iterations,0);assert_eq!(a.state_dimension,2);
        let mut original=g.clone();original.quotient=None;
        let b=original.personalized_pagerank(&seeds,o).unwrap();
        assert!(b.converged);
        assert!(a.scores.iter().zip(&b.scores).map(|(a,b)|(a.score-b.score).abs()).sum::<f64>()<2e-10);
        assert_eq!(a.work_units,cost);
        let (none,spent)=try_profile(&g,&p,PprOptions{max_work:1,..o});
        assert!(none.is_none());assert_eq!(spent,0);
    }
}
