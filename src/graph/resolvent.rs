//! Direct stationary PPR on certified reduced transition operators.
//! For the substochastic matrix P (zero rows at dangling vertices),
//! x=(I-alpha P^T)^-1 p, r=x/sum(x). The normalization is equivalent
//! to query-specific dangling redistribution in exact arithmetic.
//! This is a bounded numerical solve, not exact rational inversion.
use super::{PprOptions,PprResult,Rank,WeightedGraph};

const MAX_DIRECT_DIM:usize=32;
pub(super) fn cost(dim:usize,n:usize,full:usize,extra:usize)->usize{
    4usize.saturating_mul(dim.saturating_pow(3))
        .saturating_add(8*n).saturating_add(3*full).saturating_add(extra)
}

// Four small factorizations per immutable graph snapshot. No result or
// seed cache: the right-hand side and dangling normalization are new
// for every request. Exact matrix bit keys prevent stale reuse.
const MAX_CACHED_FACTORS:usize=4;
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
#[derive(Clone,Debug,Default)]
pub(super) struct FactorCache{
    entries:std::sync::Arc<std::sync::Mutex<Vec<(MatrixKey,std::sync::Arc<Lu>)>>>,
}
impl FactorCache{
    pub(super) fn len(&self)->usize{self.entries.lock().map_or(0,|v|v.len())}
    pub(super) fn solve(&self,a:Vec<Vec<f64>>,b:Vec<f64>)->(Option<Vec<f64>>,bool){
        let Some(key)=MatrixKey::new(&a)else{return (None,false);};
        let Ok(mut entries)=self.entries.lock()else{return (solve(a,b),false);};
        if let Some(i)=entries.iter().position(|(k,_)|k==&key){
            let entry=entries.remove(i);
            let factor=entry.1.clone();
            entries.push(entry);
            drop(entries);
            return (factor.solve(b),true);
        }
        let Some(factor)=Lu::factor(a)else{return (None,false);};
        let factor=std::sync::Arc::new(factor);
        if entries.len()>=MAX_CACHED_FACTORS{entries.remove(0);}
        entries.push((key,factor.clone()));
        drop(entries);
        (factor.solve(b),false)
    }
}
pub(super) fn solve(a:Vec<Vec<f64>>,b:Vec<f64>)->Option<Vec<f64>>{Lu::factor(a)?.solve(b)}

/// Retain the matrix construction, lookup, substitution and validation
/// allowance on a hit. Only the cubic factorization component is removed.
pub(super) fn reused_cost(full:usize,dim:usize,reused:bool)->usize{
    if reused{
        full.saturating_sub(4usize.saturating_mul(dim.saturating_pow(3)))
            .saturating_add(4usize.saturating_mul(dim.saturating_pow(2)))
    }else{full}
}

/// Independently validate the lifted candidate under the original
/// admitted CSR transition operator. In exact arithmetic a contraction
/// with factor alpha implies ||r-r*||_1 <= residual/(1-alpha).
/// The binary64 estimate does not certify rounding error.
pub(super) fn finalize(g:&WeightedGraph,p:&[f64],o:PprOptions,mut score:Vec<f64>,work:usize,
    dim:usize,basis:bool,quotient:bool,reused:bool)->Option<PprResult>{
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
        work_units:work,state_dimension:dim,used_profile_quotient:quotient,used_linear_basis:basis,used_resolvent:true,reused_resolvent_factorization:reused})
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
        let (z,reused)=g.resolvent_cache.solve(a,rhs);
        spent=reused_cost(cost,dim,reused);
        let z=z?;
        // Lift x = p + alpha B^T z, before dangling normalization.
        let mut score=p.to_vec();
        for (i,&v) in z.iter().enumerate(){
            for k in g.offsets[i]..g.offsets[i+1]{
                score[g.targets[k]]+=o.damping*v*g.probabilities[k];
            }
        }
        finalize(g,p,o,score,spent,dim,false,true,reused)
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
