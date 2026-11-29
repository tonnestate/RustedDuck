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

/// Partial pivoting; decline small or nonfinite pivots, and leave all
/// conditioning/error acceptance decisions to the original residual.
pub(super) fn solve(mut a:Vec<Vec<f64>>,mut b:Vec<f64>)->Option<Vec<f64>>{
    let n=b.len();
    if n==0||n>MAX_DIRECT_DIM||a.len()!=n||a.iter().any(|r|r.len()!=n){return None;}
    if a.iter().flatten().chain(&b).any(|x|!x.is_finite()){return None;}
    let scale=a.iter().flatten().map(|x|x.abs()).fold(1.0f64,f64::max);
    for k in 0..n{
        let pivot=(k..n).max_by(|&i,&j|a[i][k].abs().total_cmp(&a[j][k].abs()))?;
        if a[pivot][k].abs()<=32.0*f64::EPSILON*scale{return None;}
        a.swap(k,pivot);b.swap(k,pivot);
        let diagonal=a[k][k];
        for i in k+1..n{
            let f=a[i][k]/diagonal;
            a[i][k]=0.0;
            for j in k+1..n{
                let old=a[k][j];
                a[i][j]-=f*old;
            }
            let old=b[k];b[i]-=f*old;
        }
    }
    let mut x=vec![0.0;n];
    for i in (0..n).rev(){
        let mut v=b[i];
        for j in i+1..n{v-=a[i][j]*x[j];}
        x[i]=v/a[i][i];
        if !x[i].is_finite(){return None;}
    }
    Some(x)
}

/// Independently validate the lifted candidate under the original
/// admitted CSR transition operator. In exact arithmetic a contraction
/// with factor alpha implies ||r-r*||_1 <= residual/(1-alpha).
/// The binary64 estimate does not certify rounding error.
pub(super) fn finalize(g:&WeightedGraph,p:&[f64],o:PprOptions,mut score:Vec<f64>,work:usize,
    dim:usize,basis:bool,quotient:bool)->Option<PprResult>{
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
        work_units:work,state_dimension:dim,used_profile_quotient:quotient,used_linear_basis:basis,used_resolvent:true})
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
        let z=solve(a,rhs)?;
        // Lift x = p + alpha B^T z, before dangling normalization.
        let mut score=p.to_vec();
        for (i,&v) in z.iter().enumerate(){
            for k in g.offsets[i]..g.offsets[i+1]{
                score[g.targets[k]]+=o.damping*v*g.probabilities[k];
            }
        }
        finalize(g,p,o,score,cost,dim,false,true)
    })();
    (result,cost)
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
