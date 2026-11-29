//! Finite-horizon personalized PageRank, distinct from stationary PPR.
//! The exact path constructs the affine recurrence from the original
//! admitted binary64 transition probabilities, not from rounded
//! quotient sums. Its rational certificate may fail on overflow.
//! Fallback executes exactly the requested number of binary64 steps.
use super::{GraphError,Rank,Seed,WeightedGraph};
use crate::{basis::Rational as Q,observable::KrylovCertificate};
use std::sync::{Arc,Mutex};

const MAX_DIM:usize=32;
const MAX_VERTICES:usize=4096;
const MAX_EXACT_WORK:usize=65_536;
const MAX_CERTIFICATES:usize=4;
#[derive(Clone,Debug)]
struct Entry{
    matrix:Vec<Q>,
    start:Vec<Q>,
    certificate:Arc<KrylovCertificate>,
}
#[derive(Clone,Debug,Default)]
pub(super) struct CertificateCache{
    entries:Arc<Mutex<Vec<Arc<Entry>>>>,
}
#[derive(Clone,Copy,Debug,Default)]
struct Reuse{hit:bool,revalidated:bool}
impl CertificateCache{
    pub(super) fn len(&self)->usize{self.entries.lock().map_or(0,|v|v.len())}
    fn insert(&self,matrix:&[Q],start:&[Q],certificate:Arc<KrylovCertificate>){
        if let Ok(mut entries)=self.entries.lock(){
            if let Some(i)=entries.iter().position(|e|e.matrix==matrix&&e.start==start){entries.remove(i);}
            if entries.len()>=MAX_CERTIFICATES{entries.remove(0);}
            entries.push(Arc::new(Entry{matrix:matrix.to_vec(),start:start.to_vec(),certificate}));
        }
    }
    fn evaluate(&self,matrix:&[Q],start:&[Q],steps:u64,allowance:usize)->Option<(Vec<Q>,usize,usize,Reuse)>{
        let d=start.len();
        // Account for bounded exact key comparisons, copies and lookup.
        let overhead=(matrix.len()+d).checked_mul(2*MAX_CERTIFICATES+2)?;
        let mut left=allowance.checked_sub(overhead)?;
        let (hit,candidate)=if let Ok(mut entries)=self.entries.lock(){
            if let Some(i)=entries.iter().position(|e|e.matrix==matrix&&e.start==start){
                let e=entries.remove(i);let hit=e.certificate.clone();entries.push(e);
                (Some(hit),None)
            }else{
                let c=entries.iter().rev().find(|e|e.start==start&&e.matrix.len()==matrix.len()).map(|e|e.certificate.clone());
                (None,c)
            }
        }else{(None,None)};
        let mut reuse=Reuse::default();
        let certificate=if let Some(c)=hit{
            reuse.hit=true;c
        }else{
            // Spend at most one quarter of the remaining budget on
            // exact revalidation of a single prior orbit.
            let mut verified=None;
            if let Some(c)=candidate{
                let cap=left/4;
                if let Some(used)=c.revalidate(matrix,start,cap){
                    left=left.checked_sub(used)?;
                    reuse.revalidated=true;verified=Some(c);
                }else{left=left.checked_sub(cap)?;}
            }
            let c=if let Some(c)=verified{c}else{
                let (c,used)=KrylovCertificate::discover(matrix,d,start,left)?;
                left=left.checked_sub(used)?;Arc::new(c)
            };
            // The certificate is valid independently of whether a
            // particular large exponent fits bounded arithmetic.
            self.insert(matrix,start,c.clone());
            c
        };
        let (out,used)=certificate.evaluate(steps,left)?;
        left=left.checked_sub(used)?;
        Some((out,certificate.rank(),allowance-left,reuse))
    }
}
#[derive(Clone,Debug)]
pub struct PprState{
    pub scores:Vec<Rank>,
    /// Requested discrete time, not the number of executed operations.
    pub steps:u64,
    pub krylov_rank:Option<usize>,
    pub state_dimension:usize,
    /// Exact path evaluated the admitted binary64 input as rationals,
    /// then converted the result to binary64 once. Not a promise of
    /// bitwise equality with repeated floating-point iteration.
    pub exact_rational:bool,
    pub reused_krylov_certificate:bool,
    pub revalidated_krylov_certificate:bool,
    pub probability_mass:f64,
    pub work_units:usize,
}
fn finish(g:&WeightedGraph,score:Vec<f64>,steps:u64,rank:Option<usize>,dimension:usize,work:usize,reuse:Reuse)->Result<PprState,GraphError>{
    if score.iter().any(|v|!v.is_finite()||*v<0.0){return Err(GraphError::NumericalFailure);}
    let probability_mass=score.iter().sum::<f64>();
    if !probability_mass.is_finite(){return Err(GraphError::NumericalFailure);}
    Ok(PprState{scores:g.nodes.iter().zip(score).map(|(&node,score)|Rank{node,score}).collect(),
        steps,krylov_rank:rank,state_dimension:dimension,exact_rational:rank.is_some(),reused_krylov_certificate:reuse.hit,revalidated_krylov_certificate:reuse.revalidated,probability_mass,work_units:work})
}
fn exact(g:&WeightedGraph,p:&[f64],alpha:f64,steps:u64,allowance:usize)->Option<(Vec<f64>,usize,usize,usize,Reuse)>{
    let n=g.node_count();let groups=g.transition_profile_count();
    let d=groups.checked_add(1)?;
    if n>MAX_VERTICES||d>MAX_DIM{return None;}
    let setup=8usize.checked_mul(n.checked_add(g.stored_edge_count())?.checked_add(d*d)?)?;
    let remaining=allowance.checked_sub(setup)?;
    let alpha=Q::from_probability(alpha)?;
    let restart=Q::ONE.add(alpha.neg()?)?;
    let p=p.iter().map(|&v|Q::from_probability(v)).collect::<Option<Vec<_>>>()?;
    let profile=|i:usize|g.profile_of.as_ref().map_or(i,|m|m[i]);
    let mut initial=vec![Q::ZERO;d];
    for (i,&v) in p.iter().enumerate(){let j=profile(i);initial[j]=initial[j].add(v)?;}
    initial[groups]=Q::ONE;
    let mut a=vec![Q::ZERO;d*d];
    // z' = alpha B^T_profile z + alpha dangling(z) s + (1-alpha)s.
    // The last homogeneous coordinate is always one.
    a[groups*d+groups]=Q::ONE;
    for i in 0..groups{a[i*d+groups]=restart.mul(initial[i])?;}
    for j in 0..groups{
        let lo=g.offsets[j];let hi=g.offsets[j+1];
        if lo==hi{
            for i in 0..groups{a[i*d+j]=alpha.mul(initial[i])?;}
        }else{
            for k in lo..hi{
                let i=profile(g.targets[k]);
                let v=alpha.mul(Q::from_probability(g.probabilities[k])?)?;
                a[i*d+j]=a[i*d+j].add(v)?;
            }
        }
    }
    // Lift from time t-1; a direct lift at t advances one extra step.
    let (z,rank,used,reuse)=g.krylov_cache.evaluate(&a,&initial,steps.checked_sub(1)?,remaining)?;
    if z[groups]!=Q::ONE{return None;}
    let mut dangling=Q::ZERO;
    for j in 0..groups{
        if g.offsets[j]==g.offsets[j+1]{dangling=dangling.add(z[j])?;}
    }
    let reset=restart.add(alpha.mul(dangling)?)?;
    let mut score=p.iter().map(|&v|reset.mul(v)).collect::<Option<Vec<_>>>()?;
    for j in 0..groups{
        if z[j].is_zero(){continue;}
        let mass=alpha.mul(z[j])?;
        for k in g.offsets[j]..g.offsets[j+1]{
            let i=g.targets[k];
            score[i]=score[i].add(mass.mul(Q::from_probability(g.probabilities[k])?)?)?;
        }
    }
    let score=score.into_iter().map(Q::as_f64).collect::<Vec<_>>();
    if score.iter().any(|v|!v.is_finite()||*v<0.0){return None;}
    Some((score,rank,d,setup.checked_add(used)?,reuse))
}
impl WeightedGraph{
    /// Obtain the state after exactly the requested number of transitions,
    /// starting at the personalized restart vector. No convergence cutoff
    /// or stationary solve. Huge horizons require an algebraic shortcut.
    pub fn personalized_pagerank_at(&self,seeds:&[Seed],damping:f64,steps:u64,max_work:usize)->Result<PprState,GraphError>{
        if !damping.is_finite()||damping<0.0||damping>=1.0||max_work==0{return Err(GraphError::InvalidOptions);}
        let p=self.restart(seeds)?;
        let n=self.node_count();
        if steps==0||damping==0.0{return finish(self,p,steps,None,n,0,Reuse::default());}
        let per=self.iteration_work_units().ok_or(GraphError::WorkLimit)?;
        let baseline=usize::try_from(steps).ok().and_then(|s|per.checked_mul(s));
        let mut spent=0usize;
        if steps>=32&&n<=MAX_VERTICES&&self.transition_profile_count()<MAX_DIM{
            let mut allowance=(max_work/4).min(MAX_EXACT_WORK).min(baseline.unwrap_or(usize::MAX)/4);
            // If ordinary iteration already fits, preserve enough
            // budget for it even after an unsuccessful exact attempt.
            if let Some(full)=baseline.filter(|&v|v<=max_work){
                allowance=allowance.min(max_work-full);
            }
            let setup=8usize.saturating_mul(n.saturating_add(self.stored_edge_count()).saturating_add((self.transition_profile_count()+1).pow(2)));
            if allowance>setup{
                if let Some((score,rank,dimension,work,reuse))=exact(self,&p,damping,steps,allowance){
                    return finish(self,score,steps,Some(rank),dimension,work,reuse);
                }
                spent=allowance;
            }
        }
        let total=baseline.and_then(|v|v.checked_add(spent)).ok_or(GraphError::WorkLimit)?;
        if total>max_work{return Err(GraphError::WorkLimit);}
        let mut score=p.clone();let mut next=vec![0.0;n];
        let mut mass=vec![0.0;self.profile_of.as_ref().map_or(0,|_|self.transition_profile_count())];
        for _ in 0..steps{
            self.transition_step(&score,&p,damping,&mut next,&mut mass);
            if next.iter().any(|v|!v.is_finite()||*v<0.0){return Err(GraphError::NumericalFailure);}
            std::mem::swap(&mut score,&mut next);
        }
        finish(self,score,steps,None,n,total,Reuse::default())
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::graph::Edge;
    fn e(source:i64,target:i64)->Edge{Edge{source,target,weight:1.0}}
    fn s(node:i64)->Seed{Seed{node,weight:1.0}}
    #[test]
    fn exact_billion_step_idempotent_orbit(){
        let g=WeightedGraph::new(&[1,2],&[e(1,2),e(2,2)]).unwrap();
        let r=g.personalized_pagerank_at(&[s(1)],0.5,1_000_000_000,100_000).unwrap();
        assert_eq!(r.steps,1_000_000_000);assert!(r.exact_rational);
        assert_eq!(r.krylov_rank,Some(2));
        assert_eq!(r.scores[0].score,0.5);assert_eq!(r.scores[1].score,0.5);
        assert!(r.work_units<100_000);
    }
    #[test]
    fn exact_orbit_reused_across_horizons_and_revalidated_across_versions(){
        let g=WeightedGraph::new(&[1,2,3],&[e(1,2),e(2,2),e(3,3)]).unwrap();
        let a=g.personalized_pagerank_at(&[s(1)],0.5,1_000_000,100_000).unwrap();
        assert!(a.exact_rational&&!a.reused_krylov_certificate);
        let b=g.personalized_pagerank_at(&[s(1)],0.5,1_000_000,100_000).unwrap();
        assert!(b.reused_krylov_certificate&&b.work_units<a.work_units);
        let later=g.personalized_pagerank_at(&[s(1)],0.5,2_000_000,100_000).unwrap();
        assert!(later.reused_krylov_certificate);assert_eq!(a.scores,later.scores);
        let next=g.updated_snapshot(&[1,2,3],&[e(1,2),e(2,2),e(3,1)]).unwrap();
        let c=next.personalized_pagerank_at(&[s(1)],0.5,1_000_000,100_000).unwrap();
        assert!(c.revalidated_krylov_certificate&&!c.reused_krylov_certificate);
        assert_eq!(a.scores,c.scores);
        // Changed reachable dynamics cannot reuse the old orbit.
        let changed=next.updated_snapshot(&[1,2,3],&[e(1,3),e(2,2),e(3,3)]).unwrap();
        let v=changed.personalized_pagerank_at(&[s(1)],0.5,1_000_000,100_000).unwrap();
        assert!(v.exact_rational&&!v.revalidated_krylov_certificate&&!v.reused_krylov_certificate);
        assert_eq!(v.scores[2].score,0.5);assert_eq!(v.scores[1].score,0.0);
    }
    #[test]
    fn cache_does_not_confuse_personalization_and_bounds_entries(){
        let g=WeightedGraph::new(&[1,2],&[e(1,2),e(2,2)]).unwrap();
        for damping in [0.125,0.25,0.375,0.5,0.625]{
            let v=g.personalized_pagerank_at(&[s(1)],damping,1_000_000,100_000).unwrap();
            assert!(v.exact_rational&&!v.reused_krylov_certificate);
            assert_eq!(v.scores[1].score,damping);
        }
        assert_eq!(g.cached_krylov_count(),4);
        let v=g.personalized_pagerank_at(&[s(2)],0.5,1_000_000,100_000).unwrap();
        assert!(v.exact_rational&&!v.reused_krylov_certificate);
        assert_eq!(v.scores[1].score,1.0);assert_eq!(g.cached_krylov_count(),4);
    }
    #[test]
    fn finite_cycle_is_not_stationary_and_fallback_has_budget(){
        let g=WeightedGraph::new(&[1,2],&[e(1,2),e(2,1)]).unwrap();
        let a=g.personalized_pagerank_at(&[s(1)],0.5,0,100_000).unwrap();
        let b=g.personalized_pagerank_at(&[s(1)],0.5,1,100_000).unwrap();
        let c=g.personalized_pagerank_at(&[s(1)],0.5,2,100_000).unwrap();
        assert_eq!(a.scores[0].score,1.0);assert_eq!(b.scores[0].score,0.5);assert_eq!(c.scores[0].score,0.75);
        let x=g.personalized_pagerank_at(&[s(1)],0.5,40,100_000).unwrap();
        let budget=g.iteration_work_units().unwrap()*100;
        let tight=g.personalized_pagerank_at(&[s(1)],0.85,100,budget).unwrap();
        assert_eq!(tight.work_units,budget);
        assert!(!tight.exact_rational);
        let mut score=vec![1.0,0.0];
        for _ in 0..40{score=vec![0.5+0.5*score[1],0.5*score[0]];}
        assert!((x.scores[0].score-score[0]).abs()<1e-14);
        assert!(matches!(g.personalized_pagerank_at(&[s(1)],0.85,1_000_000_000,100_000),Err(GraphError::WorkLimit)));
    }
    #[test]
    fn dangling_and_arbitrary_seed_mass_exact_lift(){
        let g=WeightedGraph::new(&[1,2,3],&[e(1,2),e(2,2)]).unwrap();
        let seeds=[s(1),s(3)];
        let p=g.restart(&seeds).unwrap();
        let (x,_,_,_,_)=exact(&g,&p,0.5,20,65_536).unwrap();
        let r=g.personalized_pagerank_at(&seeds,0.5,20,100_000).unwrap();
        assert!(x.iter().zip(r.scores).all(|(a,b)|(a-b.score).abs()<1e-14));
    }
}
