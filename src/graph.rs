//! Native weighted directed graph and query-personalized PageRank.
//! Separate immutable CSR topology from per-query restart probabilities.
//! This is floating-point graph ranking, not the exact semiring engine.
use std::collections::{BTreeMap,HashMap};
use std::hash::{Hash,Hasher,DefaultHasher};
mod linear_basis;
mod resolvent;
mod dynamic;
mod persistent_index;
mod dynamic_quotient;
mod dynamic_basis;
mod krylov;
pub use krylov::PprState;
pub use dynamic::{DynamicGraph,GraphEdit,GraphUpdateStats};

const MAX_NODES:usize=1_000_000;
const MAX_EDGES:usize=8_000_000;
const MAX_SEEDS:usize=1_000_000;
#[derive(Clone,Copy,Debug,PartialEq)]
pub struct Edge{pub source:i64,pub target:i64,pub weight:f64}
#[derive(Clone,Copy,Debug,PartialEq)]
pub struct Seed{pub node:i64,pub weight:f64}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum GraphError{EmptyGraph,DuplicateNode,UnknownNode,InvalidWeight,EmptySeeds,InvalidOptions,SizeLimit,WorkLimit,NumericalFailure}
#[derive(Clone,Copy,Debug)]
pub struct PprOptions{
    /// Probability of following an edge, rather than restarting.
    pub damping:f64,
    pub tolerance:f64,
    pub max_iterations:usize,
    /// Maximum estimated vertex/edge visits per query.
    pub max_work:usize,
}
impl Default for PprOptions{
    fn default()->Self{Self{damping:0.85,tolerance:1e-10,max_iterations:200,max_work:200_000_000}}
}
#[derive(Clone,Copy,Debug,PartialEq)]
pub struct Rank{pub node:i64,pub score:f64}
#[derive(Clone,Debug)]
pub struct PprResult{
    /// Scores in ascending node-ID order.
    pub scores:Vec<Rank>,
    pub iterations:usize,
    pub converged:bool,
    pub l1_step:f64,
    /// Real-arithmetic contraction estimate, not a certified
    /// floating-point rounding error bound.
    pub estimated_l1_error:f64,
    pub probability_mass:f64,
    /// Estimated iteration and reconstruction work, not elapsed time.
    pub work_units:usize,
    /// Number of coordinates advanced by the iterative solver.
    pub state_dimension:usize,
    pub used_profile_quotient:bool,
    pub used_linear_basis:bool,
    /// A direct stationary solve has zero power iterations. In this
    /// case l1_step is the full-space fixed-point residual.
    pub used_resolvent:bool,
    /// The immutable reduced system reused an existing LU factorization.
    pub reused_resolvent_factorization:bool,
    /// Rank of the Woodbury correction used by the direct solver, zero otherwise.
    pub resolvent_update_rank:usize,
}
impl PprResult{
    pub fn ranked(&self,limit:usize)->Vec<Rank>{
        let mut out=self.scores.clone();
        let cmp=|a:&Rank,b:&Rank|b.score.total_cmp(&a.score).then_with(||a.node.cmp(&b.node));
        let k=limit.min(out.len());
        if k==0{return Vec::new();}
        if k<out.len(){out.select_nth_unstable_by(k,cmp);out.truncate(k);}
        out.sort_unstable_by(cmp);out
    }
}
/// CSR is immutable after admission. Parallel edges contribute additive
/// transition mass. Zero-weight edges are ignored; isolated nodes remain.
#[derive(Clone,Debug)]
pub struct WeightedGraph{
    nodes:Vec<i64>,
    offsets:Vec<usize>,
    targets:Vec<usize>,
    probabilities:Vec<f64>,
    // When present, each vertex points to an interned outgoing profile.
    profile_of:Option<Vec<usize>>,
    logical_edges:usize,
    quotient:Option<ProfileQuotient>,
    linear_basis:Option<linear_basis::LinearBasis>,
    resolvent_cache:resolvent::FactorCache,
    krylov_cache:krylov::CertificateCache,
}
#[derive(Clone,Debug)]
struct ProfileQuotient{
    offsets:Vec<usize>,targets:Vec<usize>,probabilities:Vec<f64>,
}
impl WeightedGraph{
    pub fn new(nodes:&[i64],edges:&[Edge])->Result<Self,GraphError>{
        if nodes.is_empty(){return Err(GraphError::EmptyGraph);}
        if nodes.len()>MAX_NODES||edges.len()>MAX_EDGES{return Err(GraphError::SizeLimit);}
        let mut nodes=nodes.to_vec();nodes.sort_unstable();
        if nodes.windows(2).any(|p|p[0]==p[1]){return Err(GraphError::DuplicateNode);}
        let index=nodes.iter().enumerate().map(|(i,&v)|(v,i)).collect::<BTreeMap<_,_>>();
        let mut indexed=Vec::with_capacity(edges.len());
        for e in edges{
            if !e.weight.is_finite()||e.weight<0.0{return Err(GraphError::InvalidWeight);}
            let source=*index.get(&e.source).ok_or(GraphError::UnknownNode)?;
            let target=*index.get(&e.target).ok_or(GraphError::UnknownNode)?;
            if e.weight>0.0{indexed.push((source,target,e.weight));}
        }
        indexed.sort_unstable_by(|a,b|a.0.cmp(&b.0).then_with(||a.1.cmp(&b.1)).then_with(||a.2.total_cmp(&b.2)));
        let mut offsets=Vec::with_capacity(nodes.len()+1);
        let mut targets=Vec::with_capacity(indexed.len());
        let mut probabilities=Vec::with_capacity(indexed.len());
        offsets.push(0);
        let mut pos=0;
        for i in 0..nodes.len(){
            let start=pos;
            while pos<indexed.len()&&indexed[pos].0==i{pos+=1;}
            let row=&indexed[start..pos];
            if !row.is_empty(){
                // Scaling first avoids overflow for multiple MAX weights.
                let scale=row.iter().map(|e|e.2).fold(0.0f64,f64::max);
                let sum=row.iter().map(|e|e.2/scale).sum::<f64>();
                let mut j=0;
                while j<row.len(){
                    let target=row[j].1;
                    let mut weight=0.0;
                    while j<row.len()&&row[j].1==target{weight+=row[j].2/scale;j+=1;}
                    let p=weight/sum;
                    if p>0.0{targets.push(target);probabilities.push(p);}
                }
            }
            offsets.push(targets.len());
        }
        Ok(Self::from_normalized_csr(nodes,offsets,targets,probabilities,resolvent::FactorCache::default()))
    }
    // Private constructor for already validated and normalized rows.
    fn from_normalized_csr(nodes:Vec<i64>,offsets:Vec<usize>,targets:Vec<usize>,probabilities:Vec<f64>,resolvent_cache:resolvent::FactorCache)->Self{
        let logical_edges=targets.len();
        let mut graph=Self{nodes,offsets,targets,probabilities,profile_of:None,logical_edges,quotient:None,linear_basis:None,resolvent_cache,krylov_cache:krylov::CertificateCache::default()};
        graph.compress_profiles();
        graph.build_profile_quotient();
        graph.linear_basis=linear_basis::LinearBasis::discover(&graph);
        graph
    }
    /// Admit a new immutable graph from a complete replacement snapshot.
    /// The bounded matrix cache is shared, but every transition profile
    /// and basis is rebuilt. Exact matrix keys or checked low-rank
    /// corrections are the only permitted reuse across snapshots.
    pub fn updated_snapshot(&self,nodes:&[i64],edges:&[Edge])->Result<Self,GraphError>{
        let mut next=Self::new(nodes,edges)?;
        next.resolvent_cache=self.resolvent_cache.clone();
        next.krylov_cache=self.krylov_cache.clone();
        Ok(next)
    }
    pub fn node_count(&self)->usize{self.nodes.len()}
    /// Number of distinct positive source-target pairs before sharing.
    pub fn edge_count(&self)->usize{self.logical_edges}
    /// Number of stored transitions after admission of shared profiles.
    pub fn stored_edge_count(&self)->usize{self.targets.len()}
    pub fn transition_profile_count(&self)->usize{self.offsets.len()-1}
    pub fn uses_profile_compression(&self)->bool{self.profile_of.is_some()}
    /// Work accounting proxy, shared by native iteration and SQL.
    /// No assertion about wall-clock speed is made.
    pub fn iteration_work_units(&self)->Option<usize>{
        let n=self.node_count();
        if self.uses_profile_compression(){
            n.checked_mul(4)?.checked_add(self.transition_profile_count().checked_mul(3)?)?.checked_add(self.stored_edge_count())
        }else{
            n.checked_mul(5)?.checked_add(self.stored_edge_count())
        }
    }
    /// Factor identical normalized transition rows into a shared CSR.
    /// Fingerprints propose candidates; full target IDs and binary64
    /// probability bits must match. No approximate equality is admitted.
    /// Each vertex keeps its independent score and restart coordinate.
    fn compress_profiles(&mut self){
        if self.profile_of.is_some()||self.nodes.len()<2||self.targets.is_empty(){return;}
        let n=self.node_count();
        let mut candidates=HashMap::<(usize,u64),Vec<usize>>::new();
        let mut representatives=Vec::<usize>::new();
        let mut mapping=Vec::with_capacity(n);
        let mut stored=0usize;
        for i in 0..n{
            let lo=self.offsets[i];let hi=self.offsets[i+1];
            let mut hasher=DefaultHasher::new();
            for k in lo..hi{
                self.targets[k].hash(&mut hasher);
                self.probabilities[k].to_bits().hash(&mut hasher);
            }
            let key=(hi-lo,hasher.finish());
            let bucket=candidates.entry(key).or_default();
            let found=bucket.iter().copied().find(|&id|{
                let j=representatives[id];
                let a=self.offsets[j];let b=self.offsets[j+1];
                self.targets[a..b]==self.targets[lo..hi] &&
                    self.probabilities[a..b].iter().zip(&self.probabilities[lo..hi]).all(|(x,y)|x.to_bits()==y.to_bits())
            });
            let id=if let Some(id)=found{id}else{
                // Bound hash-collision comparison work; on failure
                // retain the original graph without modification.
                if bucket.len()>=8{return;}
                let id=representatives.len();
                representatives.push(i);
                bucket.push(id);
                stored+=hi-lo;
                id
            };
            mapping.push(id);
        }
        let groups=representatives.len();
        if groups==n{return;}
        // Require a strict saving in both resident CSR payload bytes
        // (including the vertex->profile map) and iteration work proxy.
        let usize_bytes=std::mem::size_of::<usize>() as u128;
        let edge_bytes=usize_bytes+std::mem::size_of::<f64>() as u128;
        let old_bytes=(n as u128+1)*usize_bytes+self.logical_edges as u128*edge_bytes;
        let new_bytes=(n as u128+groups as u128+1)*usize_bytes+stored as u128*edge_bytes;
        let old_work=5*n+self.logical_edges;
        let new_work=4*n+3*groups+stored;
        if new_bytes>=old_bytes||new_work>=old_work{return;}
        let mut offsets=Vec::with_capacity(groups+1);
        let mut targets=Vec::with_capacity(stored);
        let mut probabilities=Vec::with_capacity(stored);
        offsets.push(0);
        for j in representatives{
            let lo=self.offsets[j];let hi=self.offsets[j+1];
            targets.extend_from_slice(&self.targets[lo..hi]);
            probabilities.extend_from_slice(&self.probabilities[lo..hi]);
            offsets.push(targets.len());
        }
        self.offsets=offsets;self.targets=targets;self.probabilities=probabilities;
        self.profile_of=Some(mapping);
    }
    /// Q = B C, where B stores the unique source rows and C assigns
    /// individual vertices to those rows. This is a closed mass state,
    /// not a quotient that makes the individual vertex scores equal.
    fn build_profile_quotient(&mut self){
        let Some(mapping)=&self.profile_of else{return;};
        let groups=self.transition_profile_count();
        let mut offsets=vec![0];
        let mut targets=Vec::new();let mut probabilities=Vec::new();
        for j in 0..groups{
            let mut row=BTreeMap::<usize,f64>::new();
            for k in self.offsets[j]..self.offsets[j+1]{
                *row.entry(mapping[self.targets[k]]).or_default()+=self.probabilities[k];
            }
            for (id,p) in row{
                if !p.is_finite()||p<0.0{return;}
                if p>0.0{targets.push(id);probabilities.push(p);}
            }
            offsets.push(targets.len());
        }
        let word=std::mem::size_of::<usize>() as u128;
        let edge=word+std::mem::size_of::<f64>() as u128;
        let n=self.node_count() as u128;
        let old=(n+1)*word+self.logical_edges as u128*edge;
        let combined=(n+2*(groups as u128+1))*word+(self.stored_edge_count()+targets.len()) as u128*edge;
        let reduced=5*groups+targets.len();
        // Keep the original sharing-only representation if the
        // additional quotient would erase its resident storage gain
        // or fail to reduce the estimated iteration work.
        if combined>=old||self.iteration_work_units().is_none_or(|full|reduced>=full){return;}
        self.quotient=Some(ProfileQuotient{offsets,targets,probabilities});
    }
    /// Rank of a certified exact dyadic row factorization, if admitted.
    /// Number of reusable reduced system factorizations in this snapshot.
    pub fn cached_resolvent_count(&self)->usize{self.resolvent_cache.len()}
    pub fn cached_krylov_count(&self)->usize{self.krylov_cache.len()}
    pub fn resolvent_cache_stats(&self)->crate::ExecutionCacheStats{self.resolvent_cache.stats()}
    pub fn krylov_cache_stats(&self)->crate::ExecutionCacheStats{self.krylov_cache.stats()}
    pub fn linear_basis_rank(&self)->Option<usize>{self.linear_basis.as_ref().map(linear_basis::LinearBasis::rank)}
    pub fn has_profile_quotient(&self)->bool{self.profile_of.is_some()&&self.quotient.is_some()}
    pub fn quotient_edge_count(&self)->Option<usize>{self.quotient.as_ref().filter(|_|self.profile_of.is_some()).map(|q|q.targets.len())}
    fn lift_profile_mass(&self,mass:&[f64],p:&[f64],damping:f64,next:&mut [f64]){
        let dangling=mass.iter().enumerate().filter(|(j,_)|self.offsets[*j]==self.offsets[*j+1]).map(|(_,v)|*v).sum::<f64>();
        let reset=(1.0-damping)+damping*dangling;
        for (v,s) in next.iter_mut().zip(p){*v=reset*s;}
        for (j,&v) in mass.iter().enumerate(){
            if v==0.0{continue;}
            let weighted=damping*v;
            for k in self.offsets[j]..self.offsets[j+1]{
                next[self.targets[k]]+=weighted*self.probabilities[k];
            }
        }
    }
    /// Run only the profile mass recurrence. The final two vertex
    /// iterates are reconstructed to report the original L1 step.
    /// The algebra is exact over the admitted matrix in real arithmetic;
    /// changed summation order may introduce ordinary binary64 error.
    fn try_profile_solver(&self,p:&[f64],o:PprOptions)->Result<Option<PprResult>,GraphError>{
        let (Some(mapping),Some(q))=(&self.profile_of,&self.quotient)else{return Ok(None);};
        if o.damping==0.0||o.max_iterations<4{return Ok(None);}
        let g=self.transition_profile_count();let n=self.node_count();
        let per=5*g+q.targets.len();
        let init=n+g;
        let lift=2*(3*n+2*g+self.stored_edge_count());
        let overhead=init.checked_add(lift).ok_or(GraphError::WorkLimit)?;
        let full=self.iteration_work_units().ok_or(GraphError::WorkLimit)?;
        let candidate=per.checked_mul(o.max_iterations-1).and_then(|v|v.checked_add(overhead)).ok_or(GraphError::WorkLimit)?;
        // Conservative admission uses the configured maximum horizon.
        // On very fast convergence the one-off lifts may still cost more.
        if candidate>=full.saturating_mul(o.max_iterations)||overhead.saturating_add(per)>o.max_work{return Ok(None);}
        let mut restart=vec![0.0;g];
        for (&id,&v) in mapping.iter().zip(p){restart[id]+=v;}
        let mut current=restart.clone();let mut previous=vec![0.0;g];
        let mut used=overhead;let mut steps=0usize;
        for _ in 0..o.max_iterations-1{
            used=used.checked_add(per).ok_or(GraphError::WorkLimit)?;
            if used>o.max_work{return Err(GraphError::WorkLimit);}
            let dangling=current.iter().enumerate().filter(|(j,_)|q.offsets[*j]==q.offsets[*j+1]).map(|(_,v)|*v).sum::<f64>();
            let reset=(1.0-o.damping)+o.damping*dangling;
            for (v,s) in previous.iter_mut().zip(&restart){*v=reset*s;}
            for (j,&v) in current.iter().enumerate(){
                if v==0.0{continue;}
                let mass=o.damping*v;
                for k in q.offsets[j]..q.offsets[j+1]{previous[q.targets[k]]+=mass*q.probabilities[k];}
            }
            if previous.iter().any(|v|!v.is_finite()||*v<0.0){return Err(GraphError::NumericalFailure);}
            let delta=current.iter().zip(&previous).map(|(a,b)|(a-b).abs()).sum::<f64>();
            std::mem::swap(&mut current,&mut previous);
            steps+=1;
            // ||r_(t+1)-r_t||_1 <= damping * ||q_t-q_(t-1)||_1.
            // Use extra margin, then measure the actual lifted L1 step.
            if o.damping*o.damping*delta/(1.0-o.damping)<=o.tolerance*0.5{break;}
        }
        let mut score=vec![0.0;n];let mut before=vec![0.0;n];
        self.lift_profile_mass(&current,p,o.damping,&mut score);
        self.lift_profile_mass(&previous,p,o.damping,&mut before);
        if score.iter().chain(&before).any(|v|!v.is_finite()||*v<0.0){return Err(GraphError::NumericalFailure);}
        let step=score.iter().zip(&before).map(|(a,b)|(a-b).abs()).sum::<f64>();
        let estimate=o.damping*step/(1.0-o.damping);
        let probability_mass=score.iter().sum();
        Ok(Some(PprResult{scores:self.nodes.iter().zip(score).map(|(&node,score)|Rank{node,score}).collect(),
            iterations:steps+1,converged:estimate<=o.tolerance,l1_step:step,estimated_l1_error:estimate,
            probability_mass,work_units:used,state_dimension:g,used_profile_quotient:true,used_linear_basis:false,used_resolvent:false,reused_resolvent_factorization:false,resolvent_update_rank:0}))
    }
    fn transition_step(&self,score:&[f64],p:&[f64],damping:f64,next:&mut [f64],mass:&mut [f64]){
        let dangling=if let Some(mapping)=&self.profile_of{
            mass.fill(0.0);
            for (&id,&v) in mapping.iter().zip(score){mass[id]+=v;}
            mass.iter().enumerate().filter(|(j,_)|self.offsets[*j]==self.offsets[*j+1]).map(|(_,v)|*v).sum::<f64>()
        }else{
            score.iter().enumerate().filter(|(j,_)|self.offsets[*j]==self.offsets[*j+1]).map(|(_,v)|*v).sum::<f64>()
        };
        let reset=(1.0-damping)+damping*dangling;
        for (v,s) in next.iter_mut().zip(p){*v=reset*s;}
        let source_mass=if self.profile_of.is_some(){&*mass}else{score};
        for (j,&v) in source_mass.iter().enumerate(){
            if v==0.0{continue;}
            let weighted=damping*v;
            for k in self.offsets[j]..self.offsets[j+1]{
                next[self.targets[k]]+=weighted*self.probabilities[k];
            }
        }
    }
    fn restart(&self,seeds:&[Seed])->Result<Vec<f64>,GraphError>{
        if seeds.is_empty(){return Err(GraphError::EmptySeeds);}
        if seeds.len()>MAX_SEEDS{return Err(GraphError::SizeLimit);}
        let mut scale=0.0f64;
        for s in seeds{
            if !s.weight.is_finite()||s.weight<0.0{return Err(GraphError::InvalidWeight);}
            if self.nodes.binary_search(&s.node).is_err(){return Err(GraphError::UnknownNode);}
            scale=scale.max(s.weight);
        }
        if scale==0.0{return Err(GraphError::EmptySeeds);}
        let mut p=vec![0.0;self.nodes.len()];
        for s in seeds{
            let i=self.nodes.binary_search(&s.node).map_err(|_|GraphError::UnknownNode)?;
            p[i]+=s.weight/scale;
        }
        let total=p.iter().sum::<f64>();
        for v in &mut p{*v/=total;}
        Ok(p)
    }
    /// Power iteration with query-specific dangling redistribution.
    /// Ties are ranked deterministically by node ID. A bounded run may
    /// return converged=false; callers must inspect that metadata.
    pub fn personalized_pagerank(&self,seeds:&[Seed],o:PprOptions)->Result<PprResult,GraphError>{
        if !o.damping.is_finite()||o.damping<0.0||o.damping>=1.0||
            !o.tolerance.is_finite()||o.tolerance<=0.0||o.max_iterations==0||o.max_iterations>100_000||o.max_work==0{
            return Err(GraphError::InvalidOptions);
        }
        let p=self.restart(seeds)?;
        let mut o=o;
        let original_budget=o.max_work;
        // A direct stationary solve is optional; failed attempts are
        // charged before the established iterative fallbacks.
        if o.damping>0.0&&o.max_iterations>=32{
            if let Some(basis)=&self.linear_basis{
                let (result,spent)=basis.try_resolvent(self,&p,o);
                if let Some(result)=result{return Ok(result);}
                o.max_work=o.max_work.checked_sub(spent).ok_or(GraphError::WorkLimit)?;
            }
            let (result,spent)=resolvent::try_profile(self,&p,o);
            if let Some(mut result)=result{
                result.work_units=result.work_units.checked_add(original_budget-o.max_work).ok_or(GraphError::WorkLimit)?;
                return Ok(result);
            }
            o.max_work=o.max_work.checked_sub(spent).ok_or(GraphError::WorkLimit)?;
        }
        if let Some(basis)=&self.linear_basis{
            let (result,spent)=basis.try_solve(self,&p,o)?;
            if let Some(mut result)=result{
                result.work_units=result.work_units.checked_add(original_budget-o.max_work).ok_or(GraphError::WorkLimit)?;
                return Ok(result);
            }
            o.max_work=o.max_work.checked_sub(spent).ok_or(GraphError::WorkLimit)?;
        }
        if let Some(mut result)=self.try_profile_solver(&p,o)?{
            result.work_units=result.work_units.checked_add(original_budget-o.max_work).ok_or(GraphError::WorkLimit)?;
            return Ok(result);
        }
        let mut score=p.clone();
        let mut next=vec![0.0;score.len()];
        let work_per_step=self.iteration_work_units().ok_or(GraphError::WorkLimit)?;
        let mut mass=vec![0.0;self.profile_of.as_ref().map_or(0,|_|self.transition_profile_count())];
        let mut remaining=o.max_work;
        let mut iterations=0;
        let mut step=0.0;
        let mut estimate=0.0;
        let mut converged=o.damping==0.0;
        if !converged{
            for i in 0..o.max_iterations{
                remaining=remaining.checked_sub(work_per_step).ok_or(GraphError::WorkLimit)?;
                self.transition_step(&score,&p,o.damping,&mut next,&mut mass);
                if next.iter().any(|v|!v.is_finite()||*v<0.0){return Err(GraphError::NumericalFailure);}
                step=score.iter().zip(&next).map(|(a,b)|(a-b).abs()).sum();
                estimate=o.damping*step/(1.0-o.damping);
                std::mem::swap(&mut score,&mut next);
                iterations=i+1;
                if estimate<=o.tolerance{converged=true;break;}
            }
        }
        let probability_mass=score.iter().sum();
        Ok(PprResult{scores:self.nodes.iter().zip(score).map(|(&node,score)|Rank{node,score}).collect(),
            iterations,converged,l1_step:step,estimated_l1_error:estimate,probability_mass,
            work_units:original_budget-remaining,state_dimension:self.node_count(),used_profile_quotient:false,used_linear_basis:false,used_resolvent:false,reused_resolvent_factorization:false,resolvent_update_rank:0})
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn e(source:i64,target:i64,weight:f64)->Edge{Edge{source,target,weight}}
    fn seed(node:i64)->Seed{Seed{node,weight:1.0}}
    fn near(a:f64,b:f64){assert!((a-b).abs()<1e-9,"{a} != {b}");}
    #[test]
    fn directed_cycle_exact_solution_and_personalization(){
        let g=WeightedGraph::new(&[2,1],&[e(1,2,1.0),e(2,1,1.0)]).unwrap();
        let r=g.personalized_pagerank(&[seed(1)],PprOptions::default()).unwrap();
        assert!(r.converged);
        near(r.scores[0].score,1.0/1.85);near(r.scores[1].score,0.85/1.85);
        let s=g.personalized_pagerank(&[seed(2)],PprOptions::default()).unwrap();
        assert_eq!(s.ranked(1)[0].node,2);near(s.probability_mass,1.0);
    }
    #[test]
    fn dangling_parallel_edges_and_isolated_seed(){
        let g=WeightedGraph::new(&[1,2,3],&[e(1,2,f64::MAX),e(1,2,f64::MAX)]).unwrap();
        assert_eq!(g.edge_count(),1);
        let r=g.personalized_pagerank(&[seed(1)],PprOptions::default()).unwrap();
        near(r.scores[0].score,1.0/1.85);near(r.scores[1].score,0.85/1.85);
        near(r.scores[2].score,0.0);
        let r=g.personalized_pagerank(&[seed(3)],PprOptions::default()).unwrap();
        near(r.scores[2].score,1.0);
    }
    #[test]
    fn shared_profiles_preserve_arbitrary_vertex_personalization(){
        let nodes=(0..12).collect::<Vec<i64>>();
        let mut edges=Vec::new();
        for src in 0..8{
            // Different integer scales normalize to identical rows.
            for dst in 8..12{edges.push(e(src,dst,(src+1) as f64));}
        }
        let g=WeightedGraph::new(&nodes,&edges).unwrap();
        assert!(g.uses_profile_compression());
        assert_eq!(g.edge_count(),32);
        assert_eq!(g.stored_edge_count(),4);
        assert_eq!(g.transition_profile_count(),2);
        // Construct the exact admitted dense CSR from the shared rows;
        // compare the same transition probabilities and seed vectors.
        let mut dense=g.clone();
        let mapping=dense.profile_of.take().unwrap();
        let mut offsets=vec![0];
        let mut targets=Vec::new();let mut probabilities=Vec::new();
        for id in mapping{
            let lo=dense.offsets[id];let hi=dense.offsets[id+1];
            targets.extend_from_slice(&dense.targets[lo..hi]);
            probabilities.extend_from_slice(&dense.probabilities[lo..hi]);
            offsets.push(targets.len());
        }
        dense.offsets=offsets;dense.targets=targets;dense.probabilities=probabilities;
        assert!(g.iteration_work_units().unwrap()<dense.iteration_work_units().unwrap());
        for seeds in [vec![seed(0)],vec![seed(7)],vec![Seed{node:0,weight:1.0},Seed{node:1,weight:3.0},Seed{node:11,weight:2.0}]]{
            let a=g.personalized_pagerank(&seeds,PprOptions::default()).unwrap();
            let b=dense.personalized_pagerank(&seeds,PprOptions::default()).unwrap();
            assert!(a.converged&&b.converged);
            for (x,y) in a.scores.iter().zip(&b.scores){near(x.score,y.score);}
            near(a.probability_mass,1.0);
        }
        let r=g.personalized_pagerank(&[seed(0)],PprOptions::default()).unwrap();
        assert!(r.scores[0].score>0.0);
        assert_eq!(r.scores[1].score,0.0);
    }
    #[test]
    fn distinct_profiles_are_never_merged_by_target_support_alone(){
        let nodes=(0..12).collect::<Vec<i64>>();
        let mut edges=Vec::new();
        for src in 0..8{for dst in 8..12{
            let w=if src==7&&dst==8{2.0}else{1.0};
            edges.push(e(src,dst,w));
        }}
        let g=WeightedGraph::new(&nodes,&edges).unwrap();
        assert!(g.uses_profile_compression());
        assert_eq!(g.transition_profile_count(),3);
        assert_eq!(g.stored_edge_count(),8);
        let r=g.personalized_pagerank(&[seed(7)],PprOptions::default()).unwrap();
        near(r.scores[8].score/r.scores[9].score,2.0);
        let r=g.personalized_pagerank(&[seed(0)],PprOptions::default()).unwrap();
        near(r.scores[8].score/r.scores[9].score,1.0);
    }
    #[test]
    fn closed_profile_solver_preserves_finite_horizon_and_seed_identity(){
        let nodes=(0..120).collect::<Vec<i64>>();
        let mut edges=Vec::new();
        // Three distinct outgoing profiles, including a dangling row.
        for src in 0..80{for dst in 80..110{edges.push(e(src,dst,1.0));}}
        for src in 80..110{for dst in 0..80{edges.push(e(src,dst,1.0));}}
        let g=WeightedGraph::new(&nodes,&edges).unwrap();
        assert!(g.has_profile_quotient());
        assert_eq!(g.transition_profile_count(),3);
        assert_eq!(g.quotient_edge_count(),Some(2));
        let mut reference=g.clone();reference.quotient=None;
        let seeds=[Seed{node:0,weight:1.0},Seed{node:1,weight:3.0},Seed{node:119,weight:2.0}];
        let o=PprOptions{max_iterations:7,tolerance:1e-30,..PprOptions::default()};
        let a=g.personalized_pagerank(&seeds,o).unwrap();
        let b=reference.personalized_pagerank(&seeds,o).unwrap();
        assert!(a.used_profile_quotient);assert_eq!(a.state_dimension,3);
        assert_eq!(a.iterations,7);assert_eq!(b.iterations,7);
        for (x,y) in a.scores.iter().zip(&b.scores){near(x.score,y.score);}
        near(a.l1_step,b.l1_step);
        assert!(a.work_units<b.work_units);
        let a=g.personalized_pagerank(&seeds,PprOptions::default()).unwrap();
        let b=reference.personalized_pagerank(&seeds,PprOptions::default()).unwrap();
        assert!(a.converged&&b.converged);
        for (x,y) in a.scores.iter().zip(&b.scores){near(x.score,y.score);}
        assert!(a.scores[1].score>a.scores[0].score);
        near(a.probability_mass,1.0);
    }
    #[test]
    fn short_horizon_retains_vertex_iteration(){
        let nodes=(0..100).collect::<Vec<i64>>();
        let edges=(0..90).flat_map(|src|(90..100).map(move |dst|e(src,dst,1.0))).collect::<Vec<_>>();
        let g=WeightedGraph::new(&nodes,&edges).unwrap();
        assert!(g.has_profile_quotient());
        let r=g.personalized_pagerank(&[seed(0)],PprOptions{max_iterations:1,..PprOptions::default()}).unwrap();
        assert!(!r.used_profile_quotient);assert_eq!(r.iterations,1);
        assert_eq!(r.state_dimension,100);assert_eq!(r.work_units,g.iteration_work_units().unwrap());
        near(r.scores[0].score,0.15);near(r.scores[90].score,0.085);
    }
    #[test]
    fn weights_validation_and_bounded_convergence(){
        assert_eq!(WeightedGraph::new(&[1],&[e(1,2,1.0)]).unwrap_err(),GraphError::UnknownNode);
        assert_eq!(WeightedGraph::new(&[1],&[e(1,1,f64::NAN)]).unwrap_err(),GraphError::InvalidWeight);
        let g=WeightedGraph::new(&[1,2,3],&[e(1,2,1.0),e(1,3,3.0)]).unwrap();
        let r=g.personalized_pagerank(&[seed(1)],PprOptions::default()).unwrap();
        near(r.scores[2].score/r.scores[1].score,3.0);
        assert_eq!(g.personalized_pagerank(&[Seed{node:1,weight:0.0}],PprOptions::default()).unwrap_err(),GraphError::EmptySeeds);
        let r=g.personalized_pagerank(&[seed(1)],PprOptions{max_iterations:1,..PprOptions::default()}).unwrap();
        assert!(!r.converged);assert_eq!(r.iterations,1);
        assert_eq!(g.personalized_pagerank(&[seed(1)],PprOptions{max_work:1,..PprOptions::default()}).unwrap_err(),GraphError::WorkLimit);
    }
}
