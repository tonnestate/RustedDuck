//! Native weighted directed graph and query-personalized PageRank.
//! Separate immutable CSR topology from per-query restart probabilities.
//! This is floating-point graph ranking, not the exact semiring engine.
use std::collections::BTreeMap;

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
        Ok(Self{nodes,offsets,targets,probabilities})
    }
    pub fn node_count(&self)->usize{self.nodes.len()}
    pub fn edge_count(&self)->usize{self.targets.len()}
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
        let mut score=p.clone();
        let mut next=vec![0.0;score.len()];
        let work_per_step=score.len().checked_mul(4).and_then(|n|n.checked_add(self.targets.len())).ok_or(GraphError::WorkLimit)?;
        let mut remaining=o.max_work;
        let mut iterations=0;
        let mut step=0.0;
        let mut estimate=0.0;
        let mut converged=o.damping==0.0;
        if !converged{
            for i in 0..o.max_iterations{
                remaining=remaining.checked_sub(work_per_step).ok_or(GraphError::WorkLimit)?;
                let dangling=score.iter().enumerate().filter(|(j,_)|self.offsets[*j]==self.offsets[*j+1]).map(|(_,v)|*v).sum::<f64>();
                let reset=(1.0-o.damping)+o.damping*dangling;
                for (v,s) in next.iter_mut().zip(&p){*v=reset*s;}
                for (j,&v) in score.iter().enumerate(){
                    if v==0.0{continue;}
                    let mass=o.damping*v;
                    for k in self.offsets[j]..self.offsets[j+1]{
                        next[self.targets[k]]+=mass*self.probabilities[k];
                    }
                }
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
            iterations,converged,l1_step:step,estimated_l1_error:estimate,probability_mass})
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
