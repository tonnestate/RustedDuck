//! Persistent rational basis certificates for versioned normalized
//! transition profiles. The basis coordinates are stable logical node
//! IDs, not class ordinals. Fixed-domain updates certify only new
//! profiles and apply exact rank-one contributions to V U and V d.
//! Unsupported arithmetic/domain changes decline or rebuild.
use super::{WeightedGraph,dynamic_quotient::QuotientIndex,linear_basis::LinearBasis,persistent_index::Index};
use crate::basis::Rational as Q;
use std::collections::BTreeSet;
use std::sync::Arc;

const MAX_NODES:usize=4096;
const MAX_RANK:usize=8;
const MAX_CELLS:usize=262_144;
const MAX_WORK:usize=4_000_000;
#[derive(Clone,Debug)]
struct Core{
    nodes:Vec<i64>,
    pivots:Vec<usize>,
    vectors:Vec<Vec<Q>>,
}
#[derive(Clone,Debug)]
pub(super) struct Certificate{
    core:Arc<Core>,
    coefficients:Index<Arc<Vec<Q>>>,
    m:Vec<Vec<Q>>,
    h:Vec<Q>,
}
#[derive(Clone,Copy,Debug,Default)]
pub(super) struct Update{
    pub new_certificates:usize,
    pub updated_coordinates:usize,
}
fn charge(work:&mut usize,n:usize)->Option<()>{
    *work=work.checked_sub(n)?;Some(())
}
fn residual(nodes:&[i64],row:&[(i64,f64)],work:&mut usize)->Option<Vec<Q>>{
    charge(work,nodes.len()+row.len())?;
    let mut a=vec![Q::ZERO;nodes.len()];
    for &(id,p) in row{
        let i=nodes.binary_search(&id).ok()?;
        a[i]=Q::from_probability(p)?;
    }
    Some(a)
}
fn reduce(a:&mut [Q],vectors:&[Vec<Q>],pivots:&[usize],work:&mut usize)->Option<Vec<Q>>{
    let mut out=Vec::with_capacity(vectors.len());
    for (b,&pivot) in vectors.iter().zip(pivots){
        let c=a[pivot];out.push(c);
        if c.is_zero(){continue;}
        charge(work,2*a.len())?;
        let minus=c.neg()?;
        for (x,&y) in a.iter_mut().zip(b){*x=x.add(minus.mul(y)?)?;}
    }
    Some(out)
}
impl Certificate{
    pub(super) fn rank(&self)->usize{self.core.vectors.len()}
    pub(super) fn build(nodes:Vec<i64>,profiles:&QuotientIndex)->Option<Self>{
        let n=nodes.len();let rows=profiles.count();
        if n>MAX_NODES||rows<3||rows.checked_mul(n)?>MAX_CELLS{return None;}
        let cap=MAX_RANK.min(rows-1);let mut work=MAX_WORK;
        let mut vectors=Vec::<Vec<Q>>::new();let mut pivots=Vec::new();
        let mut coeff=Vec::<(i64,Vec<Q>)>::new();
        for (id,row,_) in profiles.rows(){
            let mut a=residual(&nodes,row,&mut work)?;
            let mut c=reduce(&mut a,&vectors,&pivots,&mut work)?;
            if let Some(pivot)=a.iter().position(|v|!v.is_zero()){
                if vectors.len()>=cap{return None;}
                charge(&mut work,n)?;
                let scale=a[pivot];
                for x in &mut a{*x=x.div(scale)?;}
                c.push(scale);pivots.push(pivot);vectors.push(a);
            }
            coeff.push((id,c));
        }
        let r=vectors.len();if r==0||r>=rows{return None;}
        let coeff=coeff.into_iter().map(|(id,mut c)|{c.resize(r,Q::ZERO);(id,Arc::new(c))}).collect::<Vec<_>>();
        let mut out=Self{core:Arc::new(Core{nodes,pivots,vectors}),coefficients:Index::from_sorted(&coeff),m:vec![vec![Q::ZERO;r];r],h:vec![Q::ZERO;r]};
        // Build M=V U and h=V d using exactly the same additive
        // coordinate contributions as subsequent local updates.
        for i in 0..n{
            let class=profiles.membership(out.core.nodes[i])?;
            let coeff=out.coefficients.get(class)?.clone();
            let dangling=profiles.row(class)?.is_empty();
            out.add_coordinate(i,&coeff,dangling,&mut work)?;
        }
        Some(out)
    }
    fn add_coordinate(&mut self,i:usize,c:&[Q],dangling:bool,work:&mut usize)->Option<()>{
        let r=self.rank();
        charge(work,2*r*r+r)?;
        for k in 0..r{
            let v=self.core.vectors[k][i];
            if v.is_zero(){continue;}
            if dangling{self.h[k]=self.h[k].add(v)?;}
            for (j,&x) in c.iter().enumerate(){self.m[k][j]=self.m[k][j].add(v.mul(x)?)?;}
        }
        Some(())
    }
    fn subtract_coordinate(&mut self,i:usize,c:&[Q],dangling:bool,work:&mut usize)->Option<()>{
        let r=self.rank();
        charge(work,2*r*r+r)?;
        for k in 0..r{
            let v=self.core.vectors[k][i].neg()?;
            if v.is_zero(){continue;}
            if dangling{self.h[k]=self.h[k].add(v)?;}
            for (j,&x) in c.iter().enumerate(){self.m[k][j]=self.m[k][j].add(v.mul(x)?)?;}
        }
        Some(())
    }
    /// Reuse the exact same basis, possibly a nonminimal spanning
    /// basis after removals. A new independent profile declines this
    /// path, allowing bounded fresh discovery. Nothing is published
    /// unless every changed row reduces exactly to zero.
    pub(super) fn updated(&self,old:&QuotientIndex,new:&QuotientIndex,touched:&BTreeSet<i64>)->Option<(Self,Update)>{
        if new.count().checked_mul(self.core.nodes.len())?>MAX_CELLS{return None;}
        let mut next=self.clone();let mut work=MAX_WORK;let mut stats=Update::default();
        let mut retired=BTreeSet::new();
        for &id in touched{
            charge(&mut work,1)?;
            let i=self.core.nodes.binary_search(&id).ok()?;
            let a=old.membership(id)?;let b=new.membership(id)?;
            if a==b{continue;}
            let old_c=self.coefficients.get(a)?.clone();
            let old_d=old.row(a)?.is_empty();
            let new_row=new.row(b)?;
            let new_c=if let Some(c)=next.coefficients.get(b){c.clone()}else{
                let mut v=residual(&self.core.nodes,new_row,&mut work)?;
                let c=reduce(&mut v,&self.core.vectors,&self.core.pivots,&mut work)?;
                if v.iter().any(|v|!v.is_zero()){return None;}
                let c=Arc::new(c);
                next.coefficients.insert(b,c.clone());
                stats.new_certificates+=1;c
            };
            next.subtract_coordinate(i,&old_c,old_d,&mut work)?;
            next.add_coordinate(i,&new_c,new_row.is_empty(),&mut work)?;
            stats.updated_coordinates+=1;
            if new.row(a).is_none(){retired.insert(a);}
        }
        for id in retired{next.coefficients.remove(id);}
        Some((next,stats))
    }
    pub(super) fn plan(&self,g:&WeightedGraph,profiles:&QuotientIndex)->Option<LinearBasis>{
        if self.core.nodes!=g.nodes{return None;}
        let u=if g.profile_of.is_some(){
            profiles.rows().map(|(id,_,_)|self.coefficients.get(id).map(|c|c.as_ref().clone())).collect::<Option<Vec<_>>>()?
        }else{
            g.nodes.iter().map(|&id|self.coefficients.get(profiles.membership(id)?).map(|c|c.as_ref().clone())).collect::<Option<Vec<_>>>()?
        };
        LinearBasis::from_certificate(g,&u,&self.core.vectors,&self.m,&self.h)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::graph::{DynamicGraph,GraphEdit,Edge,Seed,PprOptions};
    fn e(source:i64,target:i64,weight:f64)->Edge{Edge{source,target,weight}}
    #[test]
    fn exact_reuse_and_local_operator_update(){
        let nodes=(0..64).collect::<Vec<i64>>();
        let mut edges=Vec::new();
        for src in 0..63{
            let w=(src+1) as f64;
            for (dst,weight) in [(0,64.0),(1,w),(63,64.0-w)]{edges.push(e(src,dst,weight));}
        }
        let old=DynamicGraph::new(&nodes,&edges).unwrap();
        assert_eq!(old.certified_basis_rank(),Some(2));
        // Change source 1 to an already existing profile (source 2).
        let (next,s)=old.apply(&[GraphEdit::SetEdge(e(1,1,3.0)),GraphEdit::SetEdge(e(1,63,61.0))]).unwrap();
        assert!(s.basis_reused);assert_eq!(s.basis_updated_coordinates,1);
        assert_eq!(s.basis_new_certificates,0);
        let fresh=edges.iter().copied().map(|mut e|{if e.source==1&&e.target==1{e.weight=3.0;}if e.source==1&&e.target==63{e.weight=61.0;}e}).collect::<Vec<_>>();
        let a=next.snapshot();let b=WeightedGraph::new(&nodes,&fresh).unwrap();
        let seeds=[Seed{node:1,weight:1.0},Seed{node:63,weight:2.0}];
        let a=a.personalized_pagerank(&seeds,PprOptions::default()).unwrap();
        let b=b.personalized_pagerank(&seeds,PprOptions::default()).unwrap();
        assert!(a.converged&&b.converged);
        assert!(a.scores.iter().zip(b.scores).all(|(a,b)|(a.score-b.score).abs()<2e-10));
        assert_eq!(old.certified_basis_rank(),Some(2));
    }
    #[test]
    fn new_direction_does_not_reuse_invalid_certificate(){
        let nodes=(0..64).collect::<Vec<i64>>();
        let edges=(0..63).flat_map(|src|[(0,64.0),(1,(src+1) as f64),(63,(63-src) as f64)].into_iter().map(move |(dst,w)|e(src,dst,w))).collect::<Vec<_>>();
        let old=DynamicGraph::new(&nodes,&edges).unwrap();
        assert_eq!(old.certified_basis_rank(),Some(2));
        let (next,s)=old.apply(&[GraphEdit::AddEdge(e(2,5,128.0))]).unwrap();
        assert!(!s.basis_reused);
        assert_eq!(next.certified_basis_rank(),Some(3));
        let (_,s)=next.apply(&[GraphEdit::AddNode(1000)]).unwrap();
        assert!(!s.basis_reused);
    }
}
