//! Exact bounded rational row-rank discovery for the admitted binary64
//! transition matrix. The iterative numerical solver uses the resulting
//! factorization only after a full-space residual check.
use super::{GraphError,PprOptions,PprResult,Rank,WeightedGraph};
use crate::basis::Rational as Q;

const MAX_RANK:usize=8;
const MAX_VERTICES:usize=4096;
const MAX_CELLS:usize=262_144;
const MAX_DISCOVERY:usize=4_000_000;
const COEFFICIENT_LIMIT:f64=1e6;

#[derive(Clone,Debug)]
pub(super) struct LinearBasis{
    // B = U V. U indexes stored transition profiles, V indexes original
    // vertex coordinates. A vertex may share an arbitrary U row.
    u:Vec<Vec<f64>>,
    v:Vec<Vec<f64>>,
    // M = V U_vertex, h = V d, with d the dangling indicator.
    m:Vec<Vec<f64>>,
    h:Vec<f64>,
}
fn charge(work:&mut usize,n:usize)->Option<()>{
    *work=work.checked_sub(n)?;Some(())
}
fn dot(a:impl Iterator<Item=Q>,b:impl Iterator<Item=Q>,work:&mut usize)->Option<Q>{
    let mut sum=Q::ZERO;
    for (x,y) in a.zip(b){
        charge(work,2)?;
        if !x.is_zero()&&!y.is_zero(){sum=sum.add(x.mul(y)?)?;}
    }
    Some(sum)
}
fn finite(q:Q)->Option<f64>{
    let v=q.as_f64();
    (v.is_finite()&&v.abs()<=COEFFICIENT_LIMIT).then_some(v)
}
impl LinearBasis{
    pub(super) fn rank(&self)->usize{self.v.len()}
    /// Materialize a previously certified factorization in the current
    /// execution coordinates. The caller has proved row equality and
    /// maintained M and h in checked rational arithmetic.
    pub(super) fn from_certificate(g:&WeightedGraph,u:&[Vec<Q>],v:&[Vec<Q>],m:&[Vec<Q>],h:&[Q])->Option<Self>{
        let r=v.len();let rows=g.transition_profile_count();let n=g.node_count();
        if r==0||r>=rows||r>MAX_RANK||u.len()!=rows||m.len()!=r||h.len()!=r||
            u.iter().any(|a|a.len()!=r)||m.iter().any(|a|a.len()!=r)||v.iter().any(|a|a.len()!=n){return None;}
        let convert=|rows:&[Vec<Q>]|->Option<Vec<Vec<f64>>>{
            rows.iter().map(|row|row.iter().copied().map(finite).collect()).collect()
        };
        let plan=Self{u:convert(u)?,v:convert(v)?,m:convert(m)?,h:h.iter().copied().map(finite).collect::<Option<_>>()?};
        let baseline=g.quotient.as_ref().map_or(g.iteration_work_units()?,|q|5*rows+q.targets.len());
        (plan.step_cost()<baseline).then_some(plan)
    }
    pub(super) fn discover(g:&WeightedGraph)->Option<Self>{
        let n=g.node_count();let rows=g.transition_profile_count();
        if n>MAX_VERTICES||rows<3||rows.checked_mul(n)?>MAX_CELLS{return None;}
        let cap=MAX_RANK.min(rows-1);
        let mut work=MAX_DISCOVERY;
        let mut basis=Vec::<Vec<Q>>::new();let mut pivots=Vec::<usize>::new();
        let mut u=Vec::<Vec<Q>>::with_capacity(rows);
        for i in 0..rows{
            charge(&mut work,n)?;
            let mut residual=vec![Q::ZERO;n];
            for k in g.offsets[i]..g.offsets[i+1]{
                residual[g.targets[k]]=Q::from_probability(g.probabilities[k])?;
            }
            let mut coeff=vec![Q::ZERO;cap];
            for (j,b) in basis.iter().enumerate(){
                let a=residual[pivots[j]];
                coeff[j]=a;
                if a.is_zero(){continue;}
                charge(&mut work,2*n)?;
                let a=a.neg()?;
                for (v,&b) in residual.iter_mut().zip(b){*v=v.add(b.mul(a)?)?;}
            }
            if let Some(pivot)=residual.iter().position(|v|!v.is_zero()){
                if basis.len()==cap{return None;}
                charge(&mut work,n)?;
                let a=residual[pivot];
                coeff[basis.len()]=a;
                for v in &mut residual{*v=v.div(a)?;}
                pivots.push(pivot);basis.push(residual);
            }
            // Checked rational elimination is a constructive equality
            // certificate: original row = eliminated terms + residual.
            u.push(coeff);
        }
        let r=basis.len();
        if r==0||r>=rows{return None;}
        for row in &mut u{row.truncate(r);}
        let profile=|i:usize|g.profile_of.as_ref().map_or(i,|m|m[i]);
        let dangling=|i:usize|{let j=profile(i);g.offsets[j]==g.offsets[j+1]};
        let mut matrix=vec![vec![Q::ZERO;r];r];let mut h=vec![Q::ZERO;r];
        for i in 0..r{
            for j in 0..r{
                matrix[i][j]=dot(basis[i].iter().copied(),(0..n).map(|k|u[profile(k)][j]),&mut work)?;
            }
            h[i]=dot(basis[i].iter().copied(),(0..n).map(|k|if dangling(k){Q::ONE}else{Q::ZERO}),&mut work)?;
        }
        let convert=|rows:Vec<Vec<Q>>|->Option<Vec<Vec<f64>>>{
            rows.into_iter().map(|row|row.into_iter().map(finite).collect()).collect()
        };
        let plan=Self{u:convert(u)?,v:convert(basis)?,m:convert(matrix)?,h:h.into_iter().map(finite).collect::<Option<_>>()?};
        // Compare with the already available profile quotient, not just
        // with dense CSR. Full reconstruction is charged at query time.
        let baseline=g.quotient.as_ref().map_or(g.iteration_work_units()?,|q|5*rows+q.targets.len());
        (plan.step_cost()<baseline).then_some(plan)
    }
    fn step_cost(&self)->usize{let r=self.rank();2*r*r+8*r+8}
    /// Solve the non-dangling resolvent in the certified row basis,
    /// then normalize. No extra dangling coordinate is needed.
    pub(super) fn try_resolvent(&self,g:&WeightedGraph,p:&[f64],o:PprOptions)->(Option<PprResult>,usize){
        let n=g.node_count();let r=self.rank();
        let full=match g.iteration_work_units(){Some(v)=>v,None=>return (None,0)};
        let cost=super::resolvent::cost(r,n,full,4*r*n);
        let baseline=g.quotient.as_ref().map_or(full,|q|5*g.transition_profile_count()+q.targets.len());
        if cost>o.max_work/2||cost>=baseline.saturating_mul(o.max_iterations){return (None,0);}
        let mut spent=cost;
        let result=(||{
            let mut rhs=vec![0.0;r];
            for (i,&w) in p.iter().enumerate(){
                let j=g.profile_of.as_ref().map_or(i,|m|m[i]);
                for (v,&u) in rhs.iter_mut().zip(&self.u[j]){*v+=w*u;}
            }
            let mut a=vec![vec![0.0;r];r];
            for i in 0..r{
                a[i][i]=1.0;
                for j in 0..r{a[j][i]-=o.damping*self.m[i][j];}
            }
            let base=super::resolvent::nonfactor_cost(cost,r);
            let (z,usage)=g.resolvent_cache.solve_ranked(a,rhs,(o.max_work/2).saturating_sub(base));
            spent=base.saturating_add(usage.work);
            let z=z?;
            let mut score=p.to_vec();
            for (row,&v) in self.v.iter().zip(&z){
                for (s,&b) in score.iter_mut().zip(row){*s+=(o.damping*v)*b;}
            }
            super::resolvent::finalize(g,p,o,score,spent,r,true,false,usage.reused,usage.rank)
        })();
        (result,spent)
    }
    fn lift(&self,p:&[f64],z:&[f64],dangling:f64,damping:f64,out:&mut [f64]){
        let reset=1.0-damping+damping*dangling;
        for (v,&s) in out.iter_mut().zip(p){*v=reset*s;}
        for (row,&a) in self.v.iter().zip(z){
            for (v,&b) in out.iter_mut().zip(row){*v+=(damping*a)*b;}
        }
    }
    /// Never publish an uncertified signed-basis result. A failed
    /// numerical attempt consumes its work, then ordinary PPR may run
    /// with the reserved remainder. Short finite horizons use CSR.
    pub(super) fn try_solve(&self,g:&WeightedGraph,p:&[f64],o:PprOptions)->Result<(Option<PprResult>,usize),GraphError>{
        let n=g.node_count();let r=self.rank();
        if o.damping==0.0||o.max_iterations<8{return Ok((None,0));}
        let full=g.iteration_work_units().ok_or(GraphError::WorkLimit)?;
        let per=self.step_cost();
        let overhead=(6*r+12)*n+full;
        let predicted=overhead.saturating_add(per.saturating_mul(o.max_iterations-1));
        let baseline=g.quotient.as_ref().map_or(full.saturating_mul(o.max_iterations),|q|{
            (5*g.transition_profile_count()+q.targets.len()).saturating_mul(o.max_iterations)
                .saturating_add(7*n+2*g.stored_edge_count()+4*g.transition_profile_count())
        });
        // Reserve half the query allowance for ordinary fallback.
        let budget=o.max_work/2;
        if predicted>=baseline||predicted>budget{return Ok((None,0));}
        let profile=|i:usize|g.profile_of.as_ref().map_or(i,|m|m[i]);
        let mut restart=vec![0.0;r];
        let mut pd=0.0;
        for (i,&v) in p.iter().enumerate(){
            let j=profile(i);
            if g.offsets[j]==g.offsets[j+1]{pd+=v;}
            for (a,&u) in restart.iter_mut().zip(&self.u[j]){*a+=v*u;}
        }
        let mut z=restart.clone();let mut d=pd;
        let mut old=z.clone();let mut old_d=d;
        let mut next=vec![0.0;r];
        let mut spent=overhead;
        let mut steps=0;
        // Bound for the lift's L1 difference using actual basis norms.
        let norms=self.v.iter().map(|row|row.iter().map(|v|v.abs()).sum::<f64>()).collect::<Vec<_>>();
        let mut candidate=false;
        for _ in 0..o.max_iterations-1{
            spent=spent.checked_add(per).ok_or(GraphError::WorkLimit)?;
            if spent>budget{return Ok((None,spent-per));}
            let reset=1.0-o.damping+o.damping*d;
            for (a,&s) in next.iter_mut().zip(&restart){*a=reset*s;}
            let mut nd=reset*pd;
            for (i,&v) in z.iter().enumerate(){
                let a=o.damping*v;
                nd+=a*self.h[i];
                for (dst,&b) in next.iter_mut().zip(&self.m[i]){*dst+=a*b;}
            }
            if !nd.is_finite()||next.iter().any(|v|!v.is_finite()){return Ok((None,spent));}
            let bound=o.damping*((nd-d).abs()+next.iter().zip(&z).zip(&norms).map(|((a,b),w)|(a-b).abs()*w).sum::<f64>());
            old.copy_from_slice(&z);old_d=d;
            std::mem::swap(&mut z,&mut next);d=nd;steps+=1;
            if o.damping*bound/(1.0-o.damping)<=o.tolerance*0.25{candidate=true;break;}
        }
        if !candidate{return Ok((None,spent));}
        let mut score=vec![0.0;n];let mut before=vec![0.0;n];
        self.lift(p,&z,d,o.damping,&mut score);
        self.lift(p,&old,old_d,o.damping,&mut before);
        if score.iter().chain(&before).any(|v|!v.is_finite()||*v<0.0){return Ok((None,spent));}
        let step=score.iter().zip(&before).map(|(a,b)|(a-b).abs()).sum::<f64>();
        let probability_mass=score.iter().sum::<f64>();
        // Independently apply the ORIGINAL admitted transition operator,
        // not the reduced matrix. The residual estimate is in the
        // full vertex space. Floating-point rounding is not certified.
        let mut check=vec![0.0;n];
        let mut scratch=vec![0.0;g.profile_of.as_ref().map_or(0,|_|g.transition_profile_count())];
        g.transition_step(&score,p,o.damping,&mut check,&mut scratch);
        let residual=score.iter().zip(&check).map(|(a,b)|(a-b).abs()).sum::<f64>();
        let estimate=(o.damping*step).max(residual)/(1.0-o.damping);
        if !estimate.is_finite()||estimate>o.tolerance||(probability_mass-1.0).abs()>o.tolerance.max(1e-12){
            return Ok((None,spent));
        }
        Ok((Some(PprResult{scores:g.nodes.iter().zip(score).map(|(&node,score)|Rank{node,score}).collect(),
            iterations:steps+1,converged:true,l1_step:step,estimated_l1_error:estimate,probability_mass,
            work_units:spent,state_dimension:r+1,used_profile_quotient:false,used_linear_basis:true,used_resolvent:false,reused_resolvent_factorization:false,resolvent_update_rank:0}),spent))
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::graph::{Edge,Seed};
    #[test]
    fn distinct_dyadic_profiles_reduce_and_preserve_scores(){
        let nodes=(0..64).collect::<Vec<i64>>();
        let mut edges=Vec::new();
        // 63 different rows, each in the span of two rational profiles.
        for src in 0..63{
            let x=(src+1) as f64;
            for (target,weight) in [(0,64.0),(1,x),(63,64.0-x)]{
                edges.push(Edge{source:src,target,weight});
            }
        }
        let g=WeightedGraph::new(&nodes,&edges).unwrap();
        assert_eq!(g.linear_basis_rank(),Some(2));
        let mut reference=g.clone();reference.linear_basis=None;
        let seeds=[Seed{node:17,weight:1.0},Seed{node:63,weight:3.0}];
        let a=g.personalized_pagerank(&seeds,PprOptions::default()).unwrap();
        let b=reference.personalized_pagerank(&seeds,PprOptions::default()).unwrap();
        assert!(a.used_linear_basis&&a.converged&&b.converged);
        assert_eq!(a.state_dimension,if a.used_resolvent{2}else{3});
        assert!(a.scores.iter().zip(&b.scores).map(|(a,b)|(a.score-b.score).abs()).sum::<f64>()<2e-10);
        assert!((a.probability_mass-1.0).abs()<1e-10);
    }
    #[test]
    fn independent_rows_and_short_horizons_decline(){
        let nodes=(0..12).collect::<Vec<i64>>();
        let edges=nodes.iter().map(|&i|Edge{source:i,target:i,weight:1.0}).collect::<Vec<_>>();
        let g=WeightedGraph::new(&nodes,&edges).unwrap();
        assert_eq!(g.linear_basis_rank(),None);
        let r=g.personalized_pagerank(&[Seed{node:3,weight:1.0}],PprOptions{max_iterations:1,..PprOptions::default()}).unwrap();
        assert!(!r.used_linear_basis);assert_eq!(r.ranked(1)[0].node,3);
    }
}
