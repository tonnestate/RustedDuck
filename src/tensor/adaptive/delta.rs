//! Exact incremental propagation of signed environment differences.
//! P'_(j+1)-P_(j+1) = T'_j(P'_j-P_j) + (T'_j-T_j)P_j.
//! The same identity applies in reverse to suffix environments.
//! No full local transfer matrix or Cartesian grid is materialized.
use super::{plan,transfer,PreparedGridInner};
use crate::tensor::{Core,kernel_charge};

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct DeltaPolicy{
    /// Additional numeric scratch payload (i128 cells) for a single
    /// sparse delta trial, excluding existing environments and output.
    pub scratch_cells:usize,
    /// Shared allowance for optional delta discovery and arithmetic.
    /// Full transfers use the caller's separate remaining work budget.
    pub delta_work:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct DeltaStats{
    pub changed_axes:usize,
    pub changed_coordinates:usize,
    pub delta_transfers:usize,
    pub full_transfers:usize,
    pub cutoff_transfers:usize,
    pub reused_environments:usize,
    pub delta_work:usize,
    pub charged_work:usize,
}

struct SparsePlan{
    terms:Vec<(usize,usize,i128)>,
    observations:Vec<(usize,i128)>,
    work:usize,
}

fn sparse_plan(a:&Core,b:&Core,state:&[i128],weights:&[i128],
    scratch:usize,work:&mut usize)->Option<SparsePlan>
{
    let cells=a.left.checked_mul(b.left)?;
    let output=a.right.checked_mul(b.right)?;
    if a.axis!=b.axis||weights.len()!=a.axis||state.len()!=cells{return None;}
    // Count before allocating. Reserve logical triples and pairs,
    // measured conservatively in i128-sized cells.
    kernel_charge(work,cells.checked_add(weights.len())?)?;
    let terms=state.iter().filter(|&&v|v!=0).count();
    let active=weights.iter().filter(|&&v|v!=0).count();
    let payload=terms.checked_mul(3)?.checked_add(active.checked_mul(2)?)?;
    if payload>scratch{return None;}
    let arithmetic=terms.checked_mul(active)?.checked_mul(output)?.checked_mul(5)?
        .checked_add(output)?.checked_add(payload)?;
    let terms=state.iter().enumerate().filter_map(|(i,&v)|
        (v!=0).then_some((i/b.left,i%b.left,v))).collect();
    let observations=weights.iter().enumerate().filter_map(|(i,&v)|(v!=0).then_some((i,v))).collect();
    Some(SparsePlan{terms,observations,work:arithmetic})
}

fn sparse_transfer(a:&Core,b:&Core,p:&SparsePlan,out:&mut [i128])->Option<()>{
    if out.len()!=a.right.checked_mul(b.right)?{return None;}
    for &(l,m,s) in &p.terms{
        for &(i,w) in &p.observations{
            let weighted=s.checked_mul(w)?;
            for r in 0..a.right{
                let x=a.at(l,i,r);
                if x==0{continue;}
                for n in 0..b.right{
                    let y=b.at(m,i,n);
                    if y==0{continue;}
                    let value=weighted.checked_mul(x)?.checked_mul(y)?;
                    let index=r*b.right+n;
                    out[index]=out[index].checked_add(value)?;
                }
            }
        }
    }
    Some(())
}

fn difference(a:&[i128],b:&[i128])->Option<Vec<i128>>{
    if a.len()!=b.len(){return None;}
    a.iter().zip(b).map(|(&x,&y)|x.checked_sub(y)).collect()
}

fn delta_candidate(a:&Core,b:&Core,old:&[i128],new:&[i128],old_output:&[i128],
    old_weights:&[u64],new_weights:&[u64],baseline:usize,policy:DeltaPolicy,
    work:&mut usize)->Option<Vec<i128>>
{
    let output=a.right.checked_mul(b.right)?;
    if old_output.len()!=output||old_weights.len()!=a.axis||new_weights.len()!=a.axis{return None;}
    let setup=new.len().checked_add(a.axis.checked_mul(2)?)?;
    let overhead=setup.checked_add(output.checked_mul(2)?)?;
    if overhead>policy.scratch_cells{return None;}
    kernel_charge(work,setup)?;
    let delta=difference(new,old)?;
    let weights:Vec<_>=new_weights.iter().map(|&v|i128::from(v)).collect();
    // Subtraction is exact even across the entire u64 range.
    let dw:Vec<_>=new_weights.iter().zip(old_weights).map(|(&x,&y)|
        i128::from(x)-i128::from(y)).collect();
    let cap=policy.scratch_cells-overhead;
    let first=sparse_plan(a,b,&delta,&weights,cap/2,work)?;
    let second=sparse_plan(a,b,old,&dw,cap-cap/2,work)?;
    let charge=first.work.checked_add(second.work)?.checked_add(output)?;
    if charge>=baseline{return None;}
    kernel_charge(work,charge)?;
    let mut result=vec![0i128;output];
    sparse_transfer(a,b,&first,&mut result)?;
    sparse_transfer(a,b,&second,&mut result)?;
    for (x,&y) in result.iter_mut().zip(old_output){*x=x.checked_add(y)?;}
    Some(result)
}

fn apply_step(a:&Core,b:&Core,old_input:&[i128],new_input:&[i128],old_output:&[i128],
    old_weights:&[u64],new_weights:&[u64],max_scratch:usize,
    policy:DeltaPolicy,remaining:&mut usize,work:&mut usize,stats:&mut DeltaStats)
    ->Option<Vec<i128>>
{
    let scan=old_input.len().checked_add(old_weights.len())?;
    kernel_charge(work,scan)?;
    if old_input==new_input&&old_weights==new_weights{
        // The entire local transfer has the same inputs. Its previous
        // certified output is still valid, including signed cancellation.
        kernel_charge(work,old_output.len())?;
        stats.cutoff_transfers+=1;
        stats.reused_environments+=1;
        return Some(old_output.to_vec());
    }
    let baseline=plan(a,b,new_weights,max_scratch)?;
    // Keep the entire ordinary step funded. Delta discovery is optional,
    // and failed signed arithmetic may use the original transfer order.
    let spare=work.saturating_sub(baseline.work);
    let limit=spare.min(*remaining).min(baseline.work);
    if limit!=0{
        let mut trial=limit;
        let candidate=delta_candidate(a,b,old_input,new_input,old_output,
            old_weights,new_weights,baseline.work,policy,&mut trial);
        let spent=limit-trial;
        kernel_charge(work,spent)?;
        *remaining=remaining.checked_sub(spent)?;
        stats.delta_work=stats.delta_work.checked_add(spent)?;
        if let Some(value)=candidate{
            stats.delta_transfers+=1;
            return Some(value);
        }
    }
    kernel_charge(work,baseline.work)?;
    stats.full_transfers+=1;
    transfer(a,b,new_input,new_weights,baseline)
}

impl<'a> PreparedGridInner<'a>{
    /// Transactional lazy delta update. Work only between the latest
    /// valid prefix before the first edit and the earliest valid suffix
    /// after the final edit. Reuse an old local transfer by its certified
    /// input/output environments when both are available; otherwise
    /// perform the ordinary adaptive transfer. This also supports a
    /// cold or partly warmed grid. The cache keeps exactly the intervals
    /// proved unchanged or newly computed.
    pub fn update_weights_delta(&mut self,edits:&[(usize,Vec<u64>)],
        policy:DeltaPolicy,work:&mut usize)->Option<(i128,DeltaStats)>
    {
        let before=*work;
        let axes=self.weights.len();
        kernel_charge(work,self.weights.iter().try_fold(axes,|n,w|n.checked_add(w.len()))?)?;
        let mut weights=self.weights.clone();
        let mut seen=vec![false;axes];
        let mut first=axes;let mut last=0;
        let mut stats=DeltaStats::default();
        for (i,w) in edits{
            let old=self.weights.get(*i)?;
            if seen[*i]||w.len()!=old.len(){return None;}
            seen[*i]=true;
            kernel_charge(work,w.len())?;
            if w!=old{
                first=first.min(*i);last=last.max(*i);
                stats.changed_axes+=1;
                stats.changed_coordinates=stats.changed_coordinates.checked_add(
                    old.iter().zip(w).filter(|(x,y)|x!=y).count())?;
                weights[*i].clone_from(w);
            }
        }
        if stats.changed_axes==0{
            // No mutation is required. evaluate() publishes its caches
            // only after its complete contraction has succeeded.
            let (value,reuse)=self.evaluate(work)?;
            stats.full_transfers=reuse.transfers;
            stats.reused_environments=reuse.reused_prefix_axes+reuse.reused_suffix_axes;
            stats.charged_work=before-*work;
            return Some((value,stats));
        }
        let start=(0..=first).rev().find(|&i|self.prefix[i].is_some())?;
        let end=(last+1..=axes).find(|&i|self.suffix[i].is_some())?;
        let mut state=self.prefix[start].as_ref()?.clone();
        kernel_charge(work,state.len())?;
        let mut pending=Vec::new();
        let mut remaining=policy.delta_work;
        stats.reused_environments=self.prefix[..=first].iter().filter(|v|v.is_some()).count()
            +self.suffix[last+1..].iter().filter(|v|v.is_some()).count();
        for i in start..end{
            let a=&self.left.cores[i];let b=&self.right.cores[i];
            state=if let (Some(old),Some(output))=(&self.prefix[i],&self.prefix[i+1]){
                apply_step(a,b,old,&state,output,&self.weights[i],&weights[i],
                    self.max_scratch,policy,&mut remaining,work,&mut stats)?
            }else{
                let p=plan(a,b,&weights[i],self.max_scratch)?;
                kernel_charge(work,p.work)?;
                stats.full_transfers+=1;
                transfer(a,b,&state,&weights[i],p)?
            };
            kernel_charge(work,state.len())?;
            pending.push((i+1,state.clone()));
        }
        let right=self.suffix[end].as_ref()?;
        if state.len()!=right.len(){return None;}
        kernel_charge(work,state.len().checked_mul(2)?)?;
        let value=state.iter().zip(right).try_fold(0i128,|s,(&a,&b)|
            s.checked_add(a.checked_mul(b)?))?;
        // If the updated boundary is exactly equal to its predecessor,
        // every old downstream prefix beyond the last edit remains valid.
        // This is an equality certificate, not a fingerprint.
        let preserve_tail=if let Some(old)=&self.prefix[end]{
            kernel_charge(work,state.len())?;
            old==&state
        }else{false};
        for p in &mut self.prefix[first+1..=end]{*p=None;}
        if !preserve_tail{
            for p in &mut self.prefix[end+1..]{*p=None;}
        }else{
            stats.reused_environments+=self.prefix[end+1..].iter().filter(|v|v.is_some()).count();
        }
        for p in &mut self.suffix[..=last]{*p=None;}
        for (i,v) in pending{self.prefix[i]=Some(v);}
        self.weights=weights;self.cached=Some(value);
        stats.charged_work=before-*work;
        Some((value,stats))
    }

    /// Update a fully warmed pair of forward/backward environments.
    /// Both directions are maintained for subsequent local edits.
    /// Returns None without changing weights or caches on any decline;
    /// performed work remains charged. For a cold/partially warmed
    /// instance use evaluate()/warm_suffix() first, or update_weights().
    ///
    /// The caller explicitly chooses eager propagation instead of the
    /// original lazy invalidation path. This is useful for repeated edits
    /// at different axes, not a universal latency improvement.
    pub fn update_weights_propagated(&mut self,edits:&[(usize,Vec<u64>)],
        policy:DeltaPolicy,work:&mut usize)->Option<(i128,DeltaStats)>
    {
        let before=*work;
        let axes=self.weights.len();
        if self.prefix.len()!=axes+1||self.suffix.len()!=axes+1
            ||self.prefix.iter().any(Option::is_none)||self.suffix.iter().any(Option::is_none){
            return None;
        }
        let old_value=self.cached?;
        kernel_charge(work,self.weights.iter().try_fold(axes,|n,w|n.checked_add(w.len()))?)?;
        let mut weights=self.weights.clone();
        let mut changed=vec![false;axes];
        let mut seen=vec![false;axes];
        let mut stats=DeltaStats::default();
        for (i,w) in edits{
            let old=self.weights.get(*i)?;
            if seen[*i]||w.len()!=old.len(){return None;}
            seen[*i]=true;
            kernel_charge(work,w.len())?;
            if w!=old{
                changed[*i]=true;
                stats.changed_axes+=1;
                stats.changed_coordinates=stats.changed_coordinates.checked_add(
                    old.iter().zip(w).filter(|(x,y)|x!=y).count())?;
                weights[*i].clone_from(w);
            }
        }
        if stats.changed_axes==0{
            stats.charged_work=before-*work;
            stats.reused_environments=2*(axes+1);
            return Some((old_value,stats));
        }
        let first=changed.iter().position(|&x|x)?;
        let last=changed.iter().rposition(|&x|x)?;
        let mut remaining=policy.delta_work;
        // Only replacement environments are accumulated; the old cache
        // remains immutable until both independent passes agree.
        let mut forward=Vec::new();
        let mut current=self.prefix[first].as_ref()?.clone();
        stats.reused_environments+=first+1;
        for i in first..axes{
            let old=self.prefix[i].as_ref()?;
            let next=self.prefix[i+1].as_ref()?;
            current=apply_step(&self.left.cores[i],&self.right.cores[i],old,&current,next,
                &self.weights[i],&weights[i],self.max_scratch,policy,&mut remaining,work,&mut stats)?;
            kernel_charge(work,current.len())?;
            forward.push((i+1,current.clone()));
        }
        if current.len()!=1{return None;}
        let value=current[0];
        let mut backward=Vec::new();
        let mut current=self.suffix[last+1].as_ref()?.clone();
        stats.reused_environments+=axes-last;
        for i in (0..=last).rev(){
            let old=self.suffix[i+1].as_ref()?;
            let next=self.suffix[i].as_ref()?;
            current=apply_step(&self.reversed_left[i],&self.reversed_right[i],old,&current,next,
                &self.weights[i],&weights[i],self.max_scratch,policy,&mut remaining,work,&mut stats)?;
            kernel_charge(work,current.len())?;
            backward.push((i,current.clone()));
        }
        if current.as_slice()!=[value]{return None;}
        for (i,p) in forward{self.prefix[i]=Some(p);}
        for (i,p) in backward{self.suffix[i]=Some(p);}
        self.weights=weights;self.cached=Some(value);
        stats.charged_work=before-*work;
        Some((value,stats))
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::tensor::TensorTrain;
    fn policy()->DeltaPolicy{DeltaPolicy{scratch_cells:65536,delta_work:1_000_000}}
    fn train()->TensorTrain{
        TensorTrain::from_separable_sum(&[1,2,-1],&[
            vec![vec![2,1,3],vec![1,0,2],vec![3,1,2],vec![1,2,3]],
            vec![vec![1,3,2],vec![2,1,0],vec![1,-2,3],vec![2,0,1]],
            vec![vec![1,2,-1],vec![3,1,2],vec![2,1,1],vec![1,3,2]],
        ],&mut 100000).unwrap()
    }
    #[test]
    fn signed_delta_transfer_matches_full_rectangular_transfer(){
        let a=Core{left:2,axis:3,right:4,values:(0..24).map(|i|i%5-2).collect()};
        let b=Core{left:3,axis:3,right:2,values:(0..18).map(|i|i%7-3).collect()};
        let old=[1,2,0,3,-1,2];let new=[1,2,0,3,-1,0];
        let w=[2,3,1];let next=[2,0,1];
        let prior=transfer(&a,&b,&old,&w,plan(&a,&b,&w,64).unwrap()).unwrap();
        let expected=transfer(&a,&b,&new,&next,plan(&a,&b,&next,64).unwrap()).unwrap();
        let result=delta_candidate(&a,&b,&old,&new,&prior,&w,&next,
            1_000_000,policy(),&mut 1_000_000).unwrap();
        assert_eq!(result,expected);
    }
    #[test]
    fn multiple_edits_include_all_cross_terms_and_repeated_versions(){
        let t=train();let mut weights=vec![vec![1,2,3];4];
        let mut p=PreparedGridInner::new(&t,&t,&weights,1024,&mut 1000000).unwrap();
        p.evaluate(&mut 1000000).unwrap();p.warm_suffix(&mut 1000000).unwrap();
        for edits in [vec![(0,vec![2,0,3]),(2,vec![1,5,3])],
            vec![(1,vec![0,0,0]),(3,vec![4,1,2])],
            vec![(1,vec![1,2,3]),(0,vec![0,4,1])]]{
            for (i,w) in &edits{weights[*i]=w.clone();}
            let (value,stats)=p.update_weights_propagated(&edits,policy(),&mut 1000000).unwrap();
            let expected=t.weighted_grid_inner_adaptive(&t,&weights,1024,&mut 1000000).unwrap().value;
            assert_eq!(value,expected);
            assert_eq!(stats.changed_axes,2);
            assert_eq!(p.evaluate(&mut 0).unwrap().0,value);
            assert!(p.prefix.iter().all(Option::is_some));
            assert!(p.suffix.iter().all(Option::is_some));
        }
    }
    #[test]
    fn sparse_weight_change_uses_delta_and_unobservable_changes_cut_off(){
        let n=12usize;
        let a=Core{left:n,axis:8,right:n,values:vec![1;n*n*8]};
        let b=a.clone();
        let mut state=vec![0i128;n*n];state[0]=1;
        let w=[1;8];let mut new=w;new[0]=2;
        let baseline=plan(&a,&b,&w,1024).unwrap();
        let old=transfer(&a,&b,&state,&w,baseline).unwrap();
        let mut stats=DeltaStats::default();let mut remaining=100000;
        let actual=apply_step(&a,&b,&state,&state,&old,&w,&new,1024,
            policy(),&mut remaining,&mut 1000000,&mut stats).unwrap();
        assert_eq!(actual,vec![9;n*n]);assert_eq!(stats.delta_transfers,1);
        let same=apply_step(&a,&b,&state,&state,&old,&w,&w,1024,
            policy(),&mut remaining,&mut 1000000,&mut stats).unwrap();
        assert_eq!(same,old);assert_eq!(stats.cutoff_transfers,1);
    }
    #[test]
    fn failed_batch_or_cold_environment_is_transactional(){
        let t=train();let weights=vec![vec![1,2,3];4];
        let mut p=PreparedGridInner::new(&t,&t,&weights,1024,&mut 1000000).unwrap();
        assert!(p.update_weights_propagated(&[(0,vec![2,3,4])],policy(),&mut 1000000).is_none());
        let value=p.evaluate(&mut 1000000).unwrap().0;
        p.warm_suffix(&mut 1000000).unwrap();
        let prefix=p.prefix.clone();let suffix=p.suffix.clone();
        assert!(p.update_weights_propagated(&[(0,vec![2,3,4]),(0,vec![3,4,5])],
            policy(),&mut 1000000).is_none());
        assert!(p.update_weights_propagated(&[(0,vec![2,3,4])],policy(),&mut 1).is_none());
        assert_eq!(p.prefix,prefix);assert_eq!(p.suffix,suffix);assert_eq!(p.weights,weights);
        assert_eq!(p.evaluate(&mut 0).unwrap().0,value);
    }
    #[test]
    fn zero_optional_allowance_retains_exact_full_transfer_fallback(){
        let t=train();let mut weights=vec![vec![1,2,3];4];
        let mut p=PreparedGridInner::new(&t,&t,&weights,1024,&mut 1000000).unwrap();
        p.evaluate(&mut 1000000).unwrap();p.warm_suffix(&mut 1000000).unwrap();
        weights[2]=vec![0,1,4];
        let (value,stats)=p.update_weights_propagated(&[(2,weights[2].clone())],
            DeltaPolicy{scratch_cells:0,delta_work:0},&mut 1000000).unwrap();
        assert_eq!(stats.delta_transfers,0);
        assert!(stats.full_transfers>0);
        assert_eq!(value,t.weighted_grid_inner_adaptive(&t,&weights,1024,&mut 1000000).unwrap().value);
    }

    #[test]
    fn lazy_delta_updates_only_the_interval_and_can_repeat_without_full_warming(){
        let t=train();let mut weights=vec![vec![1,2,3];4];
        let mut p=PreparedGridInner::new(&t,&t,&weights,1024,&mut 1000000).unwrap();
        p.evaluate(&mut 1000000).unwrap();
        p.warm_suffix(&mut 1000000).unwrap();
        weights[2]=vec![1,0,3];
        let (value,stats)=p.update_weights_delta(&[(2,weights[2].clone())],
            policy(),&mut 1000000).unwrap();
        assert_eq!(stats.full_transfers+stats.delta_transfers,1);
        assert_eq!(value,t.weighted_grid_inner_adaptive(&t,&weights,1024,&mut 1000000).unwrap().value);
        for edits in [vec![(0,vec![3,0,1]),(3,vec![2,2,0])],vec![(1,vec![0,0,0])],
            vec![(1,vec![3,2,1])]]{
            for (i,w) in &edits{weights[*i]=w.clone();}
            let (value,_)=p.update_weights_delta(&edits,policy(),&mut 1000000).unwrap();
            assert_eq!(value,t.weighted_grid_inner_adaptive(&t,&weights,1024,&mut 1000000).unwrap().value);
            assert_eq!(p.evaluate(&mut 0).unwrap().0,value);
        }
    }

    #[test]
    fn lazy_delta_cold_start_and_failed_budget_are_atomic(){
        let t=train();let mut weights=vec![vec![1,2,3];4];
        let mut p=PreparedGridInner::new(&t,&t,&weights,1024,&mut 1000000).unwrap();
        weights[1]=vec![2,2,3];
        let (value,_)=p.update_weights_delta(&[(1,weights[1].clone())],policy(),&mut 1000000).unwrap();
        assert_eq!(value,t.weighted_grid_inner_adaptive(&t,&weights,1024,&mut 1000000).unwrap().value);
        let prefix=p.prefix.clone();let suffix=p.suffix.clone();
        assert!(p.update_weights_delta(&[(1,vec![1,1,1])],policy(),&mut 1).is_none());
        assert_eq!(p.prefix,prefix);assert_eq!(p.suffix,suffix);assert_eq!(p.weights,weights);
        assert_eq!(p.evaluate(&mut 0).unwrap().0,value);
    }

    #[test]
    fn unchanged_boundary_preserves_later_prefixes(){
        let t=TensorTrain::from_separable_sum(&[1],&[vec![vec![1,0],vec![2,3],vec![1,2]]],
            &mut 10000).unwrap();
        let w=vec![vec![1,1];3];
        let mut p=PreparedGridInner::new(&t,&t,&w,64,&mut 100000).unwrap();
        let expected=p.evaluate(&mut 100000).unwrap().0;
        p.warm_suffix(&mut 100000).unwrap();
        let old=p.prefix.clone();
        let (value,_)=p.update_weights_delta(&[(0,vec![1,99])],policy(),&mut 100000).unwrap();
        assert_eq!(value,expected);
        assert_eq!(p.prefix,old);
        assert_eq!(p.evaluate(&mut 0).unwrap().0,expected);
    }

    #[test]
    fn unrepresentable_signed_difference_uses_exact_full_transfer(){
        let a=Core{left:1,axis:1,right:1,values:vec![1]};
        let b=a.clone();
        let old=[i128::MIN];let new=[i128::MAX];let weights=[1];
        assert!(difference(&new,&old).is_none());
        let mut stats=DeltaStats::default();let mut remaining=10000;
        let actual=apply_step(&a,&b,&old,&new,&old,&weights,&weights,64,
            policy(),&mut remaining,&mut 100000,&mut stats).unwrap();
        assert_eq!(actual,new);
        assert_eq!(stats.full_transfers,1);
        assert_eq!(stats.delta_transfers,0);
    }

    #[test]
    fn signed_weight_delta_handles_full_unsigned_weight_range(){
        let a=Core{left:1,axis:2,right:1,values:vec![1,1]};
        let b=a.clone();let state=[1];
        let w=[u64::MAX,0];let next=[0,u64::MAX];
        let prior=[i128::from(u64::MAX)];
        let actual=delta_candidate(&a,&b,&state,&state,&prior,&w,&next,
            100000,policy(),&mut 100000).unwrap();
        assert_eq!(actual,prior);
    }
}
