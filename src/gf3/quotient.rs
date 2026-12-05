//! Target-independent saturated-line elimination and triangular lifting.
//! Every removed pair spans its complete quotient line with Boolean
//! choices. The pair identities and projected coefficients are retained.
//! All transformations are in original coordinates, not in a mutable
//! column-basis numbering.
use super::*;
mod residual;
use residual::ResidualPlan;

#[derive(Clone,Copy)]
struct Pair{
    first:Column,
    second:Column,
    row:TritVector,
    pivot:usize,
    trace_first:TritVector,
    trace_second:TritVector,
}
/// An immutable elimination prefix. A prefix is still an exact
/// quotient when new columns arrive, provided none of its consumed
/// column values have changed. Maximality is not required for soundness.
#[derive(Default)]
pub(super) struct Quotient{
    pairs:Vec<Pair>,
    active:Vec<Column>,
    zero:usize,
    residual:ResidualPlan,
    // Optional images of the ambient unit vectors under the complete
    // linear quotient. The previous projection is independent of
    // witnesses and safe to retain even after an infeasible query.
    projection_transfer:Vec<TritVector>,
    last_projection:Option<(TritVector,TritVector)>,
    trace_transfer:Vec<TritVector>,
    last_lift:Option<LiftState>,
}
#[derive(Clone)]
struct LiftState{
    /// Exact missing original-coordinate vector before pair lifting.
    missing:TritVector,
    /// One Boolean choice pair per elimination step.
    choices:Vec<(bool,bool)>,
}
impl Quotient{
    pub(super) fn compile_symbolic(&self,width:usize,stats:&mut ReachStats,l:ReachLimits)
        ->Result<super::symbolic::TargetSpace,Gf3Error>{
        stats.saturated_dimensions=self.depth();
        stats.residual_columns=self.residual_len();
        stats.zero_columns=self.zero_len();
        let components=self.residual.compile_symbolic(stats,l)?;
        let rows=self.pairs.iter().map(|p|(p.row,p.pivot)).collect();
        super::symbolic::TargetSpace::new(width,rows,components,stats,l)
    }
    pub(super) fn depth(&self)->usize{self.pairs.len()}
    pub(super) fn residual_len(&self)->usize{self.active.len()}
    pub(super) fn zero_len(&self)->usize{self.zero}
    pub(super) fn project(&self,mut value:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<TritVector,Gf3Error>{
        for pair in &self.pairs{
            tick(stats,l,1)?;
            value=value.quotient(pair.row,pair.pivot);
        }
        Ok(value)
    }
    pub(super) fn build(columns:Vec<Column>,stats:&mut ReachStats,l:ReachLimits)
        ->Result<Self,Gf3Error>{
        let mut plan=Self{active:columns,..Self::default()};
        plan.saturate(stats,l)?;
        plan.residual=ResidualPlan::build(&plan.active,None,stats,l)?;
        Ok(plan)
    }
    fn saturate(&mut self,stats:&mut ReachStats,l:ReachLimits)->Result<(),Gf3Error>{
        loop{
            tick(stats,l,self.active.len())?;
            let old=self.active.len();
            self.active.retain(|c|c.value!=TritVector::ZERO);
            self.zero+=old-self.active.len();
            let mut seen=BTreeMap::new();let mut pair=None;
            for (i,c) in self.active.iter().enumerate(){
                tick(stats,l,1)?;
                let pivot=c.value.pivot().ok_or(Gf3Error::Invariant)?;
                let row=c.value.normalized(pivot);
                if let Some(&j)=seen.get(&row){pair=Some((j,i,row,pivot));break;}
                seen.insert(row,i);
            }
            let Some((j,i,row,pivot))=pair else{return Ok(());};
            tick(stats,l,self.active.len())?;
            let second=self.active.remove(i);let first=self.active.remove(j);
            for c in &mut self.active{c.value=c.value.quotient(row,pivot);}
            self.pairs.push(Pair{first,second,row,pivot,
                trace_first:TritVector::ZERO,trace_second:TritVector::ZERO});
        }
    }
    /// Rebuild only the suffix starting at the first consumed pair
    /// affected by a change. Unchanged prefix pairs have exactly the
    /// original values and therefore remain valid saturation steps.
    /// New columns are projected through the retained prefix before
    /// searching for further collinear pairs.
    ///
    /// The caller supplies the complete current set, in stable slot
    /// order, and the previous original values. No unchecked digest
    /// or approximate equality participates in prefix reuse.
    #[cfg(test)]
    pub(super) fn refresh(&self,old:&[Option<TritVector>],current:&[Option<TritVector>],
        stats:&mut ReachStats,l:ReachLimits)->Result<Self,Gf3Error>{
        let mapping:Vec<_>=(0..old.len()).map(|i|(i<current.len()).then_some(i)).collect();
        self.refresh_mapped(old,current,&mapping,stats,l)
    }
    pub(super) fn refresh_mapped(&self,old:&[Option<TritVector>],current:&[Option<TritVector>],
        mapping:&[Option<usize>],stats:&mut ReachStats,l:ReachLimits)->Result<Self,Gf3Error>{
        let mut next=Self::default();let mut used=BTreeSet::new();
        let same=|i:usize|->Option<usize>{
            let j=mapping.get(i).copied().flatten()?;
            let a=old.get(i).copied().flatten()?;
            (current.get(j).copied().flatten()==Some(a)).then_some(j)
        };
        for pair in &self.pairs{
            tick(stats,l,1)?;
            let (Some(a),Some(b))=(same(pair.first.index),same(pair.second.index))else{break;};
            if a==b||used.contains(&a)||used.contains(&b){return Err(Gf3Error::Invariant);}
            used.insert(a);used.insert(b);
            let mut pair=*pair;pair.first.index=a;pair.second.index=b;
            next.pairs.push(pair);
        }
        let prefix=next.depth();
        // When the whole previous prefix survives, its residual values
        // are already available. Reuse them without repeating projection.
        let mut reused=BTreeMap::new();
        if prefix==self.depth(){
            for c in &self.active{
                tick(stats,l,1)?;
                if let Some(j)=same(c.index){reused.insert(j,c.value);}
            }
            // Old unconsumed columns absent from active were projected
            // to zero. Reuse these exact zeros as well.
            for i in 0..old.len(){
                tick(stats,l,1)?;
                if let Some(j)=same(i){
                    if !used.contains(&j){reused.entry(j).or_insert(TritVector::ZERO);}
                }
            }
        }
        for (index,value) in current.iter().copied().enumerate(){
            tick(stats,l,1)?;
            if used.contains(&index){continue;}
            if let Some(value)=value{
                let value=if let Some(&v)=reused.get(&index){
                    stats.quotient_columns_reused+=1;v
                }else{next.project(value,stats,l)?};
                next.active.push(Column{index,value});
            }
        }
        stats.quotient_prefix_reused+=prefix;
        next.saturate(stats,l)?;
        if prefix==self.depth()&&prefix==next.depth(){
            next.last_projection=self.last_projection;
            let transfer_work=self.projection_transfer.len().saturating_add(self.trace_transfer.len());
            if transfer_work<=l.max_work.saturating_sub(stats.work)/8{
                tick(stats,l,transfer_work)?;
                next.projection_transfer=self.projection_transfer.clone();
                next.trace_transfer=self.trace_transfer.clone();
            }
            // All consumed original columns and their projected
            // coefficients are unchanged. The old pair witness still
            // represents its old missing vector, even after edits to
            // unconsumed columns.
            if let Some(state)=&self.last_lift{
                if state.choices.len()<=l.max_work.saturating_sub(stats.work)/8{
                    tick(stats,l,state.choices.len())?;
                    next.last_lift=Some(state.clone());
                }
            }
        }
        next.prepare_lifting(current,prefix,stats,l)?;
        next.residual=ResidualPlan::build(&next.active,Some((&self.residual,mapping)),stats,l)?;
        Ok(next)
    }
    /// Linear trace of the eliminated pivot coordinates, numbered by
    /// elimination order. Each coordinate is the coefficient of the
    /// corresponding quotient row during forward elimination.
    fn trace(&self,mut value:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<TritVector,Gf3Error>{
        let mut trace=TritVector::ZERO;
        for (i,pair) in self.pairs.iter().enumerate(){
            tick(stats,l,1)?;
            let coefficient=value.coordinate(pair.pivot);
            match coefficient{1=>trace.ones|=1u128<<i,2=>trace.twos|=1u128<<i,_=>{}}
            value=value.quotient(pair.row,pair.pivot);
        }
        Ok(trace)
    }
    /// Precompute lifting traces once for a completed plan. If a
    /// prefix survives an edit, its old traces are still correct:
    /// later quotient coordinates of a consumed column are zero.
    pub(super) fn prepare_lifting(&mut self,original:&[Option<TritVector>],reused:usize,
        stats:&mut ReachStats,l:ReachLimits)->Result<(),Gf3Error>{
        for i in reused..self.pairs.len(){
            let pair=self.pairs[i];
            let first=self.trace(original.get(pair.first.index).copied().flatten().ok_or(Gf3Error::Invariant)?,stats,l)?;
            let second=self.trace(original.get(pair.second.index).copied().flatten().ok_or(Gf3Error::Invariant)?,stats,l)?;
            self.pairs[i].trace_first=first;
            self.pairs[i].trace_second=second;
        }
        self.prepare_projection(stats,l)?;
        Ok(())
    }
    fn prepare_projection(&mut self,stats:&mut ReachStats,l:ReachLimits)->Result<(),Gf3Error>{
        if self.last_projection.is_none(){
            self.last_projection=Some((TritVector::ZERO,TritVector::ZERO));
        }
        if self.depth()<2||!self.projection_transfer.is_empty(){return Ok(());}
        let cost=128usize.saturating_mul(self.depth().saturating_add(1));
        if cost>l.max_work.saturating_sub(stats.work)/8{return Ok(());}
        let mut transfer=Vec::with_capacity(128);
        let mut traces=Vec::with_capacity(128);
        for p in 0..128{
            tick(stats,l,1)?;
            let mut value=TritVector{ones:1u128<<p,twos:0};
            let mut trace=TritVector::ZERO;
            for (i,pair) in self.pairs.iter().enumerate(){
                tick(stats,l,1)?;
                match value.coordinate(pair.pivot){
                    1=>trace.ones|=1u128<<i,2=>trace.twos|=1u128<<i,_=>{}
                }
                value=value.quotient(pair.row,pair.pivot);
            }
            transfer.push(value);traces.push(trace);
        }
        self.projection_transfer=transfer;
        self.trace_transfer=traces;
        stats.quotient_delta_projection_builds+=1;
        Ok(())
    }
    fn project_target(&mut self,target:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<TritVector,Gf3Error>{
        if self.depth()==0{return Ok(target);}
        if let Some((previous,mut projected))=self.last_projection{
            let delta=target.sub(previous);
            let changed=support(delta);let count=changed.count_ones() as usize;
            if count==0{
                tick(stats,l,1)?;
                stats.quotient_delta_projection_hits+=1;
                return Ok(projected);
            }
            if self.projection_transfer.len()==128&&count<self.depth(){
                for p in support_positions(changed){
                    tick(stats,l,1)?;
                    projected=projected.add(self.projection_transfer[p].scaled(delta.coordinate(p)));
                }
                stats.quotient_delta_projection_hits+=1;
                stats.quotient_delta_projection_coordinates+=count;
                self.last_projection=Some((target,projected));
                return Ok(projected);
            }
        }
        let projected=self.project(target,stats,l)?;
        self.last_projection=Some((target,projected));
        Ok(projected)
    }
    /// Solve the projected problem and lift in reverse order. A
    /// triangular trace turns every pair contribution into one
    /// bitplane subtraction, instead of replaying earlier quotients
    /// separately for each pair and each target.
    /// Repair a previous exact saturated witness by its missing-vector
    /// delta. Only the highest nonzero trace coordinate needs a new
    /// pair decision; the triangular structure cannot reintroduce
    /// higher coordinates. Unchanged pairs retain their Boolean bits.
    /// No state is published until the original difference is zero.
    fn lift_delta(&mut self,original:&[Option<TritVector>],missing:TritVector,
        selected:&mut [bool],stats:&mut ReachStats,l:ReachLimits)->Result<(),Gf3Error>{
        let k=self.depth();
        tick(stats,l,k)?;
        let mut choices=if let Some(previous)=&self.last_lift{
            if previous.choices.len()!=k{return Err(Gf3Error::Invariant);}
            previous.choices.clone()
        }else{vec![(false,false);k]};
        let previous=self.last_lift.as_ref().map_or(TritVector::ZERO,|s|s.missing);
        let mut difference=missing.sub(previous);
        let changed=support(difference);
        let count=changed.count_ones() as usize;
        let mut trace=if count==0{TritVector::ZERO}
        else if self.trace_transfer.len()==128&&count<k{
            let mut trace=TritVector::ZERO;
            for p in support_positions(changed){
                tick(stats,l,1)?;
                trace=trace.add(self.trace_transfer[p].scaled(difference.coordinate(p)));
            }
            stats.quotient_lift_delta_coordinates+=count;
            trace
        }else{
            stats.quotient_lift_full_trace_steps+=k;
            self.trace(difference,stats,l)?
        };
        let mut repaired=0usize;
        while let Some(i)=trace.pivot(){
            tick(stats,l,1)?;
            let pair=*self.pairs.get(i).ok_or(Gf3Error::Invariant)?;
            let (old_x,old_y)=choices[i];
            let a=pair.first.value.coordinate(pair.pivot);
            let b=pair.second.value.coordinate(pair.pivot);
            let old=(if old_x{a}else{0})+(if old_y{b}else{0});
            let wanted=(old+trace.coordinate(i))%3;
            let (x,y)=[(false,false),(true,false),(false,true),(true,true)].into_iter()
                .find(|&(x,y)|((if x{a}else{0})+(if y{b}else{0}))%3==wanted)
                .ok_or(Gf3Error::Invariant)?;
            for (old,take,c,contribution) in [(old_x,x,pair.first,pair.trace_first),(old_y,y,pair.second,pair.trace_second)]{
                if old==take{continue;}
                tick(stats,l,1)?;
                let value=original.get(c.index).copied().flatten().ok_or(Gf3Error::Invariant)?;
                if take{difference=difference.sub(value);trace=trace.sub(contribution);}
                else{difference=difference.add(value);trace=trace.add(contribution);}
            }
            choices[i]=(x,y);repaired+=1;
            if trace.pivot().map_or(false,|p|p>=i){return Err(Gf3Error::Invariant);}
        }
        if difference!=TritVector::ZERO{return Err(Gf3Error::Invariant);}
        // Returning a full witness still requires materializing every
        // chosen pair. The delta bound applies to algebraic repair.
        tick(stats,l,k)?;
        for (pair,&(x,y)) in self.pairs.iter().zip(&choices){
            selected[pair.first.index]=x;selected[pair.second.index]=y;
        }
        stats.quotient_lift_pairs_changed+=repaired;
        if self.last_lift.is_some(){
            stats.quotient_lift_pairs_reused+=k-repaired;
            stats.quotient_lift_delta_hits+=1;
        }
        self.last_lift=Some(LiftState{missing,choices});
        Ok(())
    }
    fn target_classes(&mut self,targets:&[TritVector],stats:&mut ReachStats,l:ReachLimits)
        ->Result<BTreeMap<TritVector,Vec<usize>>,Gf3Error>{
        stats.saturated_dimensions=self.depth();
        stats.residual_columns=self.residual_len();
        stats.zero_columns=self.zero_len();
        let mut classes=BTreeMap::<TritVector,Vec<usize>>::new();
        tick(stats,l,targets.len())?;
        for (i,&target) in targets.iter().enumerate(){
            tick(stats,l,1)?;
            let projected=self.project_target(target,stats,l)?;
            classes.entry(projected).or_default().push(i);
        }
        stats.batch_targets=targets.len();
        stats.batch_projection_classes=classes.len();
        stats.batch_projection_reuses=targets.len()-classes.len();
        Ok(classes)
    }
    /// Existence is constant on every coset of the saturated subspace.
    /// No original-coordinate witness needs lifting when the caller
    /// requests only the Boolean feasibility flags.
    pub(super) fn check_many(&mut self,original_len:usize,targets:&[TritVector],
        stats:&mut ReachStats,l:ReachLimits)->Result<Vec<bool>,Gf3Error>{
        let classes=self.target_classes(targets,stats,l)?;
        let projected:Vec<_>=classes.keys().copied().collect();
        stats.batch_residual_solves=projected.len();
        let outcomes=self.residual.solve_family(&projected,original_len,false,stats,l)?;
        let mut results=vec![false;targets.len()];
        for ((_,positions),outcome) in classes.into_iter().zip(outcomes){
            let ok=outcome.is_some();
            if !ok{stats.batch_negative_classes+=1;}
            tick(stats,l,positions.len())?;
            for i in positions{results[i]=ok;}
        }
        Ok(results)
    }
    /// Factor an entire target family through the same linear quotient.
    /// Each distinct projected target is solved exactly once, including
    /// negative outcomes. Independent component families share local
    /// solutions before lifting the admitted residual witnesses.
    /// Caller order is restored through the original target positions.
    pub(super) fn solve_many(&mut self,original:&[Option<TritVector>],targets:&[TritVector],
        stats:&mut ReachStats,l:ReachLimits)->Result<Vec<Option<Vec<bool>>>,Gf3Error>{
        let classes=self.target_classes(targets,stats,l)?;
        let projected:Vec<_>=classes.keys().copied().collect();
        stats.batch_residual_solves=projected.len();
        let outcomes=self.residual.solve_family(&projected,original.len(),true,stats,l)?;
        let mut results=vec![None;targets.len()];
        for ((_,positions),outcome) in classes.into_iter().zip(outcomes){
            let Some(selected)=outcome else{
                stats.batch_negative_classes+=1;
                continue;
            };
            // All targets of this class have the same residual
            // witness. Compute its original contribution once.
            let mut sum=TritVector::ZERO;
            for c in &self.active{
                tick(stats,l,1)?;
                if selected[c.index]{
                    sum=sum.add(original.get(c.index).copied().flatten().ok_or(Gf3Error::Invariant)?);
                }
            }
            // Avoid repeated pair repair for exact duplicate targets.
            // One completed result suffices for all their positions.
            let mut distinct=BTreeMap::<TritVector,Vec<usize>>::new();
            for i in positions{
                tick(stats,l,1)?;
                distinct.entry(targets[i]).or_default().push(i);
            }
            for (target,indices) in distinct{
                tick(stats,l,original.len())?;
                let mut bits=selected.clone();
                self.lift_delta(original,target.sub(sum),&mut bits,stats,l)?;
                stats.batch_lift_solves+=1;
                stats.batch_duplicate_targets+=indices.len()-1;
                for i in indices{
                    tick(stats,l,original.len())?;
                    results[i]=Some(bits.clone());
                }
            }
        }
        Ok(results)
    }
    pub(super) fn inherit_cache(&mut self,old:&mut Self){self.residual.inherit_cache(&mut old.residual);}
    pub(super) fn solve(&mut self,original:&[Option<TritVector>],target:TritVector,
        stats:&mut ReachStats,l:ReachLimits)->Result<Option<Vec<bool>>,Gf3Error>{
        stats.saturated_dimensions=self.depth();
        stats.residual_columns=self.residual_len();
        stats.zero_columns=self.zero_len();
        let reduced=self.project_target(target,stats,l)?;
        let mut selected=vec![false;original.len()];
        if !self.residual.solve(reduced,&mut selected,stats,l)?{return Ok(None);}
        let mut missing=target;
        for (i,&take) in selected.iter().enumerate(){
            tick(stats,l,1)?;
            if take{missing=missing.sub(original[i].ok_or(Gf3Error::Invariant)?);}
        }
        self.lift_delta(original,missing,&mut selected,stats,l)?;
        Ok(Some(selected))
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn v(n:usize)->TritVector{TritVector::from_trits(&[(n%3) as u8,(n/3) as u8]).unwrap()}
    fn make(values:&[Option<TritVector>])->Quotient{
        let cols=values.iter().copied().enumerate().filter_map(|(index,v)|v.map(|value|Column{index,value})).collect();
        let mut q=Quotient::build(cols,&mut ReachStats::default(),ReachLimits::default()).unwrap();
        q.prepare_lifting(values,0,&mut ReachStats::default(),ReachLimits::default()).unwrap();
        q
    }
    #[test]
    fn exact_prefix_survives_unconsumed_edits_and_rebuilds_after_pair_change(){
        let l=ReachLimits::default();
        let old=[Some(v(1)),Some(v(2)),Some(v(3)),Some(v(4)),Some(v(0))];
        let q=make(&old);assert_eq!(q.depth(),2);
        let mut next=old;next[4]=Some(v(8));
        let mut stats=ReachStats::default();
        let q=q.refresh(&old,&next,&mut stats,l).unwrap();
        assert_eq!(stats.quotient_prefix_reused,2);
        let old=next;next[2]=None;
        let mut stats=ReachStats::default();
        let mut q=q.refresh(&old,&next,&mut stats,l).unwrap();
        assert_eq!(stats.quotient_prefix_reused,1);
        for t in 0..9{
            let target=v(t);let mut stats=ReachStats::default();
            let witness=q.solve(&next,target,&mut stats,l).unwrap().unwrap();
            let sum=next.iter().zip(witness).fold(TritVector::ZERO,|s,(&v,take)|if take{s.add(v.unwrap())}else{s});
            assert_eq!(sum,target);
        }
    }
    #[test]
    fn triangular_lift_preserves_nonorthogonal_pair_contributions(){
        let old=[Some(v(1)),Some(v(1)),Some(v(3)),Some(v(4))];
        let q=make(&old);assert_eq!(q.depth(),2);
        // Insert a new ID at the front and compact the old positions.
        let current=[Some(v(8)),old[0],old[1],old[2],old[3]];
        let mapping=[Some(1),Some(2),Some(3),Some(4)];
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        let mut q=q.refresh_mapped(&old,&current,&mapping,&mut stats,l).unwrap();
        assert_eq!(stats.quotient_prefix_reused,2);
        for t in 0..9{
            let target=v(t);let mut stats=ReachStats::default();
            let bits=q.solve(&current,target,&mut stats,l).unwrap().unwrap();
            let sum=current.iter().zip(bits).fold(TritVector::ZERO,|s,(&v,take)|if take{s.add(v.unwrap())}else{s});
            assert_eq!(sum,target);
        }
    }

    #[test]
    fn sparse_quotient_projection_matches_full_projection_and_survives_unchanged_prefix(){
        let l=ReachLimits::default();
        let old=[Some(v(1)),Some(v(1)),Some(v(3)),Some(v(4))];
        let mut q=make(&old);assert_eq!(q.depth(),2);
        let mut stats=ReachStats::default();
        for n in 0..9{
            let target=v(n);
            let expected=q.project(target,&mut ReachStats::default(),l).unwrap();
            assert_eq!(q.project_target(target,&mut stats,l).unwrap(),expected);
        }
        assert!(stats.quotient_delta_projection_coordinates>=6);
        let current=[old[0],old[1],old[2],old[3],Some(v(8))];
        let mut stats=ReachStats::default();
        let mut next=q.refresh(&old,&current,&mut stats,l).unwrap();
        assert_eq!(stats.quotient_prefix_reused,2);
        assert_eq!(stats.quotient_delta_projection_builds,0);
        let target=v(8);
        let mut stats=ReachStats::default();
        assert_eq!(next.project_target(target,&mut stats,l).unwrap(),
            next.project(target,&mut ReachStats::default(),l).unwrap());
        assert_eq!(stats.quotient_delta_projection_hits,1);
        assert_eq!(stats.quotient_delta_projection_coordinates,0);
    }

    #[test]
    fn delta_lifting_repairs_one_independent_direction_and_retains_the_other_pairs(){
        let l=ReachLimits::default();let width=32;
        let original:Vec<_>=(0..width).flat_map(|p|[Some(TritVector{ones:1u128<<p,twos:0});2]).collect();
        let mut q=make(&original);
        assert_eq!(q.depth(),width);
        let target=TritVector{ones:(1u128<<width)-1,twos:0};
        let mut stats=ReachStats::default();
        assert!(q.solve(&original,target,&mut stats,l).unwrap().is_some());
        assert_eq!(stats.quotient_lift_pairs_changed,width);
        let next=target.add(TritVector{ones:1u128<<7,twos:0});
        let mut stats=ReachStats::default();
        let bits=q.solve(&original,next,&mut stats,l).unwrap().unwrap();
        assert_eq!(stats.quotient_lift_pairs_changed,1);
        assert_eq!(stats.quotient_lift_pairs_reused,31);
        assert_eq!(stats.quotient_lift_delta_coordinates,1);
        assert_eq!(stats.quotient_lift_full_trace_steps,0);
        let values:Vec<_>=original.iter().flatten().copied().collect();
        assert!(verify_boolean(width,&values,next,&bits));
        let mut stats=ReachStats::default();
        assert_eq!(q.solve(&original,next,&mut stats,l).unwrap(),Some(bits));
        assert_eq!(stats.quotient_lift_pairs_changed,0);
        assert_eq!(stats.quotient_lift_pairs_reused,width);
    }
    #[test]
    fn delta_lifting_retains_state_after_failed_query_and_remaps_retained_pairs(){
        let l=ReachLimits::default();
        let old=[Some(v(1)),Some(v(1)),Some(v(3))];
        let mut q=make(&old);
        let mut stats=ReachStats::default();
        assert!(q.solve(&old,v(4),&mut stats,l).unwrap().is_some());
        assert!(q.solve(&old,v(7),&mut ReachStats::default(),l).unwrap().is_none());
        let next=[Some(v(0)),old[0],old[1],old[2]];
        let mapping=[Some(1),Some(2),Some(3)];
        let mut q=q.refresh_mapped(&old,&next,&mapping,&mut ReachStats::default(),l).unwrap();
        let mut stats=ReachStats::default();
        let bits=q.solve(&next,v(4),&mut stats,l).unwrap().unwrap();
        assert_eq!(stats.quotient_lift_pairs_changed,0);
        assert_eq!(stats.quotient_lift_pairs_reused,1);
        let values:Vec<_>=next.iter().flatten().copied().collect();
        assert!(verify_boolean(2,&values,v(4),&bits));
    }

    #[test]
    fn delta_lifting_propagates_only_downward_through_nonorthogonal_pairs(){
        let l=ReachLimits::default();
        let original=[Some(v(1)),Some(v(1)),Some(v(3)),Some(v(4))];
        let values:Vec<_>=original.iter().flatten().copied().collect();
        let mut q=make(&original);
        assert!(q.solve(&original,v(3),&mut ReachStats::default(),l).unwrap().is_some());
        // Both second-pair columns are now needed. The additional
        // earlier trace contribution forces a first-pair repair too.
        let mut stats=ReachStats::default();
        let bits=q.solve(&original,v(6),&mut stats,l).unwrap().unwrap();
        assert_eq!(stats.quotient_lift_pairs_changed,2);
        assert!(verify_boolean(2,&values,v(6),&bits));
        // Exercise every ordered target transition on a single plan.
        for a in 0..9{for b in 0..9{
            assert!(q.solve(&original,v(a),&mut ReachStats::default(),l).unwrap().is_some());
            let bits=q.solve(&original,v(b),&mut ReachStats::default(),l).unwrap().unwrap();
            assert!(verify_boolean(2,&values,v(b),&bits));
        }}
    }

    #[test]
    fn target_families_share_positive_and_negative_projection_classes(){
        let l=ReachLimits::default();
        let original=[Some(v(1)),Some(v(1)),Some(v(3))];
        let values:Vec<_>=original.iter().flatten().copied().collect();
        let targets=[v(7),v(4),v(2),v(8),v(3),v(4),v(0),v(6),v(5),v(1)];
        let mut plan=make(&original);let mut stats=ReachStats::default();
        let results=plan.solve_many(&original,&targets,&mut stats,l).unwrap();
        assert_eq!(stats.batch_targets,10);
        assert_eq!(stats.batch_projection_classes,3);
        assert_eq!(stats.batch_projection_reuses,7);
        assert_eq!(stats.batch_residual_solves,3);
        assert_eq!(stats.batch_negative_classes,1);
        assert_eq!(stats.batch_lift_solves,6);
        assert_eq!(stats.batch_duplicate_targets,1);
        assert_eq!(results[1],results[5]);
        for (&target,actual) in targets.iter().zip(results){
            assert_eq!(actual.is_some(),reach_boolean(2,&values,target,l).unwrap().witness.is_some());
            if let Some(bits)=actual{assert!(verify_boolean(2,&values,target,&bits));}
        }
    }

    #[test]
    fn feasibility_only_batches_never_lift_pair_witnesses(){
        let l=ReachLimits::default();
        let original=[Some(v(1)),Some(v(1)),Some(v(3))];
        let mut plan=make(&original);
        let targets:Vec<_>=(0..9).map(v).collect();
        let mut stats=ReachStats::default();
        let actual=plan.check_many(original.len(),&targets,&mut stats,l).unwrap();
        assert_eq!(actual,vec![true,true,true,true,true,true,false,false,false]);
        assert_eq!(stats.batch_residual_solves,3);
        assert_eq!(stats.batch_lift_solves,0);
        assert_eq!(stats.quotient_lift_pairs_changed,0);
        assert!(plan.last_lift.is_none());
    }
    #[test]
    fn exhaustive_small_prefix_refresh_matches_cold_reachability(){
        let l=ReachLimits::default();
        for a in 0..9{for b in 0..9{for c in 0..9{
            let old=[Some(v(a)),Some(v(b)),Some(v(c))];
            let plan=make(&old);
            for changed in 0..3{for replacement in 0..10{
                let mut next=old;
                next[changed]=if replacement==9{None}else{Some(v(replacement))};
                let mut stats=ReachStats::default();
                let mut q=plan.refresh(&old,&next,&mut stats,l).unwrap();
                let dense:Vec<_>=next.iter().flatten().copied().collect();
                for t in 0..9{
                    let target=v(t);let mut stats=ReachStats::default();
                    let actual=q.solve(&next,target,&mut stats,l).unwrap();
                    assert_eq!(actual.is_some(),reach_boolean(2,&dense,target,l).unwrap().witness.is_some());
                    if let Some(bits)=actual{
                        let sum=next.iter().zip(bits).fold(TritVector::ZERO,|s,(&v,take)|if take{s.add(v.unwrap())}else{s});
                        assert_eq!(sum,target);
                    }
                }
            }}
        }}}
    }
}
