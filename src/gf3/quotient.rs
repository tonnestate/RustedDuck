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
}
impl Quotient{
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
            if self.projection_transfer.len()<=l.max_work.saturating_sub(stats.work)/8{
                tick(stats,l,self.projection_transfer.len())?;
                next.projection_transfer=self.projection_transfer.clone();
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
        for p in 0..128{
            tick(stats,l,1)?;
            transfer.push(self.project(TritVector{ones:1u128<<p,twos:0},stats,l)?);
        }
        self.projection_transfer=transfer;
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
        let mut trace=self.trace(missing,stats,l)?;
        for i in (0..self.pairs.len()).rev(){
            let pair=self.pairs[i];
            let wanted=trace.coordinate(i);
            let a=pair.first.value.coordinate(pair.pivot);
            let b=pair.second.value.coordinate(pair.pivot);
            let (x,y)=[(false,false),(true,false),(false,true),(true,true)].into_iter()
                .find(|&(x,y)|((if x{a}else{0})+(if y{b}else{0}))%3==wanted)
                .ok_or(Gf3Error::Invariant)?;
            for (take,c,contribution) in [(x,pair.first,pair.trace_first),(y,pair.second,pair.trace_second)]{
                tick(stats,l,1)?;
                if take{
                    selected[c.index]=true;
                    missing=missing.sub(original[c.index].ok_or(Gf3Error::Invariant)?);
                    trace=trace.sub(contribution);
                }
            }
        }
        if trace!=TritVector::ZERO{return Err(Gf3Error::Invariant);}
        if missing!=TritVector::ZERO{return Err(Gf3Error::Invariant);}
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
