//! Target-independent residual partition and affine basis preparation.
//! Components are exact coordinate direct summands. Edits may split or
//! merge components; reuse requires equality of every projected column
//! after mapping the original stable variable IDs to current slots.
use super::*;

struct Component{
    mask:u128,
    columns:Vec<Column>,
    // Only actual echelon rows are retained; disjoint rank-one
    // components do not each allocate a full 128-slot basis.
    basis:Vec<(usize,BasisRow)>,
    groups:Vec<AffineSystem>,
    rank:usize,
    // Local targets are in original projected coordinates. Witness
    // bits follow the stable column order of this component.
    targets:BTreeMap<TritVector,Option<Vec<bool>>>,
    target_bytes:usize,
    transfer:Vec<(usize,TritVector,TritVector)>,
    last_reduction:Option<(TritVector,TritVector,TritVector)>,
    group_states:Vec<Option<GroupState>>,
}
#[derive(Clone)]
struct GroupState{
    target:TritVector,
    witness:Option<Vec<bool>>,
}
fn reduce_target(mut residual:TritVector,basis:&[(usize,BasisRow)],
    stats:&mut ReachStats,l:ReachLimits)->Result<(TritVector,TritVector),Gf3Error>{
    let mut coords=TritVector::ZERO;
    for &(p,row) in basis{
        tick(stats,l,1)?;
        let k=residual.coordinate(p);
        if k!=0{
            residual=residual.quotient(row.value,p);
            coords=coords.add(row.coeff.scaled(k));
        }
    }
    Ok((residual,coords))
}
/// Exact linear map v -> (unrepresented residual, basis coordinates).
/// A unit response is needed only for a covered ambient coordinate.
fn prepare_transfer(mask:u128,basis:&[(usize,BasisRow)],stats:&mut ReachStats,l:ReachLimits)
    ->Result<Vec<(usize,TritVector,TritVector)>,Gf3Error>{
    if basis.len()<2{return Ok(Vec::new());}
    let cost=(mask.count_ones() as usize).saturating_mul(basis.len().saturating_add(1));
    if cost>l.max_work.saturating_sub(stats.work)/8{return Ok(Vec::new());}
    let mut transfer=Vec::new();
    for p in support_positions(mask){
        tick(stats,l,1)?;
        let unit=TritVector{ones:1u128<<p,twos:0};
        let (residual,coords)=reduce_target(unit,basis,stats,l)?;
        transfer.push((p,residual,coords));
    }
    stats.quotient_delta_transfer_builds+=1;
    Ok(transfer)
}
#[derive(Default)]
pub(super) struct ResidualPlan{
    components:Vec<Component>,
    covered:u128,
    cache:NormalCache,
}
fn partition(columns:&[Column],stats:&mut ReachStats,l:ReachLimits)
    ->Result<BTreeMap<u128,Vec<Column>>,Gf3Error>{
    let mut parent:[usize;128]=std::array::from_fn(|i|i);
    stats.quotient_residual_partition_columns+=columns.len();
    for c in columns{
        tick(stats,l,1)?;
        let bits=support(c.value);
        if bits==0{return Err(Gf3Error::Invariant);}
        let first=bits.trailing_zeros() as usize;
        for q in support_positions(bits&(bits-1)){
            tick(stats,l,1)?;
            let a=find(&mut parent,first);let b=find(&mut parent,q);
            if a!=b{parent[a]=b;}
        }
    }
    let mut groups=BTreeMap::<usize,(u128,Vec<Column>)>::new();
    for &c in columns{
        tick(stats,l,1)?;
        let bits=support(c.value);
        let root=find(&mut parent,bits.trailing_zeros() as usize);
        let entry=groups.entry(root).or_default();
        entry.0|=bits;entry.1.push(c);
    }
    Ok(groups.into_values().map(|(mask,columns)|(mask,columns)).collect())
}
impl Component{
    fn build(mask:u128,columns:Vec<Column>,stats:&mut ReachStats,l:ReachLimits)
        ->Result<Self,Gf3Error>{
        let mut basis:[Option<BasisRow>;128]=[None;128];
        let mut pivots=Vec::new();let mut free=Vec::new();
        for c in &columns{
            tick(stats,l,1)?;
            let (residual,coords)=decompose(c.value,&basis,stats,l)?;
            if let Some(p)=residual.pivot(){
                let slot=pivots.len();let k=residual.coordinate(p);
                let unit=TritVector{ones:1u128<<slot,twos:0};
                basis[p]=Some(BasisRow{value:residual.scaled(k),
                    coeff:unit.sub(coords).scaled(k)});
                pivots.push((slot,c.index));
            }else{free.push((c.index,coords));}
        }
        let rank=pivots.len();
        let system=AffineSystem{pivot_columns:pivots,free_columns:free,target:TritVector::ZERO};
        let groups=affine_partition(&system,stats,l)?;
        stats.quotient_residual_basis_builds+=1;
        let basis:Vec<_>=basis.into_iter().enumerate().rev()
            .filter_map(|(p,row)|row.map(|row|(p,row))).collect();
        let transfer=prepare_transfer(mask,&basis,stats,l)?;
        let group_states=vec![None;groups.len()];
        Ok(Self{mask,columns,basis,groups,rank,targets:BTreeMap::new(),target_bytes:0,
            transfer,last_reduction:Some((TritVector::ZERO,TritVector::ZERO,TritVector::ZERO)),group_states})
    }
    /// Exact set equality in the receiving slots. A component with
    /// any changed projected column must be rebuilt. No fingerprint
    /// is used as a proof of equality.
    fn remap(&self,columns:&[Column],mapping:&[Option<usize>],
        stats:&mut ReachStats,l:ReachLimits)->Result<Option<Self>,Gf3Error>{
        if self.columns.len()!=columns.len(){return Ok(None);}
        let mut mapped=Vec::with_capacity(columns.len());
        for c in &self.columns{
            tick(stats,l,1)?;
            let Some(index)=mapping.get(c.index).copied().flatten()else{return Ok(None);};
            mapped.push(Column{index,value:c.value});
        }
        // Stable sorted-ID compaction normally preserves order.
        // For arbitrary mappings preserve exact correspondence even
        // if the dense slots change their relative order.
        let mut order:Vec<_>=(0..mapped.len()).collect();
        order.sort_unstable_by_key(|&i|mapped[i].index);
        let mapped:Vec<_>=order.iter().map(|&i|mapped[i]).collect();
        if mapped.iter().zip(columns).any(|(a,b)|a.index!=b.index||a.value!=b.value){
            return Ok(None);
        }
        let mut groups=Vec::with_capacity(self.groups.len());
        let index=|i:usize|mapping.get(i).copied().flatten().ok_or(Gf3Error::Invariant);
        for group in &self.groups{
            let mut pivots=Vec::with_capacity(group.pivot_columns.len());
            let mut free=Vec::with_capacity(group.free_columns.len());
            for &(slot,i) in &group.pivot_columns{
                tick(stats,l,1)?;pivots.push((slot,index(i)?));
            }
            for &(i,v) in &group.free_columns{
                tick(stats,l,1)?;free.push((index(i)?,v));
            }
            groups.push(AffineSystem{pivot_columns:pivots,free_columns:free,target:TritVector::ZERO});
        }
        stats.quotient_residual_basis_reused+=1;
        stats.quotient_residual_columns_reused+=columns.len();
        tick(stats,l,self.basis.len())?;
        let mut targets=BTreeMap::new();
        // Copy only admitted complete entries. A tight edit budget
        // may discard optional memo entries without losing the basis.
        let mut target_bytes=0usize;
        for (&target,saved) in &self.targets{
            let count=saved.as_ref().map_or(0,Vec::len);
            let work=count.saturating_add(1);
            if work>l.max_work.saturating_sub(stats.work)/8{break;}
            tick(stats,l,work)?;
            let bits=if let Some(bits)=saved{
                if bits.len()!=order.len(){return Err(Gf3Error::Invariant);}
                Some(order.iter().map(|&i|bits[i]).collect())
            }else{None};
            target_bytes+=64+count;
            targets.insert(target,bits);
        }
        // Group variable ordering is preserved by the remap, even
        // when the component's sorted column order changes.
        let mut group_states=vec![None;groups.len()];
        for (next,old) in group_states.iter_mut().zip(&self.group_states){
            if let Some(old)=old{
                let count=old.witness.as_ref().map_or(0,Vec::len).saturating_add(1);
                if count>l.max_work.saturating_sub(stats.work)/8{continue;}
                tick(stats,l,count)?;*next=Some(old.clone());
            }
        }
        let transfer=if self.transfer.len()<=l.max_work.saturating_sub(stats.work)/8{
            tick(stats,l,self.transfer.len())?;self.transfer.clone()
        }else{Vec::new()};
        Ok(Some(Self{mask:self.mask,columns:mapped,basis:self.basis.clone(),groups,rank:self.rank,
            targets,target_bytes,transfer,last_reduction:self.last_reduction,group_states}))
    }
}
impl Component{
    fn solve(&mut self,target:TritVector,selected:&mut [bool],
        stats:&mut ReachStats,l:ReachLimits,cache:&mut NormalCache)->Result<bool,Gf3Error>{
        if let Some(saved)=self.targets.get(&target){
            stats.quotient_residual_target_hits+=1;
            if let Some(bits)=saved{
                if bits.len()!=self.columns.len(){return Err(Gf3Error::Invariant);}
                tick(stats,l,bits.len().saturating_mul(2))?;
                let mut sum=TritVector::ZERO;
                for (c,&take) in self.columns.iter().zip(bits){
                    if take{sum=sum.add(c.value);}
                }
                if sum!=target{return Err(Gf3Error::Invariant);}
                for (c,&take) in self.columns.iter().zip(bits){selected[c.index]=take;}
                return Ok(true);
            }
            return Ok(false);
        }
        let ok=self.solve_uncached(target,selected,stats,l,cache)?;
        // Fixed small per-component cap. Across all components the
        // stored positive witness lengths are at most four times the
        // total residual column count. No resource error is cached.
        let count=if ok{self.columns.len()}else{0};
        let bytes=64usize.saturating_add(count);
        if self.targets.len()<l.max_states.min(4)&&
            bytes<=16_384usize.saturating_sub(self.target_bytes)&&
            count.saturating_mul(2).saturating_add(1)<=l.max_work.saturating_sub(stats.work)/8{
            tick(stats,l,count.saturating_mul(2).saturating_add(1))?;
            let saved=if ok{
                let bits:Vec<_>=self.columns.iter().map(|c|selected[c.index]).collect();
                let sum=self.columns.iter().zip(&bits).fold(TritVector::ZERO,
                    |sum,(c,&take)|if take{sum.add(c.value)}else{sum});
                if sum!=target{return Err(Gf3Error::Invariant);}
                Some(bits)
            }else{None};
            self.targets.insert(target,saved);self.target_bytes+=bytes;
            stats.quotient_residual_target_entries+=1;
        }
        Ok(ok)
    }
    fn solve_uncached(&mut self,target:TritVector,selected:&mut [bool],
        stats:&mut ReachStats,l:ReachLimits,cache:&mut NormalCache)->Result<bool,Gf3Error>{
        let (residual,coords)=self.reduce_delta(target,stats,l)?;
        stats.quotient_residual_target_reductions+=1;
        if residual!=TritVector::ZERO{return Ok(false);}
        for (group,state) in self.groups.iter_mut().zip(&mut self.group_states){
            tick(stats,l,group.pivot_columns.len())?;
            let mask=group.pivot_columns.iter().fold(0u128,|m,&(p,_)|m|(1u128<<p));
            group.target=TritVector{ones:coords.ones&mask,twos:coords.twos&mask};
            stats.affine_components+=1;
            let indices=||group.pivot_columns.iter().map(|&(_,i)|i)
                .chain(group.free_columns.iter().map(|&(i,_)|i));
            let count=group.pivot_columns.len()+group.free_columns.len();
            if let Some(previous)=state{
                if previous.target==group.target{
                    stats.quotient_delta_group_hits+=1;
                    if let Some(bits)=&previous.witness{
                        if bits.len()!=count{return Err(Gf3Error::Invariant);}
                        tick(stats,l,count)?;
                        for (i,&take) in indices().zip(bits){selected[i]=take;}
                        continue;
                    }
                    return Ok(false);
                }
            }
            stats.quotient_delta_group_solves+=1;
            let ok=cache.solve(group,selected,stats,l,0)?;
            // One rolling result per group. Resource errors leave the
            // prior result intact. Positive admission verifies the full
            // affine equation; final original-coordinate verification
            // remains mandatory in the caller.
            if l.max_states>0&&(!ok||count<=16_384)&&
                count.saturating_mul(2).saturating_add(1)<=l.max_work.saturating_sub(stats.work)/8{
                let witness=if ok{
                    tick(stats,l,count.saturating_mul(2).saturating_add(1))?;
                    let mut sum=TritVector::ZERO;
                    for &(p,i) in &group.pivot_columns{
                        if selected[i]{sum.ones|=1u128<<p;}
                    }
                    for &(i,v) in &group.free_columns{
                        if selected[i]{sum=sum.add(v);}
                    }
                    if sum!=group.target{return Err(Gf3Error::Invariant);}
                    Some(indices().map(|i|selected[i]).collect())
                }else{tick(stats,l,1)?;None};
                *state=Some(GroupState{target:group.target,witness});
                stats.quotient_delta_group_entries+=1;
            }
            if !ok{return Ok(false);}
        }
        Ok(true)
    }
}

impl Component{
    fn reduce_delta(&mut self,target:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<(TritVector,TritVector),Gf3Error>{
        if let Some((previous,mut residual,mut coords))=self.last_reduction{
            let delta=target.sub(previous);
            let changed=support(delta);
            let count=changed.count_ones() as usize;
            if count==0{
                tick(stats,l,1)?;
                stats.quotient_delta_reductions+=1;
                return Ok((residual,coords));
            }
            if !self.transfer.is_empty()&&count<self.basis.len(){
                for p in support_positions(changed){
                    tick(stats,l,1)?;
                    let i=self.transfer.binary_search_by_key(&p,|&(p,_,_)|p)
                        .map_err(|_|Gf3Error::Invariant)?;
                    let (_,r,c)=self.transfer[i];let k=delta.coordinate(p);
                    residual=residual.add(r.scaled(k));coords=coords.add(c.scaled(k));
                }
                stats.quotient_delta_reductions+=1;
                stats.quotient_delta_coordinates+=count;
                self.last_reduction=Some((target,residual,coords));
                return Ok((residual,coords));
            }
        }
        let (residual,coords)=reduce_target(target,&self.basis,stats,l)?;
        self.last_reduction=Some((target,residual,coords));
        Ok((residual,coords))
    }
}

impl ResidualPlan{
    pub(super) fn compile_symbolic(&self,stats:&mut ReachStats,l:ReachLimits)
        ->Result<Vec<crate::gf3::symbolic::SymbolicComponent>,Gf3Error>{
        let mut remaining=l.max_states;
        let mut cache=crate::gf3::symbolic::FactorCache::default();
        let mut components=Vec::with_capacity(self.components.len());
        for component in &self.components{
            components.push(crate::gf3::symbolic::SymbolicComponent::build(
                component.mask,&component.basis,&component.groups,&mut remaining,&mut cache,stats,l)?);
        }
        Ok(components)
    }
    pub(super) fn build(columns:&[Column],previous:Option<(&Self,&[Option<usize>])>,
        stats:&mut ReachStats,l:ReachLimits)->Result<Self,Gf3Error>{
        let mut plan=Self::default();
        let mut changed=Vec::new();
        if let Some((old,mapping))=previous{
            // Compare complete projected vectors, not just IDs or
            // support. A modified column dirties both old and new
            // supports. A new column dirties its full support.
            let mut current=BTreeMap::new();
            for &c in columns{
                tick(stats,l,1)?;
                if current.insert(c.index,c).is_some(){return Err(Gf3Error::Invariant);}
            }
            let mut matched=BTreeSet::new();
            let mut dirty=0u128;
            for component in &old.components{
                for c in &component.columns{
                    tick(stats,l,1)?;
                    let next=mapping.get(c.index).copied().flatten()
                        .and_then(|i|current.get(&i));
                    if let Some(next)=next{
                        if !matched.insert(next.index){return Err(Gf3Error::Invariant);}
                        if next.value!=c.value{dirty|=support(c.value)|support(next.value);}
                    }else{dirty|=support(c.value);}
                }
            }
            for c in columns{
                tick(stats,l,1)?;
                if !matched.contains(&c.index){dirty|=support(c.value);}
            }
            // Old component masks are disjoint. Closing the dirty
            // region over them once includes all unchanged columns
            // reachable from any changed column. Every new/changed
            // support is already included in full, so no additional
            // propagation through new edges can leave this region.
            for component in &old.components{
                tick(stats,l,1)?;
                if component.mask&dirty!=0{dirty|=component.mask;}
            }
            for component in &old.components{
                if component.mask&dirty!=0{continue;}
                let mut same=Vec::with_capacity(component.columns.len());
                for c in &component.columns{
                    tick(stats,l,1)?;
                    let i=mapping.get(c.index).copied().flatten().ok_or(Gf3Error::Invariant)?;
                    same.push(*current.get(&i).ok_or(Gf3Error::Invariant)?);
                }
                same.sort_unstable_by_key(|c|c.index);
                let retained=component.remap(&same,mapping,stats,l)?.ok_or(Gf3Error::Invariant)?;
                plan.covered|=retained.mask;plan.components.push(retained);
            }
            for &c in columns{
                tick(stats,l,1)?;
                let bits=support(c.value);
                if bits&dirty!=0{
                    if bits&!dirty!=0{return Err(Gf3Error::Invariant);}
                    changed.push(c);
                }else if bits&!plan.covered!=0{return Err(Gf3Error::Invariant);}
            }
        }else{
            tick(stats,l,columns.len())?;
            changed.extend_from_slice(columns);
        }
        // Only dirty coordinates enter the union-find partition.
        // Merges and splits are both handled by fresh connectivity
        // inside that region, never by assuming old connectivity.
        for (mask,mut columns) in partition(&changed,stats,l)?{
            columns.sort_unstable_by_key(|c|c.index);
            if mask&plan.covered!=0{return Err(Gf3Error::Invariant);}
            plan.covered|=mask;
            plan.components.push(Component::build(mask,columns,stats,l)?);
        }
        plan.components.sort_unstable_by_key(|c|c.mask);
        Ok(plan)
    }
    pub(super) fn inherit_cache(&mut self,old:&mut Self){
        // The entire canonical key, rather than a mutable component
        // ID, establishes cache identity. It survives graph edits.
        self.cache=std::mem::take(&mut old.cache);
    }
    /// Evaluate distinct projected targets by independent component
    /// families. Unlike a bounded rolling memo, this grouping covers
    /// the complete admitted batch. One component-local equation is
    /// solved once, even if its targets are far apart in input order.
    ///
    /// None means exact infeasibility. In feasibility-only mode an
    /// empty vector denotes success; otherwise it is a full residual
    /// witness in original slot order. The public batch admission
    /// bounds the product of target count and witness length.
    pub(super) fn solve_family(&mut self,targets:&[TritVector],original_len:usize,retain:bool,
        stats:&mut ReachStats,l:ReachLimits)->Result<Vec<Option<Vec<bool>>>,Gf3Error>{
        stats.residual_components=self.components.len();
        stats.independent_residual=true;
        let mut results=Vec::with_capacity(targets.len());
        tick(stats,l,targets.len())?;
        for &target in targets{
            if support(target)&!self.covered!=0{results.push(None);}
            else if retain{
                tick(stats,l,original_len)?;
                results.push(Some(vec![false;original_len]));
            }else{results.push(Some(Vec::new()));}
        }
        tick(stats,l,original_len)?;
        let mut scratch=vec![false;original_len];
        for component in &mut self.components{
            stats.residual_rank+=component.rank;
            stats.residual_nullity+=component.columns.len()-component.rank;
            if component.columns.len()!=component.rank{stats.independent_residual=false;}
            let mut local=BTreeMap::<TritVector,Vec<usize>>::new();
            for (i,&target) in targets.iter().enumerate(){
                tick(stats,l,1)?;
                if results[i].is_none(){continue;}
                let target=TritVector{ones:target.ones&component.mask,twos:target.twos&component.mask};
                local.entry(target).or_default().push(i);
            }
            for (target,positions) in local{
                let count=component.columns.len();
                tick(stats,l,count)?;
                // Direct basis witnesses need not write every free
                // variable. Clear all local slots before each solve.
                for c in &component.columns{scratch[c.index]=false;}
                stats.batch_component_solves+=1;
                stats.batch_component_reuses+=positions.len()-1;
                if !component.solve(target,&mut scratch,stats,l,&mut self.cache)?{
                    stats.batch_component_negative_classes+=1;
                    tick(stats,l,positions.len())?;
                    for i in positions{results[i]=None;}
                    continue;
                }
                // Independent projected-coordinate verification,
                // including feasibility-only batches.
                tick(stats,l,count)?;
                let sum=component.columns.iter().fold(TritVector::ZERO,|s,c|
                    if scratch[c.index]{s.add(c.value)}else{s});
                if sum!=target{return Err(Gf3Error::Invariant);}
                if retain{
                    for i in positions{
                        tick(stats,l,count)?;
                        let bits=results[i].as_mut().ok_or(Gf3Error::Invariant)?;
                        for c in &component.columns{bits[c.index]=scratch[c.index];}
                    }
                }
            }
        }
        Ok(results)
    }
    pub(super) fn solve(&mut self,target:TritVector,selected:&mut [bool],
        stats:&mut ReachStats,l:ReachLimits)->Result<bool,Gf3Error>{
        stats.residual_components=self.components.len();
        stats.independent_residual=true;
        if support(target)&!self.covered!=0{return Ok(false);}
        for component in &mut self.components{
            stats.residual_rank+=component.rank;
            stats.residual_nullity+=component.columns.len()-component.rank;
            if component.columns.len()!=component.rank{stats.independent_residual=false;}
            let target=TritVector{ones:target.ones&component.mask,twos:target.twos&component.mask};
            if !component.solve(target,selected,stats,l,&mut self.cache)?{return Ok(false);}

        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn unit(p:usize)->TritVector{TritVector{ones:1u128<<p,twos:0}}
    fn cols(values:&[TritVector])->Vec<Column>{
        values.iter().copied().enumerate().map(|(index,value)|Column{index,value}).collect()
    }
    #[test]
    fn unchanged_components_remap_and_changed_components_rebuild(){
        let l=ReachLimits::default();let mut stats=ReachStats::default();
        let a=unit(0);let b=unit(1);let c=unit(2);let d=unit(3);
        let old=cols(&[a,b,a.add(b),c,d,c.add(d)]);
        let plan=ResidualPlan::build(&old,None,&mut stats,l).unwrap();
        assert_eq!(stats.quotient_residual_basis_builds,2);
        // Insert before all previous slots; the second component changes.
        let current=cols(&[c,a,b,a.add(b),d,c.add(d)]);
        let mapping=[Some(1),Some(2),Some(3),None,Some(4),Some(5)];
        let mut stats=ReachStats::default();
        let mut next=ResidualPlan::build(&current,Some((&plan,&mapping)),&mut stats,l).unwrap();
        assert_eq!(stats.quotient_residual_basis_reused,1);
        assert_eq!(stats.quotient_residual_basis_builds,1);
        assert_eq!(stats.quotient_residual_partition_columns,3);
        let target=a.neg().add(b.neg()).add(c.neg()).add(d.neg());
        let mut selected=vec![false;6];let mut stats=ReachStats::default();
        assert!(next.solve(target,&mut selected,&mut stats,l).unwrap());
        assert_eq!(stats.quotient_residual_basis_builds,0);
        assert_eq!(stats.quotient_residual_target_reductions,2);
        assert_eq!(current.iter().zip(selected).fold(TritVector::ZERO,
            |s,(c,take)|if take{s.add(c.value)}else{s}),target);
    }
    #[test]
    fn merge_and_split_rebuild_the_affected_direct_summands(){
        let l=ReachLimits::default();let a=unit(0);let b=unit(1);let c=unit(2);
        let old=cols(&[a,b,c]);
        let plan=ResidualPlan::build(&old,None,&mut ReachStats::default(),l).unwrap();
        let joined=cols(&[a,b,c,a.add(b)]);
        let mut stats=ReachStats::default();
        let next=ResidualPlan::build(&joined,Some((&plan,&[Some(0),Some(1),Some(2)])),&mut stats,l).unwrap();
        assert_eq!(stats.quotient_residual_basis_builds,1);
        assert_eq!(stats.quotient_residual_basis_reused,1);
        assert_eq!(stats.quotient_residual_partition_columns,3);
        let mut stats=ReachStats::default();
        let split=ResidualPlan::build(&old,Some((&next,&[Some(0),Some(1),Some(2),None])),&mut stats,l).unwrap();
        assert_eq!(stats.quotient_residual_basis_builds,2);
        assert_eq!(stats.quotient_residual_basis_reused,1);
        assert_eq!(split.components.len(),3);
        assert_eq!(stats.quotient_residual_partition_columns,2);
    }
    #[test]
    fn dirty_region_includes_old_components_and_new_bridges(){
        let l=ReachLimits::default();let a=unit(0);let b=unit(1);
        let c=unit(2);let d=unit(3);let e=unit(4);
        let old=cols(&[a,b,a.add(b),c,d,c.add(d),e]);
        let plan=ResidualPlan::build(&old,None,&mut ReachStats::default(),l).unwrap();
        // One changed support removes an old bridge and joins another
        // component. The fifth coordinate must remain untouched.
        let current=cols(&[a,b,b.add(c),c,d,c.add(d),e]);
        let mapping:Vec<_>=(0..old.len()).map(Some).collect();
        let mut stats=ReachStats::default();
        let mut next=ResidualPlan::build(&current,Some((&plan,&mapping)),&mut stats,l).unwrap();
        assert_eq!(stats.quotient_residual_basis_reused,1);
        assert_eq!(stats.quotient_residual_basis_builds,2);
        assert_eq!(stats.quotient_residual_partition_columns,6);
        for n in 0..243usize{
            let trits:Vec<_>=(0..5).map(|p|((n/3usize.pow(p))%3) as u8).collect();
            let target=TritVector::from_trits(&trits).unwrap();
            let mut selected=vec![false;current.len()];
            let values:Vec<_>=current.iter().map(|c|c.value).collect();
            let ok=next.solve(target,&mut selected,&mut ReachStats::default(),l).unwrap();
            assert_eq!(ok,reach_boolean(5,&values,target,l).unwrap().witness.is_some());
            if ok{assert!(verify_boolean(5,&values,target,&selected));}
        }
    }

    #[test]
    fn local_target_memo_survives_other_components_and_slot_reordering(){
        let l=ReachLimits::default();let a=unit(0);let b=unit(1);
        let c=unit(2);let d=unit(3);
        let old=cols(&[a,b,a.add(b),c,d,c.add(d)]);
        let mut plan=ResidualPlan::build(&old,None,&mut ReachStats::default(),l).unwrap();
        // A nonuniform witness makes slot remapping observable.
        let fixed=a;
        let target=fixed.add(c);
        let mut bits=vec![false;6];let mut stats=ReachStats::default();
        assert!(plan.solve(target,&mut bits,&mut stats,l).unwrap());
        assert_eq!(stats.quotient_residual_target_entries,2);
        let target=fixed.add(d);
        let mut bits=vec![false;6];let mut stats=ReachStats::default();
        assert!(plan.solve(target,&mut bits,&mut stats,l).unwrap());
        assert_eq!(stats.quotient_residual_target_hits,1);
        assert_eq!(stats.quotient_residual_target_reductions,1);
        // Reverse the first component's slots and replace a column
        // in the second. The first target memo must remap its bits.
        let current=cols(&[a.add(b),b,a,c,d,c.add(d.neg())]);
        let mapping=[Some(2),Some(1),Some(0),Some(3),Some(4),Some(5)];
        let mut next=ResidualPlan::build(&current,Some((&plan,&mapping)),&mut ReachStats::default(),l).unwrap();
        let target=fixed.add(d);
        let mut bits=vec![false;6];let mut stats=ReachStats::default();
        assert!(next.solve(target,&mut bits,&mut stats,l).unwrap());
        assert_eq!(stats.quotient_residual_target_hits,1);
        assert_eq!(stats.quotient_residual_target_reductions,1);
        let values:Vec<_>=current.iter().map(|c|c.value).collect();
        assert!(verify_boolean(4,&values,target,&bits));
    }
    #[test]
    fn local_negative_memo_never_survives_a_changed_component(){
        let l=ReachLimits::default();let a=unit(0);let b=unit(1);
        let old=cols(&[a,b]);
        let mut plan=ResidualPlan::build(&old,None,&mut ReachStats::default(),l).unwrap();
        let target=a.neg();
        for expected in [0,1]{
            let mut stats=ReachStats::default();
            assert!(!plan.solve(target,&mut [false;2],&mut stats,l).unwrap());
            assert_eq!(stats.quotient_residual_target_hits,expected);
        }
        let current=cols(&[a,b,a]);
        let mut next=ResidualPlan::build(&current,Some((&plan,&[Some(0),Some(1)])),&mut ReachStats::default(),l).unwrap();
        let mut bits=[false;3];
        assert!(next.solve(target,&mut bits,&mut ReachStats::default(),l).unwrap());
        assert!(verify_boolean(2,&[a,b,a],target,&bits));
    }

    fn overlapping_ambient_blocks()->Vec<Column>{
        // The ambient graph is connected through coordinate four,
        // but the independent column basis exposes two direct summands.
        let a=unit(0).add(unit(4));let b=unit(1).add(unit(4));
        let c=unit(2).add(unit(4));let d=unit(3).add(unit(4));
        cols(&[a,b,a.add(b),c,d,c.add(d)])
    }
    #[test]
    fn delta_updates_only_changed_affine_groups_in_connected_ambient_graph(){
        let l=ReachLimits::default();let columns=overlapping_ambient_blocks();
        let mut stats=ReachStats::default();
        let mut plan=ResidualPlan::build(&columns,None,&mut stats,l).unwrap();
        assert_eq!(plan.components.len(),1);
        assert_eq!(plan.components[0].groups.len(),2);
        assert_eq!(stats.quotient_delta_transfer_builds,1);
        let fixed=columns[0].value.neg().add(columns[1].value.neg());
        let target=fixed.add(columns[3].value);
        let mut selected=vec![false;6];let mut stats=ReachStats::default();
        assert!(plan.solve(target,&mut selected,&mut stats,l).unwrap());
        assert_eq!(stats.quotient_delta_group_solves,2);
        let target=target.add(columns[4].value);
        let mut selected=vec![false;6];let mut stats=ReachStats::default();
        assert!(plan.solve(target,&mut selected,&mut stats,l).unwrap());
        assert_eq!(stats.quotient_delta_coordinates,2);
        assert_eq!(stats.quotient_delta_group_hits,1);
        assert_eq!(stats.quotient_delta_group_solves,1);
        assert_eq!(stats.quotient_residual_target_hits,0);
        let values:Vec<_>=columns.iter().map(|c|c.value).collect();
        assert!(verify_boolean(5,&values,target,&selected));
    }
    #[test]
    fn sparse_transfer_matches_cold_reduction_even_outside_linear_span(){
        let l=ReachLimits::default();let columns=overlapping_ambient_blocks();
        let mut plan=ResidualPlan::build(&columns,None,&mut ReachStats::default(),l).unwrap();
        let component=&mut plan.components[0];
        let mut stats=ReachStats::default();
        for n in 0..243usize{
            let trits:Vec<_>=(0..5).map(|p|((n/3usize.pow(p))%3) as u8).collect();
            let target=TritVector::from_trits(&trits).unwrap();
            let actual=component.reduce_delta(target,&mut stats,l).unwrap();
            let expected=reduce_target(target,&component.basis,&mut ReachStats::default(),l).unwrap();
            assert_eq!(actual,expected);
        }
        assert!(stats.quotient_delta_reductions>200);
    }
    #[test]
    fn unchanged_group_state_survives_more_than_four_distinct_targets(){
        let l=ReachLimits::default();let columns=overlapping_ambient_blocks();
        let mut plan=ResidualPlan::build(&columns,None,&mut ReachStats::default(),l).unwrap();
        let a=columns[0].value;let b=columns[1].value;
        let c=columns[3].value;let d=columns[4].value;
        let fixed=a.neg().add(b.neg());
        let values:Vec<_>=columns.iter().map(|c|c.value).collect();
        for (i,t) in [TritVector::ZERO,c,d,c.add(d),c.neg().add(d),c.add(d.neg()),c.neg().add(d.neg())].into_iter().enumerate(){
            let target=fixed.add(t);
            let mut selected=vec![false;6];let mut stats=ReachStats::default();
            assert!(plan.solve(target,&mut selected,&mut stats,l).unwrap());
            assert!(verify_boolean(5,&values,target,&selected));
            assert_eq!(stats.quotient_delta_group_hits,usize::from(i>0));
        }
        assert_eq!(plan.components[0].targets.len(),4);
    }

    #[test]
    fn exact_negative_group_state_survives_changes_in_other_group_targets(){
        let l=ReachLimits::default();let columns=overlapping_ambient_blocks();
        let mut plan=ResidualPlan::build(&columns,None,&mut ReachStats::default(),l).unwrap();
        let a=columns[0].value;let b=columns[1].value;
        let c=columns[3].value;let d=columns[4].value;
        let mut stats=ReachStats::default();
        assert!(!plan.solve(a.neg().add(c),&mut [false;6],&mut stats,l).unwrap());
        let mut stats=ReachStats::default();
        assert!(!plan.solve(a.neg().add(d),&mut [false;6],&mut stats,l).unwrap());
        assert_eq!(stats.quotient_delta_group_hits,1);
        assert_eq!(stats.quotient_delta_group_solves,0);
        let target=a.neg().add(b.neg()).add(d);
        let mut selected=[false;6];
        assert!(plan.solve(target,&mut selected,&mut ReachStats::default(),l).unwrap());
        let values:Vec<_>=columns.iter().map(|c|c.value).collect();
        assert!(verify_boolean(5,&values,target,&selected));
    }
    #[test]
    fn rolling_group_states_remap_across_unchanged_projected_components(){
        let l=ReachLimits::default();let columns=overlapping_ambient_blocks();
        let mut plan=ResidualPlan::build(&columns,None,&mut ReachStats::default(),l).unwrap();
        let a=columns[0].value;
        let c=columns[3].value;let d=columns[4].value;
        // A nonuniform first-group witness makes the inverse slot map
        // observable. The second group will get a different target.
        let target=a.add(c);
        assert!(plan.solve(target,&mut [false;6],&mut ReachStats::default(),l).unwrap());
        let values:Vec<_>=columns.iter().rev().map(|c|c.value).collect();
        let current=cols(&values);
        let mapping:Vec<_>=(0..6).map(|i|Some(5-i)).collect();
        let mut stats=ReachStats::default();
        let mut next=ResidualPlan::build(&current,Some((&plan,&mapping)),&mut stats,l).unwrap();
        assert_eq!(stats.quotient_residual_basis_reused,1);
        assert_eq!(stats.quotient_residual_partition_columns,0);
        let mut stats=ReachStats::default();let mut selected=[false;6];
        let target=a.add(c).add(d);
        assert!(next.solve(target,&mut selected,&mut stats,l).unwrap());
        assert_eq!(stats.quotient_delta_group_hits,1);
        assert_eq!(stats.quotient_delta_group_solves,1);
        assert_eq!(stats.quotient_delta_coordinates,2);
        assert!(verify_boolean(5,&values,target,&selected));
    }

    #[test]
    fn component_families_factor_cartesian_target_products(){
        let l=ReachLimits::default();let a=unit(0);let b=unit(1);
        let c=unit(2);let d=unit(3);
        let columns=cols(&[a,b,a.add(b),c,d,c.add(d)]);
        let local=[TritVector::ZERO,a,b,a.add(b),a.neg().add(b.neg())];
        let other=[TritVector::ZERO,c,d,c.add(d),c.neg().add(d.neg())];
        let targets:Vec<_>=local.into_iter().flat_map(|x|other.into_iter().map(move|y|x.add(y))).collect();
        let mut plan=ResidualPlan::build(&columns,None,&mut ReachStats::default(),l).unwrap();
        let mut stats=ReachStats::default();
        let actual=plan.solve_family(&targets,6,true,&mut stats,l).unwrap();
        assert_eq!(stats.batch_component_solves,10);
        assert_eq!(stats.batch_component_reuses,40);
        let values:Vec<_>=columns.iter().map(|c|c.value).collect();
        for (&target,bits) in targets.iter().zip(actual){
            assert!(verify_boolean(4,&values,target,&bits.unwrap()));
        }
        let mut stats=ReachStats::default();
        let checks=plan.solve_family(&targets,6,false,&mut stats,l).unwrap();
        assert!(checks.iter().all(|r|r.as_ref().map_or(false,Vec::is_empty)));
        assert_eq!(stats.batch_component_solves,10);
    }

    #[test]
    fn every_small_prepared_target_matches_the_cold_solver(){
        let l=ReachLimits::default();
        let values:Vec<_>=(0..9).map(|n|TritVector::from_trits(&[(n%3) as u8,(n/3) as u8]).unwrap()).collect();
        for &a in &values{for &b in &values{for &c in &values{
            let original=[a,b,c];
            let columns:Vec<_>=cols(&original).into_iter().filter(|c|c.value!=TritVector::ZERO).collect();
            let mut plan=ResidualPlan::build(&columns,None,&mut ReachStats::default(),l).unwrap();
            for &target in &values{
                let mut selected=vec![false;3];let mut stats=ReachStats::default();
                let actual=plan.solve(target,&mut selected,&mut stats,l).unwrap();
                assert_eq!(actual,reach_boolean(2,&original,target,l).unwrap().witness.is_some());
                if actual{assert!(verify_boolean(2,&original,target,&selected));}
                assert_eq!(stats.quotient_residual_basis_builds,0);
            }
        }}}
    }
}
