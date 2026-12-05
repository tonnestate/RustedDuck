//! Target-independent residual partition and affine basis preparation.
//! Components are exact coordinate direct summands. Edits may split or
//! merge components; reuse requires equality of every projected column
//! after mapping the original stable variable IDs to current slots.
use super::*;

struct Component{
    mask:u128,
    columns:Vec<Column>,
    basis:[Option<BasisRow>;128],
    groups:Vec<AffineSystem>,
    rank:usize,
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
        Ok(Self{mask,columns,basis,groups,rank})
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
        mapped.sort_unstable_by_key(|c|c.index);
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
        Ok(Some(Self{mask:self.mask,columns:mapped,basis:self.basis,groups,rank:self.rank}))
    }
}
impl ResidualPlan{
    pub(super) fn build(columns:&[Column],previous:Option<(&Self,&[Option<usize>])>,
        stats:&mut ReachStats,l:ReachLimits)->Result<Self,Gf3Error>{
        let mut plan=Self::default();
        for (mask,mut columns) in partition(columns,stats,l)?{
            columns.sort_unstable_by_key(|c|c.index);
            plan.covered|=mask;
            let old=previous.and_then(|(old,mapping)|old.components.iter()
                .find(|c|c.mask==mask).map(|c|(c,mapping)));
            let component=if let Some((old,mapping))=old{
                if let Some(reused)=old.remap(&columns,mapping,stats,l)?{reused}
                else{Component::build(mask,columns,stats,l)?}
            }else{Component::build(mask,columns,stats,l)?};
            plan.components.push(component);
        }
        Ok(plan)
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
            let (residual,coords)=decompose(target,&component.basis,stats,l)?;
            stats.quotient_residual_target_reductions+=1;
            if residual!=TritVector::ZERO{return Ok(false);}
            // The component's prepared affine groups are disjoint.
            // Only their target coordinates need changing per solve.
            for group in &mut component.groups{
                tick(stats,l,group.pivot_columns.len())?;
                let mask=group.pivot_columns.iter().fold(0u128,|m,&(p,_)|m|(1u128<<p));
                group.target=TritVector{ones:coords.ones&mask,twos:coords.twos&mask};
                stats.affine_components+=1;
                if !self.cache.solve(group,selected,stats,l,0)?{return Ok(false);}
            }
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
        let mut stats=ReachStats::default();
        let split=ResidualPlan::build(&old,Some((&next,&[Some(0),Some(1),Some(2),None])),&mut stats,l).unwrap();
        assert_eq!(stats.quotient_residual_basis_builds,2);
        assert_eq!(stats.quotient_residual_basis_reused,1);
        assert_eq!(split.components.len(),3);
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
