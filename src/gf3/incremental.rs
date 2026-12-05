//! Mutable exact column-basis index for repeated Boolean reachability.
//! Stable caller IDs survive insertions, deletions and basis exchanges.
//! Algebraic updates publish only after validation and work admission.
//! The existing cold solver remains available for saturation-heavy cases.
use super::*;

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct UpdateStats{
    pub rank_before:usize,
    pub rank_after:usize,
    pub recoordinated_columns:usize,
    pub basis_rebuilds:usize,
    pub work:usize,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct IndexedReachResult{
    /// Sorted IDs of the selected Boolean columns. None means exact
    /// infeasibility; a budget error is never reported as infeasibility.
    pub witness:Option<Vec<u64>>,
    pub stats:ReachStats,
}
#[derive(Clone,Copy)]
struct Entry{
    value:TritVector,
    coordinates:TritVector,
}
#[derive(Clone)]
struct Index{
    columns:BTreeMap<u64,Entry>,
    pivots:Vec<u64>,
    basis:[Option<BasisRow>;128],
}
impl Default for Index{
    fn default()->Self{
        Self{columns:BTreeMap::new(),pivots:Vec::new(),basis:[None;128]}
    }
}
/// An in-memory basis and exact canonical cache, scoped to this index.
/// Limits are fixed at construction. No external dependencies or
/// persistence format are required.
pub struct IncrementalReach{
    width:usize,
    limits:ReachLimits,
    index:Index,
    cache:NormalCache,
}
fn unit(slot:usize)->TritVector{TritVector{ones:1u128<<slot,twos:0}}
fn set_coordinate(mut v:TritVector,slot:usize,value:u8)->TritVector{
    let bit=1u128<<slot;
    v.ones&=!bit;v.twos&=!bit;
    match value{1=>v.ones|=bit,2=>v.twos|=bit,_=>{}}
    v
}
fn add_pivot(basis:&mut [Option<BasisRow>;128],slot:usize,residual:TritVector,
    coordinates:TritVector)->Result<(),Gf3Error>{
    let p=residual.pivot().ok_or(Gf3Error::Invariant)?;
    if slot>=128||basis[p].is_some(){return Err(Gf3Error::Invariant);}
    let k=residual.coordinate(p);
    basis[p]=Some(BasisRow{value:residual.scaled(k),
        coeff:unit(slot).sub(coordinates).scaled(k)});
    Ok(())
}
impl Index{
    fn insert(&mut self,id:u64,value:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<(),Gf3Error>{
        if self.columns.contains_key(&id){return Err(Gf3Error::InvalidShape);}
        if self.columns.len()>=l.max_columns{return Err(Gf3Error::WorkBudget);}
        tick(stats,l,1)?;
        let (residual,coordinates)=decompose(value,&self.basis,stats,l)?;
        let coordinates=if residual!=TritVector::ZERO{
            let slot=self.pivots.len();
            // The new basis extends the old one; existing coordinates
            // acquire only a zero in the new slot and need no rewrite.
            add_pivot(&mut self.basis,slot,residual,coordinates)?;
            self.pivots.push(id);
            unit(slot)
        }else{coordinates};
        self.columns.insert(id,Entry{value,coordinates});
        Ok(())
    }
    fn remove(&mut self,id:u64,stats:&mut ReachStats,l:ReachLimits,
        rewritten:&mut usize,rebuilds:&mut usize)->Result<(),Gf3Error>{
        if !self.columns.contains_key(&id){return Err(Gf3Error::InvalidShape);}
        tick(stats,l,1)?;
        let Some(slot)=self.pivots.iter().position(|&i|i==id)else{
            // A nonbasis deletion changes neither the basis nor any
            // surviving column coordinates.
            self.columns.remove(&id);return Ok(());
        };
        // Any nonbasis column with a nonzero coefficient at the
        // deleted slot can replace that pivot without loss of rank.
        let mut replacement=None;
        for (&candidate,entry) in &self.columns{
            tick(stats,l,1)?;
            if candidate!=id&&entry.coordinates.coordinate(slot)!=0{
                replacement=Some((candidate,entry.coordinates));break;
            }
        }
        let mut pivots=self.pivots.clone();
        let last=pivots.len()-1;
        if let Some((candidate,_))=replacement{pivots[slot]=candidate;}
        else{pivots.swap_remove(slot);}
        // Stage the new echelon basis using only independent columns.
        let mut basis=[None;128];
        for (i,pivot) in pivots.iter().enumerate(){
            tick(stats,l,1)?;
            let v=self.columns.get(pivot).ok_or(Gf3Error::Invariant)?.value;
            let (residual,coeff)=decompose(v,&basis,stats,l)?;
            add_pivot(&mut basis,i,residual,coeff)?;
        }
        // Transform each surviving coordinate vector once, rather
        // than eliminating each original column against the new basis.
        let mut changes=Vec::with_capacity(self.columns.len().saturating_sub(1));
        for (&candidate,entry) in &self.columns{
            if candidate==id{continue;}
            tick(stats,l,1)?;
            let c=entry.coordinates;
            let next=if let Some((_,a))=replacement{
                let q=(c.coordinate(slot)*a.coordinate(slot))%3;
                set_coordinate(c.sub(a.scaled(q)),slot,q)
            }else{
                if c.coordinate(slot)!=0{return Err(Gf3Error::Invariant);}
                let moved=c.coordinate(last);
                let mut next=set_coordinate(c,last,0);
                if slot!=last{next=set_coordinate(next,slot,moved);}
                next
            };
            if next!=c{changes.push((candidate,next));}
        }
        // All fallible algebra and budget checks precede publication.
        self.columns.remove(&id);
        for (candidate,coordinates) in changes.iter().copied(){
            self.columns.get_mut(&candidate).expect("staged surviving column").coordinates=coordinates;
        }
        self.pivots=pivots;self.basis=basis;
        *rewritten+=changes.len();*rebuilds+=1;
        Ok(())
    }
}
impl IncrementalReach{
    pub fn new(width:usize,limits:ReachLimits)->Result<Self,Gf3Error>{
        if width>128{return Err(Gf3Error::InvalidShape);}
        Ok(Self{width,limits,index:Index::default(),cache:NormalCache::default()})
    }
    pub fn width(&self)->usize{self.width}
    pub fn len(&self)->usize{self.index.columns.len()}
    pub fn is_empty(&self)->bool{self.index.columns.is_empty()}
    pub fn rank(&self)->usize{self.index.pivots.len()}
    pub fn nullity(&self)->usize{self.len()-self.rank()}
    pub fn pivot_ids(&self)->&[u64]{&self.index.pivots}
    pub fn get(&self,id:u64)->Option<TritVector>{self.index.columns.get(&id).map(|e|e.value)}
    /// Coordinates relative to pivot_ids(), not to the original rows.
    pub fn coordinates(&self,id:u64)->Option<TritVector>{self.index.columns.get(&id).map(|e|e.coordinates)}
    pub fn clear_cache(&mut self){self.cache=NormalCache::default();}
    pub fn insert(&mut self,id:u64,value:TritVector)->Result<UpdateStats,Gf3Error>{
        if !value.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let before=self.rank();let mut stats=ReachStats::default();
        self.index.insert(id,value,&mut stats,self.limits)?;
        Ok(UpdateStats{rank_before:before,rank_after:self.rank(),recoordinated_columns:0,
            basis_rebuilds:0,work:stats.work})
    }
    pub fn remove(&mut self,id:u64)->Result<UpdateStats,Gf3Error>{
        let before=self.rank();let mut stats=ReachStats::default();
        let mut changed=0;let mut rebuilds=0;
        self.index.remove(id,&mut stats,self.limits,&mut changed,&mut rebuilds)?;
        Ok(UpdateStats{rank_before:before,rank_after:self.rank(),recoordinated_columns:changed,
            basis_rebuilds:rebuilds,work:stats.work})
    }
    /// Replace an existing column atomically, retaining its caller ID.
    /// A dependent replacement that remains in the span is a local
    /// edit. General replacements stage a copy before publication.
    pub fn replace(&mut self,id:u64,value:TritVector)->Result<UpdateStats,Gf3Error>{
        if !value.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let old=self.get(id).ok_or(Gf3Error::InvalidShape)?;
        let before=self.rank();let mut stats=ReachStats::default();
        let mut changed=0;let mut rebuilds=0;
        if old!=value{
            let (residual,coords)=decompose(value,&self.index.basis,&mut stats,self.limits)?;
            if !self.index.pivots.contains(&id)&&residual==TritVector::ZERO{
                tick(&mut stats,self.limits,1)?;
                self.index.columns.insert(id,Entry{value,coordinates:coords});
                changed=1;
            }else{
                // Charge the staging copy before allocation. The cache
                // is not cloned: full normal keys are still exact after
                // a successful edit, and no cache mutation is needed.
                tick(&mut stats,self.limits,self.len().saturating_add(before))?;
                let mut staged=self.index.clone();
                staged.remove(id,&mut stats,self.limits,&mut changed,&mut rebuilds)?;
                staged.insert(id,value,&mut stats,self.limits)?;
                self.index=staged;
            }
        }
        Ok(UpdateStats{rank_before:before,rank_after:self.rank(),recoordinated_columns:changed,
            basis_rebuilds:rebuilds,work:stats.work})
    }
    /// Query the linear span without rebuilding the basis.
    /// None means the target is outside the column span.
    pub fn target_coordinates(&self,target:TritVector)->Result<Option<TritVector>,Gf3Error>{
        if !target.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let (residual,coords)=decompose(target,&self.index.basis,&mut ReachStats::default(),self.limits)?;
        Ok((residual==TritVector::ZERO).then_some(coords))
    }
    /// Verify a sorted unique list of selected stable IDs against the
    /// current original columns, not cached basis coordinates.
    pub fn verify(&self,target:TritVector,ids:&[u64])->bool{
        if !target.valid(self.width)||ids.windows(2).any(|p|p[0]>=p[1]){return false;}
        let mut sum=TritVector::ZERO;
        for id in ids{
            let Some(entry)=self.index.columns.get(id)else{return false;};
            sum=sum.add(entry.value);
        }
        sum==target
    }
    /// Solve from the maintained affine coordinates. A linear-span
    /// rejection or Boolean basis witness avoids scanning all columns.
    /// Remaining problems use the exact affine reductions and scoped
    /// canonical cache. The cold saturation-based solver is a separate
    /// API and may be preferable on saturation-heavy inputs.
    pub fn solve(&mut self,target:TritVector)->Result<IndexedReachResult,Gf3Error>{
        if !target.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let l=self.limits;let mut stats=ReachStats::default();
        let (residual,coords)=decompose(target,&self.index.basis,&mut stats,l)?;
        stats.residual_rank=self.rank();stats.residual_columns=self.len();
        stats.residual_nullity=self.nullity();stats.independent_residual=self.nullity()==0;
        if residual!=TritVector::ZERO{return Ok(IndexedReachResult{witness:None,stats});}
        if coords.twos==0{
            tick(&mut stats,l,self.rank().saturating_mul(2))?;
            let mut ids:Vec<_>=self.index.pivots.iter().copied().enumerate()
                .filter_map(|(p,id)|(coords.coordinate(p)==1).then_some(id)).collect();
            ids.sort_unstable();
            if !self.verify(target,&ids){return Err(Gf3Error::Invariant);}
            return Ok(IndexedReachResult{witness:Some(ids),stats});
        }
        if self.nullity()==0{return Ok(IndexedReachResult{witness:None,stats});}
        let mut ids=Vec::with_capacity(self.len());
        let mut pivot_columns=Vec::with_capacity(self.rank());
        let mut free_columns=Vec::new();
        let pivot_slots:BTreeMap<_,_>=self.index.pivots.iter().copied().enumerate()
            .map(|(slot,id)|(id,slot)).collect();
        for (&id,entry) in &self.index.columns{
            tick(&mut stats,l,1)?;
            let index=ids.len();ids.push(id);
            if let Some(&slot)=pivot_slots.get(&id){pivot_columns.push((slot,index));}
            else if entry.coordinates!=TritVector::ZERO{free_columns.push((index,entry.coordinates));}
            else{stats.zero_columns+=1;}
        }
        let system=AffineSystem{pivot_columns,free_columns,target:coords};
        let groups=affine_partition(&system,&mut stats,l)?;
        stats.affine_components=groups.len();
        let mut selected=vec![false;ids.len()];
        for group in &groups{
            if !self.cache.solve(group,&mut selected,&mut stats,l,0)?{
                return Ok(IndexedReachResult{witness:None,stats});
            }
        }
        tick(&mut stats,l,ids.len())?;
        let witness:Vec<_>=ids.into_iter().zip(selected).filter_map(|(id,take)|take.then_some(id)).collect();
        tick(&mut stats,l,witness.len())?;
        if !self.verify(target,&witness){return Err(Gf3Error::Invariant);}
        Ok(IndexedReachResult{witness:Some(witness),stats})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(a:u8,b:u8)->TritVector{TritVector::from_trits(&[a,b]).unwrap()}
    fn check_coordinates(index:&IncrementalReach){
        for (&id,e) in &index.index.columns{
            let mut sum=TritVector::ZERO;
            for (p,&pivot) in index.pivot_ids().iter().enumerate(){
                sum=sum.add(index.get(pivot).unwrap().scaled(index.coordinates(id).unwrap().coordinate(p)));
            }
            assert_eq!(sum,e.value);
        }
        for (p,&id) in index.pivot_ids().iter().enumerate(){assert_eq!(index.coordinates(id),Some(unit(p)));}
    }
    #[test]
    fn stable_ids_and_incremental_exchange_preserve_all_coordinates(){
        let mut i=IncrementalReach::new(2,ReachLimits::default()).unwrap();
        i.insert(100,v(1,0)).unwrap();i.insert(7,v(0,1)).unwrap();
        i.insert(2,v(2,1)).unwrap();i.insert(99,v(1,1)).unwrap();
        let before=i.coordinates(99);
        let update=i.remove(100).unwrap();
        assert_eq!((update.rank_before,update.rank_after,update.basis_rebuilds),(2,2,1));
        assert_eq!(i.pivot_ids(),&[2,7]);assert_ne!(i.coordinates(99),before);
        check_coordinates(&i);
        let update=i.remove(99).unwrap();
        assert_eq!((update.recoordinated_columns,update.basis_rebuilds),(0,0));
        check_coordinates(&i);
        i.remove(2).unwrap();
        assert_eq!(i.rank(),1);assert_eq!(i.pivot_ids(),&[7]);
        check_coordinates(&i);
        assert!(i.solve(v(1,0)).unwrap().witness.is_none());
        assert_eq!(i.solve(v(0,1)).unwrap().witness,Some(vec![7]));
    }
    #[test]
    fn repeated_queries_and_zero_edits_reuse_verified_normal_results(){
        let mut i=IncrementalReach::new(2,ReachLimits::default()).unwrap();
        for (id,value) in [(1,v(1,0)),(2,v(0,1)),(3,v(1,1))]{i.insert(id,value).unwrap();}
        let first=i.solve(v(2,2)).unwrap();
        assert_eq!(first.witness,Some(vec![1,2,3]));
        assert_eq!(first.stats.normal_cache_entries,1);
        i.insert(88,TritVector::ZERO).unwrap();
        let next=i.solve(v(2,2)).unwrap();
        assert_eq!(next.stats.normal_cache_hits,1);
        assert_eq!(next.witness,first.witness);
        i.remove(88).unwrap();
        i.replace(3,v(2,2)).unwrap();
        let changed=i.solve(v(2,2)).unwrap();
        assert!(i.verify(v(2,2),&changed.witness.unwrap()));
        check_coordinates(&i);
    }
    #[test]
    fn all_small_deletions_and_replacements_match_cold_solver(){
        let l=ReachLimits::default();
        let values:Vec<_>=(0..9).map(|n|v(n%3,n/3)).collect();
        for &a in &values{for &b in &values{for &c in &values{
            let mut i=IncrementalReach::new(2,l).unwrap();
            for (id,value) in [(10,a),(20,b),(30,c)]{i.insert(id,value).unwrap();}
            check_coordinates(&i);
            i.remove(20).unwrap();check_coordinates(&i);
            i.replace(10,b).unwrap();check_coordinates(&i);
            i.insert(40,a).unwrap();check_coordinates(&i);
            for &target in &values{
                let expected=reach_boolean(2,&[b,c,a],target,l).unwrap().witness.is_some();
                let actual=i.solve(target).unwrap().witness;
                assert_eq!(actual.is_some(),expected);
                if let Some(ids)=actual{assert!(i.verify(target,&ids));}
            }
        }}}
    }
    #[test]
    fn budget_failure_does_not_publish_partial_pivot_deletion_or_replacement(){
        let l=ReachLimits{max_work:8,..ReachLimits::default()};
        let mut i=IncrementalReach::new(2,l).unwrap();
        i.insert(1,v(1,0)).unwrap();i.insert(2,v(0,1)).unwrap();
        for id in 3..20{i.insert(id,v(1,1)).unwrap();}
        let old=i.pivot_ids().to_vec();
        assert_eq!(i.remove(1),Err(Gf3Error::WorkBudget));
        assert_eq!(i.replace(1,v(2,1)),Err(Gf3Error::WorkBudget));
        assert_eq!(i.len(),19);assert_eq!(i.get(1),Some(v(1,0)));
        assert_eq!(i.pivot_ids(),old.as_slice());check_coordinates(&i);
        assert_eq!(i.insert(1,v(1,0)),Err(Gf3Error::InvalidShape));
        assert_eq!(i.remove(100),Err(Gf3Error::InvalidShape));
    }
    #[test]
    fn independent_append_never_recoordinates_existing_columns(){
        let mut i=IncrementalReach::new(128,ReachLimits::default()).unwrap();
        for p in 0..128{
            let stats=i.insert(p as u64,unit(p)).unwrap();
            assert_eq!(stats.recoordinated_columns,0);
            assert_eq!(stats.rank_after,p+1);
        }
        check_coordinates(&i);
        let target=TritVector{ones:u128::MAX,twos:0};
        let result=i.solve(target).unwrap();
        assert_eq!(result.witness.unwrap().len(),128);
        assert_eq!(i.rank(),128);
    }
}
