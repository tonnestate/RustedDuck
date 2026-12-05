//! Mutable exact column-basis index for repeated Boolean reachability.
//! Stable caller IDs survive insertions, deletions and basis exchanges.
//! Algebraic updates publish only after validation and work admission.
//! The existing cold solver remains available for saturation-heavy cases.
use super::*;
use super::quotient::Quotient;

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct UpdateStats{
    pub rank_before:usize,
    pub rank_after:usize,
    pub recoordinated_columns:usize,
    pub basis_rebuilds:usize,
    pub work:usize,
}
/// Edits are applied in order. The entire batch is rejected on any
/// invalid ID, invalid shape or aggregate work-budget failure.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum ColumnEdit{
    Insert{ id:u64, value:TritVector },
    Remove{ id:u64 },
    Replace{ id:u64, value:TritVector },
}
/// Aggregate statistics and input-order results under a single work budget.
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct BatchReachResult{
    pub witnesses:Vec<Option<Vec<u64>>>,
    pub stats:ReachStats,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct BatchFeasibilityResult{
    pub reachable:Vec<bool>,
    pub stats:ReachStats,
}
/// Independent hard admission caps for temporary and returned data.
pub const MAX_BATCH_TARGETS:usize=4096;
pub const MAX_BATCH_WITNESS_SLOTS:usize=1_048_576;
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
    targets:BTreeMap<TritVector,Option<Vec<u64>>>,
    target_bytes:usize,
    saturation:Option<SaturationSnapshot>,
    saturation_dirty:bool,
}
struct SaturationSnapshot{
    ids:Vec<u64>,
    values:Vec<Option<TritVector>>,
    plan:Quotient,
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
        Ok(Self{width,limits,index:Index::default(),cache:NormalCache::default(),
            targets:BTreeMap::new(),target_bytes:0,saturation:None,saturation_dirty:true})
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
    fn invalidate_targets(&mut self){
        self.targets.clear();self.target_bytes=0;self.saturation_dirty=true;
    }
    pub fn clear_cache(&mut self){
        self.cache=NormalCache::default();self.invalidate_targets();self.saturation=None;
    }
    pub fn insert(&mut self,id:u64,value:TritVector)->Result<UpdateStats,Gf3Error>{
        if !value.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let before=self.rank();let mut stats=ReachStats::default();
        self.index.insert(id,value,&mut stats,self.limits)?;
        self.invalidate_targets();
        Ok(UpdateStats{rank_before:before,rank_after:self.rank(),recoordinated_columns:0,
            basis_rebuilds:0,work:stats.work})
    }
    pub fn remove(&mut self,id:u64)->Result<UpdateStats,Gf3Error>{
        let before=self.rank();let mut stats=ReachStats::default();
        let mut changed=0;let mut rebuilds=0;
        self.index.remove(id,&mut stats,self.limits,&mut changed,&mut rebuilds)?;
        self.invalidate_targets();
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
            self.invalidate_targets();
        }
        Ok(UpdateStats{rank_before:before,rank_after:self.rank(),recoordinated_columns:changed,
            basis_rebuilds:rebuilds,work:stats.work})
    }
    /// Apply a sequence atomically under one aggregate work budget.
    /// Copy the maintained index once, not once per edit; normal cache
    /// entries remain valid by full structural key equality.
    pub fn apply(&mut self,edits:&[ColumnEdit])->Result<UpdateStats,Gf3Error>{
        let before=self.rank();let l=self.limits;
        let mut stats=ReachStats::default();let mut changed=0;let mut rebuilds=0;
        if edits.is_empty(){
            return Ok(UpdateStats{rank_before:before,rank_after:before,
                recoordinated_columns:0,basis_rebuilds:0,work:0});
        }
        tick(&mut stats,l,self.len().saturating_add(before).saturating_add(edits.len()))?;
        let mut staged=self.index.clone();
        let mut modified=false;
        for &edit in edits{
            match edit{
                ColumnEdit::Insert{id,value}=>{
                    if !value.valid(self.width){return Err(Gf3Error::InvalidShape);}
                    staged.insert(id,value,&mut stats,l)?;modified=true;
                }
                ColumnEdit::Remove{id}=>{
                    staged.remove(id,&mut stats,l,&mut changed,&mut rebuilds)?;modified=true;
                }
                ColumnEdit::Replace{id,value}=>{
                    if !value.valid(self.width){return Err(Gf3Error::InvalidShape);}
                    let old=staged.columns.get(&id).ok_or(Gf3Error::InvalidShape)?.value;
                    if old==value{continue;}
                    let (residual,coords)=decompose(value,&staged.basis,&mut stats,l)?;
                    if !staged.pivots.contains(&id)&&residual==TritVector::ZERO{
                        tick(&mut stats,l,1)?;
                        staged.columns.insert(id,Entry{value,coordinates:coords});
                        changed+=1;
                    }else{
                        staged.remove(id,&mut stats,l,&mut changed,&mut rebuilds)?;
                        staged.insert(id,value,&mut stats,l)?;
                    }
                    modified=true;
                }
            }
        }
        if modified{self.index=staged;self.invalidate_targets();}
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
        self.solve_with_stats(target,ReachStats::default(),None)
    }
    /// Choose an exact execution path without repeating the initial
    /// linear reduction. Cheap span decisions and cached targets
    /// always take the basis path. A prepared nonempty quotient is
    /// preferred for the remaining targets. Otherwise a bounded
    /// projective-pair probe may justify quotient preparation.
    ///
    /// Planning and solving share one charged work budget. This is
    /// a conservative heuristic, not a guarantee of optimal runtime.
    pub fn solve_adaptive(&mut self,target:TritVector)->Result<IndexedReachResult,Gf3Error>{
        if !target.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let l=self.limits;let mut stats=ReachStats::default();
        if self.targets.contains_key(&target){
            stats.adaptive_basis_queries=1;
            return self.solve_with_stats(target,stats,None);
        }
        let (residual,coords)=decompose(target,&self.index.basis,&mut stats,l)?;
        if residual!=TritVector::ZERO||coords.twos==0||self.nullity()==0{
            stats.adaptive_basis_queries=1;
            return self.solve_with_stats(target,stats,Some((residual,coords)));
        }
        let ready=!self.saturation_dirty&&self.saturation.is_some();
        let prepared=ready&&self.saturation.as_ref().map_or(false,|s|s.plan.depth()>0);
        let mut saturate=prepared;
        if prepared{stats.adaptive_prepared_hits=1;}
        // With small nullity, affine search already has a small
        // parameter space. Avoid a full saturation scan unless a
        // reusable quotient exists. The probe is capped separately
        // within the same request's remaining work.
        if !ready&&self.nullity()>=8&&self.len()<=l.max_work.saturating_sub(stats.work)/8{
            let mut seen=BTreeSet::new();
            for entry in self.index.columns.values(){
                tick(&mut stats,l,1)?;stats.adaptive_plan_probes+=1;
                let v=entry.coordinates;
                if let Some(p)=v.pivot(){
                    if !seen.insert(v.normalized(p)){saturate=true;break;}
                }
            }
        }
        if saturate{
            stats.adaptive_saturation_queries=1;
            self.solve_saturated_with_stats(target,stats)
        }else{
            stats.adaptive_basis_queries=1;
            self.solve_with_stats(target,stats,Some((residual,coords)))
        }
    }
    fn solve_with_stats(&mut self,target:TritVector,mut stats:ReachStats,
        reduced:Option<(TritVector,TritVector)>)->Result<IndexedReachResult,Gf3Error>{
        if !target.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let l=self.limits;
        if let Some(saved)=self.targets.get(&target){
            stats.residual_rank=self.rank();stats.residual_columns=self.len();
            stats.residual_nullity=self.nullity();stats.independent_residual=self.nullity()==0;
            stats.indexed_target_cache_hits=1;
            if let Some(ids)=saved{
                tick(&mut stats,l,ids.len().saturating_mul(2))?;
                if !self.verify(target,ids){return Err(Gf3Error::Invariant);}
            }
            return Ok(IndexedReachResult{witness:saved.clone(),stats});
        }
        let mut result=self.solve_uncached(target,stats,reduced)?;
        let ids=result.witness.as_ref().map_or(0,Vec::len);
        let bytes=96usize.saturating_add(ids.saturating_mul(8));
        if self.targets.len()<l.max_states.min(128)&&bytes<=128usize.saturating_mul(1024).saturating_sub(self.target_bytes)&&
            ids<=l.max_work.saturating_sub(result.stats.work)/8{
            tick(&mut result.stats,l,ids)?;
            self.targets.insert(target,result.witness.clone());self.target_bytes+=bytes;
            result.stats.indexed_target_cache_entries=1;
        }
        Ok(result)
    }
    /// Use a target-independent saturated quotient. This is an explicit
    /// alternative to the maintained-basis solve, which avoids the
    /// cost of preparing a quotient for simple span queries.
    /// Successful edits mark the previous plan dirty; the next call
    /// retains every still-valid prefix pair and refreshes the suffix.
    pub fn solve_saturated(&mut self,target:TritVector)->Result<IndexedReachResult,Gf3Error>{
        self.solve_saturated_with_stats(target,ReachStats::default())
    }
    fn solve_saturated_with_stats(&mut self,target:TritVector,mut stats:ReachStats)
        ->Result<IndexedReachResult,Gf3Error>{
        if !target.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let l=self.limits;
        self.ensure_saturation(&mut stats)?;
        let snapshot=self.saturation.as_mut().ok_or(Gf3Error::Invariant)?;
        let witness=match snapshot.plan.solve(&snapshot.values,target,&mut stats,l)?{
            None=>None,
            Some(bits)=>{
                tick(&mut stats,l,snapshot.ids.len())?;
                let ids:Vec<_>=snapshot.ids.iter().copied().zip(bits)
                    .filter_map(|(id,take)|take.then_some(id)).collect();
                tick(&mut stats,l,ids.len())?;
                if !self.verify(target,&ids){return Err(Gf3Error::Invariant);}
                Some(ids)
            }
        };
        Ok(IndexedReachResult{witness,stats})
    }
    fn ensure_saturation(&mut self,stats:&mut ReachStats)->Result<(),Gf3Error>{
        let l=self.limits;
        if self.saturation_dirty||self.saturation.is_none(){
            tick(stats,l,self.len())?;
            let ids:Vec<_>=self.index.columns.keys().copied().collect();
            let values:Vec<_>=self.index.columns.values().map(|e|Some(e.value)).collect();
            let mut plan=if let Some(old)=&self.saturation{
                // Compact sorted slots after edits. Stable ID equality
                // establishes the correspondence; value equality
                // separately validates every retained consumed pair.
                tick(stats,l,old.ids.len().saturating_add(ids.len()))?;
                let mut mapping=Vec::with_capacity(old.ids.len());
                let mut j=0;
                for &id in &old.ids{
                    while j<ids.len()&&ids[j]<id{j+=1;}
                    mapping.push((j<ids.len()&&ids[j]==id).then_some(j));
                }
                old.plan.refresh_mapped(&old.values,&values,&mapping,stats,l)?
            }else{
                let cols=values.iter().copied().enumerate()
                    .filter_map(|(index,v)|v.map(|value|Column{index,value})).collect();
                let mut plan=Quotient::build(cols,stats,l)?;
                plan.prepare_lifting(&values,0,stats,l)?;
                plan
            };
            // Publication happens only after a complete exact refresh.
            if let Some(old)=&mut self.saturation{plan.inherit_cache(&mut old.plan);}
            self.saturation=Some(SaturationSnapshot{ids,values,plan});
            self.saturation_dirty=false;
            stats.quotient_plan_builds=1;
        }else{stats.quotient_plan_hits=1;}
        Ok(())
    }
    /// Compile the exact set of distinct reachable targets of the
    /// current index. The returned space is an immutable snapshot.
    /// No Boolean assignment multiplicity or witness is stored.
    pub fn compile_target_space(&mut self)
        ->Result<(super::symbolic::TargetSpace,ReachStats),Gf3Error>{
        let mut stats=ReachStats::default();let l=self.limits;
        self.ensure_saturation(&mut stats)?;
        let snapshot=self.saturation.as_ref().ok_or(Gf3Error::Invariant)?;
        let space=snapshot.plan.compile_symbolic(self.width,&mut stats,l)?;
        Ok((space,stats))
    }
    fn admit_batch(&self,targets:&[TritVector],witnesses:bool)->Result<(),Gf3Error>{
        if targets.len()>MAX_BATCH_TARGETS{return Err(Gf3Error::WorkBudget);}
        if targets.iter().any(|t|!t.valid(self.width)){return Err(Gf3Error::InvalidShape);}
        if witnesses&&targets.len().saturating_mul(self.len())>MAX_BATCH_WITNESS_SLOTS{
            return Err(Gf3Error::WorkBudget);
        }
        Ok(())
    }
    /// Batch queries share one exact saturation plan and one work
    /// budget. Results preserve input order, including duplicates.
    /// On any resource error, no partial result is returned.
    pub fn solve_many_saturated(&mut self,targets:&[TritVector])->Result<BatchReachResult,Gf3Error>{
        self.admit_batch(targets,true)?;
        let l=self.limits;let mut stats=ReachStats::default();
        if targets.is_empty(){return Ok(BatchReachResult{witnesses:Vec::new(),stats});}
        tick(&mut stats,l,targets.len())?;
        self.ensure_saturation(&mut stats)?;
        let snapshot=self.saturation.as_mut().ok_or(Gf3Error::Invariant)?;
        let results=snapshot.plan.solve_many(&snapshot.values,targets,&mut stats,l)?;
        let mut witnesses=Vec::with_capacity(targets.len());
        for bits in results{
            let witness=if let Some(bits)=bits{
                tick(&mut stats,l,snapshot.ids.len())?;
                let ids:Vec<_>=snapshot.ids.iter().copied().zip(bits)
                    .filter_map(|(id,take)|take.then_some(id)).collect();
                Some(ids)
            }else{None};
            witnesses.push(witness);
        }
        for (&target,witness) in targets.iter().zip(&witnesses){
            if let Some(ids)=witness{
                tick(&mut stats,l,ids.len())?;
                if !self.verify(target,ids){return Err(Gf3Error::Invariant);}
            }
        }
        Ok(BatchReachResult{witnesses,stats})
    }
    /// Exact feasibility only: quotient membership suffices because
    /// all removed directions are saturated. No full witness output
    /// or saturated-pair lifting is required. This is not a counting
    /// interface and resource exhaustion remains an error.
    pub fn check_many_saturated(&mut self,targets:&[TritVector])->Result<BatchFeasibilityResult,Gf3Error>{
        self.admit_batch(targets,false)?;
        let l=self.limits;let mut stats=ReachStats::default();
        if targets.is_empty(){return Ok(BatchFeasibilityResult{reachable:Vec::new(),stats});}
        tick(&mut stats,l,targets.len())?;
        self.ensure_saturation(&mut stats)?;
        let snapshot=self.saturation.as_mut().ok_or(Gf3Error::Invariant)?;
        let reachable=snapshot.plan.check_many(snapshot.ids.len(),targets,&mut stats,l)?;
        Ok(BatchFeasibilityResult{reachable,stats})
    }
    fn solve_uncached(&mut self,target:TritVector,mut stats:ReachStats,
        reduced:Option<(TritVector,TritVector)>)->Result<IndexedReachResult,Gf3Error>{
        let l=self.limits;
        let (residual,coords)=match reduced{
            Some(result)=>result,
            None=>decompose(target,&self.index.basis,&mut stats,l)?,
        };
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
    fn exact_target_cache_is_invalidated_only_after_successful_edits(){
        let mut i=IncrementalReach::new(1,ReachLimits::default()).unwrap();
        i.insert(1,v(1,0)).unwrap();
        assert!(i.solve(v(2,0)).unwrap().witness.is_none());
        assert_eq!(i.solve(v(2,0)).unwrap().stats.indexed_target_cache_hits,1);
        assert!(i.apply(&[ColumnEdit::Insert{id:2,value:v(1,0)},
            ColumnEdit::Remove{id:100}]).is_err());
        assert_eq!(i.solve(v(2,0)).unwrap().stats.indexed_target_cache_hits,1);
        assert_eq!(i.len(),1);
        i.apply(&[ColumnEdit::Insert{id:2,value:v(1,0)}]).unwrap();
        let r=i.solve(v(2,0)).unwrap();
        assert_eq!(r.witness,Some(vec![1,2]));
        assert_eq!(r.stats.indexed_target_cache_hits,0);
        let hit=i.solve(v(2,0)).unwrap();
        assert_eq!(hit.stats.indexed_target_cache_hits,1);
        assert!(i.verify(v(2,0),&hit.witness.unwrap()));
        i.remove(1).unwrap();
        assert!(i.solve(v(2,0)).unwrap().witness.is_none());
    }
    #[test]
    fn atomic_batch_preserves_coordinates_and_rejects_late_failure(){
        let mut i=IncrementalReach::new(2,ReachLimits::default()).unwrap();
        i.apply(&[ColumnEdit::Insert{id:8,value:v(1,0)},
            ColumnEdit::Insert{id:9,value:v(0,1)},
            ColumnEdit::Insert{id:10,value:v(1,1)}]).unwrap();
        let before=i.pivot_ids().to_vec();
        let bad=i.apply(&[ColumnEdit::Remove{id:8},ColumnEdit::Replace{id:10,value:v(2,0)},
            ColumnEdit::Insert{id:9,value:v(0,0)}]);
        assert_eq!(bad,Err(Gf3Error::InvalidShape));
        assert_eq!(i.pivot_ids(),before.as_slice());
        assert_eq!(i.get(8),Some(v(1,0)));assert_eq!(i.get(10),Some(v(1,1)));
        let good=i.apply(&[ColumnEdit::Remove{id:8},ColumnEdit::Replace{id:10,value:v(2,0)},
            ColumnEdit::Insert{id:11,value:v(2,1)}]).unwrap();
        assert_eq!(good.rank_after,2);check_coordinates(&i);
        let values=[v(0,1),v(2,0),v(2,1)];
        for a in 0..3{for b in 0..3{
            let target=v(a,b);
            let r=i.solve(target).unwrap();
            assert_eq!(r.witness.is_some(),reach_boolean(2,&values,target,ReachLimits::default()).unwrap().witness.is_some());
            if let Some(ids)=r.witness{assert!(i.verify(target,&ids));}
        }}
    }

    #[test]
    fn saturated_index_reuses_plan_across_targets_and_stable_id_changes(){
        let mut i=IncrementalReach::new(2,ReachLimits::default()).unwrap();
        for (id,value) in [(10,v(1,0)),(20,v(2,0)),(30,v(0,1)),(40,v(1,1))]{
            i.insert(id,value).unwrap();
        }
        let first=i.solve_saturated(v(2,2)).unwrap();
        assert_eq!(first.stats.quotient_plan_builds,1);
        assert_eq!(first.stats.saturated_dimensions,2);
        assert!(i.verify(v(2,2),&first.witness.unwrap()));
        let next=i.solve_saturated(v(1,2)).unwrap();
        assert_eq!(next.stats.quotient_plan_hits,1);
        assert!(i.verify(v(1,2),&next.witness.unwrap()));
        i.insert(5,v(2,2)).unwrap();
        let next=i.solve_saturated(v(2,1)).unwrap();
        assert_eq!(next.stats.quotient_prefix_reused,2);
        assert!(i.verify(v(2,1),&next.witness.unwrap()));
        i.remove(30).unwrap();
        let next=i.solve_saturated(v(1,2)).unwrap();
        assert_eq!(next.stats.quotient_prefix_reused,1);
        assert!(i.verify(v(1,2),&next.witness.unwrap()));
        assert!(i.apply(&[ColumnEdit::Remove{id:10},ColumnEdit::Remove{id:999}]).is_err());
        let next=i.solve_saturated(v(0,2)).unwrap();
        assert_eq!(next.stats.quotient_plan_hits,1);
        assert!(i.verify(v(0,2),&next.witness.unwrap()));
    }
    #[test]
    fn saturation_refresh_reuses_unchanged_residuals_and_zero_columns(){
        let mut i=IncrementalReach::new(3,ReachLimits::default()).unwrap();
        let a=TritVector::from_trits(&[1,0,0]).unwrap();
        let b=TritVector::from_trits(&[0,1,0]).unwrap();
        let c=TritVector::from_trits(&[0,0,1]).unwrap();
        for (id,value) in [(10,a),(20,a),(30,b),(40,c),(50,TritVector::ZERO)]{
            i.insert(id,value).unwrap();
        }
        assert!(i.solve_saturated(b.add(c)).unwrap().witness.is_some());
        i.insert(5,a.add(b)).unwrap();
        let r=i.solve_saturated(b.neg().add(c)).unwrap();
        assert_eq!(r.stats.quotient_prefix_reused,1);
        assert_eq!(r.stats.quotient_columns_reused,3);
        assert_eq!(r.stats.saturated_dimensions,2);
        assert!(i.verify(b.neg().add(c),&r.witness.unwrap()));
    }
    #[test]
    fn adaptive_solver_prefers_fast_span_decisions_and_cached_targets(){
        let l=ReachLimits::default();let mut i=IncrementalReach::new(4,l).unwrap();
        let a=unit(0);let b=unit(1);
        i.insert(10,a).unwrap();i.insert(20,b).unwrap();
        for id in 30..40{i.insert(id,a.add(b)).unwrap();}
        let r=i.solve_adaptive(a).unwrap();
        assert_eq!(r.witness,Some(vec![10]));
        assert_eq!(r.stats.adaptive_basis_queries,1);
        assert_eq!(r.stats.adaptive_plan_probes,0);
        assert_eq!(i.solve_adaptive(a).unwrap().stats.indexed_target_cache_hits,1);
        let outside=i.solve_adaptive(unit(3)).unwrap();
        assert!(outside.witness.is_none());
        assert_eq!(outside.stats.adaptive_basis_queries,1);
        assert_eq!(outside.stats.adaptive_plan_probes,0);
    }
    #[test]
    fn adaptive_solver_prepares_and_reuses_saturation_on_dependent_columns(){
        let l=ReachLimits::default();let width=8;
        let mut i=IncrementalReach::new(width,l).unwrap();
        for p in 0..width{
            i.insert((2*p) as u64,unit(p)).unwrap();
            i.insert((2*p+1) as u64,unit(p)).unwrap();
        }
        let target=TritVector{ones:0,twos:(1u128<<width)-1};
        let first=i.solve_adaptive(target).unwrap();
        assert_eq!(first.stats.adaptive_saturation_queries,1);
        assert_eq!(first.stats.adaptive_plan_probes,2);
        assert_eq!(first.stats.quotient_plan_builds,1);
        assert!(i.verify(target,&first.witness.unwrap()));
        let target=target.add(unit(3));
        let next=i.solve_adaptive(target).unwrap();
        assert_eq!(next.stats.adaptive_prepared_hits,1);
        assert_eq!(next.stats.quotient_plan_hits,1);
        assert_eq!(next.stats.quotient_lift_pairs_changed,1);
        assert!(i.verify(target,&next.witness.unwrap()));
    }
    #[test]
    fn adaptive_solver_does_not_prepare_a_quotient_without_a_projective_pair(){
        let l=ReachLimits::default();let mut i=IncrementalReach::new(4,l).unwrap();
        let values:Vec<_>=(1..16u128).map(|ones|TritVector{ones,twos:0}).collect();
        for (id,&value) in values.iter().enumerate(){i.insert(id as u64,value).unwrap();}
        let target=unit(0).neg();
        let r=i.solve_adaptive(target).unwrap();
        assert_eq!(r.stats.adaptive_basis_queries,1);
        assert_eq!(r.stats.adaptive_plan_probes,15);
        assert_eq!(r.stats.quotient_plan_builds,0);
        assert_eq!(r.witness.is_some(),reach_boolean(4,&values,target,l).unwrap().witness.is_some());
        if let Some(ids)=r.witness{assert!(i.verify(target,&ids));}
    }
    #[test]
    fn adaptive_initial_reduction_is_not_charged_twice(){
        let l=ReachLimits{max_work:3,..ReachLimits::default()};
        let mut i=IncrementalReach::new(1,l).unwrap();
        i.insert(1,unit(0)).unwrap();
        let r=i.solve_adaptive(unit(0)).unwrap();
        assert_eq!(r.witness,Some(vec![1]));
        assert_eq!(r.stats.work,3);
        assert_eq!(r.stats.adaptive_basis_queries,1);
    }

    #[test]
    fn public_batches_reuse_the_same_plan_and_return_stable_ids_in_input_order(){
        let l=ReachLimits::default();let mut i=IncrementalReach::new(2,l).unwrap();
        i.insert(90,unit(0)).unwrap();i.insert(10,unit(0)).unwrap();
        i.insert(50,unit(1)).unwrap();
        let targets=[v(2,1),v(1,2),v(2,1),v(0,0)];
        let checked=i.check_many_saturated(&targets).unwrap();
        assert_eq!(checked.reachable,vec![true,false,true,true]);
        assert_eq!(checked.stats.quotient_plan_builds,1);
        assert_eq!(checked.stats.batch_lift_solves,0);
        let batch=i.solve_many_saturated(&targets).unwrap();
        assert_eq!(batch.stats.quotient_plan_hits,1);
        assert_eq!(batch.stats.batch_residual_solves,3);
        assert_eq!(batch.stats.batch_lift_solves,2);
        assert_eq!(batch.stats.batch_duplicate_targets,1);
        assert_eq!(batch.witnesses[0],Some(vec![10,50,90]));
        assert_eq!(batch.witnesses[0],batch.witnesses[2]);
        assert_eq!(batch.witnesses[1],None);
        assert_eq!(batch.witnesses[3],Some(vec![]));
        for (&target,witness) in targets.iter().zip(batch.witnesses){
            if let Some(ids)=witness{assert!(i.verify(target,&ids));}
        }
        i.remove(50).unwrap();
        let checked=i.check_many_saturated(&targets).unwrap();
        assert_eq!(checked.reachable,vec![false,false,false,true]);
        assert_eq!(checked.stats.quotient_prefix_reused,1);
    }
    #[test]
    fn batch_limits_and_invalid_shapes_never_return_partial_results(){
        let l=ReachLimits{max_work:20,..ReachLimits::default()};
        let mut i=IncrementalReach::new(1,l).unwrap();
        i.insert(1,unit(0)).unwrap();
        assert_eq!(i.check_many_saturated(&[]).unwrap().reachable,Vec::<bool>::new());
        assert_eq!(i.solve_many_saturated(&[unit(0),unit(1)]),Err(Gf3Error::InvalidShape));
        assert_eq!(i.check_many_saturated(&vec![unit(0);MAX_BATCH_TARGETS+1]),Err(Gf3Error::WorkBudget));
        assert_eq!(i.check_many_saturated(&[unit(0);20]),Err(Gf3Error::WorkBudget));
        assert_eq!(i.solve(unit(0)).unwrap().witness,Some(vec![1]));
    }
    #[test]
    fn symbolic_full_width_saturation_requires_no_decision_nodes(){
        let l=ReachLimits{max_states:0,..ReachLimits::default()};
        let mut i=IncrementalReach::new(128,l).unwrap();
        for p in 0..128{
            i.insert((2*p) as u64,unit(p)).unwrap();
            i.insert((2*p+1) as u64,unit(p)).unwrap();
        }
        let (space,stats)=i.compile_target_space().unwrap();
        assert_eq!(space.saturated_dimensions(),128);
        assert_eq!(stats.symbolic_nodes_built,0);
        assert_eq!(space.cardinality().to_string(),
            "11790184577738583171520872861412518665678211592275841109096961");
        assert!(space.contains(TritVector{ones:0,twos:u128::MAX}).unwrap());
    }
    #[test]
    fn symbolic_independent_full_width_cube_is_implicit(){
        let l=ReachLimits{max_states:0,..ReachLimits::default()};
        let mut i=IncrementalReach::new(128,l).unwrap();
        for p in 0..128{i.insert(p as u64,unit(p)).unwrap();}
        let (space,stats)=i.compile_target_space().unwrap();
        assert_eq!(stats.symbolic_boolean_dimensions,128);
        assert_eq!(stats.symbolic_nodes_built,0);
        assert_eq!(space.cardinality().to_string(),"340282366920938463463374607431768211456");
        assert!(space.contains(TritVector{ones:u128::MAX,twos:0}).unwrap());
        assert!(!space.contains(unit(127).neg()).unwrap());
    }
    #[test]
    fn symbolic_mixed_factors_count_without_enumerating_global_targets(){
        let l=ReachLimits::default();let mut i=IncrementalReach::new(128,l).unwrap();
        let mut id=0u64;
        for p in 0..32{
            for _ in 0..2{i.insert(id,unit(p)).unwrap();id+=1;}
        }
        for p in 32..64{i.insert(id,unit(p)).unwrap();id+=1;}
        for p in (64..128).step_by(2){
            for value in [unit(p),unit(p+1),unit(p).add(unit(p+1))]{
                i.insert(id,value).unwrap();id+=1;
            }
        }
        let (space,stats)=i.compile_target_space().unwrap();
        assert_eq!(space.saturated_dimensions(),32);
        assert_eq!(stats.symbolic_boolean_dimensions,32);
        assert_eq!(stats.symbolic_factors,64);
        assert_eq!(space.cardinality().to_string(),"8789765579753643555083504787829125689141207431643136");
        assert_eq!(stats.symbolic_shared_factors,31);
        assert_eq!(stats.symbolic_nodes_retained,3);
        let target=unit(0).neg().add(unit(32)).add(unit(127).neg()).add(unit(126).neg());
        assert!(space.contains(target).unwrap());
        assert!(!space.contains(target.add(unit(33).neg())).unwrap());
        assert!(!space.contains(unit(126).neg()).unwrap());
    }
    #[test]
    fn compiled_target_snapshot_is_independent_of_future_edits_and_respects_caps(){
        let mut i=IncrementalReach::new(2,ReachLimits::default()).unwrap();
        i.insert(1,unit(0)).unwrap();i.insert(2,unit(1)).unwrap();
        let (before,_)=i.compile_target_space().unwrap();
        assert_eq!(before.cardinality().as_u128(),Some(4));
        i.insert(3,unit(0).add(unit(1))).unwrap();
        let (after,_)=i.compile_target_space().unwrap();
        assert_eq!(after.cardinality().as_u128(),Some(7));
        let target=unit(0).neg().add(unit(1).neg());
        assert!(!before.contains(target).unwrap());
        assert!(after.contains(target).unwrap());
        let mut limited=IncrementalReach::new(2,ReachLimits{max_states:1,..ReachLimits::default()}).unwrap();
        for (id,value) in [(1,unit(0)),(2,unit(1)),(3,unit(0).add(unit(1)))]{limited.insert(id,value).unwrap();}
        assert!(matches!(limited.compile_target_space(),Err(Gf3Error::StateBudget)));
        assert!(limited.solve_adaptive(unit(0)).unwrap().witness.is_some());
    }
    #[test]
    fn all_small_symbolic_target_spaces_match_exact_boolean_reachability(){
        let l=ReachLimits::default();
        for a in 0..9{for b in 0..9{for c in 0..9{
            let columns=[v(a%3,a/3),v(b%3,b/3),v(c%3,c/3)];
            let mut i=IncrementalReach::new(2,l).unwrap();
            for (id,&column) in columns.iter().enumerate(){i.insert(id as u64,column).unwrap();}
            let (space,_)=i.compile_target_space().unwrap();
            let mut count=0u128;
            for x in 0..3{for y in 0..3{
                let target=v(x,y);
                let actual=space.contains(target).unwrap();
                assert_eq!(actual,reach_boolean(2,&columns,target,l).unwrap().witness.is_some());
                count+=u128::from(actual);
            }}
            assert_eq!(space.cardinality().as_u128(),Some(count));
        }}}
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
