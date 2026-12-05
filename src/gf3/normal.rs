//! Exact affine normal forms under permutations of pivot coordinates
//! and free variables. Refinement is only a partition aid; equality
//! compares the entire normalized matrix and target, never a hash.
use super::*;

const MAX_PERMUTATIONS:usize=720;
const MAX_NORMAL_WORK:usize=200_000;
const MAX_CACHE_BYTES:usize=128*1024;
const MAX_CACHE_ENTRIES:usize=128;

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct NormalKey{
    rank:usize,
    target:TritVector,
    columns:Vec<TritVector>,
}
struct NormalForm{
    key:NormalKey,
    indices:Vec<usize>, // pivots, then sorted free columns
}
fn next_permutation<T:Ord>(values:&mut [T])->bool{
    let Some(i)=(1..values.len()).rev().find(|&i|values[i-1]<values[i])else{
        values.reverse();return false;
    };
    let p=i-1;
    let j=(i..values.len()).rev().find(|&j|values[p]<values[j]).expect("permutation successor");
    values.swap(p,j);values[i..].reverse();true
}
fn remap(v:TritVector,slots:&[usize])->TritVector{
    let mut out=TritVector::ZERO;
    for (i,&p) in slots.iter().enumerate(){
        let bit=1u128<<p;
        if v.ones&bit!=0{out.ones|=1u128<<i;}
        if v.twos&bit!=0{out.twos|=1u128<<i;}
    }
    out
}
fn normal_form(system:&AffineSystem,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<NormalForm>,Gf3Error>{
    let r=system.pivot_columns.len();let n=system.free_columns.len();
    // Optional work must not exhaust the real solver's budget.
    // Charge an upper bound for scans, remaps, and sorting; decline
    // highly symmetric systems instead of claiming full canonization.
    let allowance=MAX_NORMAL_WORK.min(l.max_work.saturating_sub(stats.work)/8);
    let lg=usize::BITS as usize-n.max(1).leading_zeros() as usize;
    let initial=r.saturating_mul(n.saturating_add(16)).saturating_add(n);
    let per=r.saturating_mul(n.saturating_add(2))
        .saturating_add(n.saturating_mul(lg.saturating_add(4))).saturating_add(r*4+1);
    if initial.saturating_add(per)>allowance{return Ok(None);}
    tick(stats,l,initial)?;
    let mut signatures=BTreeMap::<(u8,usize,usize),Vec<(usize,usize)>>::new();
    for &(slot,index) in &system.pivot_columns{
        let mut one=0;let mut two=0;
        for &(_,v) in &system.free_columns{
            match v.coordinate(slot){1=>one+=1,2=>two+=1,_=>{}}
        }
        signatures.entry((system.target.coordinate(slot),one,two)).or_default().push((slot,index));
    }
    let mut groups:Vec<_>=signatures.into_values().collect();
    let mut permutations=1usize;
    for group in &mut groups{
        group.sort_unstable();
        for k in 2..=group.len(){
            permutations=permutations.saturating_mul(k);
            if permutations>MAX_PERMUTATIONS{return Ok(None);}
        }
    }
    let cost=per.saturating_mul(permutations);
    if cost>allowance.saturating_sub(initial){return Ok(None);}
    tick(stats,l,cost)?;
    let mut best:Option<NormalForm>=None;
    loop{
        let rows:Vec<_>=groups.iter().flatten().copied().collect();
        let slots:Vec<_>=rows.iter().map(|&(slot,_)|slot).collect();
        let mut free:Vec<_>=system.free_columns.iter().map(|&(i,v)|(remap(v,&slots),i)).collect();
        free.sort_unstable();
        let key=NormalKey{rank:r,target:remap(system.target,&slots),columns:free.iter().map(|&(v,_)|v).collect()};
        if best.as_ref().map_or(true,|old|key<old.key){
            let indices=rows.iter().map(|&(_,i)|i).chain(free.iter().map(|&(_,i)|i)).collect();
            best=Some(NormalForm{key,indices});
        }
        // Cartesian product of permutations within invariant signature
        // classes. Exhaustion restores each class to its original order.
        let mut advance=false;
        for group in groups.iter_mut().rev(){
            if next_permutation(group){advance=true;break;}
        }
        if !advance{break;}
    }
    Ok(best)
}

#[derive(Default)]
pub(super) struct NormalCache{
    entries:BTreeMap<NormalKey,Option<Vec<bool>>>,
    bytes:usize,
}
fn verify_local(system:&AffineSystem,selected:&[bool])->bool{
    let mut sum=TritVector::ZERO;
    for &(p,i) in &system.pivot_columns{
        if selected[i]{sum.ones|=1u128<<p;}
    }
    for &(i,v) in &system.free_columns{
        if selected[i]{sum=sum.add(v);}
    }
    sum==system.target
}
impl NormalCache{
    /// Scoped cache for siblings of a solve; no persisted/global state.
    /// Full structural equality makes negative reuse exact. Positive
    /// witnesses are mapped back through the winning permutation and
    /// verified in the receiving affine coordinates.
    pub(super) fn solve(&mut self,system:&AffineSystem,selected:&mut [bool],
        stats:&mut ReachStats,l:ReachLimits,depth:usize)->Result<bool,Gf3Error>{
        let cap=l.max_states.min(MAX_CACHE_ENTRIES);
        if cap==0||system.free_columns.is_empty()||system.target.twos==0{
            return solve_affine_component_inner(system,selected,stats,l,depth);
        }
        let Some(form)=normal_form(system,stats,l)?else{
            stats.normal_skipped+=1;
            return solve_affine_component_inner(system,selected,stats,l,depth);
        };
        if let Some(value)=self.entries.get(&form.key){
            stats.normal_cache_hits+=1;
            if let Some(bits)=value{
                if bits.len()!=form.indices.len(){return Err(Gf3Error::Invariant);}
                tick(stats,l,bits.len().saturating_mul(2))?;
                for (&index,&bit) in form.indices.iter().zip(bits){selected[index]=bit;}
                if !verify_local(system,selected){return Err(Gf3Error::Invariant);}
                return Ok(true);
            }
            return Ok(false);
        }
        stats.normal_cache_misses+=1;
        let ok=solve_affine_component_inner(system,selected,stats,l,depth)?;
        // Conservative logical byte accounting, including the matrix,
        // witness, and fixed per-entry overhead. Not allocator telemetry.
        let bytes=128usize.saturating_add(form.key.columns.len().saturating_mul(32))
            .saturating_add(form.indices.len());
        let work=form.indices.len().saturating_mul(2);
        if self.entries.len()<cap&&bytes<=MAX_CACHE_BYTES.saturating_sub(self.bytes)&&
            work<=l.max_work.saturating_sub(stats.work)/8{
            tick(stats,l,work)?;
            let value=if ok{
                if !verify_local(system,selected){return Err(Gf3Error::Invariant);}
                Some(form.indices.iter().map(|&i|selected[i]).collect())
            }else{None};
            self.entries.insert(form.key,value);self.bytes+=bytes;
            stats.normal_cache_entries+=1;
        }
        Ok(ok)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn form(rows:&[(usize,usize)],columns:&[(usize,TritVector)],target:TritVector)->AffineSystem{
        AffineSystem{pivot_columns:rows.to_vec(),free_columns:columns.to_vec(),target}
    }
    fn tr(ones:u128,twos:u128)->TritVector{TritVector::from_planes(ones,twos).unwrap()}
    #[test]
    fn exact_permutations_preserve_key_and_replay_witness(){
        let a=form(&[(0,0),(1,1)],&[(2,tr(3,0)),(3,tr(0,1)),(4,tr(2,0))],tr(0,3));
        // Exchange coordinates, reorder free variables and rename
        // all indices. The entire normalized matrix must match.
        let b=form(&[(5,8),(9,6)],&[(9,tr(1<<5,0)),(7,tr(0,1<<9)),(5,tr((1<<5)|(1<<9),0))],
            tr(0,(1<<5)|(1<<9)));
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        assert_eq!(normal_form(&a,&mut stats,l).unwrap().unwrap().key,
            normal_form(&b,&mut stats,l).unwrap().unwrap().key);
        let mut selected=vec![false;10];let mut cache=NormalCache::default();
        assert!(cache.solve(&a,&mut selected,&mut stats,l,0).unwrap());
        assert!(cache.solve(&b,&mut selected,&mut stats,l,0).unwrap());
        assert_eq!(stats.normal_cache_hits,1);
        assert!(verify_local(&a,&selected));assert!(verify_local(&b,&selected));
    }
    #[test]
    fn exact_negative_reuse_does_not_conflate_different_targets(){
        let a=form(&[(0,0),(1,1)],&[(2,tr(3,0))],tr(1,2));
        // First row requires free=0 or 1, second requires 1,
        // so choose a truly incompatible target: (0,2).
        let a=AffineSystem{target:tr(0,2),..a};
        let b=form(&[(3,3),(4,4)],&[(5,tr((1<<3)|(1<<4),0))],tr(0,1<<3));
        let c=form(&[(3,3),(4,4)],&[(5,tr((1<<3)|(1<<4),0))],tr(0,(1<<3)|(1<<4)));
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        let mut selected=vec![false;6];let mut cache=NormalCache::default();
        assert!(!cache.solve(&a,&mut selected,&mut stats,l,0).unwrap());
        assert!(!cache.solve(&b,&mut selected,&mut stats,l,0).unwrap());
        assert_eq!(stats.normal_cache_hits,1);
        assert!(cache.solve(&c,&mut selected,&mut stats,l,0).unwrap());
        assert!(verify_local(&c,&selected));
    }
    #[test]
    fn symmetric_classes_over_cap_decline_without_false_equivalence(){
        let mask=(1u128<<8)-1;
        let a=form(&(0..8).map(|i|(i,i)).collect::<Vec<_>>(),&[(8,tr(mask,0))],tr(0,mask));
        let mut stats=ReachStats::default();
        assert!(normal_form(&a,&mut stats,ReachLimits::default()).unwrap().is_none());
        let mut selected=vec![false;9];let mut cache=NormalCache::default();
        assert!(cache.solve(&a,&mut selected,&mut stats,ReachLimits::default(),0).unwrap());
        assert_eq!(stats.normal_skipped,1);assert!(verify_local(&a,&selected));
    }
}
