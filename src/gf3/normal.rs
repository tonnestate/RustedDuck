//! Exact affine normal forms under permutations of pivot coordinates
//! and free variables, including Boolean complements in either class.
//! Refinement is only a partition aid; equality
//! compares the entire normalized matrix and target, never a hash.
use super::*;
mod basis;

const MAX_PERMUTATIONS:usize=720;
const MAX_NORMAL_WORK:usize=200_000;
const MAX_CACHE_BYTES:usize=128*1024;
const MAX_CACHE_ENTRIES:usize=128;

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct NormalKey{
    rank:usize,
    centered:TritVector,
    columns:Vec<TritVector>,
}
struct NormalForm{
    key:NormalKey,
    indices:Vec<usize>, // pivots, then sorted free columns
    flips:Vec<bool>,    // original Boolean = canonical Boolean XOR flip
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
/// Within a row-signature class, exactly identical coefficient rows
/// are interchangeable. Enumerate permutations of the multiset of
/// twin classes, not permutations of each individual twin.
struct RowGroup{
    twins:Vec<Vec<(usize,usize)>>,
    order:Vec<usize>,
}
fn row_group(rows:Vec<(usize,usize)>,columns:&[(usize,TritVector)])->RowGroup{
    let mask=rows.iter().fold(0u128,|m,&(p,_)|m|(1u128<<p));
    let mut parts=vec![mask];
    for &(_,v) in columns{
        let mut next=Vec::new();
        for part in parts{
            for sub in [part&!(v.ones|v.twos),part&v.ones,part&v.twos]{
                if sub!=0{next.push(sub);}
            }
        }
        parts=next;
        if parts.len()==rows.len(){break;}
    }
    let mut twins=Vec::new();let mut order=Vec::new();
    for part in parts{
        let mut members:Vec<_>=rows.iter().copied().filter(|&(p,_)|part&(1u128<<p)!=0).collect();
        members.sort_unstable();
        order.extend(std::iter::repeat(twins.len()).take(members.len()));
        twins.push(members);
    }
    RowGroup{twins,order}
}
impl RowGroup{
    fn append_rows(&self,rows:&mut Vec<(usize,usize)>){
        let mut next=[0usize;128];
        for &class in &self.order{
            rows.push(self.twins[class][next[class]]);
            next[class]+=1;
        }
    }
    fn count(&self,mut total:usize)->Option<usize>{
        // Product of binomial insertion counts gives the multinomial
        // coefficient, without ever constructing a factorial.
        let mut previous=0usize;
        for twins in &self.twins{
            for j in 1..=twins.len(){
                total=total.checked_mul(previous+j)?/j;
                if total>MAX_PERMUTATIONS{return None;}
            }
            previous+=twins.len();
        }
        Some(total)
    }
}
fn flip_rows(v:TritVector,mask:u128)->TritVector{
    TritVector{ones:(v.ones&!mask)|(v.twos&mask),twos:(v.twos&!mask)|(v.ones&mask)}
}
/// Center the Boolean cube: u=2*x-1, v=2*z-1, so that
/// u+C*v=2*y-1-C*1. Complementing a free variable negates its
/// column without changing the centered target. Complementing a
/// pivot negates its row and the corresponding target coordinate.
fn center(system:&AffineSystem,mask:u128)->TritVector{
    system.free_columns.iter().fold(
        system.target.neg().sub(TritVector{ones:mask,twos:0}),
        |target,&(_,v)|target.sub(v))
}
/// Zero-centered rows have no preferred sign. Group their linear
/// forms modulo sign using exact bitmask refinement. Within each
/// projective twin class, signs may be restricted to make all rows
/// equal: this is an invariant slice of the complement orbit.
fn sign_patterns(system:&AffineSystem,centered:TritVector,mask:u128)
    ->Option<(Vec<u128>,usize)>{
    let zero=mask&!support(centered);
    let mut seen=0u128;let mut orient=0u128;
    for &(_,v) in &system.free_columns{
        orient|=v.twos&zero&!seen;
        seen|=support(v)&zero;
    }
    // Zero coefficient rows do not change under sign flips.
    let mut parts=if seen==0{Vec::new()}else{vec![seen]};
    for &(_,v) in &system.free_columns{
        if parts.is_empty(){break;}
        let v=flip_rows(v,orient);
        let mut next=Vec::new();
        for part in parts{
            for sub in [part&!support(v),part&v.ones,part&v.twos]{
                if sub!=0{next.push(sub);}
            }
        }
        parts=next;
        if parts.len()==seen.count_ones() as usize{break;}
    }
    let twins=seen.count_ones() as usize-parts.len();
    let mut masks=vec![centered.twos|orient];
    // Each connected support component with zero centered target has
    // an independent simultaneous sign symmetry. Negating all its rows
    // negates every incident free column, whose orientation is already
    // canonicalized. Fix one projective class per unanchored component.
    let mut parent:[usize;128]=std::array::from_fn(|i|i);
    for &(_,v) in &system.free_columns{
        let bits=support(v);
        if bits==0{continue;}
        let first=bits.trailing_zeros() as usize;
        for q in support_positions(bits&(bits-1)){
            let a=find(&mut parent,first);let b=find(&mut parent,q);
            if a!=b{parent[a]=b;}
        }
    }
    let mut anchored=BTreeSet::new();
    for q in support_positions(support(centered)){anchored.insert(find(&mut parent,q));}
    for part in parts{
        let root=find(&mut parent,part.trailing_zeros() as usize);
        if anchored.insert(root){continue;}
        if masks.len()>MAX_PERMUTATIONS/2{return None;}
        let len=masks.len();
        for i in 0..len{masks.push(masks[i]^part);}
    }
    Some((masks,twins))
}
fn normal_form(system:&AffineSystem,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<NormalForm>,Gf3Error>{
    let r=system.pivot_columns.len();let n=system.free_columns.len();
    // Optional normalization has one aggregate budget across every
    // sign configuration and every row order. A truncated orbit is
    // not admitted as a canonical key.
    let allowance=MAX_NORMAL_WORK.min(l.max_work.saturating_sub(stats.work)/8);
    let start=stats.work;
    let lg=usize::BITS as usize-n.max(1).leading_zeros() as usize;
    let initial=r.saturating_mul(n.saturating_mul(4).saturating_add(r).saturating_add(16))
        .saturating_add(n).saturating_add(MAX_PERMUTATIONS);
    let grouping=r.saturating_mul(n.saturating_mul(2).saturating_add(r).saturating_add(16))
        .saturating_add(n);
    let per=r.saturating_mul(n.saturating_add(2))
        .saturating_add(n.saturating_mul(lg.saturating_add(6))).saturating_add(r*4+1);
    if initial.saturating_add(grouping).saturating_add(per)>allowance{return Ok(None);}
    tick(stats,l,initial)?;
    let mask=system.pivot_columns.iter().fold(0u128,|m,&(p,_)|m|(1u128<<p));
    let centered=center(system,mask);
    let Some((signs,twins))=sign_patterns(system,centered,mask)else{return Ok(None);};
    stats.normal_projective_twins+=twins;
    let mut signatures=BTreeMap::<(bool,usize),Vec<(usize,usize)>>::new();
    for &(slot,index) in &system.pivot_columns{
        let degree=system.free_columns.iter().filter(|&&(_,v)|v.coordinate(slot)!=0).count();
        signatures.entry((centered.coordinate(slot)!=0,degree)).or_default().push((slot,index));
    }
    let mut total_orders=0usize;
    let mut best:Option<NormalForm>=None;
    for mask in signs{
        if grouping>allowance.saturating_sub(stats.work-start){return Ok(None);}
        tick(stats,l,grouping)?;
        let signed:Vec<_>=system.free_columns.iter().map(|&(i,v)|(i,flip_rows(v,mask))).collect();
        let signed_target=flip_rows(centered,mask);
        let mut groups:Vec<_>=signatures.values().cloned()
            .map(|rows|row_group(rows,&signed)).collect();
        let mut permutations=1usize;
        for group in &groups{
            let Some(count)=group.count(permutations)else{return Ok(None);};
            permutations=count;
        }
        total_orders=total_orders.saturating_add(permutations);
        if total_orders>MAX_PERMUTATIONS{return Ok(None);}
        let cost=per.saturating_mul(permutations);
        if cost>allowance.saturating_sub(stats.work-start){return Ok(None);}
        tick(stats,l,cost)?;
        stats.normal_sign_patterns+=1;
        stats.normal_twin_rows+=groups.iter().map(|g|g.order.len()-g.twins.len()).sum::<usize>();
        loop{
            let mut rows=Vec::with_capacity(r);
            for group in &groups{group.append_rows(&mut rows);}
            let slots:Vec<_>=rows.iter().map(|&(slot,_)|slot).collect();
            let mut free:Vec<_>=signed.iter().map(|&(i,v)|{
                let v=remap(v,&slots);let neg=v.neg();
                if neg<v{(neg,i,true)}else{(v,i,false)}
            }).collect();
            free.sort_unstable();
            let key=NormalKey{rank:r,centered:remap(signed_target,&slots),
                columns:free.iter().map(|&(v,_,_)|v).collect()};
            if best.as_ref().map_or(true,|old|key<old.key){
                let indices=rows.iter().map(|&(_,i)|i).chain(free.iter().map(|&(_,i,_)|i)).collect();
                let flips=rows.iter().map(|&(p,_)|mask&(1u128<<p)!=0)
                    .chain(free.iter().map(|&(_,_,flip)|flip)).collect();
                best=Some(NormalForm{key,indices,flips});
            }
            let mut advance=false;
            for group in groups.iter_mut().rev(){
                if next_permutation(&mut group.order){advance=true;break;}
            }
            if !advance{break;}
        }
    }
    if let Some(form)=&best{
        stats.normal_complemented_variables+=form.flips.iter().filter(|&&flip|flip).count();
    }
    Ok(best)
}

/// Prefer a complete projective-frame orbit when it fits. The
/// signed-permutation form remains the exact fallback at larger rank.
fn cache_form(system:&AffineSystem,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<NormalForm>,Gf3Error>{
    if let Some(form)=basis::basis_form(system,stats,l)?{return Ok(Some(form));}
    if let Some(form)=basis::dual_form(system,stats,l)?{return Ok(Some(form));}
    normal_form(system,stats,l)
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
/// Check a complete witness directly in the centered canonical matrix.
/// This is separate from verifying the receiving affine equation.
fn verify_normal(key:&NormalKey,bits:&[bool])->bool{
    if bits.len()!=key.rank+key.columns.len(){return false;}
    let mut sum=TritVector::ZERO;
    for (p,&take) in bits[..key.rank].iter().enumerate(){
        if take{sum.ones|=1u128<<p;}else{sum.twos|=1u128<<p;}
    }
    for (&v,&take) in key.columns.iter().zip(&bits[key.rank..]){
        sum=sum.add(if take{v}else{v.neg()});
    }
    sum==key.centered
}
impl NormalCache{
    /// Scoped cache for siblings of a solve; no persisted/global state.
    /// Full structural equality makes negative reuse exact. Positive
    /// witnesses are mapped back through the winning signed permutation and
    /// verified in the receiving affine coordinates.
    pub(super) fn solve(&mut self,system:&AffineSystem,selected:&mut [bool],
        stats:&mut ReachStats,l:ReachLimits,depth:usize)->Result<bool,Gf3Error>{
        let cap=l.max_states.min(MAX_CACHE_ENTRIES);
        if cap==0||system.free_columns.is_empty()||system.target.twos==0{
            return solve_affine_component_inner(system,selected,stats,l,depth);
        }
        let Some(form)=cache_form(system,stats,l)?else{
            stats.normal_skipped+=1;
            return solve_affine_component_inner(system,selected,stats,l,depth);
        };
        if let Some(value)=self.entries.get(&form.key){
            stats.normal_cache_hits+=1;
            if let Some(bits)=value{
                if bits.len()!=form.indices.len(){return Err(Gf3Error::Invariant);}
                tick(stats,l,bits.len().saturating_mul(3))?;
                if !verify_normal(&form.key,bits){return Err(Gf3Error::Invariant);}
                for ((&index,&flip),&bit) in form.indices.iter().zip(&form.flips).zip(bits){selected[index]=bit^flip;}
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
        let work=form.indices.len().saturating_mul(3);
        if self.entries.len()<cap&&bytes<=MAX_CACHE_BYTES.saturating_sub(self.bytes)&&
            work<=l.max_work.saturating_sub(stats.work)/8{
            tick(stats,l,work)?;
            let value=if ok{
                if !verify_local(system,selected){return Err(Gf3Error::Invariant);}
                let bits:Vec<_>=form.indices.iter().zip(&form.flips).map(|(&i,&flip)|selected[i]^flip).collect();
                if !verify_normal(&form.key,&bits){return Err(Gf3Error::Invariant);}
                Some(bits)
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
    fn identical_rows_remove_factorial_permutations_without_losing_witnesses(){
        let mask=(1u128<<32)-1;
        let a=form(&(0..32).map(|i|(i,i)).collect::<Vec<_>>(),&[(32,tr(mask,0))],tr(0,mask));
        let b=form(&(0..32).rev().map(|i|(i+64,i+33)).collect::<Vec<_>>(),
            &[(65,tr(mask<<64,0))],tr(0,mask<<64));
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        assert_eq!(normal_form(&a,&mut stats,l).unwrap().unwrap().key,
            normal_form(&b,&mut stats,l).unwrap().unwrap().key);
        let mut cache=NormalCache::default();let mut selected=vec![false;66];
        assert!(cache.solve(&a,&mut selected,&mut stats,l,0).unwrap());
        assert!(cache.solve(&b,&mut selected,&mut stats,l,0).unwrap());
        assert_eq!(stats.normal_cache_hits,1);
        assert!(stats.normal_twin_rows>=62);
        assert!(selected.iter().all(|&x|x));
        assert!(verify_local(&a,&selected));assert!(verify_local(&b,&selected));
    }

    #[test]
    fn exact_key_separates_equal_degree_nonisomorphic_matrices(){
        let rows:Vec<_>=(0..4).map(|p|(p,p)).collect();
        let a=form(&rows,&[(4,tr(3,0)),(5,tr(6,0)),(6,tr(12,0)),(7,tr(9,0))],tr(0,15));
        let b=form(&rows,&[(4,tr(3,0)),(5,tr(3,0)),(6,tr(12,0)),(7,tr(12,0))],tr(0,15));
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        assert_ne!(normal_form(&a,&mut stats,l).unwrap().unwrap().key,
            normal_form(&b,&mut stats,l).unwrap().unwrap().key);
    }
    #[test]
    fn all_row_and_column_permutations_of_equal_signature_cycle_match(){
        let base=form(&[(0,0),(1,1),(2,2)],&[(3,tr(3,0)),(4,tr(6,0)),(5,tr(5,0))],tr(0,7));
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        let key=normal_form(&base,&mut stats,l).unwrap().unwrap().key;
        let mut row_order=[0,1,2];
        loop{
            let mut col_order=[0,1,2];
            loop{
                let b=form(&[(0,0),(1,1),(2,2)],
                    &col_order.iter().enumerate().map(|(i,&j)|(3+i,remap(base.free_columns[j].1,&row_order))).collect::<Vec<_>>(),
                    remap(base.target,&row_order));
                assert_eq!(normal_form(&b,&mut stats,l).unwrap().unwrap().key,key);
                if !next_permutation(&mut col_order){break;}
            }
            if !next_permutation(&mut row_order){break;}
        }
    }

    fn complemented(system:&AffineSystem,pivot_flips:u128,free_flips:usize)->AffineSystem{
        let mut target=system.target;
        let mut columns=system.free_columns.clone();
        for (j,(_,v)) in columns.iter_mut().enumerate(){
            if free_flips&(1usize<<j)!=0{target=target.sub(*v);*v=v.neg();}
        }
        // x'=1-x in a pivot row gives C'=-C and y'=1-y.
        target=flip_rows(target,pivot_flips).add(TritVector{ones:pivot_flips,twos:0});
        for (_,v) in &mut columns{*v=flip_rows(*v,pivot_flips);}
        form(&system.pivot_columns,&columns,target)
    }
    fn canonical_accepts(normal:&NormalForm,selected:&[bool])->bool{
        let bits:Vec<_>=normal.indices.iter().zip(&normal.flips)
            .map(|(&i,&flip)|selected[i]^flip).collect();
        let mut sum=TritVector::ZERO;
        // The centered Boolean coordinate is 1 for true, 2 for false.
        for (p,&take) in bits[..normal.key.rank].iter().enumerate(){
            let v=TritVector{ones:1u128<<p,twos:0};
            sum=sum.add(if take{v}else{v.neg()});
        }
        for (&v,&take) in normal.key.columns.iter().zip(&bits[normal.key.rank..]){
            sum=sum.add(if take{v}else{v.neg()});
        }
        sum==normal.key.centered
    }
    #[test]
    fn all_small_affine_complement_orbits_preserve_exact_keys_and_witness_relations(){
        let l=ReachLimits::default();
        for a in 0..9{for b in 0..9{for t in 0..9{
            let ternary=|n:usize|TritVector::from_trits(&[(n%3) as u8,(n/3) as u8]).unwrap();
            let original=form(&[(0,0),(1,1)],&[(2,ternary(a)),(3,ternary(b))],ternary(t));
            let mut stats=ReachStats::default();
            let base=normal_form(&original,&mut stats,l).unwrap().unwrap();
            for p in 0..4u128{for z in 0..4usize{
                let changed=complemented(&original,p,z);
                let normal=normal_form(&changed,&mut stats,l).unwrap().unwrap();
                assert_eq!(base.key,normal.key);
                for bits in 0..16usize{
                    let selected:Vec<_>=(0..4).map(|i|bits&(1<<i)!=0).collect();
                    assert_eq!(verify_local(&changed,&selected),canonical_accepts(&normal,&selected));
                    let mapped:Vec<_>=(0..4).map(|i|selected[i]^
                        (if i<2{p&(1u128<<i)!=0}else{z&(1usize<<(i-2))!=0})).collect();
                    assert_eq!(verify_local(&original,&mapped),verify_local(&changed,&selected));
                }
            }}
        }}}
    }
    #[test]
    fn signed_normal_cache_replays_positive_and_negative_results(){
        let a=form(&[(0,0),(1,1)],&[(2,tr(1,2)),(3,tr(1,0))],tr(0,3));
        let changed=complemented(&a,1,2);
        let b=form(&[(4,4),(5,5)],
            &changed.free_columns.iter().map(|&(i,v)|(i+4,TritVector{ones:v.ones<<4,twos:v.twos<<4})).collect::<Vec<_>>(),
            TritVector{ones:changed.target.ones<<4,twos:changed.target.twos<<4});
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        let mut selected=vec![false;8];let mut cache=NormalCache::default();
        assert!(cache.solve(&a,&mut selected,&mut stats,l,0).unwrap());
        assert!(cache.solve(&b,&mut selected,&mut stats,l,0).unwrap());
        assert_eq!(stats.normal_cache_hits,1);
        assert!(verify_local(&a,&selected));assert!(verify_local(&b,&selected));
        let a=form(&[(0,0),(1,1)],&[(2,tr(3,0))],tr(0,2));
        let b=complemented(&a,0,1);
        assert!(!cache.solve(&a,&mut selected,&mut stats,l,0).unwrap());
        assert!(!cache.solve(&b,&mut selected,&mut stats,l,0).unwrap());
        assert_eq!(stats.normal_cache_hits,2);
    }
    #[test]
    fn zero_centered_projective_twins_require_only_one_sign_pattern(){
        let mask=(1u128<<32)-1;
        let a=form(&(0..32).map(|i|(i,i)).collect::<Vec<_>>(),&[(32,tr(mask,0))],tr(mask,0));
        let b=complemented(&a,0x5555_5555,1);
        let l=ReachLimits::default();let mut stats=ReachStats::default();
        let x=normal_form(&a,&mut stats,l).unwrap().unwrap();
        let y=normal_form(&b,&mut stats,l).unwrap().unwrap();
        assert_eq!(x.key,y.key);
        assert_eq!(stats.normal_sign_patterns,2);
        assert_eq!(stats.normal_projective_twins,62);
        assert_eq!(x.key.centered,TritVector::ZERO);
    }
    #[test]
    fn disconnected_zero_centered_components_have_independent_sign_gauges(){
        // Without per-component symmetry reduction there would be
        // 2^12 row-sign choices. All twelve are independent gauges.
        let width=12;let mask=(1u128<<width)-1;
        let a=form(&(0..width).map(|i|(i,i)).collect::<Vec<_>>(),
            &(0..width).map(|i|(width+i,tr(1u128<<i,0))).collect::<Vec<_>>(),tr(mask,0));
        let mut stats=ReachStats::default();
        let (patterns,twins)=sign_patterns(&a,center(&a,mask),mask).unwrap();
        assert_eq!(patterns.len(),1);assert_eq!(twins,0);
        // Row-order canonization remains independently capped:
        // sign reduction alone does not assert complete isomorphism.
        assert!(normal_form(&a,&mut stats,ReachLimits::default()).unwrap().is_none());
    }

    #[test]
    fn corrupted_centered_witness_cannot_be_replayed(){
        let a=form(&[(0,0)],&[(1,tr(1,0))],tr(0,1));
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        let normal=cache_form(&a,&mut stats,l).unwrap().unwrap();
        let mut bits:Vec<_>=normal.flips.iter().map(|&flip|true^flip).collect();
        assert!(verify_normal(&normal.key,&bits));
        bits[0]=!bits[0];
        assert!(!verify_normal(&normal.key,&bits));
        let mut cache=NormalCache::default();
        cache.entries.insert(normal.key,Some(bits));
        let mut selected=vec![false;2];
        assert_eq!(cache.solve(&a,&mut selected,&mut stats,l,0),Err(Gf3Error::Invariant));
        assert_eq!(selected,vec![false;2]);
    }

    #[test]
    fn symmetric_classes_over_cap_decline_without_false_equivalence(){
        let mask=(1u128<<8)-1;
        let a=form(&(0..8).map(|i|(i,i)).collect::<Vec<_>>(),
            &(0..8).map(|i|(8+i,tr((1u128<<i)|(1u128<<((i+1)%8)),0))).collect::<Vec<_>>(),tr(0,mask));
        let mut stats=ReachStats::default();
        assert!(normal_form(&a,&mut stats,ReachLimits::default()).unwrap().is_none());
        let mut selected=vec![false;16];let mut cache=NormalCache::default();
        assert!(cache.solve(&a,&mut selected,&mut stats,ReachLimits::default(),0).unwrap());
        assert_eq!(stats.normal_skipped,1);assert!(verify_local(&a,&selected));
    }
}
