//! Exact ternary algebra and bounded Boolean-column reachability over F3.
//! T258.3: two nonzero collinear columns saturate their common line.
//! Quotient that line, repeat, and reconstruct binary choices backwards.
//! This is an existence solver, not a count-preserving bag contraction.
use std::collections::{BTreeMap,BTreeSet,VecDeque};
mod normal;
use normal::NormalCache;
pub mod incremental;
mod quotient;
pub mod symbolic;

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum Gf3Error{InvalidShape,WorkBudget,StateBudget,Invariant}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq,Ord,PartialOrd,Hash)]
pub struct TritVector{ones:u128,twos:u128}
impl TritVector{
    pub const ZERO:Self=Self{ones:0,twos:0};
    pub fn from_planes(ones:u128,twos:u128)->Result<Self,Gf3Error>{
        if ones&twos!=0{return Err(Gf3Error::InvalidShape);}
        Ok(Self{ones,twos})
    }
    pub fn from_trits(trits:&[u8])->Result<Self,Gf3Error>{
        if trits.len()>128{return Err(Gf3Error::InvalidShape);}
        let mut v=Self::ZERO;
        for (i,&t) in trits.iter().enumerate(){
            match t{0=>{},1=>v.ones|=1u128<<i,2=>v.twos|=1u128<<i,_=>return Err(Gf3Error::InvalidShape)}
        }
        Ok(v)
    }
    pub fn planes(self)->(u128,u128){(self.ones,self.twos)}
    pub fn at(self,i:usize)->Option<u8>{
        if i>=128{return None;}
        Some(self.coordinate(i))
    }
    fn coordinate(self,i:usize)->u8{
        if self.ones&(1u128<<i)!=0{1}else if self.twos&(1u128<<i)!=0{2}else{0}
    }
    fn valid(self,width:usize)->bool{
        width<=128&&(width==128||(self.ones|self.twos)>>width==0)
    }
    fn pivot(self)->Option<usize>{
        let bits=self.ones|self.twos;
        (bits!=0).then(||127-bits.leading_zeros() as usize)
    }
    pub fn neg(self)->Self{Self{ones:self.twos,twos:self.ones}}
    pub fn add(self,rhs:Self)->Self{
        let az=!(self.ones|self.twos);let bz=!(rhs.ones|rhs.twos);
        Self{
            ones:(self.ones&bz)|(az&rhs.ones)|(self.twos&rhs.twos),
            twos:(self.twos&bz)|(az&rhs.twos)|(self.ones&rhs.ones),
        }
    }
    pub fn sub(self,rhs:Self)->Self{self.add(rhs.neg())}
    fn scaled(self,k:u8)->Self{match k{0=>Self::ZERO,1=>self,2=>self.neg(),_=>unreachable!()}}
    fn normalized(self,p:usize)->Self{if self.coordinate(p)==2{self.neg()}else{self}}
    fn quotient(self,row:Self,p:usize)->Self{self.sub(row.scaled(self.coordinate(p)))}
}

#[derive(Clone,Copy,Debug)]
pub struct ReachLimits{
    pub max_columns:usize,
    /// Maximum distinct table states in one residual component.
    /// Affine free-coordinate enumeration does not allocate a state table.
    pub max_states:usize,
    /// Charged algebraic operations and residual transitions, not CPU time.
    pub max_work:usize,
}
impl Default for ReachLimits{
    fn default()->Self{Self{max_columns:65536,max_states:1_000_000,max_work:50_000_000}}
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ReachStats{
    pub saturated_dimensions:usize,
    pub zero_columns:usize,
    pub residual_columns:usize,
    /// Rank of residual components examined before termination.
    pub residual_rank:usize,
    pub residual_components:usize,
    pub residual_nullity:usize,
    /// Independent components exposed in column-basis coordinates.
    pub affine_components:usize,
    pub free_search_components:usize,
    pub free_assignments:usize,
    pub forced_free_variables:usize,
    pub contracted_free_variables:usize,
    pub propagation_rows:usize,
    pub propagation_conflicts:usize,
    /// Number of original affine components that split after propagation.
    pub dynamic_splits:usize,
    /// Number of child components produced by those splits.
    pub dynamic_components:usize,
    /// Largest remaining free dimension sent to a residual search.
    pub peak_search_nullity:usize,
    /// Pivot coordinates omitted as tautologies or equivalent restrictions.
    pub projected_pivot_rows:usize,
    /// Free columns that become zero after projecting tautological rows.
    pub projected_free_columns:usize,
    /// Largest number of constrained basis coordinates sent to search.
    pub peak_search_rank:usize,
    /// Redundant pivot restrictions with equal normalized linear forms.
    pub equivalent_pivot_rows:usize,
    /// Linear forms for which all three residues are forbidden.
    pub incompatible_row_classes:usize,
    /// Accepted one- or two-variable separators in the affine support graph.
    pub separator_splits:usize,
    pub separator_candidates:usize,
    pub separator_probes:usize,
    pub separator_pair_splits:usize,
    pub separator_pair_probes:usize,
    /// Number of Boolean separator assignments examined.
    pub separator_assignments:usize,
    /// Child subproblems considered under separator assignments.
    pub separator_children:usize,
    pub separator_max_depth:usize,
    pub separator_cache_hits:usize,
    pub separator_cache_misses:usize,
    pub separator_cache_entries:usize,
    /// Separator assignments with an already examined exact total target.
    pub separator_duplicate_targets:usize,
    /// Tentative branches abandoned because a child exceeded its table cap.
    pub separator_deferred_branches:usize,
    pub normal_cache_hits:usize,
    pub normal_cache_misses:usize,
    pub normal_cache_entries:usize,
    pub normal_skipped:usize,
    /// Identical rows omitted from permutation enumeration (not from the matrix).
    pub normal_twin_rows:usize,
    /// Fully evaluated centered row-sign configurations.
    pub normal_sign_patterns:usize,
    /// Boolean variables complemented in the chosen normal form.
    pub normal_complemented_variables:usize,
    /// Zero-centered projective twin rows sharing one sign choice.
    pub normal_projective_twins:usize,
    /// Completed basis-independent normal forms (rank at most four).
    pub normal_basis_forms:usize,
    /// Independent signed projective frames actually evaluated.
    pub normal_basis_frames:usize,
    /// Repeated projective occurrences not enumerated as separate frames.
    pub normal_basis_projective_copies:usize,
    /// Completed dual affine normal forms (nullity at most four).
    pub normal_dual_forms:usize,
    pub normal_dual_frames:usize,
    pub normal_dual_twins:usize,
    /// Exact repeated-target hits in a mutable incremental index.
    pub indexed_target_cache_hits:usize,
    /// Exact target results admitted to that index's current-state cache.
    pub indexed_target_cache_entries:usize,
    pub quotient_prefix_reused:usize,
    pub quotient_columns_reused:usize,
    pub quotient_plan_hits:usize,
    pub quotient_plan_builds:usize,
    /// Projected columns entering connectivity reconstruction.
    pub quotient_residual_partition_columns:usize,
    pub quotient_residual_basis_builds:usize,
    pub quotient_residual_basis_reused:usize,
    pub quotient_residual_columns_reused:usize,
    pub quotient_residual_target_reductions:usize,
    pub quotient_residual_target_hits:usize,
    pub quotient_residual_target_entries:usize,
    pub quotient_delta_transfer_builds:usize,
    pub quotient_delta_reductions:usize,
    pub quotient_delta_coordinates:usize,
    pub quotient_delta_group_hits:usize,
    pub quotient_delta_group_solves:usize,
    pub quotient_delta_group_entries:usize,
    pub quotient_delta_projection_builds:usize,
    pub quotient_delta_projection_hits:usize,
    pub quotient_delta_projection_coordinates:usize,
    pub quotient_lift_delta_coordinates:usize,
    pub quotient_lift_full_trace_steps:usize,
    pub quotient_lift_pairs_changed:usize,
    pub quotient_lift_pairs_reused:usize,
    pub quotient_lift_delta_hits:usize,
    pub adaptive_basis_queries:usize,
    pub adaptive_saturation_queries:usize,
    pub adaptive_plan_probes:usize,
    pub adaptive_prepared_hits:usize,
    pub batch_targets:usize,
    pub batch_projection_classes:usize,
    pub batch_projection_reuses:usize,
    pub batch_residual_solves:usize,
    pub batch_negative_classes:usize,
    pub batch_lift_solves:usize,
    pub batch_duplicate_targets:usize,
    pub batch_component_solves:usize,
    pub batch_component_reuses:usize,
    pub batch_component_negative_classes:usize,
    pub symbolic_factors:usize,
    pub symbolic_boolean_dimensions:usize,
    pub symbolic_full_dimensions:usize,
    pub symbolic_nodes_built:usize,
    pub symbolic_nodes_retained:usize,
    pub symbolic_shared_factors:usize,
    /// Distinct linear predicates compiled for ambient pullbacks.
    pub symbolic_linear_forms:usize,
    pub symbolic_overlap_pairs:usize,
    pub symbolic_overlap_memo_hits:usize,
    /// Exact suffix decision pairs visited during Minkowski addition.
    pub symbolic_sum_pairs:usize,
    pub symbolic_sum_memo_hits:usize,
    pub symbolic_sum_free_levels:usize,
    pub symbolic_sum_steps:usize,
    pub symbolic_sum_fixed_points:usize,
    /// Affine span generator insertions and resulting rank.
    pub symbolic_hull_vectors:usize,
    pub symbolic_hull_rank:usize,
    /// Exact translation-transporter subproblems and equation work.
    pub symbolic_transport_pairs:usize,
    pub symbolic_transport_memo_hits:usize,
    pub symbolic_transport_equations:usize,
    pub symbolic_stabilizer_rank:usize,
    pub symbolic_stabilizer_count_shortcuts:usize,
    pub symbolic_quotient_dimensions:usize,
    /// Peak number of states retained in any one residual component.
    pub retained_states:usize,
    pub independent_residual:bool,
    pub work:usize,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ReachResult{
    /// None means exact infeasibility. Resource exhaustion is an error.
    pub witness:Option<Vec<bool>>,
    pub stats:ReachStats,
}
fn tick(stats:&mut ReachStats,l:ReachLimits,n:usize)->Result<(),Gf3Error>{
    stats.work=stats.work.checked_add(n).ok_or(Gf3Error::WorkBudget)?;
    if stats.work>l.max_work{return Err(Gf3Error::WorkBudget);}
    Ok(())
}
#[derive(Clone,Copy)]
struct Column{index:usize,value:TritVector}
#[derive(Clone,Copy)]
struct Line{
    first:Column,second:Column,row:TritVector,pivot:usize,
}
#[derive(Clone,Copy)]
struct BasisRow{value:TritVector,coeff:TritVector}

/// Coordinates in a selected column basis, with at most 128 basis
/// slots even when the number of original columns is greater than 128.
struct AffineSystem{
    pivot_columns:Vec<(usize,usize)>, // (basis coordinate, original column index)
    free_columns:Vec<(usize,TritVector)>,
    target:TritVector,
}
fn decompose(mut v:TritVector,basis:&[Option<BasisRow>;128],
    stats:&mut ReachStats,l:ReachLimits)->Result<(TritVector,TritVector),Gf3Error>{
    let mut coordinates=TritVector::ZERO;
    while let Some(p)=v.pivot(){
        tick(stats,l,1)?;
        let Some(row)=basis[p]else{break;};
        let k=v.coordinate(p);
        v=v.quotient(row.value,p);
        coordinates=coordinates.add(row.coeff.scaled(k));
    }
    Ok((v,coordinates))
}
fn linear(columns:&[Column],target:TritVector,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<AffineSystem>,Gf3Error>{
    let mut basis:[Option<BasisRow>;128]=[None;128];
    let mut pivot_columns=Vec::new();
    let mut free_columns=Vec::new();
    for c in columns{
        tick(stats,l,1)?;
        let (residual,coordinates)=decompose(c.value,&basis,stats,l)?;
        if let Some(p)=residual.pivot(){
            let slot=pivot_columns.len();
            // The new original column equals residual plus coordinates
            // in the previous basis. Normalize the residual and its
            // expression in the original independent columns together.
            let k=residual.coordinate(p);
            let unit=TritVector{ones:1u128<<slot,twos:0};
            basis[p]=Some(BasisRow{value:residual.scaled(k),
                coeff:unit.sub(coordinates).scaled(k)});
            pivot_columns.push((slot,c.index));
        }else{
            free_columns.push((c.index,coordinates));
        }
    }
    stats.residual_rank+=pivot_columns.len();
    stats.residual_nullity+=free_columns.len();
    if !free_columns.is_empty(){stats.independent_residual=false;}
    let (residual,target)=decompose(target,&basis,stats,l)?;
    if residual!=TritVector::ZERO{return Ok(None);}
    Ok(Some(AffineSystem{pivot_columns,free_columns,target}))
}

fn install_pivots(system:&AffineSystem,coordinates:TritVector,selected:&mut [bool]){
    for &(i,index) in &system.pivot_columns{
        selected[index]=coordinates.coordinate(i)==1;
    }
}
/// Enumerate only Boolean free coordinates. Each pivot assignment is
/// uniquely determined by the residual target in the independent basis.
/// The binary carry loop changes the current residual incrementally,
/// using O(nullity) bits rather than retaining a reachable-state table.
fn search_free(system:&AffineSystem,selected:&mut [bool],stats:&mut ReachStats,l:ReachLimits)
    ->Result<bool,Gf3Error>{
    let mut bits=vec![false;system.free_columns.len()];
    let mut residual=system.target;
    stats.free_search_components+=1;
    loop{
        tick(stats,l,1)?;
        stats.free_assignments=stats.free_assignments.checked_add(1).ok_or(Gf3Error::WorkBudget)?;
        if residual.twos==0{
            install_pivots(system,residual,selected);
            for (i,&(index,_)) in system.free_columns.iter().enumerate(){selected[index]=bits[i];}
            return Ok(true);
        }
        let mut i=0;
        while i<bits.len()&&bits[i]{
            tick(stats,l,1)?;
            bits[i]=false;residual=residual.add(system.free_columns[i].1);i+=1;
        }
        if i==bits.len(){return Ok(false);}
        tick(stats,l,1)?;
        bits[i]=true;residual=residual.sub(system.free_columns[i].1);
    }
}
#[derive(Clone,Copy)]
struct Trace{value:TritVector,previous:usize,column:usize}
/// A free-column contraction keeps an exact lifting map. Each original
/// free choice equals its representative XOR the accumulated edge parity.
/// Fixed representatives and zero columns need no residual search.
struct Propagation{
    system:AffineSystem,
    parent:Vec<usize>,
    parity:Vec<bool>,
    fixed:Vec<Option<bool>>,
}
fn support(v:TritVector)->u128{v.ones|v.twos}
fn support_positions(mut bits:u128)->impl Iterator<Item=usize>{
    std::iter::from_fn(move||{
        if bits==0{return None;}
        let i=bits.trailing_zeros() as usize;bits&=bits-1;Some(i)
    })
}
fn allowed_pivot(target:u8,sum:u8)->bool{(target+3-sum)%3!=2}

fn propagate(system:&AffineSystem,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<Propagation>,Gf3Error>{
    let n=system.free_columns.len();
    let mut active:Vec<_>=system.free_columns.iter().map(|&(_,v)|Some(v)).collect();
    let mut parent:Vec<_>=(0..n).collect();
    let mut sizes=vec![1usize;n];let mut parity=vec![false;n];
    let mut fixed=vec![None;n];
    let mut rows:[BTreeSet<usize>;128]=std::array::from_fn(|_|BTreeSet::new());
    let mut target=system.target;
    for (i,&(_,v)) in system.free_columns.iter().enumerate(){
        tick(stats,l,1)?;
        for p in support_positions(support(v)){tick(stats,l,1)?;rows[p].insert(i);}
    }
    let mut queue=VecDeque::new();let mut queued=[false;128];
    for &(p,_) in &system.pivot_columns{
        if rows[p].len()<=2{queue.push_back(p);queued[p]=true;}
    }
    while let Some(p)=queue.pop_front(){
        queued[p]=false;
        tick(stats,l,1)?;stats.propagation_rows+=1;
        let t=target.coordinate(p);
        let touched;
        match rows[p].len(){
            0=>{
                if t==2{stats.propagation_conflicts+=1;return Ok(None);}
                // A satisfied constant row has no changed support.
                continue;
            }
            1=>{
                let i=*rows[p].iter().next().expect("singleton row");
                let v=active[i].ok_or(Gf3Error::Invariant)?;
                let a=allowed_pivot(t,0);let b=allowed_pivot(t,v.coordinate(p));
                if !a&&!b{stats.propagation_conflicts+=1;return Ok(None);}
                if a==b{continue;}
                let take=b;
                active[i]=None;fixed[i]=Some(take);
                stats.forced_free_variables+=1;
                if take{target=target.sub(v);}
                touched=support(v);
                for q in support_positions(touched){
                    tick(stats,l,1)?;
                    if !rows[q].remove(&i){return Err(Gf3Error::Invariant);}
                }
            }
            2=>{
                let mut it=rows[p].iter().copied();
                let mut a=it.next().expect("pair");let mut b=it.next().expect("pair");
                let va=active[a].ok_or(Gf3Error::Invariant)?;
                let vb=active[b].ok_or(Gf3Error::Invariant)?;
                let ca=va.coordinate(p);let cb=vb.coordinate(p);
                // Bit order 00, 01, 10, 11. Contract only if the
                // exact allowed relation is equality or disequality.
                let allowed=[0,cb,ca,(ca+cb)%3].map(|sum|allowed_pivot(t,sum));
                let flip=match allowed{
                    [true,false,false,true]=>false,
                    [false,true,true,false]=>true,
                    [false,false,false,false]=>{stats.propagation_conflicts+=1;return Ok(None);}
                    _=>continue,
                };
                // Union by size bounds the lifting depth logarithmically.
                // The two parity relations are symmetric.
                if sizes[a]<sizes[b]{std::mem::swap(&mut a,&mut b);}
                let va=active[a].ok_or(Gf3Error::Invariant)?;
                let vb=active[b].ok_or(Gf3Error::Invariant)?;
                touched=support(va)|support(vb);
                for q in support_positions(support(va)){
                    tick(stats,l,1)?;
                    if !rows[q].remove(&a){return Err(Gf3Error::Invariant);}
                }
                for q in support_positions(support(vb)){
                    tick(stats,l,1)?;
                    if !rows[q].remove(&b){return Err(Gf3Error::Invariant);}
                }
                // Substitute z_b=z_a or z_b=1-z_a in B coordinates.
                // In the latter case the affine constant must move too.
                let combined=if flip{target=target.sub(vb);va.sub(vb)}else{va.add(vb)};
                active[a]=Some(combined);active[b]=None;
                parent[b]=a;parity[b]=flip;sizes[a]+=sizes[b];
                stats.contracted_free_variables+=1;
                for q in support_positions(support(combined)){
                    tick(stats,l,1)?;rows[q].insert(a);
                }
            }
            _=>continue,
        }
        // All affected rows must be revisited even if their degree did
        // not change, since the constant or a coefficient may differ.
        for q in support_positions(touched){
            tick(stats,l,1)?;
            if rows[q].len()<=2&&!queued[q]{queue.push_back(q);queued[q]=true;}
        }
    }
    let mut free_columns=Vec::new();
    for (i,&value) in active.iter().enumerate(){
        tick(stats,l,1)?;
        if let Some(v)=value{
            if v==TritVector::ZERO{fixed[i]=Some(false);}
            else{free_columns.push((system.free_columns[i].0,v));}
        }
    }
    Ok(Some(Propagation{system:AffineSystem{pivot_columns:system.pivot_columns.clone(),free_columns,target},
        parent,parity,fixed}))
}
impl Propagation{
    fn lift(&self,original:&AffineSystem,selected:&mut [bool],stats:&mut ReachStats,l:ReachLimits)
        ->Result<(),Gf3Error>{
        for i in 0..self.parent.len(){
            tick(stats,l,1)?;
            let mut root=i;let mut flip=false;
            while self.parent[root]!=root{
                tick(stats,l,1)?;
                flip^=self.parity[root];root=self.parent[root];
            }
            let value=self.fixed[root].unwrap_or(selected[original.free_columns[root].0]);
            selected[original.free_columns[i].0]=value^flip;
        }
        Ok(())
    }
}
#[cfg(test)]
fn solve_affine_component(system:&AffineSystem,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits)->Result<bool,Gf3Error>{
    solve_affine_component_inner(system,selected,stats,l,0)
}
fn solve_affine_component_inner(system:&AffineSystem,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits,depth:usize)->Result<bool,Gf3Error>{
    if system.target.twos==0{
        install_pivots(system,system.target,selected);
        return Ok(true);
    }
    if system.free_columns.is_empty(){return Ok(false);}
    let Some(reduced)=propagate(system,stats,l)?else{return Ok(false);};
    let remaining=&reduced.system;
    if remaining.target.twos==0||remaining.free_columns.len()==system.free_columns.len(){
        if !solve_reduced_component_inner(remaining,selected,stats,l,depth)?{return Ok(false);}
    }else{
        // Propagation has reached a fixed point. Partitioning does not
        // change any row's incident variables, so no additional local
        // propagation pass is necessary. Process each child separately
        // and lift only after every child has an exact witness.
        let groups=affine_partition(remaining,stats,l)?;
        if groups.len()>1{
            stats.dynamic_splits+=1;
            stats.dynamic_components+=groups.len();
        }
        for group in &groups{
            if !solve_reduced_component_inner(group,selected,stats,l,depth)?{return Ok(false);}
        }
    }
    reduced.lift(system,selected,stats,l)?;
    Ok(true)
}
/// Group exactly equal linear forms up to multiplication by 2.
/// Each row forbids one residue of the form. A class forbidding all
/// three residues is impossible; duplicate forbidden residues can be
/// removed. Refine bit masks column by column, without hashes or
/// per-coordinate copies of the free-column array.
fn equivalent_rows(system:&AffineSystem,keep:u128,negate:u128,
    stats:&mut ReachStats,l:ReachLimits)->Result<Option<u128>,Gf3Error>{
    if keep.count_ones()<2{return Ok(Some(0));}
    let mut groups=vec![keep];
    for &(_,v) in &system.free_columns{
        if groups.is_empty(){break;}
        let one=(v.ones&!negate)|(v.twos&negate);
        let two=(v.twos&!negate)|(v.ones&negate);
        let zero=!(one|two);
        let mut next=Vec::new();
        for group in groups{
            tick(stats,l,1)?;
            for part in [group&zero,group&one,group&two]{
                // Singleton forms have no other equivalent restriction.
                if part.count_ones()>1{next.push(part);}
            }
        }
        groups=next;
    }
    // A row with target t forbids the residue t+1 modulo three.
    // Normalize that residue with the same sign as the coefficients.
    let target_zero=!(system.target.ones|system.target.twos);
    let forbid_one=(target_zero&!negate)|(system.target.ones&negate);
    let forbid_two=(system.target.ones&!negate)|(target_zero&negate);
    let forbid_zero=system.target.twos;
    let mut removed=0u128;
    for group in groups{
        tick(stats,l,1)?;
        let classes=[group&forbid_zero,group&forbid_one,group&forbid_two];
        if classes.iter().all(|&part|part!=0){
            stats.incompatible_row_classes+=1;
            return Ok(None);
        }
        for part in classes{
            if part!=0{removed|=part&(part-1);}
        }
    }
    Ok(Some(removed))
}
#[cfg(test)]
fn solve_reduced_component(system:&AffineSystem,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits)->Result<bool,Gf3Error>{
    solve_reduced_component_inner(system,selected,stats,l,0)
}
fn solve_reduced_component_inner(system:&AffineSystem,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits,depth:usize)->Result<bool,Gf3Error>{
    if system.target.twos==0{
        install_pivots(system,system.target,selected);
        return Ok(true);
    }
    if system.free_columns.is_empty(){return Ok(false);}
    // A coordinate with no active column is constant. A coordinate
    // incident to exactly one column is unrestricted iff both values
    // of that Boolean variable yield a Boolean pivot. Such rows can
    // be projected away without changing the feasible free choices.
    let mut seen=0u128;let mut multiple=0u128;
    let mut ones=0u128;let mut twos=0u128;let mut negate=0u128;
    for &(_,v) in &system.free_columns{
        tick(stats,l,1)?;
        let bits=support(v);negate|=v.twos&!seen;multiple|=seen&bits;seen|=bits;
        ones|=v.ones;twos|=v.twos;
    }
    let mut pivot_mask=0u128;
    for &(slot,_) in &system.pivot_columns{
        tick(stats,l,1)?;pivot_mask|=1u128<<slot;
    }
    if (seen|support(system.target))&!pivot_mask!=0{return Err(Gf3Error::Invariant);}
    if system.target.twos&!seen!=0{return Ok(false);}
    let singleton=seen&!multiple;
    let zero_target=!(system.target.ones|system.target.twos);
    let taut_singleton=singleton&((system.target.ones&ones)|(zero_target&twos));
    let tautologies=pivot_mask&(!seen|taut_singleton);
    let Some(equivalent)=equivalent_rows(system,pivot_mask&!tautologies,negate,stats,l)?else{return Ok(false);};
    stats.equivalent_pivot_rows+=equivalent.count_ones() as usize;
    let removed=tautologies|equivalent;
    if removed==0{return search_reduced_inner(system,selected,stats,l,depth);}
    let keep=pivot_mask&!removed;
    stats.projected_pivot_rows+=removed.count_ones() as usize;
    let mut projected=AffineSystem{
        pivot_columns:system.pivot_columns.iter().copied().filter(|(p,_)|keep&(1u128<<p)!=0).collect(),
        free_columns:Vec::new(),
        target:TritVector{ones:system.target.ones&keep,twos:system.target.twos&keep},
    };
    for &(index,value) in &system.free_columns{
        tick(stats,l,1)?;
        let v=TritVector{ones:value.ones&keep,twos:value.twos&keep};
        if v==TritVector::ZERO{
            stats.projected_free_columns+=1;selected[index]=false;
        }else{projected.free_columns.push((index,v));}
    }
    if !search_reduced_inner(&projected,selected,stats,l,depth)?{return Ok(false);}
    // Restore every original pivot, including the omitted coordinates,
    // from the chosen free assignment. This also verifies the invariant
    // that no projected row imposes an additional restriction.
    let mut residual=system.target;
    for &(index,value) in &system.free_columns{
        tick(stats,l,1)?;
        if selected[index]{residual=residual.sub(value);}
    }
    if residual.twos!=0{return Err(Gf3Error::Invariant);}
    install_pivots(system,residual,selected);
    Ok(true)
}
// Deterministic bounded planning. An exact separator must occur among
// the columns that contributed to a coordinate spanning forest: deleting
// any other column leaves that entire spanning forest intact.
const SEPARATOR_MIN_FREE:usize=16;
const SEPARATOR_DEPTH:usize=8;
struct Separator{
    columns:Vec<(usize,TritVector)>,
    groups:Vec<AffineSystem>,
}
#[cfg(test)]
fn forest_candidates(system:&AffineSystem,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Vec<usize>,Gf3Error>{
    forest_candidates_except(system,None,stats,l)
}
fn forest_candidates_except(system:&AffineSystem,excluded:Option<usize>,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Vec<usize>,Gf3Error>{
    let mut parent:[usize;128]=std::array::from_fn(|i|i);
    let mut candidates=Vec::new();
    for (i,&(_,v)) in system.free_columns.iter().enumerate(){
        tick(stats,l,1)?;
        if Some(i)==excluded{continue;}
        let bits=support(v);
        if bits.count_ones()<2{continue;}
        let first=bits.trailing_zeros() as usize;
        let mut contributed=false;
        for q in support_positions(bits&(bits-1)){
            tick(stats,l,1)?;
            let a=find(&mut parent,first);let b=find(&mut parent,q);
            if a!=b{parent[a]=b;contributed=true;}
        }
        if contributed{candidates.push(i);}
    }
    Ok(candidates)
}
fn separator(system:&AffineSystem,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<Separator>,Gf3Error>{
    let n=system.free_columns.len();
    let rank=system.pivot_columns.len();
    if n<SEPARATOR_MIN_FREE||rank<2{return Ok(None);}
    // Limit optional planning overhead. Each free column costs at most
    // rank union operations plus one scan. Do not start a scan that
    // cannot fit; this never proves or disproves feasibility.
    let scan=n.saturating_mul(rank.saturating_add(1));
    if scan>l.max_work.saturating_sub(stats.work)/4{return Ok(None);}
    let mut candidates=forest_candidates_except(system,None,stats,l)?;
    stats.separator_candidates+=candidates.len();
    // Try wider supports first, ties by original position. If the
    // optional probe allowance runs out, keep the best proven split.
    candidates.sort_unstable_by_key(|&i|(std::cmp::Reverse(support(system.free_columns[i].1).count_ones()),i));
    let probe_allowance=l.max_work.saturating_sub(stats.work)/4;
    let probe_start=stats.work;
    let mut best:Option<(usize,Separator)>=None;
    let bound=n.saturating_mul(rank.saturating_add(2)).saturating_add(rank);
    let mut complete=true;
    for &position in &candidates{
        if bound>probe_allowance.saturating_sub(stats.work-probe_start){complete=false;break;}
        stats.separator_probes+=1;
        if let Some((largest,cut))=probe_separator(system,&[position],stats,l)?{
            if best.as_ref().map_or(true,|(old,_)|largest<*old){best=Some((largest,cut));}
        }
    }
    if best.is_some()||!complete{return Ok(best.map(|(_,cut)|cut));}
    // Every inclusion-minimal two-column cut contains an original
    // forest contributor a. After removing a, b must contribute to
    // a new spanning forest, otherwise deleting b preserves it.
    // Probe these pairs only, never all O(n^2) column pairs.
    let mut tried=BTreeSet::new();
    'pairs: for &a in &candidates{
        if scan>probe_allowance.saturating_sub(stats.work-probe_start){break;}
        let mut second=forest_candidates_except(system,Some(a),stats,l)?;
        second.sort_unstable_by_key(|&i|(std::cmp::Reverse(support(system.free_columns[i].1).count_ones()),i));
        for b in second{
            if bound>probe_allowance.saturating_sub(stats.work-probe_start){break 'pairs;}
            let pair=(a.min(b),a.max(b));
            if !tried.insert(pair){continue;}
            stats.separator_pair_probes+=1;
            if let Some((largest,cut))=probe_separator(system,&[pair.0,pair.1],stats,l)?{
                if best.as_ref().map_or(true,|(old,_)|largest<*old){best=Some((largest,cut));}
            }
        }
    }
    Ok(best.map(|(_,cut)|cut))
}
fn probe_separator(system:&AffineSystem,positions:&[usize],stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<(usize,Separator)>,Gf3Error>{
    let mut rest=AffineSystem{pivot_columns:system.pivot_columns.clone(),
        free_columns:Vec::with_capacity(system.free_columns.len()-positions.len()),target:system.target};
    let mut columns=Vec::with_capacity(positions.len());
    for (i,&c) in system.free_columns.iter().enumerate(){
        tick(stats,l,1)?;
        if positions.contains(&i){columns.push(c);}else{rest.free_columns.push(c);}
    }
    let groups=affine_partition(&rest,stats,l)?;
    let mut nonempty=0;let mut largest=0usize;
    for g in &groups{
        let d=g.free_columns.len();
        if d!=0{nonempty+=1;largest=largest.max(d);}
    }
    if nonempty<2{return Ok(None);}
    Ok(Some((largest,Separator{columns,groups})))
}
fn clear_choices(system:&AffineSystem,selected:&mut [bool]){
    for &(_,index) in &system.pivot_columns{selected[index]=false;}
    for &(index,_) in &system.free_columns{selected[index]=false;}
}
fn solve_separator(system:&AffineSystem,cut:Separator,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits,depth:usize)->Result<bool,Gf3Error>{
    stats.separator_splits+=1;
    if cut.columns.len()==2{stats.separator_pair_splits+=1;}
    stats.separator_max_depth=stats.separator_max_depth.max(depth+1);
    // Each child has disjoint pivot and free-variable indices. Clear
    // all tentative choices between separator assignments: a failed
    // later child must not leak the earlier child's witness.
    let mut groups=cut.groups;
    let mut masks=Vec::with_capacity(groups.len());
    for g in &groups{
        let mask=g.pivot_columns.iter().fold(0u128,|m,&(p,_)|m|(1u128<<p));
        masks.push(mask);
    }
    // Structural identity is implicit in the child index: its columns,
    // coordinate mask and original variable indices are immutable for
    // this invocation. Only the exact ternary target varies.
    let mut memo=BTreeMap::<(usize,TritVector),Option<Vec<bool>>>::new();
    let mut normal_cache=NormalCache::default();
    let mut witness_bits=0usize;
    let entry_cap=l.max_states.min(256);
    const MAX_MEMO_BITS:usize=65_536;
    let mut examined=BTreeSet::new();
    let mut unresolved=false;
    for assignment in 0..(1usize<<cut.columns.len()){
        tick(stats,l,1)?;
        clear_choices(system,selected);
        let mut target=system.target;
        for (i,&(index,value)) in cut.columns.iter().enumerate(){
            tick(stats,l,1)?;
            let take=assignment&(1usize<<i)!=0;
            selected[index]=take;
            if take{target=target.sub(value);}
        }
        // Equal total target means the same child equations. A previous
        // exact failure remains a failure; an unresolved attempt remains
        // unresolved. Either way a duplicate assignment adds no evidence.
        if !examined.insert(target){
            stats.separator_duplicate_targets+=1;continue;
        }
        stats.separator_assignments+=1;
        let mut feasible=true;
        for (child,(g,&mask)) in groups.iter_mut().zip(&masks).enumerate(){
            tick(stats,l,1)?;
            stats.separator_children+=1;
            g.target=TritVector{ones:target.ones&mask,twos:target.twos&mask};
            let key=(child,g.target);
            let indices=g.pivot_columns.iter().map(|&(_,i)|i)
                .chain(g.free_columns.iter().map(|&(i,_)|i));
            let count=g.pivot_columns.len()+g.free_columns.len();
            if let Some(saved)=memo.get(&key){
                stats.separator_cache_hits+=1;
                match saved{
                    None=>{feasible=false;break;}
                    Some(bits)=>{
                        if bits.len()!=count{return Err(Gf3Error::Invariant);}
                        tick(stats,l,count)?;
                        for (i,&value) in indices.zip(bits){selected[i]=value;}
                        continue;
                    }
                }
            }
            stats.separator_cache_misses+=1;
            // Conditioning can create new forced variables or parity
            // contractions. Re-run exact reductions for the child.
            // Budget errors are propagated, never memoized as false.
            let ok=match normal_cache.solve(g,selected,stats,l,depth+1){
                Ok(ok)=>ok,
                Err(Gf3Error::StateBudget)=>{
                    // A different separator assignment may admit a
                    // cheap witness. Never treat this branch as false.
                    stats.separator_deferred_branches+=1;
                    unresolved=true;feasible=false;break;
                }
                Err(e)=>return Err(e),
            };
            if memo.len()<entry_cap{
                if !ok{
                    memo.insert(key,None);stats.separator_cache_entries+=1;
                }else if count<=MAX_MEMO_BITS.saturating_sub(witness_bits)&&
                    count<=l.max_work.saturating_sub(stats.work)/4{
                    tick(stats,l,count)?;
                    let bits=indices.map(|i|selected[i]).collect();
                    memo.insert(key,Some(bits));witness_bits+=count;
                    stats.separator_cache_entries+=1;
                }
            }
            if !ok{feasible=false;break;}
        }
        if feasible{return Ok(true);}
    }
    clear_choices(system,selected);
    if unresolved{return Err(Gf3Error::StateBudget);}
    Ok(false)
}
fn search_reduced_inner(system:&AffineSystem,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits,depth:usize)->Result<bool,Gf3Error>{
    if system.target.twos==0{
        install_pivots(system,system.target,selected);
        return Ok(true);
    }
    if system.free_columns.is_empty(){return Ok(false);}
    if depth<SEPARATOR_DEPTH{
        if let Some(cut)=separator(system,stats,l)?{
            return solve_separator(system,cut,selected,stats,l,depth);
        }
    }
    let nullity=system.free_columns.len();
    stats.peak_search_nullity=stats.peak_search_nullity.max(nullity);
    let rank=system.pivot_columns.len();
    stats.peak_search_rank=stats.peak_search_rank.max(rank);
    let assignments=u32::try_from(nullity).ok().and_then(|d|1usize.checked_shl(d));
    let state_bound=3usize.saturating_pow(rank as u32);
    // Fewer than three charged steps per complete free assignment on
    // average, including the final binary carry. Only select the full
    // enumeration when its conservative work bound fits the budget.
    let use_free=assignments.map_or(false,|n|{
        n.checked_mul(3).map_or(false,|w|w<=l.max_work.saturating_sub(stats.work))&&
            (n<=state_bound||state_bound>l.max_states)
    });
    if use_free{return search_free(system,selected,stats,l);}
    if l.max_states==0{return Err(Gf3Error::StateBudget);}
    // The fallback works in the same independent coordinates rather
    // than rebuilding an ambient-space table.
    let mut columns=Vec::with_capacity(system.pivot_columns.len()+system.free_columns.len());
    for &(slot,index) in &system.pivot_columns{
        tick(stats,l,1)?;
        columns.push(Column{index,value:TritVector{ones:1u128<<slot,twos:0}});
    }
    for &(index,value) in &system.free_columns{
        tick(stats,l,1)?;
        columns.push(Column{index,value});
    }
    let mut states=BTreeMap::from([(TritVector::ZERO,0usize)]);
    let mut trace=vec![Trace{value:TritVector::ZERO,previous:0,column:usize::MAX}];
    for c in &columns{
        if states.contains_key(&system.target){break;}
        // Freeze the old length: a column may be selected at most once.
        let old_len=trace.len();
        for previous in 0..old_len{
            tick(stats,l,1)?;
            let value=trace[previous].value.add(c.value);
            if states.contains_key(&value){continue;}
            if trace.len()>=l.max_states{return Err(Gf3Error::StateBudget);}
            states.insert(value,trace.len());trace.push(Trace{value,previous,column:c.index});
            if value==system.target{break;}
        }
    }
    stats.retained_states=stats.retained_states.max(trace.len());
    let Some(&mut_index)=states.get(&system.target)else{return Ok(false);};
    let mut index=mut_index;
    while index!=0{
        tick(stats,l,1)?;
        let t=trace[index];selected[t.column]=true;index=t.previous;
    }
    Ok(true)
}

/// Partition the current affine support, never the pre-contraction
/// graph. Coefficient cancellation and fixed substitutions can remove
/// edges, so a previous connected component need not remain connected.
fn affine_partition(system:&AffineSystem,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Vec<AffineSystem>,Gf3Error>{
    // In the independent column basis, each pivot variable appears
    // only in its own coordinate. A free column joins exactly the
    // coordinates in its fundamental circuit. Disjoint coordinate
    // groups define independent affine Boolean feasibility problems.
    let mut parent:[usize;128]=std::array::from_fn(|i|i);
    for &(_,value) in &system.free_columns{
        let mut bits=value.ones|value.twos;
        if bits==0{continue;}
        let first=bits.trailing_zeros() as usize;
        while bits!=0{
            tick(stats,l,1)?;
            let i=bits.trailing_zeros() as usize;bits&=bits-1;
            let a=find(&mut parent,first);let b=find(&mut parent,i);
            if a!=b{parent[a]=b;}
        }
    }
    let mut groups=BTreeMap::<usize,AffineSystem>::new();
    for &(slot,index) in &system.pivot_columns{
        tick(stats,l,1)?;
        let p=find(&mut parent,slot);
        let entry=groups.entry(p).or_insert_with(||AffineSystem{
            pivot_columns:Vec::new(),free_columns:Vec::new(),target:TritVector::ZERO});
        entry.pivot_columns.push((slot,index));
        let bit=1u128<<slot;
        entry.target.ones|=system.target.ones&bit;
        entry.target.twos|=system.target.twos&bit;
    }
    for &(index,value) in &system.free_columns{
        tick(stats,l,1)?;
        let bits=value.ones|value.twos;
        if bits==0{continue;} // This free column can always remain false.
        let p=find(&mut parent,bits.trailing_zeros() as usize);
        groups.get_mut(&p).ok_or(Gf3Error::Invariant)?.free_columns.push((index,value));
    }
    Ok(groups.into_values().collect())
}

#[cfg(test)]
fn residual_search(columns:&[Column],target:TritVector,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits)->Result<bool,Gf3Error>{
    residual_search_cached(columns,target,selected,stats,l,&mut NormalCache::default())
}
fn residual_search_cached(columns:&[Column],target:TritVector,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits,cache:&mut NormalCache)->Result<bool,Gf3Error>{
    let Some(system)=linear(columns,target,stats,l)?else{return Ok(false);};
    if system.target.twos==0{
        install_pivots(&system,system.target,selected);
        return Ok(true);
    }
    if system.free_columns.is_empty(){return Ok(false);}
    let groups=affine_partition(&system,stats,l)?;
    stats.affine_components+=groups.len();
    for group in &groups{
        if !cache.solve(group,selected,stats,l,0)?{return Ok(false);}
    }
    Ok(true)
}

fn find(parent:&mut [usize;128],mut i:usize)->usize{
    while parent[i]!=i{
        parent[i]=parent[parent[i]];i=parent[i];
    }
    i
}
fn solve_components(columns:&[Column],target:TritVector,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits)->Result<bool,Gf3Error>{
    // Every nonzero column lies in one connected coordinate component.
    // Components are independent direct summands, so their Boolean
    // witnesses concatenate and their state tables need not coexist.
    let mut parent:[usize;128]=std::array::from_fn(|i|i);
    let mut covered=0u128;
    for c in columns{
        let mut bits=c.value.ones|c.value.twos;
        covered|=bits;
        let first=bits.trailing_zeros() as usize;
        while bits!=0{
            tick(stats,l,1)?;
            let i=bits.trailing_zeros() as usize;bits&=bits-1;
            let a=find(&mut parent,first);let b=find(&mut parent,i);
            if a!=b{parent[a]=b;}
        }
    }
    if (target.ones|target.twos)&!covered!=0{return Ok(false);}
    let mut groups=BTreeMap::<usize,(u128,Vec<Column>)>::new();
    for &c in columns{
        tick(stats,l,1)?;
        let bits=c.value.ones|c.value.twos;
        let p=find(&mut parent,bits.trailing_zeros() as usize);
        let entry=groups.entry(p).or_default();
        entry.0|=bits;entry.1.push(c);
    }
    stats.residual_components=groups.len();stats.independent_residual=true;
    let mut cache=NormalCache::default();
    for (_, (mask,columns)) in groups{
        let target=TritVector{ones:target.ones&mask,twos:target.twos&mask};
        if !residual_search_cached(&columns,target,selected,stats,l,&mut cache)?{return Ok(false);}
    }
    Ok(true)
}

/// Decide whether target = sum_i x_i columns[i], x_i in {0,1}.
/// Repeated collinear-pair saturation removes complete F3 lines, not
/// arbitrary linear dependencies. Witnesses are independently replayed
/// against the original columns before success is returned.
pub fn reach_boolean(width:usize,columns:&[TritVector],target:TritVector,l:ReachLimits)
    ->Result<ReachResult,Gf3Error>{
    if width>128||!target.valid(width)||columns.iter().any(|c|!c.valid(width)){
        return Err(Gf3Error::InvalidShape);
    }
    if columns.len()>l.max_columns{return Err(Gf3Error::WorkBudget);}
    let mut stats=ReachStats::default();
    tick(&mut stats,l,columns.len())?;
    let mut active:Vec<_>=columns.iter().copied().enumerate().map(|(index,value)|Column{index,value}).collect();
    let mut lines=Vec::<Line>::new();let mut residual=target;
    loop{
        let old=active.len();active.retain(|c|c.value!=TritVector::ZERO);
        stats.zero_columns+=old-active.len();
        let mut seen=BTreeMap::new();let mut pair=None;
        for (i,c) in active.iter().enumerate(){
            tick(&mut stats,l,1)?;
            let p=c.value.pivot().expect("nonzero column");
            let row=c.value.normalized(p);
            if let Some(&j)=seen.get(&row){pair=Some((j,i,row,p));break;}
            seen.insert(row,i);
        }
        let Some((j,i,row,pivot))=pair else{break;};
        let first=active[j];let second=active[i];
        lines.push(Line{first,second,row,pivot});
        active.remove(i);active.remove(j);
        tick(&mut stats,l,active.len()+1)?;
        for c in &mut active{c.value=c.value.quotient(row,pivot);}
        residual=residual.quotient(row,pivot);
        stats.saturated_dimensions+=1;
    }
    stats.residual_columns=active.len();
    let mut selected=vec![false;columns.len()];
    if !solve_components(&active,residual,&mut selected,&mut stats,l)?{
        return Ok(ReachResult{witness:None,stats});
    }
    // Replay the chosen residual columns in original coordinates.
    let mut missing=target;
    for (i,&take) in selected.iter().enumerate(){
        if take{tick(&mut stats,l,1)?;missing=missing.sub(columns[i]);}
    }
    // Later quotient lifts may change earlier pivot coordinates. Lift
    // backwards, projecting the current residual through the earlier
    // lines before selecting a pair in its own quotient coordinates.
    for i in (0..lines.len()).rev(){
        let line=lines[i];let mut projected=missing;
        for earlier in &lines[..i]{
            tick(&mut stats,l,1)?;
            projected=projected.quotient(earlier.row,earlier.pivot);
        }
        let wanted=projected.coordinate(line.pivot);
        let a=line.first.value.coordinate(line.pivot);
        let b=line.second.value.coordinate(line.pivot);
        let (x,y)=[(false,false),(true,false),(false,true),(true,true)].into_iter()
            .find(|&(x,y)|((if x{a}else{0})+(if y{b}else{0}))%3==wanted)
            .ok_or(Gf3Error::Invariant)?;
        for (take,c) in [(x,line.first),(y,line.second)]{
            tick(&mut stats,l,1)?;
            if take{selected[c.index]=true;missing=missing.sub(columns[c.index]);}
        }
    }
    if missing!=TritVector::ZERO||!verify_boolean(width,columns,target,&selected){
        return Err(Gf3Error::Invariant);
    }
    Ok(ReachResult{witness:Some(selected),stats})
}

pub fn verify_boolean(width:usize,columns:&[TritVector],target:TritVector,witness:&[bool])->bool{
    if witness.len()!=columns.len()||!target.valid(width)||columns.iter().any(|c|!c.valid(width)){return false;}
    columns.iter().zip(witness).fold(TritVector::ZERO,|sum,(&c,&x)|if x{sum.add(c)}else{sum})==target
}

/// Positive Exact-One constraints: each clause is a multiset of three
/// variable indices, and its integer sum must equal one. On Boolean
/// assignments the possible sums are 0,1,2,3, so congruence to one in F3
/// is equivalent to exact satisfaction, including repeated variables.
/// The interface is explicit; general SQL predicates are not reinterpreted.
pub fn solve_exact_one(variables:usize,clauses:&[[usize;3]],limits:ReachLimits)
    ->Result<ReachResult,Gf3Error>{
    if clauses.len()>128||clauses.iter().flatten().any(|&v|v>=variables){
        return Err(Gf3Error::InvalidShape);
    }
    if variables>limits.max_columns{return Err(Gf3Error::WorkBudget);}
    let setup=variables.checked_add(clauses.len()*3).ok_or(Gf3Error::WorkBudget)?;
    let remaining=limits.max_work.checked_sub(setup).ok_or(Gf3Error::WorkBudget)?;
    let mut columns=vec![TritVector::ZERO;variables];
    for (i,clause) in clauses.iter().enumerate(){
        let basis=TritVector{ones:1u128<<i,twos:0};
        for &v in clause{columns[v]=columns[v].add(basis);}
    }
    let mask=if clauses.len()==128{u128::MAX}else{(1u128<<clauses.len())-1};
    let mut result=reach_boolean(clauses.len(),&columns,TritVector{ones:mask,twos:0},
        ReachLimits{max_work:remaining,..limits})?;
    result.stats.work+=setup;
    if let Some(w)=&result.witness{
        if clauses.iter().any(|c|c.iter().filter(|&&v|w[v]).count()!=1){
            return Err(Gf3Error::Invariant);
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(mut n:usize,width:usize)->TritVector{
        let mut trits=vec![0;width];
        for t in &mut trits{*t=(n%3) as u8;n/=3;}
        TritVector::from_trits(&trits).unwrap()
    }
    fn brute(columns:&[TritVector],target:TritVector)->bool{
        (0..1usize<<columns.len()).any(|bits|columns.iter().enumerate()
            .fold(TritVector::ZERO,|sum,(i,&c)|if bits&(1<<i)!=0{sum.add(c)}else{sum})==target)
    }
    #[test]
    fn exhaustive_ternary_plane_arithmetic(){
        for a in 0..27{for b in 0..27{
            let x=v(a,3);let y=v(b,3);let z=x.add(y);
            for i in 0..3{assert_eq!(z.at(i),Some((x.coordinate(i)+y.coordinate(i))%3));}
            assert_eq!(z.sub(y),x);
        }}
        let x=TritVector::from_planes(1u128<<127,0).unwrap();
        assert_eq!(x.add(x),x.neg());assert_eq!(x.add(x.neg()),TritVector::ZERO);
        assert!(TritVector::from_planes(1,1).is_err());
    }
    #[test]
    fn exhaustive_three_columns_in_two_coordinates(){
        for a in 0..9{for b in 0..9{for c in 0..9{
            let columns=[v(a,2),v(b,2),v(c,2)];
            for t in 0..9{
                let target=v(t,2);let r=reach_boolean(2,&columns,target,ReachLimits::default()).unwrap();
                assert_eq!(r.witness.is_some(),brute(&columns,target));
                if let Some(w)=r.witness{assert!(verify_boolean(2,&columns,target,&w));}
            }
        }}}
    }
    #[test]
    fn quotient_creates_new_pairs_and_lifts_original_columns(){
        let a=v(1,2);let b=v(3,2);let columns=[a,a.neg(),b,b.add(a)];
        for t in 0..9{
            let target=v(t,2);
            let r=reach_boolean(2,&columns,target,ReachLimits::default()).unwrap();
            assert_eq!(r.stats.saturated_dimensions,2);
            assert_eq!(r.stats.residual_columns,0);
            assert!(verify_boolean(2,&columns,target,&r.witness.unwrap()));
        }
    }
    #[test]
    fn independent_residual_uses_no_state_table(){
        let columns=[v(1,3),v(3,3),v(9,3)];
        let l=ReachLimits{max_states:0,..ReachLimits::default()};
        let r=reach_boolean(3,&columns,v(13,3),l).unwrap();
        assert!(r.stats.independent_residual);assert_eq!(r.stats.retained_states,0);
        assert_eq!(r.witness,Some(vec![true,true,true]));
        assert!(reach_boolean(3,&columns,v(2,3),l).unwrap().witness.is_none());
        assert!(reach_boolean(3,&columns[..2],v(9,3),l).unwrap().witness.is_none());
    }
    #[test]
    fn dependent_residual_is_bounded_and_not_silently_rejected(){
        let columns=[v(1,2),v(3,2),v(4,2)];
        assert!(reach_boolean(2,&columns,v(8,2),ReachLimits{max_states:0,..ReachLimits::default()}).unwrap().witness.is_some());
        let r=reach_boolean(2,&columns,v(8,2),ReachLimits::default()).unwrap();
        assert!(verify_boolean(2,&columns,v(8,2),&r.witness.unwrap()));
        assert_eq!(reach_boolean(2,&columns,v(8,2),ReachLimits{max_work:0,..ReachLimits::default()}),Err(Gf3Error::WorkBudget));
        assert_eq!(reach_boolean(1,&columns,v(0,2),ReachLimits::default()),Err(Gf3Error::InvalidShape));
    }
    #[test]
    fn disjoint_dependent_components_do_not_multiply_state_tables(){
        let mut columns=Vec::new();let mut target=TritVector::ZERO;
        for i in 0..16{
            let a=TritVector::from_planes(1u128<<(2*i),0).unwrap();
            let b=TritVector::from_planes(1u128<<(2*i+1),0).unwrap();
            columns.extend([a,b,a.add(b)]);target=target.add(a.neg()).add(b.neg());
        }
        let r=reach_boolean(32,&columns,target,ReachLimits{max_states:8,..ReachLimits::default()}).unwrap();
        assert_eq!(r.stats.saturated_dimensions,0);
        assert_eq!(r.stats.residual_components,16);
        assert_eq!(r.stats.residual_rank,32);
        assert!(r.stats.retained_states<=8);
        assert!(verify_boolean(32,&columns,target,&r.witness.unwrap()));
    }

    #[test]
    fn exact_one_multisets_and_k4_obstruction(){
        let l=ReachLimits::default();
        let k4=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]];
        assert!(solve_exact_one(4,&k4,ReachLimits{max_states:0,..l}).unwrap().witness.is_none());
        let r=solve_exact_one(2,&[[0,0,1]],l).unwrap();
        assert_eq!(r.witness,Some(vec![false,true]));
        assert!(solve_exact_one(1,&[[0,0,0]],l).unwrap().witness.is_none());
        assert_eq!(solve_exact_one(0,&[],l).unwrap().witness,Some(vec![]));
        assert_eq!(solve_exact_one(1,&[[0,0,1]],l),Err(Gf3Error::InvalidShape));
    }
    #[test]
    fn affine_search_uses_nullity_instead_of_rank_state_space(){
        // All 96 basis coordinates belong to one support component.
        // The extra column has all coordinates one. Target all twos
        // needs that free column plus all original basis columns.
        let mut columns=Vec::new();
        for i in 0..96{columns.push(TritVector{ones:1u128<<i,twos:0});}
        let mask=(1u128<<96)-1;
        columns.push(TritVector{ones:mask,twos:0});
        let target=TritVector{ones:0,twos:mask};
        let r=reach_boolean(96,&columns,target,ReachLimits{max_states:0,..ReachLimits::default()}).unwrap();
        assert_eq!(r.stats.residual_rank,96);
        assert_eq!(r.stats.residual_nullity,1);
        assert_eq!(r.stats.free_assignments,0);
        assert_eq!(r.stats.forced_free_variables,1);
        assert_eq!(r.stats.retained_states,0);
        assert!(r.witness.unwrap().iter().all(|&x|x));
    }
    #[test]
    fn affine_coordinates_match_brute_force_for_nontrivial_basis(){
        // Call the residual kernel directly to exercise basis changes
        // even in cases that the outer saturation would eliminate.
        for a in 0..9{for b in 0..9{for c in 0..9{for d in 0..9{
            let original=[v(a,2),v(b,2),v(c,2),v(d,2)];
            let columns:Vec<_>=original.iter().copied().enumerate()
                .map(|(index,value)|Column{index,value}).collect();
            for t in 0..9{
                let target=v(t,2);let mut stats=ReachStats{independent_residual:true,..ReachStats::default()};
                let mut selected=vec![false;4];
                let l=ReachLimits{max_states:0,..ReachLimits::default()};
                let actual=residual_search(&columns,target,&mut selected,&mut stats,l).unwrap();
                assert_eq!(actual,brute(&original,target));
                if actual{assert!(verify_boolean(2,&original,target,&selected));}
            }
        }}}}
    }
    #[test]
    fn hidden_direct_summands_are_exposed_by_affine_basis(){
        let mut columns=Vec::new();let mut target=TritVector::ZERO;
        // Every basis column shares coordinate zero in the ambient
        // space. In column coordinates there are 16 separate pairs.
        for i in 0..16{
            let a=TritVector{ones:1|(1u128<<(2*i+1)),twos:0};
            let b=TritVector{ones:1|(1u128<<(2*i+2)),twos:0};
            columns.extend([a,b,a.add(b)]);
            target=target.add(a.neg()).add(b.neg());
        }
        let r=reach_boolean(33,&columns,target,ReachLimits{max_states:0,..ReachLimits::default()}).unwrap();
        assert_eq!(r.stats.saturated_dimensions,0);
        assert_eq!(r.stats.residual_components,1);
        assert_eq!(r.stats.affine_components,16);
        assert_eq!(r.stats.residual_rank,32);
        assert_eq!(r.stats.residual_nullity,16);
        assert_eq!(r.stats.free_assignments,0);
        assert_eq!(r.stats.forced_free_variables,16);
        assert_eq!(r.stats.retained_states,0);
        assert!(verify_boolean(33,&columns,target,&r.witness.unwrap()));
    }

    #[test]
    fn large_nullity_preserves_bounded_state_fallback(){
        let mut columns=vec![v(1,3),v(3,3),v(9,3)];
        for i in 1..27{
            let x=v(i,3);
            if x.coordinate(x.pivot().unwrap())==1&&!columns.contains(&x){columns.push(x);}
        }
        // Thirteen distinct projective lines, rank three, nullity ten.
        let residual:Vec<_>=columns.iter().copied().enumerate().map(|(index,value)|Column{index,value}).collect();
        let mut stats=ReachStats{independent_residual:true,..ReachStats::default()};
        let mut selected=vec![false;columns.len()];
        let l=ReachLimits{max_states:1,max_work:1000,..ReachLimits::default()};
        assert_eq!(residual_search(&residual,v(2,3),&mut selected,&mut stats,l),Err(Gf3Error::StateBudget));
        let r=reach_boolean(3,&columns,v(2,3),ReachLimits::default()).unwrap();
        assert!(verify_boolean(3,&columns,v(2,3),&r.witness.unwrap()));
        assert_eq!(r.stats.free_search_components,0);
    }

    #[test]
    fn affine_basis_slots_do_not_depend_on_original_column_indices(){
        let mut original=vec![v(1,2);130];
        original.push(v(3,2));
        let columns:Vec<_>=original.iter().copied().enumerate()
            .map(|(index,value)|Column{index,value}).collect();
        let mut stats=ReachStats{independent_residual:true,..ReachStats::default()};
        let mut selected=vec![false;original.len()];
        assert!(residual_search(&columns,v(3,2),&mut selected,&mut stats,
            ReachLimits{max_states:0,..ReachLimits::default()}).unwrap());
        assert_eq!(stats.residual_rank,2);
        assert_eq!(stats.residual_nullity,129);
        assert!(selected[130]);assert!(selected[..130].iter().all(|&x|!x));
        assert!(verify_boolean(2,&original,v(3,2),&selected));
    }

    #[test]
    fn equality_and_disequality_contract_then_lift_forced_values(){
        let original=[v(1,3),v(3,3),v(9,3),v(10,3),v(4,3),v(6,3)];
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2)],
            free_columns:vec![(3,original[3]),(4,original[4]),(5,original[5])],target:v(24,3)};
        let mut selected=vec![false;6];let mut stats=ReachStats::default();
        assert!(solve_affine_component(&system,&mut selected,&mut stats,
            ReachLimits{max_states:0,..ReachLimits::default()}).unwrap());
        assert_eq!(stats.contracted_free_variables,2);
        assert_eq!(stats.forced_free_variables,1);
        assert_eq!(stats.free_assignments,0);
        assert_eq!(&selected[3..],&[true,true,false]);
        assert!(verify_boolean(3,&original,system.target,&selected));
    }
    #[test]
    fn complemented_lifting_survives_union_by_size_representative_swap(){
        // First merge b=c, then a=1-c. The larger representative is
        // b even though the next pair is encountered in order a,b.
        // Force a=0, hence b=c=1, and verify all original equations.
        // Row 0: b=c. Row 1: a!=c. Row 2: a=0.
        let columns=[v(1,3),v(3,3),v(9,3),v(12,3),v(1,3),v(7,3)];
        let target=v(6,3);
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2)],
            free_columns:vec![(3,columns[3]),(4,columns[4]),(5,columns[5])],target};
        let mut selected=vec![false;6];let mut stats=ReachStats::default();
        assert!(solve_affine_component(&system,&mut selected,&mut stats,
            ReachLimits{max_states:0,..ReachLimits::default()}).unwrap());
        assert_eq!(stats.contracted_free_variables,2);
        assert_eq!(&selected[3..],&[false,true,true]);
        assert!(verify_boolean(3,&columns,target,&selected));
    }
    #[test]
    fn contradictory_propagation_is_not_budget_exhaustion(){
        // Same relations as above, plus an incompatible forced c=1.
        let original=[v(1,4),v(3,4),v(9,4),v(27,4),v(10,4),v(4,4),v(33,4)];
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2),(3,3)],
            free_columns:vec![(4,original[4]),(5,original[5]),(6,original[6])],target:v(78,4)};
        let mut selected=vec![false;7];let mut stats=ReachStats::default();
        assert!(!solve_affine_component(&system,&mut selected,&mut stats,
            ReachLimits{max_states:0,..ReachLimits::default()}).unwrap());
        assert_eq!(stats.propagation_conflicts,1);
        assert!(!brute(&original,system.target));
    }
    #[test]
    fn exhaustive_low_degree_propagation_matches_boolean_enumeration(){
        let l=ReachLimits{max_states:0,..ReachLimits::default()};
        for a in 0..9{for b in 0..9{for c in 0..9{
            let original=[v(1,2),v(3,2),v(a,2),v(b,2),v(c,2)];
            for t in 0..9{
                let target=v(t,2);
                let system=AffineSystem{pivot_columns:vec![(0,0),(1,1)],
                    free_columns:vec![(2,original[2]),(3,original[3]),(4,original[4])],target};
                let mut selected=vec![false;5];let mut stats=ReachStats::default();
                let actual=solve_affine_component(&system,&mut selected,&mut stats,l).unwrap();
                assert_eq!(actual,brute(&original,target));
                if actual{assert!(verify_boolean(2,&original,target,&selected));}
            }
        }}}
    }
    #[test]
    fn forced_bridge_exposes_sixteen_independent_residuals(){
        // Initially one free column touches every row. Its last coordinate
        // forces it to one. The remaining 48 free choices split into 16
        // independent triples, each of which can satisfy its own row.
        let width=17;let mut original=Vec::new();
        for p in 0..width{original.push(TritVector{ones:1u128<<p,twos:0});}
        let mut free_columns=Vec::new();
        for p in 0..16{
            for _ in 0..3{
                let value=TritVector{ones:1u128<<p,twos:0};
                free_columns.push((original.len(),value));original.push(value);
            }
        }
        let bridge=TritVector{ones:(1u128<<width)-1,twos:0};
        free_columns.push((original.len(),bridge));original.push(bridge);
        let target=TritVector{ones:0,twos:1u128<<16};
        let system=AffineSystem{pivot_columns:(0..width).map(|p|(p,p)).collect(),free_columns,target};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        assert_eq!(affine_partition(&system,&mut stats,ReachLimits::default()).unwrap().len(),1);
        let l=ReachLimits{max_states:0,max_work:10000,..ReachLimits::default()};
        assert!(solve_affine_component(&system,&mut selected,&mut stats,l).unwrap());
        assert_eq!(stats.forced_free_variables,1);
        assert_eq!(stats.dynamic_splits,1);
        assert_eq!(stats.dynamic_components,17);
        assert_eq!(stats.peak_search_nullity,3);
        assert_eq!(stats.free_assignments,32);
        assert_eq!(stats.retained_states,0);
        assert!(verify_boolean(width,&original,target,&selected));
    }
    #[test]
    fn coefficient_cancellation_splits_an_affine_component(){
        // Row 0 enforces a=b. Rows 1 and 2 have opposite contributions
        // from the two variables, so substituting a=b removes the bridge.
        let mut original=vec![v(1,3),v(3,3),v(9,3),v(13,3),v(25,3)];
        original.extend([v(3,3);3]);original.extend([v(9,3);3]);
        let target=v(24,3);
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2)],
            free_columns:original.iter().copied().enumerate().skip(3).collect(),target};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        assert_eq!(affine_partition(&system,&mut stats,ReachLimits::default()).unwrap().len(),1);
        assert!(solve_affine_component(&system,&mut selected,&mut stats,
            ReachLimits{max_states:0,..ReachLimits::default()}).unwrap());
        assert_eq!(stats.contracted_free_variables,1);
        assert_eq!(stats.dynamic_splits,1);assert_eq!(stats.dynamic_components,3);
        assert_eq!(stats.peak_search_nullity,3);
        assert_eq!(stats.free_assignments,4);
        assert_eq!(selected[3],selected[4]);
        assert!(verify_boolean(3,&original,target,&selected));
    }
    #[test]
    fn tautological_rows_reduce_search_rank_and_restore_omitted_pivots(){
        let width=96;let mask=(1u128<<width)-1;
        let mut original:Vec<_>=(0..width).map(|p|TritVector{ones:1u128<<p,twos:0}).collect();
        let private0=((1u128<<32)-1)&!1;
        let private1=((1u128<<64)-1)&!((1u128<<32)-1);
        let private2=mask&!((1u128<<64)-1);
        original.extend([
            TritVector{ones:1,twos:private0},
            TritVector{ones:1|private1,twos:0},
            TritVector{ones:1|private2,twos:0},
        ]);
        // All 95 private rows admit either value of their only incident
        // free variable: t=0,c=2 or t=1,c=1. Only row zero constrains.
        let target=TritVector{ones:private1|private2,twos:1};
        let system=AffineSystem{pivot_columns:(0..width).map(|p|(p,p)).collect(),
            free_columns:original.iter().copied().enumerate().skip(width).collect(),target};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        let l=ReachLimits{max_states:3,..ReachLimits::default()};
        assert!(solve_affine_component(&system,&mut selected,&mut stats,l).unwrap());
        assert_eq!(stats.projected_pivot_rows,95);
        assert_eq!(stats.peak_search_rank,1);
        assert_eq!(stats.peak_search_nullity,3);
        assert_eq!(stats.retained_states,3);
        assert_eq!(stats.free_assignments,0);
        assert!(selected[width]);
        assert!(selected[1..32].iter().all(|&x|x));
        assert!(verify_boolean(width,&original,target,&selected));
    }
    #[test]
    fn projected_zero_columns_are_lifted_without_search(){
        let original=[v(1,2),v(3,2),v(1,2),v(1,2),v(1,2),v(6,2)];
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1)],
            free_columns:original.iter().copied().enumerate().skip(2).collect(),target:v(2,2)};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        assert!(solve_reduced_component(&system,&mut selected,&mut stats,
            ReachLimits{max_states:3,..ReachLimits::default()}).unwrap());
        assert_eq!(stats.projected_pivot_rows,1);
        assert_eq!(stats.projected_free_columns,1);
        assert!(!selected[5]);
        assert!(verify_boolean(2,&original,system.target,&selected));
    }

    #[test]
    fn proportional_restrictions_project_only_identical_forbidden_residues(){
        // Rows 0 and 1 are negatives, both forbid zero. Row 2
        // has the same normalized form but forbids residue one.
        let mut original=vec![v(1,3),v(3,3),v(9,3)];
        original.extend([v(16,3);3]); // (1,2,1)
        let target=v(8,3); // (2,2,0)
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2)],
            free_columns:original.iter().copied().enumerate().skip(3).collect(),target};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        assert!(solve_affine_component(&system,&mut selected,&mut stats,
            ReachLimits{max_states:0,..ReachLimits::default()}).unwrap());
        assert_eq!(stats.equivalent_pivot_rows,1);
        assert_eq!(stats.peak_search_rank,2);
        assert_eq!(selected[3..].iter().filter(|&&x|x).count(),2);
        assert!(verify_boolean(3,&original,target,&selected));
    }
    #[test]
    fn three_distinct_forbidden_residues_reject_without_search(){
        let mut original=vec![v(1,3),v(3,3),v(9,3)];
        original.extend([v(13,3);3]);
        let target=v(21,3); // (0,1,2)
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2)],
            free_columns:original.iter().copied().enumerate().skip(3).collect(),target};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        assert!(!solve_affine_component(&system,&mut selected,&mut stats,
            ReachLimits{max_states:0,..ReachLimits::default()}).unwrap());
        assert_eq!(stats.incompatible_row_classes,1);
        assert_eq!(stats.free_assignments,0);assert_eq!(stats.retained_states,0);
        assert!(!brute(&original,target));
    }
    #[test]
    fn normalized_row_projection_matches_all_small_affine_systems(){
        // Two free columns over three basis coordinates. Every row may
        // have either leading sign; all target residues are covered.
        let l=ReachLimits{max_states:0,..ReachLimits::default()};
        for a in 0..27{for b in 0..27{for t in 0..27{
            let original=[v(1,3),v(3,3),v(9,3),v(a,3),v(b,3)];
            let target=v(t,3);
            let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2)],
                free_columns:vec![(3,original[3]),(4,original[4])],target};
            let mut selected=vec![false;5];let mut stats=ReachStats::default();
            let found=solve_reduced_component(&system,&mut selected,&mut stats,l).unwrap();
            assert_eq!(found,brute(&original,target));
            if found{assert!(verify_boolean(3,&original,target,&selected));}
        }}}
    }
    #[test]
    fn satisfied_constant_row_revisited_after_contraction(){
        // Equal coefficients and t=0 force equality. The opposite
        // coefficients in row 1 cancel exactly under that substitution.
        let original=[v(1,2),v(3,2),v(4,2),v(7,2)];
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1)],
            free_columns:vec![(2,original[2]),(3,original[3])],target:v(3,2)};
        let mut stats=ReachStats::default();
        let reduced=propagate(&system,&mut stats,ReachLimits::default()).unwrap().unwrap();
        assert_eq!(stats.contracted_free_variables,1);
        assert!(reduced.system.free_columns.iter().all(|(_,v)|v.coordinate(1)==0));
        let mut selected=vec![false;original.len()];
        assert!(solve_reduced_component(&reduced.system,&mut selected,&mut stats,ReachLimits::default()).unwrap());
        reduced.lift(&system,&mut selected,&mut stats,ReachLimits::default()).unwrap();
        assert!(verify_boolean(2,&original,system.target,&selected));
    }
    #[test]
    fn single_variable_separator_replaces_global_enumeration(){
        // One free variable spans every coordinate, with three private
        // free columns per row. No singleton or binary row can force it.
        let width=20;
        let mut original:Vec<_>=(0..width).map(|p|TritVector{ones:1u128<<p,twos:0}).collect();
        for p in 0..width{
            original.extend([TritVector{ones:1u128<<p,twos:0};3]);
        }
        original.push(TritVector{ones:(1u128<<width)-1,twos:0});
        let target=TritVector{ones:0,twos:(1u128<<width)-1};
        let system=AffineSystem{pivot_columns:(0..width).map(|p|(p,p)).collect(),
            free_columns:original.iter().copied().enumerate().skip(width).collect(),target};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        let l=ReachLimits{max_states:0,max_work:100_000,..ReachLimits::default()};
        assert!(solve_affine_component(&system,&mut selected,&mut stats,l).unwrap());
        assert_eq!(stats.separator_splits,1);
        assert_eq!(stats.separator_assignments,1);
        assert_eq!(stats.separator_children,20);
        assert_eq!(stats.peak_search_nullity,3);
        assert_eq!(stats.retained_states,0);
        assert!(!selected[original.len()-1]);
        assert!(verify_boolean(width,&original,target,&selected));
    }
    #[test]
    fn separator_retry_clears_failed_branch_witnesses(){
        // First child can satisfy either separator assignment. Last
        // child has no private columns and forces the separator to one.
        let original=[v(1,2),v(3,2),v(1,2),v(4,2)];
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1)],
            free_columns:vec![(2,original[2]),(3,original[3])],target:v(8,2)};
        let cut=Separator{columns:vec![(3,original[3])],groups:vec![
            AffineSystem{pivot_columns:vec![(0,0)],free_columns:vec![(2,original[2])],target:v(2,2)},
            AffineSystem{pivot_columns:vec![(1,1)],free_columns:vec![],target:v(6,2)},
        ]};
        let mut selected=vec![false;4];let mut stats=ReachStats::default();
        assert!(solve_separator(&system,cut,&mut selected,&mut stats,
            ReachLimits{max_states:0,..ReachLimits::default()},0).unwrap());
        assert_eq!(stats.separator_assignments,2);
        assert_eq!(selected,vec![true,true,false,true]);
        assert!(verify_boolean(2,&original,system.target,&selected));
    }

    #[test]
    fn forest_candidates_cover_all_single_column_connectivity_cuts(){
        // All 3-column supports in three coordinates, including zero.
        // Removing a nonforest column must preserve connectivity.
        for a in 0..8u128{for b in 0..8u128{for c in 0..8u128{
            let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2)],
                free_columns:[a,b,c].into_iter().enumerate()
                    .map(|(i,ones)|(i+3,TritVector{ones,twos:0})).collect(),
                target:TritVector::ZERO};
            let mut stats=ReachStats::default();let l=ReachLimits::default();
            let candidates=forest_candidates(&system,&mut stats,l).unwrap();
            assert!(candidates.len()<=2);
            let before=affine_partition(&system,&mut stats,l).unwrap().len();
            for removed in 0..3{
                let rest=AffineSystem{pivot_columns:system.pivot_columns.clone(),
                    free_columns:system.free_columns.iter().copied().enumerate()
                        .filter_map(|(i,c)|(i!=removed).then_some(c)).collect(),
                    target:system.target};
                let after=affine_partition(&rest,&mut stats,l).unwrap().len();
                if after>before{assert!(candidates.contains(&removed));}
            }
        }}}
    }
    #[test]
    fn forest_planner_finds_narrow_bridge_behind_wider_local_columns(){
        let width=10;
        let mut original:Vec<_>=(0..width).map(|p|TritVector{ones:1u128<<p,twos:0}).collect();
        original.extend([TritVector{ones:0b11111,twos:0};8]);
        original.extend([TritVector{ones:0b1111100000,twos:0};8]);
        let bridge=TritVector{ones:(1u128<<4)|(1u128<<5),twos:0};
        original.push(bridge);
        let target=TritVector{ones:0,twos:(1u128<<width)-1};
        let system=AffineSystem{pivot_columns:(0..width).map(|p|(p,p)).collect(),
            free_columns:original.iter().copied().enumerate().skip(width).collect(),target};
        let mut stats=ReachStats::default();let l=ReachLimits{max_states:0,..ReachLimits::default()};
        let cut=separator(&system,&mut stats,l).unwrap().unwrap();
        assert_eq!(cut.columns[0].0,original.len()-1);
        assert_eq!(stats.separator_candidates,3);
        assert_eq!(cut.groups.len(),2);
        let mut selected=vec![false;original.len()];
        assert!(solve_separator(&system,cut,&mut selected,&mut stats,l,0).unwrap());
        assert!(verify_boolean(width,&original,target,&selected));
    }

    #[test]
    fn conditioning_reactivates_propagation_in_each_child(){
        // Every row forbids only the pair (bridge=0,local=0).
        // Before conditioning neither variable is forced. The first
        // separator assignment forces all private variables to one.
        let width=16;let mask=(1u128<<width)-1;
        let mut original:Vec<_>=(0..width).map(|p|TritVector{ones:1u128<<p,twos:0}).collect();
        original.extend((0..width).map(|p|TritVector{ones:1u128<<p,twos:0}));
        original.push(TritVector{ones:mask,twos:0});
        let target=TritVector{ones:0,twos:mask};
        let system=AffineSystem{pivot_columns:(0..width).map(|p|(p,p)).collect(),
            free_columns:original.iter().copied().enumerate().skip(width).collect(),target};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        assert!(solve_affine_component(&system,&mut selected,&mut stats,
            ReachLimits{max_states:0,..ReachLimits::default()}).unwrap());
        assert_eq!(stats.separator_splits,1);
        assert_eq!(stats.separator_assignments,1);
        assert_eq!(stats.forced_free_variables,16);
        assert_eq!(stats.free_assignments,0);
        assert_eq!(stats.retained_states,0);
        assert!(selected[..2*width].iter().all(|&x|x));
        assert!(!selected[2*width]);
        assert!(verify_boolean(width,&original,target,&selected));
    }

    #[test]
    fn pair_separator_disconnects_two_redundant_bridges(){
        let width=20;let mask=(1u128<<width)-1;
        let mut original:Vec<_>=(0..width).map(|p|TritVector{ones:1u128<<p,twos:0}).collect();
        for p in 0..width{
            original.extend([TritVector{ones:1u128<<p,twos:0};3]);
        }
        original.extend([TritVector{ones:mask,twos:0},TritVector{ones:0,twos:mask}]);
        let target=TritVector{ones:0,twos:mask};
        let system=AffineSystem{pivot_columns:(0..width).map(|p|(p,p)).collect(),
            free_columns:original.iter().copied().enumerate().skip(width).collect(),target};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        let l=ReachLimits{max_states:0,max_work:100_000,..ReachLimits::default()};
        assert!(solve_affine_component(&system,&mut selected,&mut stats,l).unwrap());
        assert_eq!(stats.separator_pair_splits,1);
        assert_eq!(stats.separator_assignments,1);
        assert_eq!(stats.separator_children,20);
        assert_eq!(stats.peak_search_nullity,3);
        assert!(verify_boolean(width,&original,target,&selected));
    }
    #[test]
    fn two_forests_cover_minimal_pair_connectivity_cuts(){
        let l=ReachLimits::default();
        for a in 0..8u128{for b in 0..8u128{for c in 0..8u128{for d in 0..8u128{
            let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2)],
                free_columns:[a,b,c,d].into_iter().enumerate()
                    .map(|(i,ones)|(i+3,TritVector{ones,twos:0})).collect(),
                target:TritVector::ZERO};
            let mut stats=ReachStats::default();
            let count=|skip:&[usize],stats:&mut ReachStats|{
                let rest=AffineSystem{pivot_columns:system.pivot_columns.clone(),
                    free_columns:system.free_columns.iter().copied().enumerate()
                        .filter_map(|(i,c)|(!skip.contains(&i)).then_some(c)).collect(),
                    target:system.target};
                affine_partition(&rest,stats,l).unwrap().len()
            };
            let before=count(&[],&mut stats);
            let forest=forest_candidates(&system,&mut stats,l).unwrap();
            for i in 0..4{for j in i+1..4{
                if count(&[i],&mut stats)!=before||count(&[j],&mut stats)!=before||
                    count(&[i,j],&mut stats)==before{continue;}
                let (first,second)=if forest.contains(&i){(i,j)}else{assert!(forest.contains(&j));(j,i)};
                assert!(forest_candidates_except(&system,Some(first),&mut stats,l).unwrap().contains(&second));
            }}
        }}}}
    }

    #[test]
    fn separator_memo_reuses_exact_positive_and_negative_child_states(){
        // Manually condition on two free variables. The first child's
        // target is invariant, while the other two force both choices.
        // Branches 00,01,10 fail; 11 succeeds. A positive first-child
        // witness and a negative constant-row result are reused.
        let original=[v(1,3),v(3,3),v(9,3),v(1,3),v(3,3),v(9,3)];
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1),(2,2)],
            free_columns:vec![(3,original[3]),(4,original[4]),(5,original[5])],target:v(26,3)};
        let cut=Separator{columns:vec![(4,original[4]),(5,original[5])],groups:vec![
            AffineSystem{pivot_columns:vec![(0,0)],free_columns:vec![(3,original[3])],target:v(2,3)},
            AffineSystem{pivot_columns:vec![(1,1)],free_columns:vec![],target:v(6,3)},
            AffineSystem{pivot_columns:vec![(2,2)],free_columns:vec![],target:v(18,3)},
        ]};
        let mut selected=vec![false;6];let mut stats=ReachStats::default();
        assert!(solve_separator(&system,cut,&mut selected,&mut stats,ReachLimits::default(),0).unwrap());
        assert_eq!(stats.separator_assignments,4);
        assert_eq!(stats.separator_cache_hits,5);
        assert_eq!(stats.separator_cache_misses,5);
        assert_eq!(stats.separator_cache_entries,5);
        assert!(selected.iter().all(|&x|x));
        assert!(verify_boolean(3,&original,system.target,&selected));
    }

    #[test]
    fn duplicate_separator_targets_do_not_repeat_exact_failures(){
        let original=[v(1,2),v(3,2),v(1,2),v(2,2)];
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1)],
            free_columns:vec![(2,original[2]),(3,original[3])],target:v(6,2)};
        let cut=Separator{columns:vec![(2,original[2]),(3,original[3])],groups:vec![
            AffineSystem{pivot_columns:vec![(0,0)],free_columns:vec![],target:TritVector::ZERO},
            AffineSystem{pivot_columns:vec![(1,1)],free_columns:vec![],target:v(6,2)},
        ]};
        let mut selected=vec![false;4];let mut stats=ReachStats::default();
        assert!(!solve_separator(&system,cut,&mut selected,&mut stats,ReachLimits::default(),0).unwrap());
        assert_eq!(stats.separator_assignments,3);
        assert_eq!(stats.separator_duplicate_targets,1);
        assert!(!brute(&original,system.target));
    }
    #[test]
    fn table_budget_on_one_branch_does_not_hide_a_later_witness(){
        let mut original=vec![v(1,2),v(3,2)];
        original.extend([v(1,2);70]);original.push(v(4,2));
        let bridge=original.len()-1;
        let system=AffineSystem{pivot_columns:vec![(0,0),(1,1)],
            free_columns:original.iter().copied().enumerate().skip(2).collect(),target:v(8,2)};
        let make_cut=||Separator{columns:vec![(bridge,original[bridge])],groups:vec![
            AffineSystem{pivot_columns:vec![(0,0)],
                free_columns:original.iter().copied().enumerate().take(bridge).skip(2).collect(),
                target:v(2,2)},
            AffineSystem{pivot_columns:vec![(1,1)],free_columns:vec![],target:v(6,2)},
        ]};
        let l=ReachLimits{max_states:0,..ReachLimits::default()};
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        assert!(solve_separator(&system,make_cut(),&mut selected,&mut stats,l,0).unwrap());
        assert_eq!(stats.separator_deferred_branches,1);
        assert_eq!(stats.separator_assignments,2);
        assert!(verify_boolean(2,&original,system.target,&selected));
        // With the second constant pivot now forbidding the other
        // assignment, an unresolved branch must not become false.
        let mut impossible_to_finish=system;
        impossible_to_finish.target=v(5,2); // (2,1): bridge=1 would be allowed
        // Instead use a separator with opposite second coefficient:
        // t=1, coefficient=2 -> second pivot 2 when bridge=1.
        impossible_to_finish.free_columns.last_mut().unwrap().1=v(7,2);
        let mut cut=make_cut();cut.columns[0].1=v(7,2);
        let mut selected=vec![false;original.len()];let mut stats=ReachStats::default();
        assert_eq!(solve_separator(&impossible_to_finish,cut,&mut selected,&mut stats,l,0),
            Err(Gf3Error::StateBudget));
    }

    #[test]
    fn repeated_disjoint_affine_blocks_reuse_normalized_witnesses(){
        let mut columns=Vec::new();let mut target=TritVector::ZERO;
        for i in 0..16{
            let a=TritVector{ones:1u128<<(2*i),twos:0};
            let b=TritVector{ones:1u128<<(2*i+1),twos:0};
            columns.extend([a,b,a.add(b)]);
            target=target.add(a.neg()).add(b.neg());
        }
        let r=reach_boolean(32,&columns,target,ReachLimits::default()).unwrap();
        assert_eq!(r.stats.residual_components,16);
        assert_eq!(r.stats.normal_cache_hits,15);
        assert_eq!(r.stats.normal_cache_misses,1);
        assert_eq!(r.stats.normal_cache_entries,1);
        assert_eq!(r.stats.forced_free_variables,1);
        assert!(verify_boolean(32,&columns,target,&r.witness.unwrap()));
    }

    #[test]
    fn full_width_saturated_basis_needs_no_exponential_table(){
        let mut columns=Vec::new();let mut target=TritVector::ZERO;
        for i in 0..128{
            let a=TritVector::from_planes(1u128<<i,0).unwrap();columns.extend([a,a]);target=target.add(a.neg());
        }
        let r=reach_boolean(128,&columns,target,ReachLimits{max_states:0,..ReachLimits::default()}).unwrap();
        assert_eq!(r.stats.saturated_dimensions,128);assert_eq!(r.stats.retained_states,0);
        assert!(r.witness.unwrap().iter().all(|&x|x));
    }
}
