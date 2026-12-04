//! Exact ternary algebra and bounded Boolean-column reachability over F3.
//! T258.3: two nonzero collinear columns saturate their common line.
//! Quotient that line, repeat, and reconstruct binary choices backwards.
//! This is an existence solver, not a count-preserving bag contraction.
use std::collections::BTreeMap;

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
    /// Number of distinct states retained by the residual search.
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

/// If the residual columns are independent, their linear solution is
/// unique. A coefficient 2 makes the Boolean-column problem infeasible.
/// For dependent columns, only the linear consistency filter is used.
fn linear(columns:&[Column],target:TritVector,stats:&mut ReachStats,l:ReachLimits)
    ->Result<(bool,Option<TritVector>),Gf3Error>{
    let track=columns.len()<=128;
    let mut basis:[Option<BasisRow>;128]=[None;128];
    let mut rank=0usize;
    for (i,c) in columns.iter().enumerate(){
        let mut v=c.value;
        let mut coeff=if track{TritVector{ones:1u128<<i,twos:0}}else{TritVector::ZERO};
        while let Some(p)=v.pivot(){
            tick(stats,l,1)?;
            if let Some(b)=basis[p]{
                let k=v.coordinate(p);v=v.quotient(b.value,p);coeff=coeff.sub(b.coeff.scaled(k));
            }else{
                let k=v.coordinate(p);
                basis[p]=Some(BasisRow{value:v.scaled(k),coeff:coeff.scaled(k)});
                rank+=1;stats.residual_rank+=1;break;
            }
        }
    }
    let mut residual=target;let mut solution=TritVector::ZERO;
    while let Some(p)=residual.pivot(){
        tick(stats,l,1)?;
        let Some(row)=basis[p]else{return Ok((false,None));};
        let k=residual.coordinate(p);
        residual=residual.quotient(row.value,p);solution=solution.add(row.coeff.scaled(k));
    }
    if rank==columns.len(){
        Ok((solution.twos==0,Some(solution)))
    }else{stats.independent_residual=false;Ok((true,None))}
}

#[derive(Clone,Copy)]
struct Trace{value:TritVector,previous:usize,column:usize}
fn residual_search(columns:&[Column],target:TritVector,selected:&mut [bool],
    stats:&mut ReachStats,l:ReachLimits)->Result<bool,Gf3Error>{
    let (consistent,unique)=linear(columns,target,stats,l)?;
    if !consistent{return Ok(false);}
    if let Some(solution)=unique{
        for (i,c) in columns.iter().enumerate(){selected[c.index]=solution.coordinate(i)==1;}
        return Ok(true);
    }
    if l.max_states==0{return Err(Gf3Error::StateBudget);}
    let mut states=BTreeMap::from([(TritVector::ZERO,0usize)]);
    let mut trace=vec![Trace{value:TritVector::ZERO,previous:0,column:usize::MAX}];
    for c in columns{
        if states.contains_key(&target){break;}
        // Freeze the old length: a column may be selected at most once.
        let old_len=trace.len();
        for previous in 0..old_len{
            tick(stats,l,1)?;
            let value=trace[previous].value.add(c.value);
            if states.contains_key(&value){continue;}
            if trace.len()>=l.max_states{return Err(Gf3Error::StateBudget);}
            states.insert(value,trace.len());trace.push(Trace{value,previous,column:c.index});
            if value==target{break;}
        }
    }
    stats.retained_states=stats.retained_states.max(trace.len());
    let Some(&mut_index)=states.get(&target)else{return Ok(false);};
    let mut index=mut_index;
    while index!=0{
        tick(stats,l,1)?;
        let t=trace[index];selected[t.column]=true;index=t.previous;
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
    let mut parent=std::array::from_fn::<_,128,_>(|i|i);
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
    for (_, (mask,columns)) in groups{
        let target=TritVector{ones:target.ones&mask,twos:target.twos&mask};
        if !residual_search(&columns,target,selected,stats,l)?{return Ok(false);}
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
        assert_eq!(reach_boolean(2,&columns,v(8,2),ReachLimits{max_states:1,..ReachLimits::default()}),Err(Gf3Error::StateBudget));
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
