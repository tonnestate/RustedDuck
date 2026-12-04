//! Recursive exact contraction across algebraic interfaces (T271.4/T272).
//! Factor scopes are split by row-space intersection, not coordinate names.
use super::{BinaryBasis, BinaryWeight, Gf2Error, ReducedBinaryWeight,
    reduce_support, scale, validate, state_count};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RecursiveBudget {
    pub nodes: usize,
    pub interfaces: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecursiveContraction {
    pub value: u128,
    pub nodes: usize,
    pub interface_states: usize,
    pub maximum_interface_rank: usize,
}

/// Optional planning and cache allowances shared across the complete tree.
/// Extra checks count candidate cuts and greedy rank probes; the three
/// baseline cuts and exact component partition are mandatory overhead.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct RecursiveOptions{
    pub extra_cut_checks:usize,
    pub memo_entries:usize,
    /// Total stored coefficient/form words, excluding container overhead.
    pub memo_words:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct RecursiveTelemetry{
    pub candidate_cuts:usize,
    pub extra_checks:usize,
    pub improved_cuts:usize,
    pub independent_splits:usize,
    pub memo_hits:usize,
    pub memo_entries:usize,
    pub memo_words:usize,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct PlannedContraction{
    pub result:RecursiveContraction,
    pub telemetry:RecursiveTelemetry,
}

type MemoKey=(usize,Vec<(Vec<u128>,Vec<u128>)>);

struct Work {
    budget: RecursiveBudget,
    options:RecursiveOptions,
    telemetry:RecursiveTelemetry,
    memo:BTreeMap<MemoKey,u128>,
    nodes: usize,
    interfaces: usize,
    maximum_rank: usize,
}

impl Work {
    fn node(&mut self) -> Result<(), Gf2Error> {
        if self.nodes >= self.budget.nodes { return Err(Gf2Error::StateBudget); }
        self.nodes += 1;
        Ok(())
    }

    fn extra(&mut self)->bool{
        if self.telemetry.extra_checks>=self.options.extra_cut_checks{return false;}
        self.telemetry.extra_checks+=1;
        true
    }

    fn key(&self,width:usize,factors:&[ReducedBinaryWeight])->Option<(MemoKey,usize)>{
        if self.options.memo_entries==0||self.options.memo_words==0{return None;}
        let words=factors.iter().try_fold(1usize,|s,f|
            s.checked_add(2)?.checked_add(f.forms.len())?.checked_add(f.weights.len()))?;
        if words>self.options.memo_words{return None;}
        let mut entries:Vec<_>=factors.iter().map(|f|(f.forms.clone(),f.weights.clone())).collect();
        entries.sort();
        Some(((width,entries),words))
    }

    fn remember(&mut self,key:MemoKey,words:usize,value:u128){
        if self.memo.contains_key(&key){return;}
        if self.memo.len()>=self.options.memo_entries{return;}
        let Some(total)=self.telemetry.memo_words.checked_add(words) else{return;};
        if total>self.options.memo_words{return;}
        self.memo.insert(key,value);
        self.telemetry.memo_words=total;
        self.telemetry.memo_entries=self.memo.len();
    }

    fn interface(&mut self, rank: usize) -> Result<usize, Gf2Error> {
        let n = state_count(rank, self.budget.interfaces-self.interfaces)?;
        self.interfaces += n;
        self.maximum_rank = self.maximum_rank.max(rank);
        Ok(n)
    }
}

/// Compute a basis of U intersect V in original coordinates.
/// Elimination tracks the contribution from U while inserting V's
/// independent rows. Each dependency gives a vector in both spaces.
pub fn intersection_basis(width: usize, left: &[u128], right: &[u128])
    -> Result<Vec<u128>, Gf2Error>
{
    let l = BinaryBasis::from_rows(width,left)?;
    let r = BinaryBasis::from_rows(width,right)?;
    let mut pivots = [0u128;128];
    let mut origins = [0u128;128];
    for row in l.vectors() {
        let i = (127-row.leading_zeros()) as usize;
        pivots[i] = row;
        origins[i] = row;
    }
    let mut shared = BinaryBasis::new(width)?;
    let mut union_rank = l.rank();
    for mut row in r.vectors() {
        let mut origin = 0u128;
        while row != 0 {
            let i = (127-row.leading_zeros()) as usize;
            if pivots[i] == 0 { break; }
            row ^= pivots[i];
            origin ^= origins[i];
        }
        if row == 0 {
            if !l.contains(origin)? || !r.contains(origin)? { return Err(Gf2Error::NonIntegral); }
            shared.insert(origin)?;
        } else {
            let i = (127-row.leading_zeros()) as usize;
            pivots[i] = row;
            origins[i] = origin;
            union_rank += 1;
        }
    }
    if shared.rank() != l.rank()+r.rank()-union_rank { return Err(Gf2Error::NonIntegral); }
    Ok(shared.vectors())
}

/// Express an original form as a mask on independent basis coordinates.
fn coordinates(mut form:u128, basis:&[u128]) -> Result<u128,Gf2Error> {
    let mut result = 0;
    for (i,&row) in basis.iter().enumerate().rev() {
        let pivot = 1u128 << (127-row.leading_zeros());
        if form & pivot != 0 { form ^= row; result |= 1u128<<i; }
    }
    if form != 0 { Err(Gf2Error::NonIntegral) } else { Ok(result) }
}

/// A fixed-width affine port certificate, independent of the interface
/// assignment. Elimination is performed once; subsequent assignments
/// only permute local tables.
struct PortTable{
    forms:Vec<u128>,
    offsets:Vec<usize>,
    weights:Vec<u128>,
}
struct Side{
    width:usize,
    tables:Vec<PortTable>,
}

fn side(factors:&[ReducedBinaryWeight],basis:&[u128],shared:&[u128])
    ->Result<Side,Gf2Error>
{
    if shared.len()>=usize::BITS as usize{return Err(Gf2Error::StateBudget);}
    let mut pivots=[0u128;128];
    let mut rhs=[0usize;128];
    for (i,&f) in shared.iter().enumerate(){
        let mut row=coordinates(f,basis)?;
        let mut mask=1usize<<i;
        loop{
            if row==0{return Err(Gf2Error::NonIntegral);}
            let p=(127-row.leading_zeros()) as usize;
            if pivots[p]==0{pivots[p]=row;rhs[p]=mask;break;}
            row^=pivots[p];mask^=rhs[p];
        }
    }
    let free:Vec<_>=(0..basis.len()).filter(|&p|pivots[p]==0).collect();
    let mut tables=Vec::with_capacity(factors.len());
    for factor in factors{
        let mut forms=Vec::with_capacity(factor.forms.len());
        let mut offsets=Vec::with_capacity(factor.forms.len());
        for &f in &factor.forms{
            let mut row=coordinates(f,basis)?;
            let mut mask=0usize;
            for p in (0..basis.len()).rev(){
                if pivots[p]!=0 && row>>p&1!=0{
                    row^=pivots[p];mask^=rhs[p];
                }
            }
            let packed=free.iter().enumerate().fold(0u128,|m,(j,&p)|
                m|(((row>>p)&1)<<j));
            forms.push(packed);offsets.push(mask);
        }
        tables.push(PortTable{forms,offsets,weights:factor.weights.clone()});
    }
    Ok(Side{width:free.len(),tables})
}

fn condition(side:&Side,assignment:usize)->(usize,Vec<ReducedBinaryWeight>){
    let factors=side.tables.iter().map(|t|{
        let shift=t.offsets.iter().enumerate().fold(0usize,|s,(i,&mask)|
            s|((((mask&assignment).count_ones()&1) as usize)<<i));
        ReducedBinaryWeight{forms:t.forms.clone(),
            weights:(0..t.weights.len()).map(|i|t.weights[i^shift]).collect()}
    }).collect();
    (side.width,factors)
}

/// Express each port in the ordered first-independent-original-row basis.
/// This quotient preserves the entire pointwise product and is invariant
/// under common invertible linear changes preserving port order.
fn quotient(width:usize,factors:&[ReducedBinaryWeight])
    ->Result<(usize,Vec<ReducedBinaryWeight>),Gf2Error>
{
    validate(width,&[])?;
    let mut pivots=[0u128;128];
    let mut witness=[0u128;128];
    let mut rank=0usize;
    let mut output=Vec::with_capacity(factors.len());
    // Weight/arity ordering is independent of ambient variable names.
    let mut order:Vec<_>=(0..factors.len()).collect();
    order.sort_by(|&a,&b|factors[a].weights.cmp(&factors[b].weights)
        .then_with(||factors[a].forms.len().cmp(&factors[b].forms.len())));
    for i in order{
        let f=&factors[i];
        let mut forms=Vec::with_capacity(f.forms.len());
        for &original in &f.forms{
            let mut row=original;
            let mut mask=0u128;
            while row!=0{
                let p=(127-row.leading_zeros()) as usize;
                if pivots[p]==0{break;}
                row^=pivots[p];mask^=witness[p];
            }
            if row==0{forms.push(mask);}
            else{
                if rank>=width{return Err(Gf2Error::NonIntegral);}
                let unit=1u128<<rank;
                let p=(127-row.leading_zeros()) as usize;
                pivots[p]=row;witness[p]=mask^unit;
                rank+=1;forms.push(unit);
            }
        }
        output.push(ReducedBinaryWeight{forms,weights:f.weights.clone()});
    }
    Ok((rank,output))
}

struct Cut{
    left:Vec<usize>,
    right:Vec<usize>,
    l:Vec<u128>,
    r:Vec<u128>,
    shared:Vec<u128>,
    score:(usize,usize,usize,usize),
    extra:bool,
}

fn basis_for(width:usize,factors:&[ReducedBinaryWeight],ids:&[usize])
    ->Result<Vec<u128>,Gf2Error>
{
    let mut basis=BinaryBasis::new(width)?;
    for &i in ids{for &r in &factors[i].forms{basis.insert(r)?;}}
    Ok(basis.vectors())
}

fn cut(width:usize,factors:&[ReducedBinaryWeight],order:&[usize],at:usize,
    extra:bool,work:&mut Work)->Result<Cut,Gf2Error>
{
    work.telemetry.candidate_cuts=work.telemetry.candidate_cuts.saturating_add(1);
    let left=order[..at].to_vec();
    let right=order[at..].to_vec();
    let l=basis_for(width,factors,&left)?;
    let r=basis_for(width,factors,&right)?;
    let shared=intersection_basis(width,&l,&r)?;
    let s=shared.len();
    let score=(s,(l.len()-s).max(r.len()-s),left.len().max(right.len()),
        l.len().abs_diff(r.len()));
    Ok(Cut{left,right,l,r,shared,score,extra})
}

fn consider(width:usize,factors:&[ReducedBinaryWeight],order:&[usize],at:usize,
    best:&mut Cut,work:&mut Work)->Result<(),Gf2Error>
{
    if !work.extra(){return Ok(());}
    let next=cut(width,factors,order,at,true,work)?;
    if next.score<best.score{*best=next;}
    Ok(())
}

fn choose_cut(width:usize,factors:&[ReducedBinaryWeight],work:&mut Work)
    ->Result<Cut,Gf2Error>
{
    let n=factors.len();
    let original:Vec<_>=(0..n).collect();
    let mut best=cut(width,factors,&original,n/2,false,work)?;
    for at in [(n/4).max(1),(n-n/4).min(n-1)]{
        if at==n/2{continue;}
        let next=cut(width,factors,&original,at,false,work)?;
        if next.score<best.score{best=next;}
    }
    // A coordinate-local ordering is inexpensive and may expose
    // a cut concealed by the caller's factor ordering.
    let mut ordered=original.clone();
    ordered.sort_by_key(|&i|factors[i].forms.iter().copied().fold(0u128,|a,b|a|b));
    for at in [(n/4).max(1),n/2,(n-n/4).min(n-1)]{
        if ordered!=original{consider(width,factors,&ordered,at,&mut best,work)?;}
    }
    // Rank-greedy agglomeration. A candidate is preferred when more of
    // its row span is already in the prefix span. Charge every probe,
    // including incomplete orders. Bound quadratic search to 64 factors.
    if n<=64 && work.telemetry.extra_checks<work.options.extra_cut_checks{
        let mut prefix=vec![0usize];
        let mut remaining:Vec<_>=(1..n).collect();
        let mut basis=BinaryBasis::from_rows(width,&factors[0].forms)?;
        while !remaining.is_empty(){
            let mut choice=None;
            let mut exhausted=false;
            for (position,&i) in remaining.iter().enumerate(){
                if !work.extra(){exhausted=true;break;}
                let mut joined=basis.clone();
                let before=joined.rank();
                for &row in &factors[i].forms{joined.insert(row)?;}
                let added=joined.rank()-before;
                let overlap=factors[i].forms.len()-added;
                let score=(overlap,std::cmp::Reverse(added),std::cmp::Reverse(i));
                if choice.as_ref().map_or(true,|(_,old)|score>*old){
                    choice=Some((position,score));
                }
            }
            if exhausted{prefix.extend_from_slice(&remaining);break;}
            let (position,_)=choice.ok_or(Gf2Error::NonIntegral)?;
            let i=remaining.remove(position);
            for &row in &factors[i].forms{basis.insert(row)?;}
            prefix.push(i);
        }
        if prefix.len()!=n{return Err(Gf2Error::NonIntegral);}
        for at in [(n/4).max(1),n/2,(n-n/4).min(n-1)]{
            consider(width,factors,&prefix,at,&mut best,work)?;
        }
    }
    // Bounded swap refinement across the best cut. Recompute the actual
    // algebraic interface for every trial, never just graph adjacency.
    let mut trial=best.left.clone();
    let at=trial.len();
    trial.extend_from_slice(&best.right);
    for a in 0..at.min(8){for b in at..(at+8).min(n){
        if work.telemetry.extra_checks>=work.options.extra_cut_checks{break;}
        trial.swap(a,b);
        consider(width,factors,&trial,at,&mut best,work)?;
        trial.swap(a,b);
    }}
    if best.extra{work.telemetry.improved_cuts=work.telemetry.improved_cuts.saturating_add(1);}
    Ok(best)
}

fn eval_active(width:usize,factors:&[ReducedBinaryWeight],work:&mut Work,depth:usize)
    ->Result<u128,Gf2Error>
{
    match factors.len(){
        0=>return scale(1,width),
        1=>{
            let f=&factors[0];
            let sum=f.weights.iter().try_fold(0u128,|a,&b|
                a.checked_add(b).ok_or(Gf2Error::Overflow))?;
            return scale(sum,width-f.forms.len());
        }
        _=>{}
    }
    let blocks:Vec<_>=factors.iter().map(|f|BinaryWeight{forms:&f.forms,weights:&f.weights}).collect();
    let groups=super::independent_blocks(width,&blocks)?;
    if groups.len()>1{
        work.telemetry.independent_splits=work.telemetry.independent_splits.saturating_add(1);
        work.interface(0)?;
        let mut values=Vec::with_capacity(groups.len());
        let mut total_rank=0usize;
        for g in groups{
            let local:Vec<_>=g.factors.iter().map(|&i|factors[i].clone()).collect();
            let (rank,local)=quotient(width,&local)?;
            if rank!=g.rank{return Err(Gf2Error::NonIntegral);}
            total_rank=total_rank.checked_add(rank).ok_or(Gf2Error::Overflow)?;
            let value=eval(rank,&local,work,depth+1)?;
            if value==0{return Ok(0);}
            values.push(value);
        }
        if total_rank!=width{return Err(Gf2Error::NonIntegral);}
        return values.into_iter().try_fold(1u128,|a,b|
            a.checked_mul(b).ok_or(Gf2Error::Overflow));
    }
    let best=choose_cut(width,factors,work)?;
    let union=best.l.len()+best.r.len()-best.shared.len();
    if union!=width{return Err(Gf2Error::NonIntegral);}
    let left_factors:Vec<_>=best.left.iter().map(|&i|factors[i].clone()).collect();
    let right_factors:Vec<_>=best.right.iter().map(|&i|factors[i].clone()).collect();
    let states=work.interface(best.shared.len())?;
    let left=side(&left_factors,&best.l,&best.shared)?;
    let right=side(&right_factors,&best.r,&best.shared)?;
    let mut sum=0u128;
    for w in 0..states{
        let (d,a)=condition(&left,w);
        let av=eval(d,&a,work,depth+1)?;
        if av==0{continue;}
        let (d,b)=condition(&right,w);
        let bv=eval(d,&b,work,depth+1)?;
        sum=sum.checked_add(av.checked_mul(bv).ok_or(Gf2Error::Overflow)?)
            .ok_or(Gf2Error::Overflow)?;
    }
    Ok(sum)
}

fn eval(width:usize,factors:&[ReducedBinaryWeight],work:&mut Work,depth:usize)->Result<u128,Gf2Error>{
    if depth>256{return Err(Gf2Error::StateBudget);}
    // Every visit, including a cache hit, consumes a node allowance.
    work.node()?;
    let blocks:Vec<_>=factors.iter().map(|f|BinaryWeight{forms:&f.forms,weights:&f.weights}).collect();
    let reduced=reduce_support(width,&blocks)?;
    if reduced.constant==0{return Ok(0);}
    let (rank,active)=quotient(width,&reduced.factors)?;
    let key=work.key(rank,&active);
    let cached=key.as_ref().and_then(|(k,_)|work.memo.get(k).copied());
    let value=if let Some(value)=cached{
        work.telemetry.memo_hits=work.telemetry.memo_hits.saturating_add(1);
        value
    }else{
        let value=eval_active(rank,&active,work,depth)?;
        if let Some((key,words))=key{work.remember(key,words,value);}
        value
    };
    scale(value.checked_mul(reduced.constant).ok_or(Gf2Error::Overflow)?,width-rank)
}

/// Recursive contraction with explicit planning and memo allowances.
/// Every split and support restriction is recertified on its current
/// quotient. A cache entry contains an exact reduced count, never an
/// approximate estimate. Free multiplicities are restored at its caller.
pub fn contract_recursive_planned(width:usize,factors:&[BinaryWeight<'_>],
    budget:RecursiveBudget,options:RecursiveOptions)->Result<PlannedContraction,Gf2Error>
{
    validate(width,&[])?;
    let factors:Vec<_>=factors.iter().map(|f|ReducedBinaryWeight{
        forms:f.forms.to_vec(),weights:f.weights.to_vec(),
    }).collect();
    let mut work=Work{budget,options,telemetry:RecursiveTelemetry::default(),
        memo:BTreeMap::new(),nodes:0,interfaces:0,maximum_rank:0};
    let value=eval(width,&factors,&mut work,0)?;
    Ok(PlannedContraction{result:RecursiveContraction{value,nodes:work.nodes,
        interface_states:work.interfaces,maximum_interface_rank:work.maximum_rank},
        telemetry:work.telemetry})
}

/// Existing hybrid entry point: use bounded planning and memoization by
/// default. No public budget or return type changes are required.
pub fn contract_recursive(width:usize,factors:&[BinaryWeight<'_>],budget:RecursiveBudget)
    ->Result<RecursiveContraction,Gf2Error>
{
    let options=RecursiveOptions{
        extra_cut_checks:budget.nodes.saturating_mul(16).min(65_536),
        memo_entries:budget.nodes.min(1024),memo_words:65_536,
    };
    Ok(contract_recursive_planned(width,factors,budget,options)?.result)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn budget()->RecursiveBudget { RecursiveBudget {nodes:4096,interfaces:4096} }

    #[test]
    fn intersection_is_intrinsic_and_has_certified_rank() {
        assert_eq!(intersection_basis(4,&[1,2],&[3,4]).unwrap(),vec![3]);
        assert!(intersection_basis(3,&[3],&[5]).unwrap().is_empty());
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    let s=intersection_basis(3,&[a,b],&[c]).unwrap();
                    assert_eq!(s.len(),super::super::interface_dimension(3,&[a,b],&[c]).unwrap());
                }
            }
        }
    }

    #[test]
    fn recursive_weighted_maps_match_direct_sums() {
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    let factors=[BinaryWeight{forms:&[a,b],weights:&[1,0,2,4]},
                        BinaryWeight{forms:&[b,c],weights:&[3,1,0,2]},
                        BinaryWeight{forms:&[c],weights:&[1,5]}];
                    let expected:u128=(0..8).map(|z| factors.iter()
                        .map(|f| f.weights[super::super::parity_index(f.forms,z)])
                        .product::<u128>()).sum();
                    assert_eq!(contract_recursive(3,&factors,budget()).unwrap().value,expected);
                }
            }
        }
    }

    #[test]
    fn long_chain_has_one_dimensional_balanced_interfaces() {
        let forms:Vec<_>=(0..31).map(|i| [1u128<<i,1u128<<(i+1)]).collect();
        let factors:Vec<_>=forms.iter().map(|f| BinaryWeight{forms:f,weights:&[1,0,0,1]}).collect();
        let result=contract_recursive(32,&factors,budget()).unwrap();
        assert_eq!(result.value,2);
        // Equalities reduce to unary parity factors; their row spaces
        // are independent, so the exact separator may even be zero.
        assert!(result.maximum_interface_rank<=1);
    }

    #[test]
    fn dependent_shared_forms_and_offsets() {
        let factors=[BinaryWeight{forms:&[1,2],weights:&[0,2,3,4]},
            BinaryWeight{forms:&[3,4],weights:&[1,0,5,6]}];
        let result=contract_recursive(4,&factors,budget()).unwrap();
        assert_eq!(result.maximum_interface_rank,1);
        assert_eq!(result.value,(0..16).map(|z| factors.iter()
            .map(|f| f.weights[super::super::parity_index(f.forms,z)])
            .product::<u128>()).sum::<u128>());
        assert_eq!(contract_recursive(4,&factors,RecursiveBudget{nodes:1,interfaces:2}),
            Err(Gf2Error::StateBudget));
    }

    #[test]
    fn interleaved_chain_finds_better_algebraic_cut(){
        let forms:Vec<_>=[0usize,2,4,1,3,5].iter().map(|&i|[1u128<<i,1u128<<(i+1)]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|BinaryWeight{forms:f,weights:&[1,2,3,5]}).collect();
        let result=contract_recursive_planned(7,&blocks,budget(),
            RecursiveOptions{extra_cut_checks:4096,memo_entries:128,memo_words:8192}).unwrap();
        let expected=(0..128).map(|z|blocks.iter().map(|f|
            f.weights[super::super::parity_index(f.forms,z)]).product::<u128>()).sum::<u128>();
        assert_eq!(result.result.value,expected);
        assert!(result.telemetry.improved_cuts>0);
        assert!(result.result.maximum_interface_rank<=1);
    }

    #[test]
    fn independent_components_share_rank_quotient_memo(){
        let forms:Vec<_>=(0..32).map(|i|[1u128<<i]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|BinaryWeight{forms:f,weights:&[1,1+1]}).collect();
        let r=contract_recursive_planned(36,&blocks,budget(),
            RecursiveOptions{extra_cut_checks:0,memo_entries:16,memo_words:128}).unwrap();
        assert_eq!(r.result.value,3u128.pow(32)*16);
        assert_eq!(r.telemetry.independent_splits,1);
        assert_eq!(r.telemetry.memo_hits,31);
        assert_eq!(r.result.maximum_interface_rank,0);
        let no_cache=contract_recursive_planned(36,&blocks,budget(),
            RecursiveOptions{extra_cut_checks:0,memo_entries:0,memo_words:0}).unwrap();
        assert_eq!(r.result.value,no_cache.result.value);
        assert_eq!(no_cache.telemetry.memo_hits,0);
    }

    #[test]
    fn ordered_row_quotient_preserves_dependencies(){
        let a=vec![ReducedBinaryWeight{forms:vec![1,2],weights:vec![1,2,3,4]},
            ReducedBinaryWeight{forms:vec![3],weights:vec![2,1]}];
        let b=vec![ReducedBinaryWeight{forms:vec![9,12],weights:vec![1,2,3,4]},
            ReducedBinaryWeight{forms:vec![5],weights:vec![2,1]}];
        assert_eq!(quotient(2,&a).unwrap(),quotient(4,&b).unwrap());
    }

    #[test]
    fn all_shared_budgets_are_respected(){
        let blocks=[BinaryWeight{forms:&[1,2],weights:&[1,2,3,5]},
            BinaryWeight{forms:&[2,4],weights:&[1,2,3,5]}];
        let options=RecursiveOptions{extra_cut_checks:1,memo_entries:1,memo_words:16};
        let r=contract_recursive_planned(3,&blocks,budget(),options).unwrap();
        assert!(r.telemetry.extra_checks<=1);
        assert!(r.telemetry.memo_entries<=1);
        assert!(r.telemetry.memo_words<=16);
        assert_eq!(contract_recursive_planned(3,&blocks,RecursiveBudget{nodes:1,interfaces:2},options),
            Err(Gf2Error::StateBudget));
    }

    #[test]
    fn affine_port_certificate_reuses_geometry_for_all_shared_assignments(){
        let f=ReducedBinaryWeight{forms:vec![1,2,4],weights:(0..8).collect()};
        let prepared=side(&[f.clone()],&[1,2,4],&[3,6]).unwrap();
        assert_eq!(prepared.width,1);
        for w in 0..4{
            let (d,conditioned)=condition(&prepared,w);
            let actual=(0..1u128<<d).map(|z|
                conditioned[0].weights[super::super::parity_index(&conditioned[0].forms,z)])
                .collect::<Vec<_>>();
            let expected=(0..8u128).filter(|&z|
                super::super::parity_index(&[3,6],z)==w).map(|z|f.weights[z as usize]).collect::<Vec<_>>();
            let mut actual=actual;let mut expected=expected;
            actual.sort();expected.sort();
            assert_eq!(actual,expected);
        }
    }
}
