//! Rank-decreasing disjoint branching for affine defect covers (T272.2).
//! The Fibonacci bound applies only to residual defects of codimension two.
use super::{BinaryBasis, BinaryWeight, Gf2Error, reduce_support, scale};
use super::mobius::{AffineSpace, reduce_cover};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BranchBudget {
    pub nodes: usize,
    pub intersections: usize,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct BranchStats {
    pub nodes: usize,
    pub leaves: usize,
    pub intersections: usize,
    pub forced_equations: usize,
    pub residual_rank: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RankBranchContraction {
    pub value: u128,
    pub stats: BranchStats,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RankBranchDecision {
    pub witness: Option<u128>,
    pub stats: BranchStats,
}

struct Work {
    budget: BranchBudget,
    stats: BranchStats,
}

struct Answer {
    count: u128,
    witness: Option<u128>,
}

impl Work {
    fn new(budget: BranchBudget) -> Self {
        Self { budget, stats: BranchStats::default() }
    }

    fn enter(&mut self) -> Result<(), Gf2Error> {
        if self.stats.nodes >= self.budget.nodes {
            return Err(Gf2Error::StateBudget);
        }
        self.stats.nodes += 1;
        Ok(())
    }

    fn leaf(&mut self) {
        self.stats.leaves += 1;
    }
}

fn witness(space: &AffineSpace) -> u128 {
    // All nonpivot coordinates zero in canonical reduced row form.
    space.equations().iter().fold(0u128, |point, &(row, rhs)| {
        if rhs { point | (1u128 << (127-row.leading_zeros())) }
        else { point }
    })
}

/// Dimension of the residual row span modulo equations already imposed.
/// This quotient is the rank measure, not the ambient number of variables.
fn residual_rank(base: &AffineSpace, defects: &[AffineSpace]) -> Result<usize, Gf2Error> {
    let rows: Vec<_> = base.equations().iter().map(|&(row,_)| row).collect();
    let mut basis = BinaryBasis::from_rows(base.width(), &rows)?;
    for defect in defects {
        for &(row,_) in defect.equations() { basis.insert(row)?; }
    }
    Ok(basis.rank()-base.rank())
}

fn independent_pins(base: &AffineSpace, defect: &AffineSpace)
    -> Result<[(u128,bool);2], Gf2Error>
{
    let rows: Vec<_> = base.equations().iter().map(|&(row,_)| row).collect();
    let mut basis = BinaryBasis::from_rows(base.width(), &rows)?;
    let mut pins = Vec::new();
    for &(row,rhs) in defect.equations() {
        if basis.insert(row)? { pins.push((row,rhs)); }
    }
    if pins.len()!=2 { return Err(Gf2Error::NonIntegral); }
    Ok([pins[0],pins[1]])
}

fn restrict(base: &AffineSpace, pins: &[(u128,bool)])
    -> Result<AffineSpace,Gf2Error>
{
    let mut equations = base.equations().to_vec();
    equations.extend_from_slice(pins);
    AffineSpace::from_equations(base.width(), &equations)?
        .ok_or(Gf2Error::NonIntegral)
}

/// None denotes a valid but unsupported residual codimension, never UNSAT.
/// Node and cover-intersection allowances are global across both branches.
/// Per-node rank computations and restriction construction are polynomial
/// overhead, not included in the intersection counter.
fn visit(base: &AffineSpace, defects: &[AffineSpace], rank_cap: Option<usize>,
    decision_only: bool, work: &mut Work) -> Result<Option<Answer>,Gf2Error>
{
    work.enter()?;
    let remaining = work.budget.intersections-work.stats.intersections;
    let reduced = reduce_cover(base,defects,remaining)?;
    work.stats.intersections += reduced.intersections;
    work.stats.forced_equations = work.stats.forced_equations
        .checked_add(reduced.forced_equations).ok_or(Gf2Error::Overflow)?;

    let Some(base) = reduced.base else {
        work.leaf();
        return Ok(Some(Answer{count:0,witness:None}));
    };
    let defects = reduced.residual;
    let rho = residual_rank(&base,&defects)?;
    if let Some(cap) = rank_cap {
        if rho > cap { return Err(Gf2Error::NonIntegral); }
    } else {
        work.stats.residual_rank = rho;
    }
    if defects.is_empty() {
        work.leaf();
        return Ok(Some(Answer{
            count:if decision_only {1} else {scale(1,base.dimension())?},
            witness:Some(witness(&base)),
        }));
    }
    if defects.iter().any(|d| d.rank()-base.rank()!=2) {
        return Ok(None);
    }
    if rho<2 { return Err(Gf2Error::NonIntegral); }

    let [(a,alpha),(b,beta)] = independent_pins(&base,&defects[0])?;
    // Complement of a forbidden pair (a=alpha,b=beta):
    // (a!=alpha) OR (a=alpha,b!=beta), a disjoint partition.
    let first = restrict(&base,&[(a,!alpha)])?;
    let second = restrict(&base,&[(a,alpha),(b,!beta)])?;
    let rest = &defects[1..];
    let Some(left) = visit(&first,rest,Some(rho-1),decision_only,work)?
        else { return Ok(None); };
    if decision_only && left.witness.is_some() { return Ok(Some(left)); }
    let Some(right) = visit(&second,rest,Some(rho-2),decision_only,work)?
        else { return Ok(None); };
    if decision_only { return Ok(Some(right)); }
    Ok(Some(Answer {
        count:left.count.checked_add(right.count).ok_or(Gf2Error::Overflow)?,
        witness:left.witness.or(right.witness),
    }))
}

/// Exact weighted-independent cover count. None means the residual cover
/// is outside the T272.2 codimension-two class after propagation.
pub fn count_cover(base:&AffineSpace, forbidden:&[AffineSpace], budget:BranchBudget)
    -> Result<Option<RankBranchContraction>,Gf2Error>
{
    let mut work=Work::new(budget);
    Ok(visit(base,forbidden,None,false,&mut work)?.map(|a|
        RankBranchContraction{value:a.count,stats:work.stats}))
}

/// Decision and witness search do not require representing the model count.
/// The witness, if present, satisfies the original affine cover complement.
pub fn decide_cover(base:&AffineSpace, forbidden:&[AffineSpace], budget:BranchBudget)
    -> Result<Option<RankBranchDecision>,Gf2Error>
{
    let mut work=Work::new(budget);
    let result=visit(base,forbidden,None,true,&mut work)?;
    if let Some(a)=&result {
        if let Some(x)=a.witness {
            if !base.contains(x)? { return Err(Gf2Error::NonIntegral); }
            for defect in forbidden {
                if defect.contains(x)? { return Err(Gf2Error::NonIntegral); }
            }
        }
    }
    Ok(result.map(|a| RankBranchDecision{witness:a.witness,stats:work.stats}))
}

/// Admission for zero/one local tables, with a possible constant multiplier.
/// General weighted tables decline; a zero value is never returned on budget
/// exhaustion or unsupported residual codimension.
pub fn contract_rank_branch(width:usize, factors:&[BinaryWeight<'_>], budget:BranchBudget)
    -> Result<Option<RankBranchContraction>,Gf2Error>
{
    let reduced=reduce_support(width,factors)?;
    if reduced.constant==0 {
        return Ok(Some(RankBranchContraction{value:0,stats:BranchStats::default()}));
    }
    let mut forbidden=Vec::new();
    for f in &reduced.factors {
        if f.weights.iter().any(|&v| v>1) { return Ok(None); }
        for (u,&weight) in f.weights.iter().enumerate() {
            if weight!=0 { continue; }
            let rows:Vec<_>=f.forms.iter().enumerate().map(|(i,&r)|
                (r,u>>i&1!=0)).collect();
            if let Some(space)=AffineSpace::from_equations(width,&rows)? {
                forbidden.push(space);
            }
        }
    }
    let Some(mut result)=count_cover(&AffineSpace::full(width)?,&forbidden,budget)?
        else { return Ok(None); };
    result.value=result.value.checked_mul(reduced.constant).ok_or(Gf2Error::Overflow)?;
    Ok(Some(result))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn space(width:usize, rows:&[(u128,bool)])->AffineSpace {
        AffineSpace::from_equations(width,rows).unwrap().unwrap()
    }
    fn budget()->BranchBudget {BranchBudget{nodes:4096,intersections:65536}}
    fn fib(n:usize)->usize {
        let (mut a,mut b)=(0usize,1usize);
        for _ in 0..n { (a,b)=(b,a+b); }
        a
    }

    #[test]
    fn disjoint_fibonacci_branching_counts_and_lifts_witness() {
        let base=space(3,&[]);
        let defects=[space(3,&[(1,true),(2,true)]),
            space(3,&[(2,true),(4,true)]),space(3,&[(1,true),(4,true)])];
        let count=count_cover(&base,&defects,budget()).unwrap().unwrap();
        assert_eq!(count.value,4);
        assert_eq!(count.stats.residual_rank,3);
        assert!(count.stats.leaves<=fib(4));
        let decision=decide_cover(&base,&defects,budget()).unwrap().unwrap();
        assert!(decision.witness.is_some());
        assert!(defects.iter().all(|d| !d.contains(decision.witness.unwrap()).unwrap()));
    }

    #[test]
    fn rank_bound_uses_affine_quotient_not_ambient_width() {
        let base=space(100,&[(1,false),(2,true)]);
        let defects=[space(100,&[(4,true),(8,true)])];
        let result=count_cover(&base,&defects,budget()).unwrap().unwrap();
        assert_eq!(result.stats.residual_rank,2);
        assert_eq!(result.value,3u128<<96);
        assert_eq!(result.stats.leaves,2);
    }

    #[test]
    fn decision_is_independent_of_count_representation() {
        let base=space(128,&[]);
        assert_eq!(count_cover(&base,&[],budget()),Err(Gf2Error::Overflow));
        assert_eq!(decide_cover(&base,&[],budget()).unwrap().unwrap().witness,Some(0));
    }

    #[test]
    fn unsupported_and_budget_are_distinct_from_unsatisfiable() {
        let base=space(3,&[]);
        let triple=space(3,&[(1,true),(2,true),(4,true)]);
        assert_eq!(count_cover(&base,&[triple],budget()),Ok(None));
        let defect=space(3,&[(1,true),(2,true)]);
        assert_eq!(count_cover(&base,&[defect],
            BranchBudget{nodes:1,intersections:100}),Err(Gf2Error::StateBudget));
        let defects:Vec<_>=(0..4).map(|u| space(3,&[(1,u&1!=0),(2,u&2!=0)])).collect();
        assert_eq!(count_cover(&base,&defects,budget()).unwrap().unwrap().value,0);
        assert_eq!(decide_cover(&base,&defects,budget()).unwrap().unwrap().witness,None);
    }

    #[test]
    fn exhaustive_small_paired_defects_and_rank_bound() {
        let base=space(3,&[]);
        let mut defects=Vec::new();
        for a in 1..8 {
            for b in 1..8 {
                if a==b {continue;}
                for rhs in 0..4 {
                    defects.push(space(3,&[(a,rhs&1!=0),(b,rhs&2!=0)]));
                }
            }
        }
        defects.sort();
        defects.dedup();
        for a in &defects {
            for b in &defects {
                let pair=[a.clone(),b.clone()];
                let expected=(0..8).filter(|&z|
                    pair.iter().all(|d| !d.contains(z).unwrap())).count() as u128;
                let result=count_cover(&base,&pair,budget()).unwrap().unwrap();
                assert_eq!(result.value,expected);
                assert!(result.stats.leaves<=fib(result.stats.residual_rank+1));
                let decision=decide_cover(&base,&pair,budget()).unwrap().unwrap();
                assert_eq!(decision.witness.is_some(),expected!=0);
            }
        }
    }

    #[test]
    fn indicator_admission_and_constant_multiplier() {
        let factors=[BinaryWeight{forms:&[1,2],weights:&[1,1,1,0]},
            BinaryWeight{forms:&[2,4],weights:&[1,1,1,0]},
            BinaryWeight{forms:&[4],weights:&[3,3]}];
        let result=contract_rank_branch(3,&factors,budget()).unwrap().unwrap();
        assert_eq!(result.value,15);
        let weighted=[BinaryWeight{forms:&[1],weights:&[1,2]}];
        assert_eq!(contract_rank_branch(1,&weighted,budget()),Ok(None));
    }
}
