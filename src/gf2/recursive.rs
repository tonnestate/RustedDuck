//! Recursive exact contraction across algebraic interfaces (T271.4/T272).
//! Factor scopes are split by row-space intersection, not coordinate names.
use super::{BinaryBasis, BinaryWeight, Gf2Error, ReducedBinaryWeight,
    reduce_support, scale, validate, state_count};
use super::mobius::AffineSpace;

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

struct Work {
    budget: RecursiveBudget,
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

fn row_basis(width: usize, factors: &[ReducedBinaryWeight]) -> Result<Vec<u128>,Gf2Error> {
    let mut basis = BinaryBasis::new(width)?;
    for factor in factors {
        for &row in &factor.forms { basis.insert(row)?; }
    }
    Ok(basis.vectors())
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

struct Side {
    width:usize,
    factors:Vec<ReducedBinaryWeight>,
    interface:Vec<u128>,
}

fn side(factors:&[ReducedBinaryWeight], basis:&[u128], shared:&[u128]) -> Result<Side,Gf2Error> {
    let mut local = Vec::with_capacity(factors.len());
    for factor in factors {
        let forms = factor.forms.iter().map(|&r| coordinates(r,basis))
            .collect::<Result<Vec<_>,_>>()?;
        local.push(ReducedBinaryWeight {forms, weights:factor.weights.clone()});
    }
    let interface = shared.iter().map(|&r| coordinates(r,basis))
        .collect::<Result<Vec<_>,_>>()?;
    Ok(Side { width:basis.len(), factors:local, interface })
}

fn affine_coordinates(space:&AffineSpace) -> (u128,Vec<u128>) {
    let mut pivots = 0;
    let mut offset = 0;
    for &(row,rhs) in space.equations() {
        let bit = 1u128<<(127-row.leading_zeros());
        pivots |= bit;
        if rhs { offset |= bit; }
    }
    let mut free = Vec::new();
    for i in 0..space.width() {
        let bit = 1u128<<i;
        if pivots & bit != 0 { continue; }
        let mut vector = bit;
        for &(row,_) in space.equations() {
            if row & bit != 0 { vector |= 1u128<<(127-row.leading_zeros()); }
        }
        free.push(vector);
    }
    (offset,free)
}

/// Restrict one side to a shared interface assignment. Substitution
/// preserves local table weights, including their affine offsets.
fn condition(side:&Side, assignment:usize) -> Result<(usize,Vec<ReducedBinaryWeight>),Gf2Error> {
    let equations:Vec<_> = side.interface.iter().enumerate()
        .map(|(i,&r)| (r, assignment>>i & 1 != 0)).collect();
    let space = AffineSpace::from_equations(side.width,&equations)?
        .ok_or(Gf2Error::NonIntegral)?;
    let (offset,basis) = affine_coordinates(&space);
    let mut factors = Vec::with_capacity(side.factors.len());
    for factor in &side.factors {
        let shift = super::parity_index(&factor.forms,offset);
        let forms = factor.forms.iter().map(|&r| {
            basis.iter().enumerate().fold(0u128,|m,(i,&v)| {
                if (r&v).count_ones() & 1 != 0 {m | (1u128<<i)} else {m}
            })
        }).collect();
        let weights = (0..factor.weights.len()).map(|i| factor.weights[i^shift]).collect();
        factors.push(ReducedBinaryWeight {forms,weights});
    }
    Ok((basis.len(),factors))
}

fn eval(width:usize, factors:&[ReducedBinaryWeight], work:&mut Work) -> Result<u128,Gf2Error> {
    work.node()?;
    let borrowed:Vec<_> = factors.iter().map(|f|
        BinaryWeight { forms:&f.forms,weights:&f.weights }).collect();
    let reduced = reduce_support(width,&borrowed)?;
    if reduced.constant == 0 { return Ok(0); }
    let factors = &reduced.factors;
    let value = match factors.len() {
        0 => scale(1,width)?,
        1 => {
            let f = &factors[0];
            let sum = f.weights.iter().try_fold(0u128,|a,&b| a.checked_add(b)
                .ok_or(Gf2Error::Overflow))?;
            scale(sum,width-f.forms.len())?
        }
        n => {
            // Compare a bounded set of balanced cuts, prioritizing their
            // exact algebraic separator dimension. Not an optimal tree claim.
            let mut candidates = vec![(n/4).max(1), n/2, (n-n/4).min(n-1)];
            candidates.sort_unstable();
            candidates.dedup();
            let mut best:Option<(usize,Vec<u128>,Vec<u128>,Vec<u128>)> = None;
            for cut in candidates {
                let l = row_basis(width,&factors[..cut])?;
                let r = row_basis(width,&factors[cut..])?;
                let shared = intersection_basis(width,&l,&r)?;
                if best.as_ref().map_or(true,|b| shared.len()<b.3.len()
                    || (shared.len()==b.3.len() && cut.abs_diff(n/2)<b.0.abs_diff(n/2))) {
                    best = Some((cut,l,r,shared));
                }
            }
            let (cut,l,r,shared) = best.ok_or(Gf2Error::NonIntegral)?;
            let union = l.len()+r.len()-shared.len();
            if union > width { return Err(Gf2Error::NonIntegral); }
            let left = side(&factors[..cut],&l,&shared)?;
            let right = side(&factors[cut..],&r,&shared)?;
            let states = work.interface(shared.len())?;
            let mut sum = 0u128;
            for w in 0..states {
                let (d,a) = condition(&left,w)?;
                let av = eval(d,&a,work)?;
                if av == 0 { continue; }
                let (d,b) = condition(&right,w)?;
                let bv = eval(d,&b,work)?;
                sum = sum.checked_add(av.checked_mul(bv).ok_or(Gf2Error::Overflow)?)
                    .ok_or(Gf2Error::Overflow)?;
            }
            // Each compatible pair of side assignments has 2^(width-union)
            // preimages in the original coordinates.
            scale(sum,width-union)?
        }
    };
    value.checked_mul(reduced.constant).ok_or(Gf2Error::Overflow)
}

/// Recursively contract an exact weighted binary factor expression.
/// Node and interface budgets are shared throughout the recursion.
/// No table containing all original input assignments is materialized.
pub fn contract_recursive(width:usize, factors:&[BinaryWeight<'_>], budget:RecursiveBudget)
    -> Result<RecursiveContraction,Gf2Error>
{
    validate(width,&[])?;
    let factors:Vec<_> = factors.iter().map(|f| ReducedBinaryWeight {
        forms:f.forms.to_vec(),weights:f.weights.to_vec(),
    }).collect();
    let mut work = Work {budget,nodes:0,interfaces:0,maximum_rank:0};
    let value = eval(width,&factors,&mut work)?;
    Ok(RecursiveContraction { value, nodes:work.nodes, interface_states:work.interfaces,
        maximum_interface_rank:work.maximum_rank })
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
}
