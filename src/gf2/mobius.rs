//! Canonical affine intersection algebra over GF(2).
//! PNP-001 T269.5: aggregate inclusion-exclusion terms by their actual
//! intersection, not merely by their generating subsets.
//! This is an exact weighted computation path, not a general P=NP claim.

use super::{mask, validate, reduce_support, BinaryWeight, Gf2Error};
use std::collections::{BTreeMap, BTreeSet};

/// A nonempty affine space, represented by a canonical reduced row system.
/// Equations use a bit-packed linear form and a Boolean right-hand side.
/// Empty spaces are represented separately by None.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct AffineSpace {
    width: usize,
    rows: Vec<(u128, bool)>,
}

impl AffineSpace {
    pub fn full(width: usize) -> Result<Self, Gf2Error> {
        validate(width, &[])?;
        Ok(Self { width, rows: Vec::new() })
    }

    pub fn from_equations(width: usize, equations: &[(u128, bool)])
        -> Result<Option<Self>, Gf2Error>
    {
        let mut space = Self::full(width)?;
        // Validate the entire input before returning an inconsistency.
        if equations.iter().any(|&(r, _)| r & !mask(width) != 0) {
            return Err(Gf2Error::InvalidShape);
        }
        for &(row, rhs) in equations {
            if !space.insert(row, rhs) { return Ok(None); }
        }
        Ok(Some(space))
    }

    pub fn width(&self) -> usize { self.width }
    pub fn rank(&self) -> usize { self.rows.len() }
    pub fn dimension(&self) -> usize { self.width - self.rank() }
    pub fn equations(&self) -> &[(u128, bool)] { &self.rows }

    pub fn contains(&self, point: u128) -> Result<bool, Gf2Error> {
        validate(self.width, &[point])?;
        Ok(self.rows.iter().all(|&(row, rhs)|
            ((row & point).count_ones() & 1 != 0) == rhs))
    }

    /// Reduce against ALL existing pivots, then clear the new pivot from
    /// existing rows. This gives a unique RREF, independent of insertion order.
    /// The caller validates row width. A contradictory row changes nothing.
    fn insert(&mut self, mut row: u128, mut rhs: bool) -> bool {
        for &(old, value) in &self.rows {
            let pivot = 1u128 << (127 - old.leading_zeros());
            if row & pivot != 0 { row ^= old; rhs ^= value; }
        }
        if row == 0 { return !rhs; }
        let pivot = 1u128 << (127 - row.leading_zeros());
        for (old, value) in &mut self.rows {
            if *old & pivot != 0 { *old ^= row; *value ^= rhs; }
        }
        let i = self.rows.partition_point(|&(old, _)| old.leading_zeros() < row.leading_zeros());
        self.rows.insert(i, (row, rhs));
        true
    }

    pub fn intersect(&self, other: &Self) -> Result<Option<Self>, Gf2Error> {
        if self.width != other.width { return Err(Gf2Error::InvalidShape); }
        let (larger, smaller) = if self.rank() >= other.rank() {
            (self, other)
        } else { (other, self) };
        let mut result = larger.clone();
        for &(row, rhs) in &smaller.rows {
            if !result.insert(row, rhs) { return Ok(None); }
        }
        Ok(Some(result))
    }
}

/// Each attempted affine intersection consumes one work unit, including
/// inconsistent intersections and coefficients that subsequently cancel.
/// The support cap also covers transient entries in the next accumulator.
/// These are operation/entry budgets, not a wall-clock or byte budget.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MobiusBudget {
    pub intersections: usize,
    pub terms: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MobiusContraction {
    pub value: u128,
    pub intersections: usize,
    pub peak_terms: usize,
    pub final_terms: usize,
}

type Terms = BTreeMap<AffineSpace, i128>;

struct Accumulator {
    terms: Terms,
    budget: MobiusBudget,
    intersections: usize,
    peak: usize,
}

fn add_term(terms: &mut Terms, space: AffineSpace, coefficient: i128,
    cap: usize, peak: &mut usize) -> Result<(), Gf2Error>
{
    if coefficient == 0 { return Ok(()); }
    let old = terms.get(&space).copied();
    let next = old.unwrap_or(0).checked_add(coefficient).ok_or(Gf2Error::Overflow)?;
    if next == 0 { terms.remove(&space); }
    else {
        if old.is_none() && terms.len() >= cap { return Err(Gf2Error::StateBudget); }
        terms.insert(space, next);
        *peak = (*peak).max(terms.len());
    }
    Ok(())
}

impl Accumulator {
    fn new(base: AffineSpace, budget: MobiusBudget) -> Result<Self, Gf2Error> {
        if budget.terms == 0 { return Err(Gf2Error::StateBudget); }
        let mut terms = Terms::new();
        terms.insert(base, 1);
        Ok(Self { terms, budget, intersections: 0, peak: 1 })
    }

    fn charge(&mut self) -> Result<(), Gf2Error> {
        if self.intersections >= self.budget.intersections {
            return Err(Gf2Error::StateBudget);
        }
        self.intersections += 1;
        Ok(())
    }

    /// Pointwise multiplication of signed affine indicators.
    /// The identity 1_A 1_B = 1_(A intersect B) supplies the composition law.
    fn multiply(&mut self, factor: &[(AffineSpace, i128)]) -> Result<(), Gf2Error> {
        let mut next = Terms::new();
        // Keep the old map intact until the new map is complete.
        for (space, coefficient) in std::mem::take(&mut self.terms) {
            for (other, weight) in factor {
                if *weight == 0 { continue; }
                self.charge()?;
                if let Some(intersection) = space.intersect(other)? {
                    let product = coefficient.checked_mul(*weight).ok_or(Gf2Error::Overflow)?;
                    add_term(&mut next, intersection, product, self.budget.terms, &mut self.peak)?;
                }
            }
        }
        self.terms = next;
        Ok(())
    }

    fn finish(self, constant: u128) -> Result<MobiusContraction, Gf2Error> {
        let value = sum_terms(&self.terms)?.checked_mul(constant).ok_or(Gf2Error::Overflow)?;
        Ok(MobiusContraction {
            value, intersections: self.intersections, peak_terms: self.peak,
            final_terms: self.terms.len(),
        })
    }
}

/// Sum c_A * 2^dim(A) without first materializing those powers in i128.
/// Signed binary carries allow cancellation even when individual terms
/// have cardinality 2^128. Coefficient/carry overflow declines explicitly.
fn sum_terms(terms: &Terms) -> Result<u128, Gf2Error> {
    let mut bins = [0i128; 129];
    for (space, &coefficient) in terms {
        let slot = &mut bins[space.dimension()];
        *slot = slot.checked_add(coefficient).ok_or(Gf2Error::Overflow)?;
    }
    let mut result = 0u128;
    for i in 0..128 {
        let value = bins[i];
        if value.rem_euclid(2) != 0 { result |= 1u128 << i; }
        bins[i+1] = bins[i+1].checked_add(value.div_euclid(2))
            .ok_or(Gf2Error::Overflow)?;
    }
    match bins[128].cmp(&0) {
        std::cmp::Ordering::Less => Err(Gf2Error::NonIntegral),
        std::cmp::Ordering::Greater => Err(Gf2Error::Overflow),
        std::cmp::Ordering::Equal => Ok(result),
    }
}

/// Count points in base outside the union of forbidden affine spaces.
/// Canonicalize intersections with base and deduplicate them before
/// inclusion-exclusion. No assumption of small support is made.
pub fn count_excluding(base: &AffineSpace, forbidden: &[AffineSpace], budget: MobiusBudget)
    -> Result<MobiusContraction, Gf2Error>
{
    if forbidden.iter().any(|space| space.width != base.width) {
        return Err(Gf2Error::InvalidShape);
    }
    let mut acc = Accumulator::new(base.clone(), budget)?;
    let mut distinct = BTreeSet::new();
    for space in forbidden {
        acc.charge()?;
        if let Some(clipped) = base.intersect(space)? {
            if &clipped == base {
                acc.terms.clear();
                return acc.finish(1);
            }
            distinct.insert(clipped);
        }
    }
    // A lower-rank affine restriction covers at least as many points.
    let mut defects: Vec<_> = distinct.into_iter().collect();
    defects.sort_by_key(|space| space.rank());
    let full = AffineSpace::full(base.width)?;
    for defect in defects {
        acc.multiply(&[(full.clone(), 1), (defect, -1)])?;
        if acc.terms.is_empty() { break; }
    }
    acc.finish(1)
}

fn signed_difference(value: u128, base: u128) -> Result<i128, Gf2Error> {
    if value >= base {
        i128::try_from(value - base).map_err(|_| Gf2Error::Overflow)
    } else {
        let magnitude = base - value;
        if magnitude == (1u128 << 127) { Ok(i128::MIN) }
        else { i128::try_from(magnitude).map(|v| -v).map_err(|_| Gf2Error::Overflow) }
    }
}

/// Transfer arbitrary nonnegative local weight tables into signed affine
/// indicators. Choose the most frequent table value as a baseline:
/// g = b + sum_{u:g(u)!=b} (g(u)-b) * 1_{Lz=u}.
/// In the Exact-One defect representation this is precisely 1 - 1_B.
/// First apply the existing exact local support quotient.
pub fn contract_mobius(width: usize, blocks: &[BinaryWeight<'_>], budget: MobiusBudget)
    -> Result<MobiusContraction, Gf2Error>
{
    let reduced = reduce_support(width, blocks)?;
    if reduced.constant == 0 {
        return Ok(MobiusContraction {
            value: 0, intersections: 0, peak_terms: 0, final_terms: 0,
        });
    }
    let full = AffineSpace::full(width)?;
    let mut acc = Accumulator::new(full.clone(), budget)?;
    for factor in &reduced.factors {
        let base = factor.weights.iter().copied()
            .max_by_key(|v| (factor.weights.iter().filter(|w| *w == v).count(), *v))
            .ok_or(Gf2Error::InvalidShape)?;
        let mut terms = Vec::new();
        if base != 0 {
            terms.push((full.clone(), i128::try_from(base).map_err(|_| Gf2Error::Overflow)?));
        }
        for (u, &weight) in factor.weights.iter().enumerate() {
            if weight == base { continue; }
            let equations: Vec<_> = factor.forms.iter().enumerate()
                .map(|(i, &row)| (row, (u >> i) & 1 != 0)).collect();
            // The reduced local forms are independent, but still check.
            if let Some(space) = AffineSpace::from_equations(width, &equations)? {
                terms.push((space, signed_difference(weight, base)?));
            }
        }
        acc.multiply(&terms)?;
        if acc.terms.is_empty() { break; }
    }
    acc.finish(reduced.constant)
}

/// Use the established effective-support planner first. On a representation,
/// arithmetic or operation-budget decline, try affine Möbius contraction with
/// a separate explicit budget. No failure is treated as a zero result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExtendedContraction {
    Effective(super::EffectiveContraction),
    Mobius(MobiusContraction),
}

impl ExtendedContraction {
    pub fn value(&self) -> u128 {
        match self {
            Self::Effective(v) => v.value(),
            Self::Mobius(v) => v.value,
        }
    }
}

pub fn contract_extended(width: usize, blocks: &[BinaryWeight<'_>],
    max_states: usize, max_products: usize, budget: MobiusBudget)
    -> Result<ExtendedContraction, Gf2Error>
{
    match super::contract_effective(width, blocks, max_states, max_products) {
        Ok(v) => Ok(ExtendedContraction::Effective(v)),
        Err(Gf2Error::NonIntegral) => Err(Gf2Error::NonIntegral),
        Err(_) => contract_mobius(width, blocks, budget).map(ExtendedContraction::Mobius),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn space(width: usize, rows: &[(u128, bool)]) -> AffineSpace {
        AffineSpace::from_equations(width, rows).unwrap().unwrap()
    }

    fn budget() -> MobiusBudget { MobiusBudget { intersections: 1024, terms: 128 } }

    #[test]
    fn canonical_affine_rows_independent_of_generators() {
        let a = space(4, &[(9, true), (3, false), (4, true)]);
        let b = space(4, &[(10, true), (4, true), (3, false), (9, true)]);
        assert_eq!(a, b);
        assert_eq!(a.rank(), 3);
        assert_eq!(a.intersect(&b), Ok(Some(a.clone())));
        for z in 0..16 {
            assert_eq!(a.contains(z).unwrap(), b.contains(z).unwrap());
        }
        assert_eq!(AffineSpace::from_equations(4, &[(9, true), (9, false)]), Ok(None));
        assert_eq!(AffineSpace::from_equations(4, &[(0, true), (16, false)]),
                   Err(Gf2Error::InvalidShape));
    }

    #[test]
    fn equivalent_intersections_cancel_and_duplicate_defects_merge() {
        let base = space(3, &[(3, false)]);
        let a = space(3, &[(1, true)]);
        let b = space(3, &[(2, true)]);
        let result = count_excluding(&base, &[a,b], budget()).unwrap();
        assert_eq!(result.value, 2);
        assert_eq!(result.final_terms, 2);
        assert_eq!(result.intersections, 4);
    }

    #[test]
    fn contradictory_union_covers_the_entire_space() {
        let base = space(4, &[]);
        let a = space(4, &[(1, true)]);
        let b = space(4, &[(1, false)]);
        let result = count_excluding(&base, &[a,b], budget()).unwrap();
        assert_eq!(result.value, 0);
        let full = count_excluding(&base, &[base.clone()], budget()).unwrap();
        assert_eq!(full.value, 0);
        assert_eq!(full.final_terms, 0);
    }

    #[test]
    fn signed_cardinality_carry_avoids_premature_power_overflow() {
        let base = space(128, &[]);
        let half = space(128, &[(1u128 << 127, true)]);
        let result = count_excluding(&base, &[half], budget()).unwrap();
        assert_eq!(result.value, 1u128 << 127);
        assert_eq!(count_excluding(&base, &[], budget()), Err(Gf2Error::Overflow));
    }

    #[test]
    fn all_small_weighted_maps_match_direct_evaluation() {
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    let blocks = [
                        BinaryWeight { forms: &[a,b], weights: &[1,0,3,2] },
                        BinaryWeight { forms: &[c], weights: &[4,1] },
                    ];
                    let expected: u128 = (0u128..8).map(|z| {
                        blocks.iter().map(|f|
                            f.weights[super::super::parity_index(f.forms,z)])
                            .product::<u128>()
                    }).sum();
                    assert_eq!(contract_mobius(3, &blocks, budget()).unwrap().value, expected);
                }
            }
        }
    }

    #[test]
    fn repeated_defects_have_bounded_support() {
        let base = space(64, &[]);
        let defect = space(64, &[(1, true), (2, true)]);
        let forbidden = vec![defect; 256];
        let result = count_excluding(&base, &forbidden,
            MobiusBudget { intersections: 258, terms: 2 }).unwrap();
        assert_eq!(result.value, 3u128 << 62);
        assert_eq!(result.intersections, 258);
        assert_eq!(result.peak_terms, 2);
    }

    #[test]
    fn budget_declines_without_approximate_result() {
        let base = space(3, &[]);
        let a = space(3, &[(1, true)]);
        assert_eq!(count_excluding(&base, &[a.clone()],
            MobiusBudget { intersections: 2, terms: 8 }), Err(Gf2Error::StateBudget));
        assert_eq!(count_excluding(&base, &[a],
            MobiusBudget { intersections: 3, terms: 1 }), Err(Gf2Error::StateBudget));
    }

    #[test]
    fn extended_planner_can_use_mobius_without_enumeration() {
        let factors = [BinaryWeight { forms: &[1,2], weights: &[1,1,1,0] }];
        let result = contract_extended(3, &factors, 0, 0, budget()).unwrap();
        assert!(matches!(result, ExtendedContraction::Mobius(_)));
        assert_eq!(result.value(), 6);
    }
}
