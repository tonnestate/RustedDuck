//! Exact sparse factor execution. No SQL compatibility is claimed yet.
#![deny(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::collections::{BTreeMap, BTreeSet, HashMap};

pub mod predicate;
mod representation;
pub mod expression;
pub mod types;
pub mod wide;
pub mod numeric;
pub(crate) mod statistics;
pub mod temporal;
pub mod uuid;
pub mod blob;
pub mod bitstring;
pub mod list;
pub mod nested;
pub(crate) mod json;
mod text;
#[cfg(feature = "explicit-simd")]
mod simd;
pub mod query;
pub mod graph;
pub mod tensor;
pub mod gf2;
pub mod gf3;
pub mod join;
pub mod optimizer;
pub mod database;
#[allow(unsafe_code)]
pub mod bindings;
pub mod version;
mod sql;
mod forest;
mod join_tree;
mod bounded_width;
mod normalize;
mod separator;
mod transform;
mod prism;
mod affine;
mod semantic;
mod memo;
pub mod composition;
mod observable;
mod execution_cache;
pub use execution_cache::ExecutionCacheStats;
mod reduce;
mod quotient;
mod substitution;
mod basis;
pub use basis::{join_basis_cache_stats,join_basis_evolution_stats,JoinBasisEvolutionStats};
mod planner;
mod incremental_join;
mod incremental_bucket;
pub mod dependency;
pub use incremental_bucket::{multiway_cache_stats,multiway_delta_stats,MultiwayDeltaStats};
pub use incremental_join::{join_contraction_cache_stats,join_contraction_delta_stats,JoinDeltaStats};
pub use reduce::evaluate_projected;

pub type Var = u32;
pub type Key = u64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    InvalidScope,
    InvalidRow,
    MissingVariable(Var),
    Overflow,
}

/// Implementations must satisfy the commutative semiring laws on exact values.
/// Checked operations may reject results outside their representation.
pub trait Semiring: Clone + Eq {
    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, rhs: &Self) -> Result<Self, Error>;
    fn mul(&self, rhs: &Self) -> Result<Self, Error>;

    /// Optional fingerprint contribution for quotient admission. Equal
    /// weights should return equal keys. Collisions are checked by Eq;
    /// the default supports custom semirings without changing their API.
    fn quotient_weight_key(&self) -> Option<u128> { None }

    /// Opt in only for exact natural-number weights: both conversions must
    /// preserve equality, zero, one, addition and multiplication wherever
    /// representable, with no modular reduction, rounding or saturation.
    /// This is deliberately separate from a hash/fingerprint contribution.
    fn quotient_natural(&self) -> Option<u128> { None }
    fn quotient_from_natural(_value: u128) -> Option<Self> { None }
}

impl Semiring for u128 {
    fn quotient_natural(&self) -> Option<u128> { Some(*self) }
    fn quotient_from_natural(value: u128) -> Option<Self> { Some(value) }
    fn quotient_weight_key(&self) -> Option<u128> { Some(*self) }
    fn zero() -> Self { 0 }
    fn one() -> Self { 1 }
    fn add(&self, rhs: &Self) -> Result<Self, Error> {
        self.checked_add(*rhs).ok_or(Error::Overflow)
    }
    fn mul(&self, rhs: &Self) -> Result<Self, Error> {
        self.checked_mul(*rhs).ok_or(Error::Overflow)
    }
}

impl Semiring for bool {
    fn quotient_weight_key(&self) -> Option<u128> { Some(*self as u128) }
    fn zero() -> Self { false }
    fn one() -> Self { true }
    fn add(&self, rhs: &Self) -> Result<Self, Error> { Ok(*self || *rhs) }
    fn mul(&self, rhs: &Self) -> Result<Self, Error> { Ok(*self && *rhs) }
}

/// A missing row denotes zero. Scope must be strictly increasing.
/// Equal keys are combined using semiring addition (bag multiplicity).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Factor<S> {
    scope: Vec<Var>,
    rows: BTreeMap<Vec<Key>, S>,
}

impl<S: Semiring> Factor<S> {
    pub fn new(
        scope: Vec<Var>,
        rows: impl IntoIterator<Item = (Vec<Key>, S)>,
    ) -> Result<Self, Error> {
        if scope.windows(2).any(|p| p[0] >= p[1]) {
            return Err(Error::InvalidScope);
        }
        let mut f = Self { scope, rows: BTreeMap::new() };
        for (key, weight) in rows {
            if key.len() != f.scope.len() { return Err(Error::InvalidRow); }
            f.accumulate(key, weight)?;
        }
        Ok(f)
    }

    pub fn scalar(weight: S) -> Self {
        let mut rows = BTreeMap::new();
        if weight != S::zero() { rows.insert(Vec::new(), weight); }
        Self { scope: Vec::new(), rows }
    }

    pub fn scope(&self) -> &[Var] { &self.scope }
    pub fn rows(&self) -> &BTreeMap<Vec<Key>, S> { &self.rows }

    fn accumulate(&mut self, key: Vec<Key>, weight: S) -> Result<(), Error> {
        if weight == S::zero() { return Ok(()); }
        let next = match self.rows.get(&key) {
            Some(old) => old.add(&weight)?,
            None => weight,
        };
        if next == S::zero() { self.rows.remove(&key); }
        else { self.rows.insert(key, next); }
        Ok(())
    }

    /// Sum over one variable without enumerating absent (zero) rows.
    pub fn sum_out(&self, var: Var) -> Result<Self, Error> {
        let pos = self.scope.binary_search(&var)
            .map_err(|_| Error::MissingVariable(var))?;
        let mut scope = self.scope.clone();
        scope.remove(pos);
        let mut out = Self { scope, rows: BTreeMap::new() };
        for (key, value) in &self.rows {
            let mut projected = key.clone();
            projected.remove(pos);
            out.accumulate(projected, value.clone())?;
        }
        Ok(out)
    }

    pub fn join(&self, rhs: &Self) -> Result<Self, Error> {
        self.contract(rhs, None)
    }

    /// Exact natural join, optionally fusing summation over a variable.
    /// The projected join is never materialized in full.
    pub fn join_sum_out(&self, rhs: &Self, var: Var) -> Result<Self, Error> {
        // Distributivity: eliminate a private variable before joining.
        match (self.scope.binary_search(&var).is_ok(), rhs.scope.binary_search(&var).is_ok()) {
            (true, false) => self.sum_out(var)?.join(rhs),
            (false, true) => self.join(&rhs.sum_out(var)?),
            (true, true) => planner::contract_pair(self, rhs, var),
            (false, false) => Err(Error::MissingVariable(var)),
        }
    }

    fn contract(&self, rhs: &Self, eliminate: Option<Var>) -> Result<Self, Error> {
        let (left, right) = if self.rows.len() < rhs.rows.len() {
            (rhs, self)
        } else { (self, rhs) };
        let shared: Vec<(usize, usize)> = left.scope.iter().enumerate()
            .filter_map(|(i, v)| right.scope.binary_search(v).ok().map(|j| (i, j)))
            .collect();
        let mut scope: Vec<Var> = left.scope.iter().chain(&right.scope)
            .copied().collect::<BTreeSet<_>>().into_iter().collect();
        if let Some(v) = eliminate {
            let pos = scope.binary_search(&v).map_err(|_| Error::MissingVariable(v))?;
            scope.remove(pos);
        }
        let projection: Vec<(bool, usize)> = scope.iter().map(|v| {
            match left.scope.binary_search(v) {
                Ok(i) => (true, i),
                Err(_) => (false, right.scope.binary_search(v).expect("union scope")),
            }
        }).collect();

        let mut out = Self { scope, rows: BTreeMap::new() };
        // Same exact projection and arithmetic for both lookup layouts.
        let mut emit = |lk: &[Key], lw: &S, rk: &[Key], rw: &S| -> Result<(), Error> {
            let weight = lw.mul(rw)?;
            let key = projection.iter().map(|&(l, i)| {
                if l { lk[i] } else { rk[i] }
            }).collect();
            out.accumulate(key, weight)
        };
        // Index only the smaller factor. A single shared key needs no
        // temporary Vec allocation on either side of the join.
        if let [(i, j)] = shared.as_slice() {
            let mut index: HashMap<Key, Vec<(&Vec<Key>, &S)>> = HashMap::new();
            for (key, weight) in &right.rows {
                index.entry(key[*j]).or_default().push((key, weight));
            }
            for (lk, lw) in &left.rows {
                if let Some(matches) = index.get(&lk[*i]) {
                    for &(rk, rw) in matches { emit(lk, lw, rk, rw)?; }
                }
            }
        } else if shared.is_empty() {
            // Cartesian product: no lookup structure is necessary.
            for (lk, lw) in &left.rows {
                for (rk, rw) in &right.rows { emit(lk, lw, rk, rw)?; }
            }
        } else {
            let mut index: HashMap<Vec<Key>, Vec<(&Vec<Key>, &S)>> = HashMap::new();
            for (key, weight) in &right.rows {
                let shared_key = shared.iter().map(|&(_, j)| key[j]).collect();
                index.entry(shared_key).or_default().push((key, weight));
            }
            let mut probe = Vec::with_capacity(shared.len());
            for (lk, lw) in &left.rows {
                probe.clear();
                probe.extend(shared.iter().map(|&(i, _)| lk[i]));
                if let Some(matches) = index.get(probe.as_slice()) {
                    for &(rk, rw) in matches { emit(lk, lw, rk, rw)?; }
                }
            }
        }
        Ok(out)
    }
}

/// Eliminate one variable from its entire bucket by distributivity.
/// Factor scopes outside the bucket are untouched. A functional selector
/// may leave several independent reduced factors rather than one product.
/// Otherwise fuse the last join with projection where applicable.
pub fn eliminate<S: Semiring>(
    factors: &mut Vec<Factor<S>>, var: Var,
) -> Result<(), Error> {
    // Plan and execute against immutable inputs before replacing the bucket.
    let bucket: Vec<&Factor<S>> = factors.iter()
        .filter(|f| f.scope.binary_search(&var).is_ok()).collect();
    let reduced = planner::execute_bucket(bucket, var)?;
    factors.retain(|f| f.scope.binary_search(&var).is_err());
    factors.extend(reduced);
    Ok(())
}

/// Contract the finite factor expression, keeping the requested free variables.
/// Variables outside the factor scopes must be supplied as explicit domain factors.
/// Order is chosen by the caller; any remaining scopes are joined exactly.
pub fn evaluate<S: Semiring>(
    mut factors: Vec<Factor<S>>, order: &[Var],
) -> Result<Factor<S>, Error> {
    for &v in order { eliminate(&mut factors, v)?; }
    factors.sort_by_key(|f| f.rows.len());
    let mut it = factors.into_iter();
    let mut result = it.next().unwrap_or_else(|| Factor::scalar(S::one()));
    for f in it { result = result.join(&f)?; }
    Ok(result)
}
