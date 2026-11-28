//! Bounded exact sparse rank factorization for natural-number contractions.
//! Internal rational arithmetic permits signed coefficients, but only
//! verified nonnegative integral results are exported to the semiring.
//! Every unsupported case, work limit, or arithmetic failure declines.
use crate::{Factor, Key, Semiring, Var};
use std::collections::BTreeMap;

const MAX_RANK: usize = 8;
const MAX_INPUT_ROWS: u128 = 100_000;
const MAX_WORK: u128 = 2_000_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rational {
    n: i128,
    d: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Rational {
    const ONE: Self = Self { n: 1, d: 1 };

    fn new(mut n: i128, mut d: i128) -> Option<Self> {
        if d == 0 { return None; }
        if n == 0 { return Some(Self { n: 0, d: 1 }); }
        if d < 0 {
            n = n.checked_neg()?;
            d = d.checked_neg()?;
        }
        let g = gcd(n.checked_abs()?, d);
        Some(Self { n: n / g, d: d / g })
    }

    fn from_natural(n: u128) -> Option<Self> {
        Self::new(i128::try_from(n).ok()?, 1)
    }

    fn is_zero(self) -> bool { self.n == 0 }

    fn neg(self) -> Option<Self> {
        Self::new(self.n.checked_neg()?, self.d)
    }

    fn add(self, rhs: Self) -> Option<Self> {
        let g = gcd(self.d, rhs.d);
        let a = rhs.d / g;
        let b = self.d / g;
        let n = self.n.checked_mul(a)?.checked_add(rhs.n.checked_mul(b)?)?;
        Self::new(n, self.d.checked_mul(a)?)
    }

    fn mul(self, rhs: Self) -> Option<Self> {
        if self.is_zero() || rhs.is_zero() { return Self::new(0, 1); }
        let g = gcd(self.n.checked_abs()?, rhs.d);
        let h = gcd(rhs.n.checked_abs()?, self.d);
        Self::new(
            (self.n / g).checked_mul(rhs.n / h)?,
            (self.d / h).checked_mul(rhs.d / g)?,
        )
    }

    fn div(self, rhs: Self) -> Option<Self> {
        self.mul(Self::new(rhs.d, rhs.n)?)
    }

    fn natural(self) -> Option<u128> {
        if self.d != 1 || self.n < 0 { return None; }
        u128::try_from(self.n).ok()
    }
}

type Sparse = BTreeMap<Vec<Key>, Rational>;
type Row<'a, S> = (&'a [Key], &'a S);
type Slices<'a, S> = BTreeMap<Key, Vec<Row<'a, S>>>;

fn slices<S: Semiring>(f: &Factor<S>, pos: usize) -> Slices<'_, S> {
    let mut result: Slices<'_, S> = BTreeMap::new();
    for (row, value) in &f.rows {
        result.entry(row[pos]).or_default().push((row.as_slice(), value));
    }
    result
}

fn boundary(row: &[Key], pos: usize) -> Vec<Key> {
    row[..pos].iter().chain(&row[pos + 1..]).copied().collect()
}

fn sparse_profile<S: Semiring>(rows: &[Row<'_, S>], pos: usize) -> Option<Sparse> {
    let mut result = Sparse::new();
    for &(row, weight) in rows {
        let value = Rational::from_natural(weight.quotient_natural()?)?;
        if !value.is_zero() { result.insert(boundary(row, pos), value); }
    }
    Some(result)
}

fn accumulate(out: &mut Sparse, key: Vec<Key>, value: Rational) -> Option<()> {
    if value.is_zero() { return Some(()); }
    let next = match out.get(&key) {
        Some(old) => old.add(value)?,
        None => value,
    };
    if next.is_zero() { out.remove(&key); }
    else { out.insert(key, next); }
    Some(())
}

fn add_scaled(out: &mut Sparse, vector: &Sparse, coefficient: Rational) -> Option<()> {
    for (key, &value) in vector {
        accumulate(out, key.clone(), value.mul(coefficient)?)?;
    }
    Some(())
}

struct Work {
    remaining: u128,
}

impl Work {
    fn charge(&mut self, n: u128) -> Option<()> {
        self.remaining = self.remaining.checked_sub(n)?;
        Some(())
    }
}

struct BasisVector {
    pivot: Vec<Key>,
    vector: Sparse,
    opposite: Sparse,
}

/// Construct A=UV by sparse rational elimination and accumulate VB online.
/// Each new basis vector has zeros at every earlier pivot and value one at
/// its own pivot. Later reductions cannot reintroduce earlier pivots.
/// A profile that reduces to zero is reconstructed by its recorded
/// coefficients; a nonzero residual adds its normalized vector exactly.
pub(super) fn try_contract<S: Semiring>(
    a: &Factor<S>, b: &Factor<S>, var: Var,
) -> Option<Factor<S>> {
    // Only the explicit exact natural-number interface authorizes this path.
    S::quotient_from_natural(1)?;
    let (left, right) = if a.rows.len() <= b.rows.len() { (a, b) } else { (b, a) };
    let lp = left.scope.binary_search(&var).ok()?;
    let rp = right.scope.binary_search(&var).ok()?;
    if left.scope.len() <= 1 || right.scope.len() <= 1
        || left.scope.iter().any(|v| *v != var && right.scope.binary_search(v).is_ok())
    {
        return None;
    }
    let input = (left.rows.len() as u128).checked_add(right.rows.len() as u128)?;
    if input < 128 || input > MAX_INPUT_ROWS { return None; }
    let ls = slices(left, lp);
    let rs = slices(right, rp);
    let mut baseline = 0u128;
    let mut matched = 0usize;
    for (k, lrows) in &ls {
        if let Some(rrows) = rs.get(k) {
            matched += 1;
            baseline = baseline.saturating_add(
                (lrows.len() as u128).saturating_mul(rrows.len() as u128));
        }
    }
    if matched < 3 || baseline <= input.saturating_mul(8) { return None; }
    // Count sparse-coordinate work, not wall time. Rational operations can
    // cost more than native integer products; leave a conservative margin.
    let mut work = Work { remaining: (baseline / 2).min(MAX_WORK) };
    work.charge(input)?;
    let mut basis: Vec<BasisVector> = Vec::new();

    for (k, lrows) in &ls {
        let Some(rrows) = rs.get(k) else { continue; };
        work.charge((lrows.len() as u128).saturating_add(rrows.len() as u128))?;
        let mut residual = sparse_profile(lrows, lp)?;
        let opposite = sparse_profile(rrows, rp)?;
        for entry in &mut basis {
            work.charge(1)?;
            let Some(coefficient) = residual.get(&entry.pivot).copied() else { continue; };
            work.charge((entry.vector.len() as u128).saturating_add(opposite.len() as u128))?;
            add_scaled(&mut residual, &entry.vector, coefficient.neg()?)?;
            add_scaled(&mut entry.opposite, &opposite, coefficient)?;
        }
        if let Some((pivot, &coefficient)) = residual.first_key_value() {
            if basis.len() >= MAX_RANK { return None; }
            let pivot = pivot.clone();
            work.charge((residual.len() as u128).saturating_add(opposite.len() as u128))?;
            let inverse = Rational::ONE.div(coefficient)?;
            for value in residual.values_mut() { *value = value.mul(inverse)?; }
            let mut scaled = Sparse::new();
            add_scaled(&mut scaled, &opposite, coefficient)?;
            basis.push(BasisVector { pivot, vector: residual, opposite: scaled });
        }
    }
    if basis.len() >= matched { return None; }

    let mut left_scope = left.scope.clone();
    left_scope.remove(lp);
    let mut right_scope = right.scope.clone();
    right_scope.remove(rp);
    let mut scope: Vec<Var> = left_scope.iter().chain(&right_scope).copied().collect();
    scope.sort_unstable();
    let positions: Vec<(bool, usize)> = scope.iter().map(|v| {
        match left_scope.binary_search(v) {
            Ok(p) => (true, p),
            Err(_) => (false, right_scope.binary_search(v).expect("right boundary")),
        }
    }).collect();
    // Reject the whole optimization before generating any output products
    // if their count exceeds the remaining work allowance.
    for entry in &basis {
        work.charge((entry.vector.len() as u128)
            .saturating_mul(entry.opposite.len() as u128))?;
    }
    let mut exact = Sparse::new();
    for entry in &basis {
        for (lrow, &lw) in &entry.vector {
            for (rrow, &rw) in &entry.opposite {
                let key = positions.iter().map(|&(is_left, p)| {
                    if is_left { lrow[p] } else { rrow[p] }
                }).collect();
                accumulate(&mut exact, key, lw.mul(rw)?)?;
            }
        }
    }
    work.charge(exact.len() as u128)?;
    let mut out = Factor { scope, rows: BTreeMap::new() };
    for (key, value) in exact {
        let weight = S::quotient_from_natural(value.natural()?)?;
        if weight != S::zero() { out.rows.insert(key, weight); }
    }
    Some(out)
}
