//! Algebraic boundary reduction: remove unobservable private dimensions
//! before constructing join combinations, and fuse unary bucket contraction.
use crate::{eliminate, evaluate, Error, Factor, Key, Semiring, Var};
use std::collections::BTreeMap;

impl<S: Semiring> Factor<S> {
    /// Marginalize all variables except a strictly increasing subset of the scope.
    /// Equal projected keys are combined in one pass. Missing rows denote zero.
    pub fn project(&self, retained: &[Var]) -> Result<Self, Error> {
        if retained.windows(2).any(|p| p[0] >= p[1]) {
            return Err(Error::InvalidScope);
        }
        let positions: Vec<usize> = retained.iter().map(|&v| {
            self.scope.binary_search(&v).map_err(|_| Error::MissingVariable(v))
        }).collect::<Result<_, _>>()?;
        let mut out = Self {
            scope: retained.to_vec(),
            rows: BTreeMap::new(),
        };
        for (row, value) in &self.rows {
            let key = positions.iter().map(|&p| row[p]).collect::<Vec<Key>>();
            out.accumulate(key, value.clone())?;
        }
        Ok(out)
    }
}

/// All factors in this bucket have the same single variable and are sorted
/// by support size. Compute the scalar in one traversal of the smallest
/// support, without constructing binary join outputs.
pub(super) fn unary_bucket<S: Semiring>(
    bucket: &[&Factor<S>],
) -> Result<Factor<S>, Error> {
    let first = bucket[0];
    let mut total = S::zero();
    let mut weights = Vec::with_capacity(bucket.len() - 1);
    'keys: for (key, first_weight) in &first.rows {
        weights.clear();
        // Confirm that the key exists in every factor before arithmetic.
        for f in &bucket[1..] {
            match f.rows.get(key) {
                Some(weight) => weights.push(weight),
                None => continue 'keys,
            }
        }
        let mut product = first_weight.clone();
        for weight in &weights {
            product = product.mul(*weight)?;
        }
        total = total.add(&product)?;
    }
    Ok(Factor::scalar(total))
}

/// Evaluate an exact finite factor expression with precisely the given free
/// variables. All other variables in the input scopes are summed out.
///
/// Private dimensions are eliminated together per factor before any joins.
/// Remaining shared variables are selected by a cheap support-product
/// heuristic. This heuristic does not promise a globally optimal order.
///
/// Reordering is valid for exact commutative semirings; checked arithmetic
/// can still fail if an intermediate is not representable. SQL-specific
/// observable errors, NULL semantics and types must be handled above this API.
pub fn evaluate_projected<S: Semiring>(
    mut factors: Vec<Factor<S>>,
    retained: &[Var],
) -> Result<Factor<S>, Error> {
    if retained.windows(2).any(|p| p[0] >= p[1]) {
        return Err(Error::InvalidScope);
    }
    for &v in retained {
        if !factors.iter().any(|f| f.scope.binary_search(&v).is_ok()) {
            return Err(Error::MissingVariable(v));
        }
    }

    loop {
        let mut occurrences: BTreeMap<Var, usize> = BTreeMap::new();
        for f in &factors {
            for &v in &f.scope {
                *occurrences.entry(v).or_default() += 1;
            }
        }

        // Every removed variable occurs in exactly one input factor, and
        // does not appear in the requested output. Thus these simultaneous
        // marginalizations are independent and preserve the exact result.
        for f in &mut factors {
            let keep: Vec<Var> = f.scope.iter().copied().filter(|v| {
                retained.binary_search(v).is_ok()
                    || occurrences.get(v).copied().unwrap_or(0) > 1
            }).collect();
            if keep.len() != f.scope.len() {
                *f = f.project(&keep)?;
            }
        }

        // Rank remaining shared variables using an upper bound on the number
        // of matching combinations, not a measured runtime estimate.
        let mut candidates: BTreeMap<Var, (u128, usize)> = BTreeMap::new();
        for f in &factors {
            for &v in &f.scope {
                if retained.binary_search(&v).is_ok() { continue; }
                let score = candidates.entry(v).or_insert((1, 0));
                score.0 = score.0.saturating_mul(f.rows.len() as u128);
                score.1 = score.1.saturating_add(f.scope.len());
            }
        }
        let next = candidates.iter()
            .min_by_key(|(v, score)| (score.0, score.1, **v))
            .map(|(&v, _)| v);
        match next {
            Some(v) => eliminate(&mut factors, v)?,
            None => return evaluate(factors, &[]),
        }
    }
}
