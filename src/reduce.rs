//! Algebraic boundary reduction: remove unobservable private dimensions
//! before constructing join combinations, and fuse unary bucket contraction.
use crate::{eliminate, evaluate, planner, Error, Factor, Key, Semiring, Var};
use std::collections::{BTreeMap, HashSet};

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

/// Bounded exact semijoin filtering. If a target shares coordinates with
/// an anchor, any target tuple without a matching anchor boundary has zero
/// contribution to the full product. No independence assumption is needed.
/// The small anchor is selected by row count; the shared tuple is checked
/// as a whole, not by potentially misleading individual-column ranges.
fn prune_support<S: Semiring>(factors: &mut [Factor<S>]) {
    const MAX_ANCHOR_ROWS: usize = 16_384;
    const MIN_TARGET_ROWS: usize = 128;
    const MAX_PRUNED_ROWS: usize = 1_000_000;
    // At most one anchor per target, and one bounded pass. Reusing an
    // already pruned factor as an anchor is sound because only globally
    // noncontributing tuples have been removed.
    let mut remaining = MAX_PRUNED_ROWS;
    for target in 0..factors.len() {
        let n = factors[target].rows.len();
        if n < MIN_TARGET_ROWS || n > remaining { continue; }
        let candidate = (0..factors.len()).filter(|&i| i != target)
            .filter(|&i| {
                let size = factors[i].rows.len();
                size <= MAX_ANCHOR_ROWS && size <= n / 4
            })
            .filter_map(|i| {
                let shared: Vec<(usize, usize)> = factors[target].scope.iter().enumerate()
                    .filter_map(|(p, v)| {
                        factors[i].scope.binary_search(v).ok().map(|q| (p, q))
                    }).collect();
                if shared.is_empty() { None } else { Some((i, shared)) }
            })
            .min_by_key(|(i, shared)| (factors[*i].rows.len(), std::cmp::Reverse(shared.len()), *i));
        let Some((anchor, shared)) = candidate else { continue; };
        let keys: HashSet<Vec<Key>> = factors[anchor].rows.keys()
            .map(|row| shared.iter().map(|&(_, q)| row[q]).collect())
            .collect();
        let mut probe = Vec::with_capacity(shared.len());
        factors[target].rows.retain(|row, _| {
            probe.clear();
            probe.extend(shared.iter().map(|&(p, _)| row[p]));
            keys.contains(probe.as_slice())
        });
        remaining -= n;
    }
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

    // Admit the affine fast path only for full scalar projection. It
    // certifies all supports and natural weights; every decline retains
    // the original execution path.
    if retained.is_empty() {
        if let Some(result) = crate::gf2::relational::try_scalar(&factors) {
            return Ok(result);
        }
    }

    let mut support_pruned = false;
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

        if !support_pruned {
            prune_support(&mut factors);
            support_pruned = true;
        }
        let next = planner::next_variable(&factors, retained);
        match next {
            Some(v) => eliminate(&mut factors, v)?,
            None => return evaluate(factors, &[]),
        }
    }
}
