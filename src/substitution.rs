//! Functional selector elimination over finite sparse factors.
//! A partial function is recognized from exact support, not inferred from
//! statistics. No SQL uniqueness, foreign-key or NULL assumptions are made.
use crate::{Factor, Key, Semiring, Var};
use std::collections::{BTreeMap, BTreeSet};

/// Try a support-preserving substitution of v across its entire bucket.
/// If D -> v holds in a defining factor H(D,v), and every other bucket
/// factor already contains D, then each can be restricted independently
/// to v=f(D). H's weight is retained as a separate factor on D exactly once.
///
/// Returns separate reduced factors, not their product. None means the
/// ordinary elimination path must run. All factors are read-only.
/// The candidate policy is intentionally incomplete: only the cheapest
/// structurally eligible selector is inspected for functionality.
pub(super) fn try_substitute<S: Semiring>(
    bucket: &[&Factor<S>], var: Var,
) -> Option<Vec<Factor<S>>> {
    if bucket.len() < 2 || bucket.iter().all(|f| f.scope.len() == 1) {
        return None;
    }

    // Substitution must not introduce extra variables into any factor.
    // Choose a small defining factor whose determinant is already present
    // in every other factor. All bucket factors contain var.
    let (selector_index, selector) = bucket.iter().copied().enumerate()
        .filter(|(_, h)| {
            h.scope.iter().filter(|&&d| d != var).all(|d| {
                bucket.iter().all(|g| g.scope.binary_search(d).is_ok())
            })
        })
        .min_by_key(|(i, h)| (h.rows.len(), h.scope.len(), *i))?;

    let vp = selector.scope.binary_search(&var).ok()?;
    let determinant: Vec<Var> = selector.scope.iter().copied()
        .filter(|&v| v != var).collect();

    // Every nonzero row is a point in the selector's support. More than
    // one selected value for one determinant invalidates this optimization.
    let mut mapping: BTreeMap<Vec<Key>, Key> = BTreeMap::new();
    for row in selector.rows.keys() {
        let d: Vec<Key> = row[..vp].iter().chain(&row[vp + 1..])
            .copied().collect();
        if mapping.insert(d, row[vp]).is_some() {
            return None;
        }
    }

    // Restrict each factor independently using the same proven selector.
    // Projected keys cannot collide: they contain D, so the discarded
    // coordinate is uniquely determined by the retained key.
    let mut reduced = Vec::with_capacity(bucket.len());
    for (i, factor) in bucket.iter().copied().enumerate() {
        let pos = factor.scope.binary_search(&var).ok()?;
        let mut scope = factor.scope.clone();
        scope.remove(pos);
        let mut out = Factor { scope, rows: BTreeMap::new() };

        if i == selector_index {
            // Carry H's multiplicities/weights exactly once, including
            // the case of an empty selector (the zero factor).
            for (row, weight) in &factor.rows {
                let key = row[..pos].iter().chain(&row[pos + 1..])
                    .copied().collect();
                out.rows.insert(key, weight.clone());
            }
        } else {
            let positions: Vec<usize> = determinant.iter().map(|d| {
                factor.scope.binary_search(d).ok()
            }).collect::<Option<_>>()?;
            let mut probe = Vec::with_capacity(positions.len());
            for (row, weight) in &factor.rows {
                probe.clear();
                probe.extend(positions.iter().map(|&p| row[p]));
                if mapping.get(probe.as_slice()).copied() != Some(row[pos]) {
                    continue;
                }
                let key = row[..pos].iter().chain(&row[pos + 1..])
                    .copied().collect();
                out.rows.insert(key, weight.clone());
            }
        }
        reduced.push(out);
    }
    Some(reduced)
}

/// Eliminate v by an exact partial bijection H(d,v). Unlike the ordinary
/// selector path, a dependent factor need not already contain d: replace
/// its v-coordinate by the unique inverse d, without expanding its rows.
///
/// This includes invertible affine coordinate changes on a finite support,
/// but does not assume that opaque domain identifiers are numeric values.
/// Only try multiway buckets where preserving separate boundaries can
/// avoid the creation of a large intermediate product.
pub(super) fn try_rekey<S: Semiring>(
    bucket: &[&Factor<S>], var: Var,
) -> Option<Vec<Factor<S>>> {
    if bucket.len() < 3 { return None; }

    // Only inspect one small binary selector. Require at least one other
    // factor missing its determinant; the existing path handles the case
    // where all factors already contain it.
    let (selector_index, selector, determinant) = bucket.iter().copied()
        .enumerate()
        .filter_map(|(i, h)| {
            if h.scope.len() != 2 { return None; }
            let d = h.scope.iter().copied().find(|&v| v != var)?;
            if bucket.iter().all(|g| g.scope.binary_search(&d).is_ok()) {
                return None;
            }
            Some((i, h, d))
        })
        .min_by_key(|(i, h, _)| (h.rows.len(), *i))?;

    let vp = selector.scope.binary_search(&var).ok()?;
    let dp = selector.scope.binary_search(&determinant).ok()?;

    // Both directions must be functional on the exact nonzero support.
    // In particular, a many-to-one relation cannot use this coordinate
    // replacement: collapsing its source keys would lose join consistency.
    let mut inverse: BTreeMap<Key, Key> = BTreeMap::new();
    let mut determinants = BTreeSet::new();
    for row in selector.rows.keys() {
        let v = row[vp];
        let d = row[dp];
        if inverse.insert(v, d).is_some() || !determinants.insert(d) {
            return None;
        }
    }

    let mut reduced = Vec::with_capacity(bucket.len());
    for (i, factor) in bucket.iter().copied().enumerate() {
        let pos = factor.scope.binary_search(&var).ok()?;
        let existing = factor.scope.binary_search(&determinant);
        let mut scope = factor.scope.clone();
        scope.remove(pos);
        let inserted = match existing {
            Ok(_) => None,
            Err(_) => {
                let at = scope.binary_search(&determinant).err()?;
                scope.insert(at, determinant);
                Some(at)
            }
        };
        let mut out = Factor { scope, rows: BTreeMap::new() };
        for (row, weight) in &factor.rows {
            let d = if i == selector_index {
                // Preserve the selector weight itself, once.
                row[dp]
            } else {
                let Some(&d) = inverse.get(&row[pos]) else { continue; };
                d
            };
            if let Ok(p) = existing {
                if row[p] != d { continue; }
            }
            let mut key = row.clone();
            key.remove(pos);
            if let Some(at) = inserted { key.insert(at, d); }

            // Injectivity is proven on the selector's support; surviving
            // rows cannot collide after replacement or projection.
            // Still decline if this invariant is unexpectedly violated.
            if out.rows.insert(key, weight.clone()).is_some() {
                return None;
            }
        }
        reduced.push(out);
    }
    Some(reduced)
}
