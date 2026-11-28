//! Exact quotient contraction for a shared eliminated key with disjoint
//! remaining boundaries. Independently derived from finite distributivity.
use crate::{Error, Factor, Key, Semiring, Var};
use std::collections::{BTreeMap, HashMap};
use std::hash::{DefaultHasher, Hash, Hasher};

type Row<'a, S> = (&'a [Key], &'a S);
type Slices<'a, S> = BTreeMap<Key, Vec<Row<'a, S>>>;

fn slices<S: Semiring>(f: &Factor<S>, pos: usize) -> Slices<'_, S> {
    let mut out: Slices<'_, S> = BTreeMap::new();
    for (key, weight) in &f.rows {
        out.entry(key[pos]).or_default().push((key.as_slice(), weight));
    }
    out
}

fn fingerprint<S: Semiring>(rows: &[Row<'_, S>], pos: usize) -> u64 {
    let mut h = DefaultHasher::new();
    rows.len().hash(&mut h);
    for &(key, weight) in rows {
        key[..pos].hash(&mut h);
        key[pos + 1..].hash(&mut h);
        weight.quotient_weight_key().hash(&mut h);
    }
    h.finish()
}

fn equal_profile<S: Semiring>(a: &[Row<'_, S>], b: &[Row<'_, S>], pos: usize) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(&(ak, aw), &(bk, bw))| {
        ak[..pos] == bk[..pos] && ak[pos + 1..] == bk[pos + 1..] && aw == bw
    })
}

struct Class {
    representative: Key,
    members: Vec<Key>,
}

/// Try an exact quotient; None means the existing contraction should run.
/// The sole shared variable must be eliminated, not observable in the result.
/// Every other variable belongs to exactly one of these two factors.
/// Weight equality is always checked, never inferred from a hash.
pub(super) fn try_contract<S: Semiring>(
    a: &Factor<S>, b: &Factor<S>, var: Var,
) -> Result<Option<Factor<S>>, Error> {
    let (left, right) = if a.rows.len() <= b.rows.len() { (a, b) } else { (b, a) };
    let lp = left.scope.binary_search(&var).map_err(|_| Error::MissingVariable(var))?;
    let rp = right.scope.binary_search(&var).map_err(|_| Error::MissingVariable(var))?;
    if left.scope.len() <= 1 || right.scope.len() <= 1
        || left.scope.iter().any(|v| *v != var && right.scope.binary_search(v).is_ok())
    {
        return Ok(None);
    }

    // Reject small contractions before allocating per-key structures.
    let input = (left.rows.len() as u128).saturating_add(right.rows.len() as u128);
    if input < 128 { return Ok(None); }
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
    // A conservative, uncalibrated work guard, not a latency prediction.
    if matched < 2 || baseline <= input.saturating_mul(4) { return Ok(None); }

    let mut classes: Vec<Class> = Vec::new();
    let mut buckets: HashMap<u64, Vec<usize>> = HashMap::new();
    for (&k, rows) in &ls {
        if !rs.contains_key(&k) { continue; }
        let hash = fingerprint(rows, lp);
        let candidates = buckets.entry(hash).or_default();
        let same = candidates.iter().copied().find(|&i| {
            equal_profile(rows, &ls[&classes[i].representative], lp)
        });
        if let Some(i) = same {
            classes[i].members.push(k);
        } else {
            // Bound the cost of collisions or non-discriminating custom weights.
            if candidates.len() >= 8 { return Ok(None); }
            candidates.push(classes.len());
            classes.push(Class { representative: k, members: vec![k] });
        }
    }
    if classes.len() == matched { return Ok(None); }

    let mut right_scope = right.scope.clone();
    right_scope.remove(rp);
    // Aggregate the opposite boundary within each class. This scan is not
    // a cross product. Retain the actual aggregate support size for admission.
    let mut aggregates: Vec<Factor<S>> = Vec::with_capacity(classes.len());
    let mut products = 0u128;
    for class in &classes {
        let mut f = Factor { scope: right_scope.clone(), rows: BTreeMap::new() };
        for k in &class.members {
            for &(row, weight) in &rs[k] {
                let key = row[..rp].iter().chain(&row[rp + 1..]).copied().collect();
                f.accumulate(key, weight.clone())?;
            }
        }
        products = products.saturating_add(
            (ls[&class.representative].len() as u128).saturating_mul(f.rows.len() as u128));
        aggregates.push(f);
    }
    // Savings must cover a rough allowance for extra grouping work.
    if products.saturating_add(input.saturating_mul(2)) >= baseline { return Ok(None); }

    let mut scope: Vec<Var> = left.scope.iter().chain(&right_scope)
        .copied().filter(|v| *v != var).collect();
    scope.sort_unstable();
    let positions: Vec<(bool, usize)> = scope.iter().map(|v| {
        match left.scope.binary_search(v) {
            Ok(p) => (true, p),
            Err(_) => (false, right_scope.binary_search(v).expect("right boundary")),
        }
    }).collect();
    let mut out = Factor { scope, rows: BTreeMap::new() };
    for (class, aggregate) in classes.iter().zip(aggregates.iter()) {
        for &(lrow, lw) in &ls[&class.representative] {
            for (rrow, rw) in &aggregate.rows {
                let weight = lw.mul(rw)?;
                let key = positions.iter().map(|&(is_left, p)| {
                    if is_left { lrow[p] } else { rrow[p] }
                }).collect();
                out.accumulate(key, weight)?;
            }
        }
    }
    Ok(Some(out))
}
