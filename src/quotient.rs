//! Exact quotient and primitive-ray contraction over disjoint boundaries.
//! For natural-number weights, normalize a nonzero profile by its GCD.
//! Proportional profiles then share one primitive vector, with their
//! individual positive integer scales transferred to the opposite factor.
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

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// A missing scale means ordinary exact-equality mode. The natural-weight
/// interface is opt-in; the existing fingerprint is never used as a value.
fn primitive_scale<S: Semiring>(rows: &[Row<'_, S>]) -> Option<u128> {
    let mut g = 0u128;
    for &(_, weight) in rows {
        let n = weight.quotient_natural()?;
        if n == 0 { return None; }
        // Once the divisor is one, subsequent values cannot lower it.
        // Still check the natural representation of every weight.
        if g != 1 { g = gcd(g, n); }
    }
    if g == 0 { None } else { Some(g) }
}

fn fingerprint<S: Semiring>(rows: &[Row<'_, S>], pos: usize, scale: Option<u128>) -> u64 {
    let mut h = DefaultHasher::new();
    rows.len().hash(&mut h);
    scale.is_some().hash(&mut h);
    for &(key, weight) in rows {
        key[..pos].hash(&mut h);
        key[pos + 1..].hash(&mut h);
        match scale {
            Some(g) => weight.quotient_natural().map(|n| n / g).hash(&mut h),
            None => weight.quotient_weight_key().hash(&mut h),
        }
    }
    h.finish()
}

fn equal_profile<S: Semiring>(
    a: &[Row<'_, S>], sa: Option<u128>,
    b: &[Row<'_, S>], sb: Option<u128>, pos: usize,
) -> bool {
    if a.len() != b.len() { return false; }
    a.iter().zip(b).all(|(&(ak, aw), &(bk, bw))| {
        if ak[..pos] != bk[..pos] || ak[pos + 1..] != bk[pos + 1..] {
            return false;
        }
        match (sa, sb) {
            (Some(ga), Some(gb)) => {
                match (aw.quotient_natural(), bw.quotient_natural()) {
                    (Some(x), Some(y)) => x / ga == y / gb,
                    _ => false,
                }
            }
            (None, None) => aw == bw,
            _ => false,
        }
    })
}

struct Class {
    representative: Key,
    scale: Option<u128>,
    members: Vec<(Key, Option<u128>)>,
}

/// Try an exact quotient; None means the existing contraction should run.
/// The sole shared variable must be eliminated, not observable in the result.
/// Every other variable belongs to exactly one of these two factors.
/// Primitive profiles are checked by exact coordinates and integer division,
/// or exact weight equality for semirings without natural-number support.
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
    if matched < 2 || baseline <= input.saturating_mul(4) { return Ok(None); }

    let mut classes: Vec<Class> = Vec::new();
    let mut buckets: HashMap<u64, Vec<usize>> = HashMap::new();
    for (&k, rows) in &ls {
        if !rs.contains_key(&k) { continue; }
        let scale = primitive_scale(rows);
        let hash = fingerprint(rows, lp, scale);
        let candidates = buckets.entry(hash).or_default();
        let same = candidates.iter().copied().find(|&i| {
            let c = &classes[i];
            equal_profile(rows, scale, &ls[&c.representative], c.scale, lp)
        });
        if let Some(i) = same {
            classes[i].members.push((k, scale));
        } else {
            if candidates.len() >= 8 { return Ok(None); }
            candidates.push(classes.len());
            classes.push(Class { representative: k, scale, members: vec![(k, scale)] });
        }
    }
    if classes.len() == matched { return Ok(None); }

    let mut right_scope = right.scope.clone();
    right_scope.remove(rp);
    let mut aggregates: Vec<Factor<S>> = Vec::with_capacity(classes.len());
    let mut products = 0u128;
    let mut scale_products = 0u128;
    for class in &classes {
        let mut f = Factor { scope: right_scope.clone(), rows: BTreeMap::new() };
        for &(k, scale) in &class.members {
            // Scale each opposite profile before adding it. For ordinary
            // equality classes or unit scales no multiplication is needed.
            let coefficient = match scale {
                Some(g) if g != 1 => {
                    let Some(c) = S::quotient_from_natural(g) else { return Ok(None); };
                    scale_products = scale_products.saturating_add(rs[&k].len() as u128);
                    Some(c)
                }
                _ => None,
            };
            for &(row, weight) in &rs[&k] {
                let key = row[..rp].iter().chain(&row[rp + 1..]).copied().collect();
                let weighted = match &coefficient {
                    Some(c) => c.mul(weight)?,
                    None => weight.clone(),
                };
                f.accumulate(key, weighted)?;
            }
        }
        products = products.saturating_add(
            (ls[&class.representative].len() as u128).saturating_mul(f.rows.len() as u128));
        aggregates.push(f);
    }
    // Count the scale multiplications as well as the final products.
    // The remaining allowance for indexing/GCD/aggregation is heuristic.
    if products.saturating_add(scale_products).saturating_add(input.saturating_mul(2)) >= baseline {
        return Ok(None);
    }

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
            let primitive = match class.scale {
                Some(g) if g != 1 => {
                    let Some(n) = lw.quotient_natural() else { return Ok(None); };
                    let Some(p) = S::quotient_from_natural(n / g) else { return Ok(None); };
                    p
                }
                _ => lw.clone(),
            };
            for (rrow, rw) in &aggregate.rows {
                let weight = primitive.mul(rw)?;
                let key = positions.iter().map(|&(is_left, p)| {
                    if is_left { lrow[p] } else { rrow[p] }
                }).collect();
                out.accumulate(key, weight)?;
            }
        }
    }
    Ok(Some(out))
}
