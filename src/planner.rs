//! Lightweight admission and execution planning for the exact factor kernel.
//! Structural information and a bounded sample choose at most one expensive
//! reduction. Samples never authorize a semantic rewrite: the selected
//! kernel must independently establish its exact algebraic conditions.
use crate::{basis, quotient, reduce, substitution, Error, Factor, Key, Semiring, Var};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(super) type Row<'a, S> = (&'a [Key], &'a S);
pub(super) type Slices<'a, S> = BTreeMap<Key, Vec<Row<'a, S>>>;

// Initial engineering limits, not calibrated latency parameters.
const MAX_INDEX_ROWS: u128 = 250_000;
pub(super) const MAX_BASIS_ROWS: u128 = 100_000;
const SAMPLE_KEYS: usize = 16;
const SAMPLE_COORDINATES: usize = 16;
const SAMPLE_ROWS: usize = 4096;
const MAX_SAMPLE_RANK: usize = 8;
const PRIME: u128 = 65521;

fn slices<S: Semiring>(f: &Factor<S>, pos: usize) -> Slices<'_, S> {
    let mut out: Slices<'_, S> = BTreeMap::new();
    for (row, weight) in &f.rows {
        out.entry(row[pos]).or_default().push((row.as_slice(), weight));
    }
    out
}

/// One set of indexes shared by the admission probe and selected kernel.
/// Only applies when the eliminated variable is the sole shared coordinate.
pub(super) struct Pair<'a, S> {
    pub(super) left: &'a Factor<S>,
    pub(super) right: &'a Factor<S>,
    pub(super) lp: usize,
    pub(super) rp: usize,
    pub(super) ls: Slices<'a, S>,
    pub(super) rs: Slices<'a, S>,
    pub(super) input: u128,
    pub(super) baseline: u128,
    pub(super) matched: usize,
}

impl<'a, S: Semiring> Pair<'a, S> {
    fn new(a: &'a Factor<S>, b: &'a Factor<S>, var: Var) -> Option<Self> {
        let (left, right) = if a.rows.len() <= b.rows.len() { (a, b) } else { (b, a) };
        let lp = left.scope.binary_search(&var).ok()?;
        let rp = right.scope.binary_search(&var).ok()?;
        if left.scope.len() <= 1 || right.scope.len() <= 1
            || left.scope.iter().any(|v| *v != var && right.scope.binary_search(v).is_ok())
        {
            return None;
        }
        let input = (left.rows.len() as u128).saturating_add(right.rows.len() as u128);
        let upper = (left.rows.len() as u128).saturating_mul(right.rows.len() as u128);
        if input < 128 || input > MAX_INDEX_ROWS || upper <= input.saturating_mul(4) {
            return None;
        }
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
        Some(Self { left, right, lp, rp, ls, rs, input, baseline, matched })
    }

    /// Deterministic evenly spaced matching keys, at most SAMPLE_KEYS.
    fn sample(&self) -> Vec<Key> {
        let count = self.matched.min(SAMPLE_KEYS);
        if count == 0 { return Vec::new(); }
        let targets: Vec<usize> = (0..count)
            .map(|i| ((i as u128 * self.matched as u128) / count as u128) as usize)
            .collect();
        let mut result = Vec::with_capacity(count);
        for (i, &k) in self.ls.keys().filter(|k| self.rs.contains_key(*k)).enumerate() {
            if result.len() == count { break; }
            if i == targets[result.len()] { result.push(k); }
        }
        result
    }

    /// Reuse the prepared indexes for ordinary sole-key contraction.
    /// No quotient or rational arithmetic is used here.
    fn direct(&self, var: Var) -> Result<Factor<S>, Error> {
        let mut scope: Vec<Var> = self.left.scope.iter().chain(&self.right.scope)
            .copied().filter(|&v| v != var).collect();
        scope.sort_unstable();
        let positions: Vec<(bool, usize)> = scope.iter().map(|v| {
            match self.left.scope.binary_search(v) {
                Ok(p) => (true, p),
                Err(_) => (false, self.right.scope.binary_search(v).expect("right scope")),
            }
        }).collect();
        let mut out = Factor { scope, rows: BTreeMap::new() };
        for (k, lrows) in &self.ls {
            let Some(rrows) = self.rs.get(k) else { continue; };
            for &(lrow, lw) in lrows {
                for &(rrow, rw) in rrows {
                    let key = positions.iter().map(|&(is_left, p)| {
                        if is_left { lrow[p] } else { rrow[p] }
                    }).collect();
                    out.accumulate(key, lw.mul(rw)?)?;
                }
            }
        }
        Ok(out)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PairPlan { Direct, Quotient, Basis }

fn boundary(row: &[Key], pos: usize) -> Vec<Key> {
    row[..pos].iter().chain(&row[pos + 1..]).copied().collect()
}

fn pow_mod(mut a: u128, mut n: u128) -> u128 {
    let mut r = 1u128;
    while n != 0 {
        if n & 1 != 0 { r = r * a % PRIME; }
        a = a * a % PRIME;
        n >>= 1;
    }
    r
}

/// Rank of a tiny projected sample modulo PRIME. This is solely a cost
/// signal, not a rank certificate over Q. Projection and reduction modulo
/// a prime may hide rank. The exact basis kernel still verifies everything.
fn sample_rank<S: Semiring>(pair: &Pair<'_, S>, sample: &[Key]) -> Option<usize> {
    let mut coordinates = BTreeSet::new();
    'collect: for k in sample {
        for &(row, _) in &pair.ls[k] {
            coordinates.insert(boundary(row, pair.lp));
            if coordinates.len() == SAMPLE_COORDINATES { break 'collect; }
        }
    }
    let coords: BTreeMap<Vec<Key>, usize> = coordinates.into_iter().enumerate()
        .map(|(i, k)| (k, i)).collect();
    let mut matrix = Vec::with_capacity(sample.len());
    for k in sample {
        let mut vector = vec![0u128; coords.len()];
        for &(row, weight) in &pair.ls[k] {
            if let Some(&j) = coords.get(&boundary(row, pair.lp)) {
                vector[j] = weight.quotient_natural()? % PRIME;
            }
        }
        matrix.push(vector);
    }
    let mut rank = 0;
    for col in 0..coords.len() {
        let Some(p) = (rank..matrix.len()).find(|&i| matrix[i][col] != 0) else { continue; };
        matrix.swap(rank, p);
        let inverse = pow_mod(matrix[rank][col], PRIME - 2);
        for j in col..coords.len() { matrix[rank][j] = matrix[rank][j] * inverse % PRIME; }
        let pivot = matrix[rank].clone();
        for row in matrix.iter_mut().skip(rank + 1) {
            let c = row[col];
            if c == 0 { continue; }
            for j in col..coords.len() {
                row[j] = (row[j] + PRIME - c * pivot[j] % PRIME) % PRIME;
            }
        }
        rank += 1;
        if rank > MAX_SAMPLE_RANK { return Some(rank); }
        if rank == matrix.len() { break; }
    }
    Some(rank)
}

fn choose_pair<S: Semiring>(pair: &Pair<'_, S>) -> PairPlan {
    if pair.matched < 2 || pair.baseline <= pair.input.saturating_mul(4) {
        return PairPlan::Direct;
    }
    let sample = pair.sample();
    let sampled_rows = sample.iter().fold(0usize, |n, k| n.saturating_add(pair.ls[k].len()));
    if sampled_rows > SAMPLE_ROWS { return PairPlan::Direct; }

    // Equality/primitive-ray checks are cheaper than rational elimination.
    // Require at least 25% duplicate profiles in the sample.
    if quotient::sample_duplicates(pair, &sample).saturating_mul(4) >= sample.len() {
        return PairPlan::Quotient;
    }
    if pair.input <= MAX_BASIS_ROWS
        && pair.matched >= 3
        && pair.baseline > pair.input.saturating_mul(8)
        && S::quotient_from_natural(1).is_some()
    {
        if let Some(rank) = sample_rank(pair, &sample) {
            if rank > 0 && rank <= MAX_SAMPLE_RANK && rank < sample.len() {
                return PairPlan::Basis;
            }
        }
    }
    PairPlan::Direct
}

pub(super) fn contract_pair<S: Semiring>(
    a: &Factor<S>, b: &Factor<S>, var: Var,
) -> Result<Factor<S>, Error> {
    let Some(pair) = Pair::new(a, b, var) else { return a.contract(b, Some(var)); };
    let probe=crate::incremental_join::prepare(&pair,var);
    if let Some(result)=probe.as_ref().and_then(|p|p.reuse(&pair)){
        return Ok(result);
    }
    let optimized = match choose_pair(&pair) {
        PairPlan::Direct => None,
        PairPlan::Quotient => quotient::try_contract(&pair, var).ok().flatten(),
        PairPlan::Basis => basis::try_contract(&pair),
    };
    // Never attempt another expensive method after rejection.
    let out=match optimized {
        Some(out) => Ok(out),
        None => {
            // On a checked failure, use the pre-existing ordinary order
            // as well; the exact semiring API is not a SQL error contract.
            match pair.direct(var) {
                Ok(out) => Ok(out),
                Err(_) => a.contract(b, Some(var)),
            }
        }
    }?;
    if let Some(probe)=probe{probe.remember(&out);}
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SelectorPlan { Substitute(usize), Rekey(usize) }

fn choose_selector<S: Semiring>(bucket: &[&Factor<S>], var: Var) -> Option<SelectorPlan> {
    bucket.iter().enumerate().filter_map(|(i, h)| {
        let determinant_present = h.scope.iter().filter(|&&d| d != var)
            .all(|d| bucket.iter().all(|g| g.scope.binary_search(d).is_ok()));
        let plan = if determinant_present {
            SelectorPlan::Substitute(i)
        } else if bucket.len() >= 3 && h.scope.len() == 2 {
            SelectorPlan::Rekey(i)
        } else {
            return None;
        };
        let preference = if determinant_present { 0 } else { 1 };
        Some(((h.rows.len(), preference, h.scope.len(), i), plan))
    }).min_by_key(|(score, _)| *score).map(|(_, plan)| plan)
}

/// Decide structurally before touching row data. Try at most one selector;
/// rejection proceeds to conventional contraction (whose final binary step
/// has its own independent, bounded admission decision).
pub(super) fn execute_bucket<S: Semiring>(
    bucket: Vec<&Factor<S>>, var: Var,
) -> Result<Vec<Factor<S>>, Error> {
    let probe=crate::incremental_bucket::prepare(&bucket,var);
    if let Some(result)=probe.as_ref().and_then(|p|p.reuse::<S>()){
        return Ok(result);
    }
    let result=execute_bucket_uncached(bucket,var)?;
    if let Some(probe)=probe{probe.remember(&result);}
    Ok(result)
}
fn execute_bucket_uncached<S: Semiring>(
    mut bucket: Vec<&Factor<S>>, var: Var,
) -> Result<Vec<Factor<S>>, Error> {
    if bucket.is_empty() { return Err(Error::MissingVariable(var)); }
    if bucket.len() == 1 { return Ok(vec![bucket[0].sum_out(var)?]); }
    bucket.sort_by_key(|f| f.rows.len());
    if bucket.iter().all(|f| f.scope.len() == 1) {
        return Ok(vec![reduce::unary_bucket(&bucket)?]);
    }
    let reduced = match choose_selector(&bucket, var) {
        Some(SelectorPlan::Substitute(i)) => substitution::try_substitute(&bucket, var, i),
        Some(SelectorPlan::Rekey(i)) => substitution::try_rekey(&bucket, var, i),
        None => None,
    };
    if let Some(factors) = reduced { return Ok(factors); }

    let mut acc = (*bucket[0]).clone();
    for f in &bucket[1..bucket.len()-1] { acc = acc.join(*f)?; }
    Ok(vec![acc.join_sum_out(bucket[bucket.len()-1], var)?])
}

/// Compare elimination costs using observed support, when the complete
/// histogram construction is within a small explicit work budget.
/// For v with factors F_i, sum_k product_i n_i(k) counts all combinations
/// consistent on v; other shared coordinates can only reduce that number.
/// The metric ignores weights (multiplicities), which affect result values,
/// not the number of stored factor rows. It is not a latency prediction.
pub(super) fn next_variable<S: Semiring>(factors: &[Factor<S>], retained: &[Var]) -> Option<Var> {
    const MAX_HISTOGRAM_CELLS:usize=32_768;
    struct Candidate {
        cartesian:u128,
        input:u128,
        boundary:BTreeSet<Var>,
        positions:Vec<(usize,usize)>,
    }
    let mut candidates=BTreeMap::<Var,Candidate>::new();
    let mut work=0usize;
    for (i,f) in factors.iter().enumerate() {
        for (pos,&v) in f.scope.iter().enumerate() {
            if retained.binary_search(&v).is_ok() {continue;}
            let c=candidates.entry(v).or_insert_with(||Candidate {
                cartesian:1,input:0,boundary:BTreeSet::new(),positions:Vec::new()
            });
            c.cartesian=c.cartesian.saturating_mul(f.rows.len() as u128);
            c.input=c.input.saturating_add(f.rows.len() as u128);
            c.boundary.extend(f.scope.iter().copied().filter(|&u|u!=v));
            c.positions.push((i,pos));
            work=work.saturating_add(f.rows.len());
        }
    }
    // Compare every candidate under one shared analysis allowance.
    // Never mix exact semantic scores with unanalysed proxy scores.
    // On exhaustion retain the previous histogram/Cartesian planner.
    if candidates.len()>=2 && work<=crate::semantic::MAX_ANALYSIS_WORK {
        let mut remaining=crate::semantic::MAX_ANALYSIS_WORK;
        let mut best=None;
        let mut complete=true;
        for (&v,c) in &candidates {
            let bucket=c.positions.iter().map(|&(i,_)|&factors[i]).collect();
            let Some(cost)=crate::semantic::profile(bucket,v,&mut remaining) else {
                complete=false;
                break;
            };
            // Zero is a certified empty bucket. Otherwise account for
            // arithmetic work and intermediate information separately.
            let score=(cost.compatible!=0,cost.work.saturating_add(cost.peak_cells),
                cost.peak_cells,cost.states,c.boundary.len(),v);
            if best.as_ref().map_or(true,|old|score<*old) {best=Some(score);}
            if cost.compatible==0 {return Some(v);}
        }
        if complete {
            if let Some(score)=best {return Some(score.5);}
        }
    }
    if candidates.len()<2 || work>MAX_HISTOGRAM_CELLS {
        return candidates.iter().min_by_key(|(v,c)|(c.cartesian,c.boundary.len(),**v)).map(|(&v,_)|v);
    }

    candidates.iter().map(|(&v,c)| {
        let mut histograms=Vec::<HashMap<Key,u128>>::with_capacity(c.positions.len());
        for &(i,pos) in &c.positions {
            let mut h=HashMap::<Key,u128>::new();
            for row in factors[i].rows.keys() {*h.entry(row[pos]).or_default()+=1;}
            histograms.push(h);
        }
        histograms.sort_by_key(|h|h.len());
        let mut matched=0u128;
        if let Some(first)=histograms.first() {
            'key: for (k,&n) in first {
                let mut product=n;
                for h in &histograms[1..] {
                    match h.get(k) {
                        Some(&m)=>product=product.saturating_mul(m),
                        None=>continue 'key,
                    }
                }
                matched=matched.saturating_add(product);
            }
        }
        // A shared-key-only count may be large while a unary bucket
        // needs only support intersection; price the actual unary kernel.
        let unary=c.positions.iter().all(|&(i,_)|factors[i].scope.len()==1);
        let work=if unary {c.input} else {c.input.saturating_add(matched)};
        ((matched!=0,work,c.boundary.len(),matched,v),v)
    }).min_by_key(|(score,_)|*score).map(|(_,v)|v)
}
