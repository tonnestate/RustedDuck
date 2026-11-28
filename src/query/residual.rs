//! Shared-observation SUM over certified residual views (offset / ADD / SUB /
//! MUL over immutable sources). A residual column is expanded into a sparse
//! polynomial over its source columns; SUM(z) is then a linear combination of
//! observations "sum over selected jointly-valid rows of a monomial".
//! Identical observations are computed once per (selection, leaf set) and
//! shared by all residual columns. Cancellation of source terms (w = z - y = x)
//! happens in the coefficients, while the validity mask always covers every
//! source of the ORIGINAL expression, so NULL propagation is preserved.
//! No target vector is allocated. Any unsupported shape returns None and the
//! caller uses the ordinary checked row fold.
use super::*;
use std::collections::{BTreeMap, HashMap};

type Key = [u64; 6];
type Mono = Vec<usize>;
type Terms = BTreeMap<Mono, i128>;
const MAX_DEGREE: usize = 2;

#[derive(Default)]
struct Leaves<'a> { cols: Vec<&'a Column>, keys: Vec<Key> }
impl<'a> Leaves<'a> {
    fn index(&mut self, c: &'a Column) -> usize {
        let k = c.leaf_key();
        if let Some(i) = self.keys.iter().position(|&x| x == k) { return i; }
        self.cols.push(c);
        self.keys.push(k);
        self.cols.len() - 1
    }
}

fn add_term(t: &mut Terms, m: Mono, c: i128) -> Option<()> {
    let e = t.entry(m.clone()).or_insert(0);
    *e = e.checked_add(c)?;
    if *e == 0 { t.remove(&m); }
    Some(())
}

fn expand<'a>(c: &'a Column, l: &mut Leaves<'a>) -> Option<Terms> {
    let mut out = Terms::new();
    if let Some((s, d)) = c.offset_parts() {
        out = expand(s, l)?;
        add_term(&mut out, vec![], d as i128)?;
    } else if let Some((a, b, op)) = c.binary_parts() {
        let (ta, tb) = (expand(a, l)?, expand(b, l)?);
        match op {
            ViewOp::Add | ViewOp::Sub => {
                for (m, k) in ta { add_term(&mut out, m, k)?; }
                for (m, k) in tb { add_term(&mut out, m, if op == ViewOp::Add { k } else { k.checked_neg()? })?; }
            }
            ViewOp::Mul => {
                for (ma, ka) in &ta {
                    for (mb, kb) in &tb {
                        let mut m = ma.clone();
                        m.extend_from_slice(mb);
                        if m.len() > MAX_DEGREE { return None; }
                        m.sort_unstable();
                        add_term(&mut out, m, ka.checked_mul(*kb)?)?;
                    }
                }
            }
        }
    } else if let Some(v) = c.constant_value() {
        add_term(&mut out, vec![], v as i128)?;
    } else {
        let i = l.index(c);
        out.insert(vec![i], 1);
    }
    Some(out)
}

#[derive(Default)]
struct MaskObs {
    words: Option<Vec<u64>>,
    count: usize,
    moments: Option<SelectionMoments>,
    sums: HashMap<Vec<Key>, Option<i128>>,
}

/// Per selection cache shared by every residual column of one aggregate.
#[derive(Default)]
pub(super) struct Observations {
    masks: HashMap<Vec<Key>, MaskObs>,
    /// Source values read while computing observations (instrumentation).
    pub value_reads: usize,
    /// Distinct observations computed (not served from the cache).
    pub computed: usize,
}

fn build_mask(sel: Selection<'_>, leaves: &Leaves<'_>) -> MaskObs {
    let mut words: Option<Vec<u64>> = sel.words.map(|w| w.to_vec());
    for c in &leaves.cols {
        if let Some(v) = c.validity_words() {
            match &mut words {
                Some(w) => w.iter_mut().zip(v).for_each(|(a, &b)| *a &= b),
                None => words = Some(v.to_vec()),
            }
        }
    }
    let count = match &words {
        None => sel.count,
        Some(w) => w.iter().map(|x| x.count_ones() as usize).sum(),
    };
    MaskObs { words, count, moments: None, sums: HashMap::new() }
}

fn polynomial(c: &Column) -> Option<[i128; 3]> {
    if let Some((a, b)) = c.affine_parameters() { return Some([a as i128, b as i128, 0]); }
    c.quadratic_parameters().map(|(a, b, d)| [a as i128, b as i128, d as i128])
}

/// Exact SUM of `col` over the selected rows, or None when unsupported or
/// when an intermediate i128 value would overflow. Callers must have
/// verified `col` has at least one selected valid row.
pub(super) fn sum(col: &Column, sel: Selection<'_>, obs: &mut Observations) -> Option<i128> {
    let mut leaves = Leaves::default();
    let terms = expand(col, &mut leaves)?;
    let mut mask_key = leaves.keys.clone();
    mask_key.sort_unstable();
    let Observations { masks, value_reads, computed } = obs;
    let mask = masks.entry(mask_key).or_insert_with(|| build_mask(sel, &leaves));
    let mut total: i128 = 0;
    for (mono, coef) in &terms {
        let mut ck: Vec<Key> = mono.iter().map(|&i| leaves.keys[i]).collect();
        ck.sort_unstable();
        let v = match mask.sums.get(&ck) {
            Some(v) => *v,
            None => {
                let v = observe(mono, &leaves, mask, sel.count, value_reads);
                *computed += 1;
                mask.sums.insert(ck, v);
                v
            }
        }?;
        total = total.checked_add(coef.checked_mul(v)?)?;
    }
    Some(total)
}

fn observe(mono: &Mono, leaves: &Leaves<'_>, m: &mut MaskObs, rows: usize, reads: &mut usize) -> Option<i128> {
    if mono.is_empty() { return Some(m.count as i128); }
    let msel = Selection { count: rows, words: m.words.as_deref() };
    let polys: Option<Vec<[i128; 3]>> = mono.iter().map(|&i| polynomial(leaves.cols[i])).collect();
    // Polynomial leaves: degree 1 (M0, M1, M2) or affine x affine.
    if let Some(p) = &polys {
        let mo = m.moments.get_or_insert_with(|| msel.moments());
        let m1 = mo.index_sum;
        let m2 = *mo.pair_sum.get_or_insert_with(|| msel.pair_moment(m1));
        let n = m.count as i128;
        if p.len() == 1 {
            return Some(p[0][0] * n + p[0][1] * m1 + p[0][2] * m2);
        }
        if p.iter().all(|q| q[2] == 0) {
            // (a1 + b1 i)(a2 + b2 i); sum i^2 = 2*M2 + M1
            let s2 = 2 * m2 + m1;
            return Some(p[0][0] * p[1][0] * n + (p[0][0] * p[1][1] + p[1][0] * p[0][1]) * m1 + p[0][1] * p[1][1] * s2);
        }
    }
    let mut acc: i128 = 0;
    // Flat sources: direct slice indexing over the joint mask. NULL slots
    // are excluded by the mask, so only valid values are ever read.
    let flats: Option<Vec<&[i64]>> = mono.iter().map(|&i| leaves.cols[i].flat_values()).collect();
    if let Some(f) = flats {
        *reads += m.count * mono.len();
        let one = |row: usize| -> Option<i128> {
            let mut prod = f[0][row] as i128;
            if f.len() == 2 { prod = prod.checked_mul(f[1][row] as i128)?; }
            Some(prod)
        };
        if let Some(words) = msel.words {
            for (wi, &w0) in words.iter().enumerate() {
                let mut w = w0;
                while w != 0 {
                    let row = wi * 64 + w.trailing_zeros() as usize;
                    w &= w - 1;
                    acc = acc.checked_add(one(row)?)?;
                }
            }
        } else {
            for row in 0..rows { acc = acc.checked_add(one(row)?)?; }
        }
        return Some(acc);
    }
    for row in msel.rows() {
        let mut prod: i128 = 1;
        for &i in mono {
            prod = prod.checked_mul(leaves.cols[i].get(row)? as i128)?;
        }
        acc = acc.checked_add(prod)?;
    }
    *reads += m.count * mono.len();
    Some(acc)
}
