//! Exact version-payload codecs for explicitly tagged i64 vectors.
//! No interpretation of arbitrary text, JSON or SQL BLOBs is inferred.
//! Polynomial coefficients are finite differences in i128. Every candidate
//! is checked against every input lane; all reconstructed lanes fit i64.

const VECTOR_MAGIC: &[u8; 8] = b"RDI64V01";
const HEADER: usize = 16;

#[derive(Clone, Copy, Debug)]
pub(super) struct Vector<'a> {
    bytes: &'a [u8],
    len: usize,
}

impl<'a> Vector<'a> {
    pub(super) fn parse(bytes: &'a [u8]) -> Option<Self> {
        if bytes.get(..8)? != VECTOR_MAGIC { return None; }
        let len = usize::try_from(u64::from_le_bytes(bytes.get(8..16)?.try_into().ok()?)).ok()?;
        if encoded_len(len)? != bytes.len() { return None; }
        Some(Self { bytes, len })
    }
    pub(super) fn len(self) -> usize { self.len }
    fn lane(self, i: usize) -> i64 {
        debug_assert!(i < self.len);
        let start = HEADER + i * 8;
        i64::from_le_bytes(self.bytes[start..start + 8].try_into().expect("validated lane"))
    }
}

pub(super) fn encoded_len(n: usize) -> Option<usize> {
    n.checked_mul(8)?.checked_add(HEADER)
}

fn header(n: usize) -> Vec<u8> {
    let mut out = VECTOR_MAGIC.to_vec();
    out.extend_from_slice(&(n as u64).to_le_bytes());
    out
}

/// Canonical numeric payload, independent of host endianness.
pub fn encode_i64_vector(values: &[i64]) -> Vec<u8> {
    let mut out = header(values.len());
    for v in values { out.extend_from_slice(&v.to_le_bytes()); }
    out
}

/// Returns None unless the complete payload has the exact numeric format.
pub fn decode_i64_vector(bytes: &[u8]) -> Option<Vec<i64>> {
    let v = Vector::parse(bytes)?;
    Some((0..v.len()).map(|i| v.lane(i)).collect())
}

pub(super) type Coefficients = [i128; 3];

/// Newton basis: a + b*i + c*binom(i,2). Iterate differences rather than
/// multiplying a potentially malicious coefficient by a large index.
fn advance(value: &mut i128, step: &mut i128, second: i128, more: bool) -> Option<()> {
    *value = value.checked_add(*step)?;
    if more { *step = step.checked_add(second)?; }
    Some(())
}

fn polynomial(n: usize, f: impl Fn(usize) -> i128) -> Option<Coefficients> {
    if n < 3 { return None; }
    let a = f(0);
    let b = f(1).checked_sub(a)?;
    let c = f(2).checked_sub(f(1))?.checked_sub(b)?;
    let mut value = a;
    let mut step = b;
    for i in 0..n {
        if f(i) != value { return None; }
        if i + 1 < n { advance(&mut value, &mut step, c, i + 2 < n)?; }
    }
    Some([a, b, c])
}

#[derive(Debug, Eq, PartialEq)]
pub(super) enum Codec {
    Raw,
    Polynomial { count: usize, coefficients: Coefficients },
    Relative { base: usize, coefficients: Coefficients },
    Sparse { base: usize, edits: Vec<(usize, i64)> },
}

/// Inspect at most one previous vector of the same length. Encoded byte
/// costs include the fields after the common mode byte; no speculative
/// candidate may cost as much as the raw representation.
pub(super) fn choose(payload: &[u8], previous: Option<(usize, Vector<'_>)>) -> Codec {
    let Some(v) = Vector::parse(payload) else { return Codec::Raw; };
    let raw = payload.len().saturating_add(8);
    let mut best = Codec::Raw;
    let mut cost = raw;
    const POLY_BYTES: usize = 8 + 3 * 16;
    if POLY_BYTES < cost {
        if let Some(coefficients) = polynomial(v.len(), |i| i128::from(v.lane(i))) {
            best = Codec::Polynomial { count: v.len(), coefficients };
            cost = POLY_BYTES;
        }
    }
    if let Some((id, base)) = previous.filter(|(_, b)| b.len() == v.len()) {
        if POLY_BYTES < cost {
            if let Some(coefficients) = polynomial(v.len(), |i| {
                i128::from(v.lane(i)) - i128::from(base.lane(i))
            }) {
                best = Codec::Relative { base: id, coefficients };
                cost = POLY_BYTES;
            }
        }
        // Sparse replacement: base id, edit count, sorted (index,i64).
        if cost > 32 {
            let max_edits = (cost - 17) / 16;
            let mut edits = Vec::new();
            for i in 0..v.len() {
                let target = v.lane(i);
                if target != base.lane(i) {
                    if edits.len() == max_edits { return best; }
                    edits.push((i, target));
                }
            }
            if !edits.is_empty() && 16 + 16 * edits.len() < cost {
                best = Codec::Sparse { base: id, edits };
            }
        }
    }
    best
}

/// Decode a certified polynomial or relative polynomial. Caller checks
/// per-payload and cumulative decoded-byte limits before invoking this.
pub(super) fn reconstruct(n: usize, coefficients: Coefficients, base: Option<Vector<'_>>)
    -> Option<Vec<u8>>
{
    if base.map_or(false, |b| b.len() != n) { return None; }
    let size = encoded_len(n)?;
    let mut out = header(n);
    out.reserve_exact(size - HEADER);
    let [mut value, mut step, second] = coefficients;
    for i in 0..n {
        let lane = match base {
            Some(b) => i128::from(b.lane(i)).checked_add(value)?,
            None => value,
        };
        out.extend_from_slice(&i64::try_from(lane).ok()?.to_le_bytes());
        if i + 1 < n { advance(&mut value, &mut step, second, i + 2 < n)?; }
    }
    Some(out)
}

/// Canonical sorted sparse replacement. Reject duplicate/out-of-order
/// indices, redundant edits and empty patches.
pub(super) fn reconstruct_sparse(base: Vector<'_>, edits: &[(usize, i64)]) -> Option<Vec<u8>> {
    if edits.is_empty() { return None; }
    let mut out = base.bytes.to_vec();
    let mut previous = None;
    for &(i, v) in edits {
        if i >= base.len() || previous.map_or(false, |p| p >= i) || base.lane(i) == v {
            return None;
        }
        let start = HEADER + 8 * i;
        out[start..start + 8].copy_from_slice(&v.to_le_bytes());
        previous = Some(i);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_format_and_direct_polynomial() {
        let values: Vec<_> = (0..100).map(|i| 7 - 2*i + 3*i*(i-1)/2).collect();
        let data = encode_i64_vector(&values);
        assert_eq!(decode_i64_vector(&data), Some(values));
        assert_eq!(choose(&data, None), Codec::Polynomial { count: 100, coefficients: [7,-2,3] });
        assert_eq!(reconstruct(100, [7,-2,3], None), Some(data.clone()));
        assert!(decode_i64_vector(&data[..data.len()-1]).is_none());
        assert_eq!(choose(b"ordinary knowledge", None), Codec::Raw);
    }

    #[test]
    fn relative_polynomial_and_sparse() {
        let values: Vec<i64> = (0..100).map(|i| i*i*i - 5*(i%7)).collect();
        let base = encode_i64_vector(&values);
        let b = Vector::parse(&base).unwrap();
        let target: Vec<_> = values.iter().enumerate().map(|(i, v)| v + 3*i as i64 + 2).collect();
        let bytes = encode_i64_vector(&target);
        assert_eq!(choose(&bytes, Some((4,b))), Codec::Relative { base:4, coefficients:[2,3,0] });
        assert_eq!(reconstruct(100,[2,3,0],Some(b)), Some(bytes));
        let mut target = values;
        target[5] = i64::MAX;
        let bytes = encode_i64_vector(&target);
        assert_eq!(choose(&bytes,Some((4,b))), Codec::Sparse { base:4, edits:vec![(5,i64::MAX)] });
        assert_eq!(reconstruct_sparse(b,&[(5,i64::MAX)]),Some(bytes));
        assert!(reconstruct_sparse(b,&[(5,1),(5,2)]).is_none());
        assert!(reconstruct_sparse(b,&[(100,1)]).is_none());
        assert!(reconstruct_sparse(b,&[(5,b.lane(5))]).is_none());
    }

    #[test]
    fn extreme_relative_difference_and_overflow() {
        let base = encode_i64_vector(&vec![i64::MIN; 100]);
        let b = Vector::parse(&base).unwrap();
        let d = i128::from(i64::MAX) - i128::from(i64::MIN);
        assert_eq!(reconstruct(100,[d,0,0],Some(b)),Some(encode_i64_vector(&vec![i64::MAX;100])));
        assert!(reconstruct(100,[d+1,0,0],Some(b)).is_none());
        assert!(reconstruct(3,[0,i128::MAX,1],None).is_none());
        assert!(encoded_len(usize::MAX).is_none());
    }
}
