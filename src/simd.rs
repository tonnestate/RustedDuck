//! Optional architecture-specific integer comparisons. No raw pointer
//! escapes this module. The portable core does not require this feature.
#![allow(unsafe_code)]
use crate::predicate::Compare;

const EQ: u8 = 0;
const LT: u8 = 1;
const GT: u8 = 2;

fn scalar<const OP: u8>(a: i64, b: i64) -> bool {
    match OP { EQ => a == b, LT => a < b, GT => a > b, _ => unreachable!() }
}

/// Returns true if all output words were filled. False means use the
/// portable kernel. The output encodes only raw comparisons, not NULLs.
pub(super) fn compare(values: &[i64], rhs: i64, op: Compare, out: &mut [u64]) -> bool {
    assert_eq!(out.len(), values.len() / 64 + usize::from(values.len() % 64 != 0));
    if values.len() < 64 { return false; }
    match op {
        Compare::Eq => dispatch::<EQ, false>(values, rhs, out),
        Compare::Ne => dispatch::<EQ, true>(values, rhs, out),
        Compare::Lt => dispatch::<LT, false>(values, rhs, out),
        Compare::Le => dispatch::<GT, true>(values, rhs, out),
        Compare::Gt => dispatch::<GT, false>(values, rhs, out),
        Compare::Ge => dispatch::<LT, true>(values, rhs, out),
    }
}

fn dispatch<const OP: u8, const INVERT: bool>(values: &[i64], rhs: i64, out: &mut [u64]) -> bool {
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("avx2") {
        // SAFETY: runtime AVX2 detection includes OS support. The slices
        // are valid and disjoint by safe Rust; output length was checked.
        unsafe { avx2::<OP, INVERT>(values, rhs, out); }
        return true;
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    if std::arch::is_aarch64_feature_detected!("neon") {
        // SAFETY: runtime NEON detection and valid slices as above.
        unsafe { neon::<OP, INVERT>(values, rhs, out); }
        return true;
    }
    false
}

#[inline]
fn finish<const OP: u8, const INVERT: bool>(chunk: &[i64], rhs: i64, processed: usize, mut bits: u64) -> u64 {
    for (j, &v) in chunk.iter().enumerate().skip(processed) {
        bits |= u64::from(scalar::<OP>(v, rhs)) << j;
    }
    let live = if chunk.len() == 64 { u64::MAX } else { (1u64 << chunk.len()) - 1 };
    if INVERT { !bits & live } else { bits & live }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn avx2<const OP: u8, const INVERT: bool>(values: &[i64], rhs: i64, out: &mut [u64]) {
    use std::arch::x86_64::*;
    let target = _mm256_set1_epi64x(rhs);
    for (chunk, dst) in values.chunks(64).zip(out.iter_mut()) {
        let processed = chunk.len() / 4 * 4;
        let mut bits = 0u64;
        for i in (0..processed).step_by(4) {
            // SAFETY: i+4 <= chunk.len(); loadu requires no alignment.
            let v = unsafe { _mm256_loadu_si256(chunk.as_ptr().add(i).cast::<__m256i>()) };
            let mask = match OP {
                EQ => _mm256_cmpeq_epi64(v, target),
                LT => _mm256_cmpgt_epi64(target, v),
                GT => _mm256_cmpgt_epi64(v, target),
                _ => unreachable!(),
            };
            bits |= (_mm256_movemask_pd(_mm256_castsi256_pd(mask)) as u64) << i;
        }
        *dst = finish::<OP, INVERT>(chunk, rhs, processed, bits);
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[target_feature(enable = "neon")]
unsafe fn neon<const OP: u8, const INVERT: bool>(values: &[i64], rhs: i64, out: &mut [u64]) {
    use std::arch::aarch64::*;
    let target = vdupq_n_s64(rhs);
    for (chunk, dst) in values.chunks(64).zip(out.iter_mut()) {
        let processed = chunk.len() / 2 * 2;
        let mut bits = 0u64;
        for i in (0..processed).step_by(2) {
            // SAFETY: i+2 <= chunk.len(); source is a valid i64 slice.
            let v = unsafe { vld1q_s64(chunk.as_ptr().add(i)) };
            let mask = match OP {
                EQ => vceqq_s64(v, target),
                LT => vcgtq_s64(target, v),
                GT => vcgtq_s64(v, target),
                _ => unreachable!(),
            };
            let lo = vgetq_lane_u64::<0>(mask) >> 63;
            let hi = vgetq_lane_u64::<1>(mask) >> 63;
            bits |= (lo | (hi << 1)) << i;
        }
        *dst = finish::<OP, INVERT>(chunk, rhs, processed, bits);
    }
}


// Lower the existing strong-Kleene DAG to native register pairs.
// The portable evaluator handles the tail and unsupported processors.
// The caller supplies already-bound, same-length atomic truth masks.
pub(crate) fn filter_masks(
    instructions: &[crate::predicate::Instruction], root: usize,
    atoms: &[Option<std::sync::Arc<crate::predicate::TruthMask>>],
    yes: &mut [u64], no: &mut [u64],
) -> usize {
    assert_eq!(yes.len(), no.len());
    #[cfg(target_arch = "x86_64")]
    if yes.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        // SAFETY: runtime AVX2 detection includes OS support; Rust
        // slices ensure output validity and non-aliasing. Each atomic
        // mask has the checked word count of the originating block.
        return unsafe { filter_avx2(instructions, root, atoms, yes, no) };
    }
    let _ = (instructions, root, atoms);
    0
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn filter_avx2(
    instructions: &[crate::predicate::Instruction], root: usize,
    atoms: &[Option<std::sync::Arc<crate::predicate::TruthMask>>],
    yes: &mut [u64], no: &mut [u64],
) -> usize {
    use crate::predicate::Instruction;
    use std::arch::x86_64::*;
    let end = yes.len() / 4 * 4;
    assert_eq!(atoms.len(), instructions.len());
    for mask in atoms.iter().flatten() {
        assert_eq!(mask.true_words().len(), yes.len());
        assert_eq!(mask.false_words().len(), yes.len());
    }
    let zero = _mm256_setzero_si256();
    let mut registers = vec![(zero, zero); instructions.len()];
    for word in (0..end).step_by(4) {
        for (i, &inst) in instructions.iter().enumerate() {
            let pair = match inst {
                Instruction::Atom(_) | Instruction::Membership(..) => {
                    let mask = atoms[i].as_ref().expect("bound atomic mask");
                    // SAFETY: word+4 <= end <= both slice lengths.
                    unsafe {
                        (_mm256_loadu_si256(mask.true_words().as_ptr().add(word).cast()),
                         _mm256_loadu_si256(mask.false_words().as_ptr().add(word).cast()))
                    }
                }
                Instruction::And(a,b) => {
                    let (at,af) = registers[a];
                    let (bt,bf) = registers[b];
                    (_mm256_and_si256(at,bt), _mm256_or_si256(af,bf))
                }
                Instruction::Or(a,b) => {
                    let (at,af) = registers[a];
                    let (bt,bf) = registers[b];
                    (_mm256_or_si256(at,bt), _mm256_and_si256(af,bf))
                }
                Instruction::Not(a) => {
                    let (t,f) = registers[a];
                    (f,t)
                }
            };
            registers[i] = pair;
        }
        let (t,f) = registers[root];
        // SAFETY: both output slices contain four words at this offset.
        unsafe {
            _mm256_storeu_si256(yes.as_mut_ptr().add(word).cast(),t);
            _mm256_storeu_si256(no.as_mut_ptr().add(word).cast(),f);
        }
    }
    end
}
