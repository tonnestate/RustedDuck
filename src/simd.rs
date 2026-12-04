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

/// Exact packed XOR. Return false on short slices or unsupported CPUs;
/// in that case dst is unchanged and the caller uses its portable loop.
pub(crate) fn xor_packed(dst:&mut [u64],src:&[u64])->bool{
    assert_eq!(dst.len(),src.len());
    if dst.len()<16{return false;}
    #[cfg(target_arch="x86_64")]
    if std::arch::is_x86_feature_detected!("avx2"){
        // SAFETY: feature detection, equal lengths and nonaliasing slices.
        unsafe{xor_packed_avx2(dst,src);}
        return true;
    }
    #[cfg(target_arch="aarch64")]
    if std::arch::is_aarch64_feature_detected!("neon"){
        // SAFETY: same invariants as the AVX2 path.
        unsafe{xor_packed_neon(dst,src);}
        return true;
    }
    false
}

/// GF(2) dot product is parity of the XOR-reduced bitwise AND words.
/// None means the portable implementation must be used.
pub(crate) fn parity_packed(a:&[u64],b:&[u64])->Option<bool>{
    assert_eq!(a.len(),b.len());
    if a.len()<16{return None;}
    #[cfg(target_arch="x86_64")]
    if std::arch::is_x86_feature_detected!("avx2"){
        // SAFETY: feature detection and equal valid slice lengths.
        return Some(unsafe{parity_packed_avx2(a,b)});
    }
    #[cfg(target_arch="aarch64")]
    if std::arch::is_aarch64_feature_detected!("neon"){
        // SAFETY: feature detection and equal valid slice lengths.
        return Some(unsafe{parity_packed_neon(a,b)});
    }
    None
}

#[cfg(target_arch="x86_64")]
#[target_feature(enable="avx2")]
unsafe fn xor_packed_avx2(dst:&mut [u64],src:&[u64]){
    use std::arch::x86_64::*;
    let end=dst.len()/4*4;
    for i in (0..end).step_by(4){
        // SAFETY: i+4 <= end <= both slice lengths. Unaligned loads/stores.
        unsafe{
            let a=_mm256_loadu_si256(dst.as_ptr().add(i).cast());
            let b=_mm256_loadu_si256(src.as_ptr().add(i).cast());
            _mm256_storeu_si256(dst.as_mut_ptr().add(i).cast(),_mm256_xor_si256(a,b));
        }
    }
    for (a,b) in dst[end..].iter_mut().zip(&src[end..]){*a^=*b;}
}

#[cfg(target_arch="x86_64")]
#[target_feature(enable="avx2")]
unsafe fn parity_packed_avx2(a:&[u64],b:&[u64])->bool{
    use std::arch::x86_64::*;
    let end=a.len()/4*4;
    let mut acc=_mm256_setzero_si256();
    for i in (0..end).step_by(4){
        // SAFETY: all four input words are within the valid slices.
        unsafe{
            let x=_mm256_loadu_si256(a.as_ptr().add(i).cast());
            let y=_mm256_loadu_si256(b.as_ptr().add(i).cast());
            acc=_mm256_xor_si256(acc,_mm256_and_si256(x,y));
        }
    }
    let mut lanes=[0u64;4];
    // SAFETY: lanes has exactly 32 writable bytes.
    unsafe{_mm256_storeu_si256(lanes.as_mut_ptr().cast(),acc);}
    let mut reduced=lanes.into_iter().fold(0u64,|x,y|x^y);
    for (&x,&y) in a[end..].iter().zip(&b[end..]){reduced^=x&y;}
    reduced.count_ones()&1!=0
}

#[cfg(target_arch="aarch64")]
#[target_feature(enable="neon")]
unsafe fn xor_packed_neon(dst:&mut [u64],src:&[u64]){
    use std::arch::aarch64::*;
    let end=dst.len()/2*2;
    for i in (0..end).step_by(2){
        // SAFETY: both input words and both destination words are in range.
        unsafe{
            let a=vld1q_u64(dst.as_ptr().add(i));
            let b=vld1q_u64(src.as_ptr().add(i));
            vst1q_u64(dst.as_mut_ptr().add(i),veorq_u64(a,b));
        }
    }
    for (a,b) in dst[end..].iter_mut().zip(&src[end..]){*a^=*b;}
}

#[cfg(target_arch="aarch64")]
#[target_feature(enable="neon")]
unsafe fn parity_packed_neon(a:&[u64],b:&[u64])->bool{
    use std::arch::aarch64::*;
    let end=a.len()/2*2;
    let mut acc=vdupq_n_u64(0);
    for i in (0..end).step_by(2){
        // SAFETY: both loaded words are within the valid slices.
        unsafe{
            let x=vld1q_u64(a.as_ptr().add(i));
            let y=vld1q_u64(b.as_ptr().add(i));
            acc=veorq_u64(acc,vandq_u64(x,y));
        }
    }
    let mut reduced=vgetq_lane_u64::<0>(acc)^vgetq_lane_u64::<1>(acc);
    for (&x,&y) in a[end..].iter().zip(&b[end..]){reduced^=x&y;}
    reduced.count_ones()&1!=0
}

#[cfg(test)]
mod packed_tests{
    use super::*;
    #[test]
    fn native_packed_operations_match_scalar_including_all_tails(){
        for n in 0..70usize{
            let a:Vec<_>=(0..n).map(|i|(i as u64).wrapping_mul(0x9e3779b97f4a7c15)).collect();
            let b:Vec<_>=(0..n).map(|i|(!(i as u64)).rotate_left((i%64) as u32)).collect();
            let expected:Vec<_>=a.iter().zip(&b).map(|(&x,&y)|x^y).collect();
            let parity=a.iter().zip(&b).fold(0u64,|v,(&x,&y)|v^(x&y)).count_ones()&1!=0;
            let mut out=a.clone();
            if xor_packed(&mut out,&b){assert_eq!(out,expected);}
            else{assert_eq!(out,a);}
            if let Some(actual)=parity_packed(&a,&b){assert_eq!(actual,parity);}
        }
    }
}
