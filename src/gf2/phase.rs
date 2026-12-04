//! Quadratic Boolean phases and exact Gauss sums over GF(2).
//! T272: evaluate quadratic characters by symplectic elimination;
//! expand independent phase constraints only, never individual input points.
use super::{mask, validate, reduce_support, BinaryWeight, Gf2Error};
use super::mobius::AffineSpace;
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct QuadraticPhase {
    width: usize,
    linear: u128,
    // Row i stores coefficients of x_i x_j only for j > i.
    upper: Vec<u128>,
    constant: bool,
}

impl QuadraticPhase {
    pub fn new(width: usize) -> Result<Self, Gf2Error> {
        validate(width, &[])?;
        Ok(Self { width, linear: 0, upper: vec![0; width], constant: false })
    }

    pub fn width(&self) -> usize { self.width }

    pub fn toggle_constant(&mut self) { self.constant ^= true; }

    pub fn add_linear(&mut self, form: u128, offset: bool) -> Result<(), Gf2Error> {
        validate(self.width, &[form])?;
        self.linear ^= form;
        self.constant ^= offset;
        Ok(())
    }

    /// XOR in (a.x + alpha)(b.x + beta), using x_i^2 = x_i.
    pub fn add_product(&mut self, a: u128, alpha: bool, b: u128, beta: bool)
        -> Result<(), Gf2Error>
    {
        validate(self.width, &[a,b])?;
        self.linear ^= a & b;
        if alpha { self.linear ^= b; }
        if beta { self.linear ^= a; }
        self.constant ^= alpha & beta;
        let mut active = a | b;
        while active != 0 {
            let i = active.trailing_zeros() as usize;
            active &= active - 1;
            let mut row = 0;
            if a >> i & 1 != 0 { row ^= b; }
            if b >> i & 1 != 0 { row ^= a; }
            self.upper[i] ^= row & !mask(i+1);
        }
        Ok(())
    }

    pub fn xor_assign(&mut self, rhs: &Self) -> Result<(), Gf2Error> {
        if self.width != rhs.width { return Err(Gf2Error::InvalidShape); }
        self.linear ^= rhs.linear;
        self.constant ^= rhs.constant;
        for (a,b) in self.upper.iter_mut().zip(&rhs.upper) { *a ^= *b; }
        Ok(())
    }

    fn homogeneous(&self, x: u128) -> bool {
        let mut parity = (self.linear & x).count_ones() & 1;
        let mut active = x;
        while active != 0 {
            let i = active.trailing_zeros() as usize;
            active &= active - 1;
            parity ^= (self.upper[i] & x).count_ones() & 1;
        }
        parity != 0
    }

    pub fn evaluate(&self, x: u128) -> Result<bool, Gf2Error> {
        validate(self.width, &[x])?;
        Ok(self.homogeneous(x) ^ self.constant)
    }

    fn pivot(&self) -> Option<usize> {
        for (i,&row) in self.upper.iter().enumerate().rev() {
            if row != 0 { return Some(129 + 128*i + (127-row.leading_zeros()) as usize); }
        }
        if self.linear != 0 { Some(1 + (127-self.linear.leading_zeros()) as usize) }
        else if self.constant { Some(0) } else { None }
    }

    /// Boolean ANF of a local zero/one table's forbidden indicator.
    /// A cubic term cannot be represented here and declines explicitly.
    pub fn from_indicator(width: usize, factor: &BinaryWeight<'_>)
        -> Result<Option<Self>, Gf2Error>
    {
        let n = factor.forms.len();
        if !(1..=3).contains(&n) || factor.weights.len() != 1usize << n {
            return Err(Gf2Error::InvalidShape);
        }
        validate(width, factor.forms)?;
        if factor.weights.iter().any(|&v| v > 1) { return Ok(None); }
        let mut anf: Vec<bool> = factor.weights.iter().map(|&v| v == 0).collect();
        for bit in 0..n {
            for i in 0..anf.len() {
                if i & (1<<bit) != 0 { let prior = anf[i ^ (1<<bit)]; anf[i] ^= prior; }
            }
        }
        let mut phase = Self::new(width)?;
        for (i,&active) in anf.iter().enumerate() {
            if !active { continue; }
            let indices: Vec<_> = (0..n).filter(|&j| i & (1<<j) != 0).collect();
            match indices.as_slice() {
                [] => phase.toggle_constant(),
                &[a] => phase.add_linear(factor.forms[a], false)?,
                &[a,b] => phase.add_product(factor.forms[a], false, factor.forms[b], false)?,
                _ => return Ok(None),
            }
        }
        Ok(Some(phase))
    }
}

/// Signed power of two, including 2^128 without integer overflow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GaussSum { Zero, Power { negative: bool, exponent: usize } }

fn affine_coordinates(space: &AffineSpace) -> (u128, Vec<u128>) {
    let mut pivots = 0u128;
    let mut offset = 0u128;
    for &(row,rhs) in space.equations() {
        let pivot = 1u128 << (127-row.leading_zeros());
        pivots |= pivot;
        if rhs { offset |= pivot; }
    }
    let mut basis = Vec::new();
    for j in 0..space.width() {
        let bit = 1u128 << j;
        if pivots & bit != 0 { continue; }
        let mut v = bit;
        for &(row,_) in space.equations() {
            if row & bit != 0 { v |= 1u128 << (127-row.leading_zeros()); }
        }
        basis.push(v);
    }
    (offset,basis)
}

/// Sum (-1)^q on an affine space. Eliminate symplectic pairs of the
/// polar form B; a nontrivial radical character cancels the entire sum.
/// Each pair contributes +/-2 and each trivial radical direction 2.
pub fn gauss_sum(phase: &QuadraticPhase, space: &AffineSpace)
    -> Result<GaussSum, Gf2Error>
{
    if phase.width != space.width() { return Err(Gf2Error::InvalidShape); }
    let (offset,mut basis) = affine_coordinates(space);
    let mut negative = phase.evaluate(offset)?;
    let q = |v| phase.homogeneous(offset ^ v) ^ phase.homogeneous(offset);
    let polar = |a,b| phase.homogeneous(a ^ b) ^ phase.homogeneous(a) ^ phase.homogeneous(b);
    let mut pairs = 0;
    while !basis.is_empty() {
        let a = basis.pop().unwrap();
        if let Some(i) = basis.iter().position(|&b| polar(a,b)) {
            let b = basis.swap_remove(i);
            negative ^= q(a) & q(b);
            pairs += 1;
            for v in &mut basis {
                let pa = polar(*v,b);
                let pb = polar(*v,a);
                if pa { *v ^= a; }
                if pb { *v ^= b; }
            }
        } else if q(a) {
            return Ok(GaussSum::Zero);
        }
    }
    Ok(GaussSum::Power { negative, exponent: space.dimension() - pairs })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PhaseContraction {
    pub value: u128,
    pub phase_rank: usize,
    pub gauss_sums: usize,
}

/// Count simultaneous equations q_j(x)=0 on an affine space.
/// Polynomial-coefficient elimination removes dependent phase equations.
/// Orthogonality gives 2^-h sum over the phase span of Gauss sums.
/// The signed power accumulator divides exactly before checking u128.
pub fn count_phases(space: &AffineSpace, phases: &[QuadraticPhase], max_sums: usize)
    -> Result<PhaseContraction, Gf2Error>
{
    if phases.iter().any(|p| p.width != space.width()) {
        return Err(Gf2Error::InvalidShape);
    }
    let mut basis = BTreeMap::<usize,QuadraticPhase>::new();
    for mut phase in phases.iter().cloned() {
        while let Some(p) = phase.pivot() {
            if p == 0 { return Ok(PhaseContraction { value: 0, phase_rank: basis.len(), gauss_sums: 0 }); }
            if let Some(old) = basis.get(&p) { phase.xor_assign(old)?; }
            else { basis.insert(p,phase); break; }
        }
    }
    let h = basis.len();
    let states = super::state_count(h,max_sums)?;
    let basis: Vec<_> = basis.into_values().collect();
    let mut phase = QuadraticPhase::new(space.width())?;
    let mut bins = vec![0i128; 129+h];
    for i in 0..states {
        if i != 0 { phase.xor_assign(&basis[i.trailing_zeros() as usize])?; }
        if let GaussSum::Power {negative,exponent} = gauss_sum(&phase,space)? {
            bins[exponent] = bins[exponent].checked_add(if negative {-1} else {1})
                .ok_or(Gf2Error::Overflow)?;
        }
    }
    let mut value = 0u128;
    for i in 0..h+128 {
        let current = bins[i];
        if current.rem_euclid(2) != 0 {
            if i < h { return Err(Gf2Error::NonIntegral); }
            value |= 1u128 << (i-h);
        }
        bins[i+1] = bins[i+1].checked_add(current.div_euclid(2)).ok_or(Gf2Error::Overflow)?;
    }
    if bins[h+128] != 0 {
        return Err(if bins[h+128] < 0 {Gf2Error::NonIntegral} else {Gf2Error::Overflow});
    }
    Ok(PhaseContraction { value, phase_rank: h, gauss_sums: states })
}

/// Admission for exact zero/one local tables of quadratic degree after
/// support reduction. Unsupported weights or cubic tables return None.
pub fn contract_phases(width: usize, factors: &[BinaryWeight<'_>], max_sums: usize)
    -> Result<Option<PhaseContraction>, Gf2Error>
{
    let reduced = reduce_support(width,factors)?;
    if reduced.constant == 0 {
        return Ok(Some(PhaseContraction {value:0,phase_rank:0,gauss_sums:0}));
    }
    let mut phases = Vec::new();
    for f in &reduced.factors {
        let factor = BinaryWeight { forms:&f.forms,weights:&f.weights };
        match QuadraticPhase::from_indicator(width,&factor)? {
            Some(q) => phases.push(q),
            None => return Ok(None),
        }
    }
    let mut result = count_phases(&AffineSpace::full(width)?,&phases,max_sums)?;
    result.value = result.value.checked_mul(reduced.constant).ok_or(Gf2Error::Overflow)?;
    Ok(Some(result))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn full(n: usize) -> AffineSpace { AffineSpace::full(n).unwrap() }

    #[test]
    fn gauss_all_three_variable_quadratic_polynomials() {
        for coefficients in 0u128..128 {
            let mut q = QuadraticPhase::new(3).unwrap();
            q.add_linear(coefficients & 7,coefficients & 64 != 0).unwrap();
            for (i,(a,b)) in [(1,2),(1,4),(2,4)].into_iter().enumerate() {
                if coefficients & (8<<i) != 0 { q.add_product(a,false,b,false).unwrap(); }
            }
            for rhs in [false,true] {
                let space = AffineSpace::from_equations(3,&[(3,rhs)]).unwrap().unwrap();
                for a in [full(3),space] {
                    let expected: i128 = (0..8).filter(|&x| a.contains(x).unwrap())
                        .map(|x| if q.evaluate(x).unwrap() {-1} else {1}).sum();
                    let actual = match gauss_sum(&q,&a).unwrap() {
                        GaussSum::Zero => 0,
                        GaussSum::Power {negative,exponent} =>
                            if negative {-(1i128<<exponent)} else {1i128<<exponent},
                    };
                    assert_eq!(actual,expected);
                }
            }
        }
    }

    #[test]
    fn phase_products_with_affine_offsets() {
        let mut q = QuadraticPhase::new(4).unwrap();
        q.add_product(7,true,13,false).unwrap();
        for x in 0u128..16 {
            assert_eq!(q.evaluate(x).unwrap(),
                ((x&7).count_ones()%2 == 0) && ((x&13).count_ones()%2 == 1));
        }
    }

    #[test]
    fn enormous_gauss_sums_remain_symbolic() {
        let mut q = QuadraticPhase::new(128).unwrap();
        assert_eq!(gauss_sum(&q,&full(128)),Ok(GaussSum::Power {negative:false,exponent:128}));
        q.add_product(1,false,2,false).unwrap();
        assert_eq!(gauss_sum(&q,&full(128)),Ok(GaussSum::Power {negative:false,exponent:127}));
        assert_eq!(count_phases(&full(128),&[q],2).unwrap().value,3u128<<126);
    }

    #[test]
    fn repeated_phases_are_eliminated_and_contradiction_detected() {
        let mut q = QuadraticPhase::new(8).unwrap();
        q.add_product(1,false,2,false).unwrap();
        let phases = vec![q.clone();256];
        let result = count_phases(&full(8),&phases,2).unwrap();
        assert_eq!((result.value,result.phase_rank,result.gauss_sums),(192,1,2));
        let mut opposite = q.clone();
        opposite.toggle_constant();
        assert_eq!(count_phases(&full(8),&[q,opposite],0).unwrap().value,0);
        assert_eq!(count_phases(&full(8),&phases,1),Err(Gf2Error::StateBudget));
    }

    #[test]
    fn all_binary_indicator_pairs_match_brute_force() {
        for a in 0u16..16 {
            for b in 0u16..16 {
                let wa:Vec<_> = (0..4).map(|i| ((a>>i)&1) as u128).collect();
                let wb:Vec<_> = (0..4).map(|i| ((b>>i)&1) as u128).collect();
                let factors = [BinaryWeight {forms:&[1,3],weights:&wa},
                    BinaryWeight {forms:&[2,4],weights:&wb}];
                let expected:u128 = (0..8).map(|z| wa[super::super::parity_index(&[1,3],z)]
                    *wb[super::super::parity_index(&[2,4],z)]).sum();
                assert_eq!(contract_phases(3,&factors,4).unwrap().unwrap().value,expected);
            }
        }
    }

    #[test]
    fn genuinely_cubic_and_weighted_tables_decline() {
        let cubic = [BinaryWeight {forms:&[1,2,4],weights:&[1,1,1,1,1,1,1,0]}];
        assert_eq!(contract_phases(3,&cubic,8),Ok(None));
        let weighted = [BinaryWeight {forms:&[1],weights:&[2,3]}];
        assert_eq!(contract_phases(1,&weighted,8),Ok(None));
    }
}
