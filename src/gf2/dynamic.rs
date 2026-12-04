//! Dynamically sized bit-packed GF(2) execution. The original u128 fast
//! path remains available; ambient dimensions and output counts here are
//! not restricted to 128. Exact weighted results are still checked u128.
use super::{Gf2Error, BinaryWeight, HybridBudget, HybridContraction,
    ContractionSide, scale, normalize, state_count, walsh};
use std::collections::BTreeMap;

fn words_for(width: usize) -> usize {
    width / 64 + usize::from(width % 64 != 0)
}

/// Canonical packed vector, including a zeroed unused high-word tail.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct BitVector {
    width: usize,
    words: Vec<u64>,
}

impl BitVector {
    pub fn zero(width: usize) -> Self {
        Self { width, words: vec![0; words_for(width)] }
    }

    pub fn from_words(width: usize, words: Vec<u64>) -> Result<Self, Gf2Error> {
        if words.len() != words_for(width) { return Err(Gf2Error::InvalidShape); }
        let tail = width % 64;
        if tail != 0 && words.last().copied().unwrap_or(0) >> tail != 0 {
            return Err(Gf2Error::InvalidShape);
        }
        Ok(Self { width, words })
    }

    pub fn from_indices(width: usize, indices: &[usize]) -> Result<Self, Gf2Error> {
        let mut result = Self::zero(width);
        for &i in indices { result.set(i, true)?; }
        Ok(result)
    }

    pub fn width(&self) -> usize { self.width }
    pub fn words(&self) -> &[u64] { &self.words }
    pub fn is_zero(&self) -> bool { self.words.iter().all(|&w| w == 0) }

    pub fn get(&self, index: usize) -> Option<bool> {
        if index >= self.width { None }
        else { Some(self.bit(index)) }
    }

    fn bit(&self, index: usize) -> bool {
        self.words[index / 64] >> (index % 64) & 1 != 0
    }

    pub fn set(&mut self, index: usize, value: bool) -> Result<(), Gf2Error> {
        if index >= self.width { return Err(Gf2Error::InvalidShape); }
        let bit = 1u64 << (index % 64);
        if value { self.words[index/64] |= bit; }
        else { self.words[index/64] &= !bit; }
        Ok(())
    }

    pub fn highest(&self) -> Option<usize> {
        self.words.iter().enumerate().rev().find(|&(_, w)| *w != 0)
            .map(|(i,w)| 64*i + (63-w.leading_zeros()) as usize)
    }

    pub fn xor_assign(&mut self, rhs: &Self) -> Result<(), Gf2Error> {
        if self.width != rhs.width { return Err(Gf2Error::InvalidShape); }
        self.xor_same(rhs);
        Ok(())
    }

    fn xor_same(&mut self, rhs: &Self) {
        debug_assert_eq!(self.width,rhs.width);
        #[cfg(feature="explicit-simd")]
        if crate::simd::xor_packed(&mut self.words,&rhs.words){return;}
        for (a,b) in self.words.iter_mut().zip(&rhs.words) { *a ^= *b; }
    }

    pub fn dot(&self, rhs: &Self) -> Result<bool, Gf2Error> {
        if self.width != rhs.width { return Err(Gf2Error::InvalidShape); }
        #[cfg(feature="explicit-simd")]
        if let Some(value)=crate::simd::parity_packed(&self.words,&rhs.words){return Ok(value);}
        // XOR-reduce words before popcount: parity is linear over GF(2).
        let folded=self.words.iter().zip(&rhs.words).fold(0u64,|p,(&a,&b)|p^(a&b));
        Ok(folded.count_ones()&1!=0)
    }
}

/// Sparse pivot index over dense packed rows. No quadratic allocation
/// for unused ambient coordinates.
#[derive(Clone, Debug)]
pub struct DynamicBasis {
    width: usize,
    pivots: BTreeMap<usize, BitVector>,
}

impl DynamicBasis {
    pub fn new(width: usize) -> Self { Self { width, pivots: BTreeMap::new() } }

    pub fn from_rows(width: usize, rows: &[BitVector]) -> Result<Self, Gf2Error> {
        let mut result = Self::new(width);
        for row in rows { result.insert(row.clone())?; }
        Ok(result)
    }

    pub fn width(&self) -> usize { self.width }
    pub fn rank(&self) -> usize { self.pivots.len() }

    pub fn insert(&mut self, mut row: BitVector) -> Result<bool, Gf2Error> {
        if row.width != self.width { return Err(Gf2Error::InvalidShape); }
        while let Some(p) = row.highest() {
            if let Some(old) = self.pivots.get(&p) { row.xor_same(old); }
            else {
                self.pivots.insert(p,row);
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn contains(&self, mut row: BitVector) -> Result<bool, Gf2Error> {
        if row.width != self.width { return Err(Gf2Error::InvalidShape); }
        while let Some(p) = row.highest() {
            if let Some(old) = self.pivots.get(&p) { row.xor_same(old); }
            else { return Ok(false); }
        }
        Ok(true)
    }

    pub fn vectors(&self) -> impl Iterator<Item=&BitVector> { self.pivots.values() }

    /// Express a row in the independent echelon basis, using dense basis
    /// coordinates ordered by increasing pivot. None means nonmembership.
    pub fn coordinates(&self, mut row: BitVector) -> Result<Option<BitVector>,Gf2Error> {
        if row.width != self.width { return Err(Gf2Error::InvalidShape); }
        let mut result = BitVector::zero(self.rank());
        for (i,(&p,old)) in self.pivots.iter().enumerate().rev() {
            if row.bit(p) {
                row.xor_same(old);
                result.set(i,true)?;
            }
        }
        Ok(row.is_zero().then_some(result))
    }
}

/// T271.4: algebraic intersection basis in original dynamic coordinates.
/// Each pivot carries its left-space contribution; dependencies among
/// right-basis rows recover precisely the common subspace.
pub fn intersection_basis(width:usize,left:&[BitVector],right:&[BitVector])
    -> Result<DynamicBasis,Gf2Error>
{
    let l=DynamicBasis::from_rows(width,left)?;
    let r=DynamicBasis::from_rows(width,right)?;
    let mut pivots=BTreeMap::<usize,(BitVector,BitVector)>::new();
    for (&p,row) in &l.pivots { pivots.insert(p,(row.clone(),row.clone())); }
    let mut common=DynamicBasis::new(width);
    for original in r.vectors() {
        let mut row=original.clone();
        let mut origin=BitVector::zero(width);
        loop {
            let Some(p)=row.highest() else {
                if !l.contains(origin.clone())? || !r.contains(origin.clone())? {
                    return Err(Gf2Error::NonIntegral);
                }
                common.insert(origin)?;
                break;
            };
            if let Some((old,source))=pivots.get(&p) {
                row.xor_same(old);
                origin.xor_same(source);
            } else {
                pivots.insert(p,(row,origin));
                break;
            }
        }
    }
    let sum=l.rank().checked_add(r.rank()).ok_or(Gf2Error::Overflow)?;
    if common.rank()!=sum-pivots.len() { return Err(Gf2Error::NonIntegral); }
    Ok(common)
}

pub fn interface_dimension(width:usize,left:&[BitVector],right:&[BitVector])
    -> Result<usize,Gf2Error>
{
    let mut l=DynamicBasis::from_rows(width,left)?;
    let r=DynamicBasis::from_rows(width,right)?;
    let sum=l.rank().checked_add(r.rank()).ok_or(Gf2Error::Overflow)?;
    for row in r.vectors() { l.insert(row.clone())?; }
    Ok(sum-l.rank())
}

/// Basis of ker(L^T), with arbitrary output dimension. Each dependency
/// has a distinct highest original row index and is therefore independent.
pub fn left_kernel(width:usize,rows:&[BitVector]) -> Result<Vec<BitVector>,Gf2Error> {
    let mut pivots=BTreeMap::<usize,(BitVector,BitVector)>::new();
    let mut kernel=Vec::new();
    for (i,original) in rows.iter().enumerate() {
        if original.width!=width {return Err(Gf2Error::InvalidShape);}
        let mut row=original.clone();
        let mut witness=BitVector::from_indices(rows.len(),&[i])?;
        loop {
            let Some(p)=row.highest() else {kernel.push(witness);break;};
            if let Some((old,source))=pivots.get(&p) {
                row.xor_same(old);
                witness.xor_same(source);
            } else {
                pivots.insert(p,(row,witness));
                break;
            }
        }
    }
    Ok(kernel)
}

/// Image of L in arbitrary output coordinates. First quotient its input
/// by the row span, so unused ambient coordinates never create columns.
pub fn image_basis(width:usize,rows:&[BitVector]) -> Result<DynamicBasis,Gf2Error> {
    let basis=DynamicBasis::from_rows(width,rows)?;
    let mut columns=vec![BitVector::zero(rows.len());basis.rank()];
    for (i,row) in rows.iter().enumerate() {
        let coordinates=basis.coordinates(row.clone())?.ok_or(Gf2Error::NonIntegral)?;
        for (j,column) in columns.iter_mut().enumerate() {
            if coordinates.bit(j) { column.set(i,true)?; }
        }
    }
    let result=DynamicBasis::from_rows(rows.len(),&columns)?;
    if result.rank()!=basis.rank(){return Err(Gf2Error::NonIntegral);}
    Ok(result)
}

#[derive(Clone, Debug)]
pub struct DynamicWeight<'a> {
    pub forms: &'a [BitVector],
    pub weights: &'a [u128],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DynamicContraction {
    pub value:u128,
    pub rank:usize,
    pub dual_dimension:usize,
    pub side:ContractionSide,
    pub states:usize,
}

fn collect_rows(width:usize,blocks:&[DynamicWeight<'_>]) -> Result<Vec<BitVector>,Gf2Error> {
    let mut rows=Vec::new();
    for block in blocks {
        let n=block.forms.len();
        if !(1..=3).contains(&n) || block.weights.len()!=1usize<<n
            || block.forms.iter().any(|f| f.width!=width)
        {return Err(Gf2Error::InvalidShape);}
        rows.extend(block.forms.iter().cloned());
    }
    Ok(rows)
}

fn index(state:&BitVector,offset:usize,n:usize)->usize {
    (0..n).fold(0,|v,i| v | (usize::from(state.bit(offset+i))<<i))
}

fn primal(width:usize,rows:&[BitVector],blocks:&[DynamicWeight<'_>],rank:usize,states:usize)
    -> Result<u128,Gf2Error>
{
    let basis=image_basis(width,rows)?;
    let vectors:Vec<_>=basis.vectors().collect();
    let mut state=BitVector::zero(rows.len());
    let mut sum=0u128;
    for i in 0..states {
        if i!=0 {state.xor_same(vectors[i.trailing_zeros() as usize]);}
        let mut product=1u128;
        let mut offset=0;
        for block in blocks {
            let n=block.forms.len();
            product=product.checked_mul(block.weights[index(&state,offset,n)])
                .ok_or(Gf2Error::Overflow)?;
            if product==0 {break;}
            offset+=n;
        }
        sum=sum.checked_add(product).ok_or(Gf2Error::Overflow)?;
    }
    scale(sum,width-rank)
}

fn dual(width:usize,rows:&[BitVector],blocks:&[DynamicWeight<'_>],states:usize)
    -> Result<u128,Gf2Error>
{
    let basis=left_kernel(width,rows)?;
    let mut spectra=Vec::with_capacity(blocks.len());
    let mut extracted=0usize;
    for block in blocks {
        let mut spectrum=walsh(block.weights)?;
        if spectrum.iter().all(|&x|x==0) {return Ok(0);}
        let shift=spectrum.iter().filter(|&&x|x!=0)
            .map(|x|x.unsigned_abs().trailing_zeros()).min().unwrap_or(0);
        extracted=extracted.checked_add(shift as usize).ok_or(Gf2Error::Overflow)?;
        for x in &mut spectrum {*x >>= shift;}
        spectra.push(spectrum);
    }
    let mut state=BitVector::zero(rows.len());
    let mut sum=0i128;
    for i in 0..states {
        if i!=0 {state.xor_same(&basis[i.trailing_zeros() as usize]);}
        let mut product=1i128;
        let mut offset=0;
        for (block,spectrum) in blocks.iter().zip(&spectra) {
            let n=block.forms.len();
            product=product.checked_mul(spectrum[index(&state,offset,n)])
                .ok_or(Gf2Error::Overflow)?;
            if product==0 {break;}
            offset+=n;
        }
        sum=sum.checked_add(product).ok_or(Gf2Error::Overflow)?;
    }
    normalize(sum,width.checked_add(extracted).ok_or(Gf2Error::Overflow)?,rows.len())
}

/// Dynamic primal/dual enumeration. The shared state budget bounds
/// enumerated states, not matrix construction memory or wall-clock time.
/// Signed intermediate overflow can decline an otherwise representable result.
pub fn contract(width:usize,blocks:&[DynamicWeight<'_>],max_states:usize)
    -> Result<DynamicContraction,Gf2Error>
{
    let rows=collect_rows(width,blocks)?;
    let rank=DynamicBasis::from_rows(width,&rows)?.rank();
    let nullity=rows.len()-rank;
    let order=if rank<=nullity {[ContractionSide::Primal,ContractionSide::Dual]}
        else {[ContractionSide::Dual,ContractionSide::Primal]};
    let mut remaining=max_states;
    let mut failure=Gf2Error::StateBudget;
    for side in order {
        let dimension=match side {ContractionSide::Primal=>rank,ContractionSide::Dual=>nullity};
        let Ok(states)=state_count(dimension,remaining) else {continue;};
        remaining-=states;
        let value=match side {
            ContractionSide::Primal=>primal(width,&rows,blocks,rank,states),
            ContractionSide::Dual=>dual(width,&rows,blocks,states),
        };
        match value {
            Ok(value)=>return Ok(DynamicContraction{value,rank,dual_dimension:nullity,side,
                states:max_states-remaining}),
            Err(Gf2Error::NonIntegral)=>return Err(Gf2Error::NonIntegral),
            Err(e)=>failure=e,
        }
    }
    Err(failure)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompressedContraction {
    pub value:u128,
    pub original_width:usize,
    pub rank:usize,
    pub execution:HybridContraction,
}

/// For dynamic systems of rank <= 128, project onto independent row
/// coordinates and reuse the ENTIRE original hybrid evaluator. Every
/// reduced assignment has exactly 2^(width-rank) original preimages.
/// None indicates a rank too large for this particular bridge.
pub fn contract_compressed(width:usize,blocks:&[DynamicWeight<'_>],budget:HybridBudget)
    -> Result<Option<CompressedContraction>,Gf2Error>
{
    let rows=collect_rows(width,blocks)?;
    let basis=DynamicBasis::from_rows(width,&rows)?;
    let rank=basis.rank();
    if rank>128 {return Ok(None);}
    let mut forms=Vec::with_capacity(blocks.len());
    for block in blocks {
        let mut local=Vec::with_capacity(block.forms.len());
        for row in block.forms {
            let c=basis.coordinates(row.clone())?.ok_or(Gf2Error::NonIntegral)?;
            let lo=c.words.first().copied().unwrap_or(0) as u128;
            let hi=c.words.get(1).copied().unwrap_or(0) as u128;
            local.push(lo | (hi<<64));
        }
        forms.push(local);
    }
    let factors:Vec<_>=blocks.iter().zip(&forms).map(|(b,f)|
        BinaryWeight{forms:f,weights:b.weights}).collect();
    let execution=super::contract_hybrid(rank,&factors,budget)?;
    let value=scale(execution.value(),width-rank)?;
    Ok(Some(CompressedContraction{value,original_width:width,rank,execution}))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DynamicBlock {
    pub factors: Vec<usize>,
    pub rank: usize,
    pub coordinates: usize,
}

/// Algebraic components from fundamental row circuits, merged along
/// complete local weight functions. Witness coordinates refer only to
/// independent rows, not all output forms. Verify global rank additivity.
pub fn independent_blocks(width:usize,blocks:&[DynamicWeight<'_>])
    -> Result<Vec<DynamicBlock>,Gf2Error>
{
    let rows=collect_rows(width,blocks)?;
    let global=DynamicBasis::from_rows(width,&rows)?;
    let mut groups=super::Components::new(blocks.len());
    let mut pivots=BTreeMap::<usize,(BitVector,BitVector)>::new();
    let mut owners=Vec::<usize>::new();
    for (owner,block) in blocks.iter().enumerate() {
        for original in block.forms {
            let mut row=original.clone();
            let mut support=BitVector::zero(global.rank());
            loop {
                let Some(p)=row.highest() else {
                    for (word_index,&word) in support.words.iter().enumerate() {
                        let mut bits=word;
                        while bits!=0 {
                            let i=64*word_index+bits.trailing_zeros() as usize;
                            groups.join(owner,*owners.get(i).ok_or(Gf2Error::NonIntegral)?);
                            bits&=bits-1;
                        }
                    }
                    break;
                };
                if let Some((old,source))=pivots.get(&p) {
                    row.xor_same(old);
                    support.xor_same(source);
                } else {
                    support.set(owners.len(),true)?;
                    owners.push(owner);
                    pivots.insert(p,(row,support));
                    break;
                }
            }
        }
    }
    let mut partition=BTreeMap::<usize,Vec<usize>>::new();
    for i in 0..blocks.len(){partition.entry(groups.root(i)).or_default().push(i);}
    let mut result=Vec::new();
    let mut total_rank=0usize;
    for (_,factors) in partition {
        let mut basis=DynamicBasis::new(width);
        let mut coordinates=0usize;
        for &i in &factors {
            coordinates=coordinates.checked_add(blocks[i].forms.len()).ok_or(Gf2Error::Overflow)?;
            for row in blocks[i].forms{basis.insert(row.clone())?;}
        }
        total_rank=total_rank.checked_add(basis.rank()).ok_or(Gf2Error::Overflow)?;
        result.push(DynamicBlock{factors,rank:basis.rank(),coordinates});
    }
    if total_rank!=global.rank() || owners.len()!=global.rank(){return Err(Gf2Error::NonIntegral);}
    Ok(result)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DynamicBlockContraction {
    pub value:u128,
    pub rank:usize,
    pub states:usize,
    pub blocks:Vec<DynamicContraction>,
}

/// Independent block contraction in arbitrary ambient dimensions. All
/// blocks receive reduced independent coordinates, and free-variable
/// multiplicity is applied once at the root. The shared state budget
/// reserves the minimum required states for not-yet-evaluated blocks.
pub fn contract_blockwise(width:usize,blocks:&[DynamicWeight<'_>],max_states:usize)
    -> Result<DynamicBlockContraction,Gf2Error>
{
    let plan=independent_blocks(width,blocks)?;
    let rank:usize=plan.iter().map(|g|g.rank).sum();
    let mut minimum=0usize;
    for g in &plan {
        let n=state_count(g.rank.min(g.coordinates-g.rank),max_states)?;
        minimum=minimum.checked_add(n).ok_or(Gf2Error::StateBudget)?;
        if minimum>max_states{return Err(Gf2Error::StateBudget);}
    }
    let mut remaining=max_states;
    let mut result=Vec::new();
    for g in plan {
        let mut basis=DynamicBasis::new(width);
        for &i in &g.factors {
            for row in blocks[i].forms{basis.insert(row.clone())?;}
        }
        if basis.rank()!=g.rank{return Err(Gf2Error::NonIntegral);}
        let mut forms=Vec::new();
        for &i in &g.factors {
            forms.push(blocks[i].forms.iter().map(|r|
                basis.coordinates(r.clone())?.ok_or(Gf2Error::NonIntegral))
                .collect::<Result<Vec<_>,_>>()?);
        }
        let local:Vec<_>=g.factors.iter().zip(&forms).map(|(&i,f)|
            DynamicWeight{forms:f,weights:blocks[i].weights}).collect();
        let n=state_count(g.rank.min(g.coordinates-g.rank),remaining)?;
        minimum-=n;
        let value=contract(g.rank,&local,remaining-minimum)?;
        remaining-=value.states;
        if value.value==0 {
            result.push(value);
            return Ok(DynamicBlockContraction{value:0,rank,states:max_states-remaining,blocks:result});
        }
        result.push(value);
    }
    let product=result.iter().try_fold(1u128,|p,b|p.checked_mul(b.value).ok_or(Gf2Error::Overflow))?;
    let value=scale(product,width-rank)?;
    Ok(DynamicBlockContraction{value,rank,states:max_states-remaining,blocks:result})
}

#[cfg(test)]
mod tests {
    use super::*;
    fn v(width:usize,indices:&[usize])->BitVector {
        BitVector::from_indices(width,indices).unwrap()
    }

    #[test]
    fn word_boundaries_and_tail_validation() {
        let a=v(257,&[0,63,64,127,128,256]);
        assert_eq!(a.highest(),Some(256));
        assert_eq!(a.get(257),None);
        assert_eq!(a.dot(&v(257,&[64,128,256])),Ok(true));
        let mut b=a.clone();
        b.xor_assign(&a).unwrap();
        assert!(b.is_zero());
        assert_eq!(BitVector::from_words(65,vec![0,2]),Err(Gf2Error::InvalidShape));
        assert_eq!(BitVector::from_words(0,vec![0]),Err(Gf2Error::InvalidShape));
    }

    #[test]
    fn dynamic_rank_and_intersection_beyond_128() {
        let rows:Vec<_>=(0..257).map(|i|v(300,&[i])).collect();
        let basis=DynamicBasis::from_rows(300,&rows).unwrap();
        assert_eq!(basis.rank(),257);
        assert_eq!(basis.coordinates(v(300,&[128,256])).unwrap(),Some(v(257,&[128,256])));
        let common=intersection_basis(300,&rows[..200],&rows[150..]).unwrap();
        assert_eq!(common.rank(),50);
        assert_eq!(interface_dimension(300,&rows[..200],&rows[150..]),Ok(50));
        assert!(common.contains(v(300,&[199])).unwrap());
    }

    #[test]
    fn dynamic_kernel_and_image_have_exact_rank() {
        let mut rows:Vec<_>=(0..150).map(|i|v(200,&[i])).collect();
        rows.push(v(200,&[0,64,149]));
        rows.push(v(200,&[]));
        let kernel=left_kernel(200,&rows).unwrap();
        assert_eq!(kernel.len(),2);
        for relation in kernel {
            let mut sum=BitVector::zero(200);
            for (i,row) in rows.iter().enumerate(){
                if relation.get(i)==Some(true){sum.xor_assign(row).unwrap();}
            }
            assert!(sum.is_zero());
        }
        assert_eq!(image_basis(200,&rows).unwrap().rank(),150);
    }

    #[test]
    fn full_rank_256_variables_contract_in_one_dual_state() {
        let forms:Vec<_>=(0..256).map(|i|[v(256,&[i])]).collect();
        let factors:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0]}).collect();
        let result=contract(256,&factors,1).unwrap();
        assert_eq!(result.value,1);
        assert_eq!(result.rank,256);
        assert_eq!(result.side,ContractionSide::Dual);
        assert_eq!(result.states,1);
    }

    #[test]
    fn large_output_nullity_uses_two_primal_states() {
        let forms=[v(1,&[0])];
        let factors=vec![DynamicWeight{forms:&forms,weights:&[1,0]};300];
        let result=contract(1,&factors,2).unwrap();
        assert_eq!(result.value,1);
        assert_eq!(result.dual_dimension,299);
        assert_eq!(result.side,ContractionSide::Primal);
        assert_eq!(contract(1,&factors,1),Err(Gf2Error::StateBudget));
    }

    #[test]
    fn dynamic_weighted_small_maps_match_fixed_kernel() {
        for a in 0..8u128 {
            for b in 0..8u128 {
                for c in 0..8u128 {
                    let forms=[BitVector::from_words(3,vec![a as u64]).unwrap(),
                        BitVector::from_words(3,vec![b as u64]).unwrap()];
                    let last=[BitVector::from_words(3,vec![c as u64]).unwrap()];
                    let blocks=[DynamicWeight{forms:&forms,weights:&[0,2,3,1]},
                        DynamicWeight{forms:&last,weights:&[1,4]}];
                    let fixed=[BinaryWeight{forms:&[a,b],weights:&[0,2,3,1]},
                        BinaryWeight{forms:&[c],weights:&[1,4]}];
                    assert_eq!(contract(3,&blocks,16).unwrap().value,
                        super::super::contract(3,&fixed,16).unwrap().value);
                }
            }
        }
    }

    #[test]
    fn compressed_bridge_preserves_free_multiplicity() {
        let forms=[v(129,&[0,128]),v(129,&[64,128])];
        let blocks=[DynamicWeight{forms:&forms,weights:&[1,0,0,0]}];
        let budget=HybridBudget{states:1,spectral_products:0,phase_sums:0,
            mobius:super::super::mobius::MobiusBudget{intersections:0,terms:0},
            recursive:super::super::recursive::RecursiveBudget{nodes:0,interfaces:0}};
        let result=contract_compressed(129,&blocks,budget).unwrap().unwrap();
        assert_eq!(result.rank,2);
        assert_eq!(result.value,1u128<<127);
        assert_eq!(contract(129,&blocks,1).unwrap().value,result.value);
    }

    #[test]
    fn result_range_remains_checked() {
        assert_eq!(contract(256,&[],1),Err(Gf2Error::Overflow));
        let forms=[v(256,&[255])];
        let blocks=[DynamicWeight{forms:&forms,weights:&[0,0]}];
        assert_eq!(contract(256,&blocks,1).unwrap().value,0);
    }

    #[test]
    fn large_dynamic_components_are_evaluated_independently() {
        let forms:Vec<_>=(0..192).map(|i|[v(192,&[i]),v(192,&[i])]).collect();
        let factors:Vec<_>=forms.iter().map(|f|
            DynamicWeight{forms:f,weights:&[1,0,0,0]}).collect();
        assert_eq!(contract(192,&factors,384),Err(Gf2Error::StateBudget));
        let result=contract_blockwise(192,&factors,384).unwrap();
        assert_eq!(result.rank,192);
        assert_eq!(result.value,1);
        assert_eq!(result.states,384);
        assert_eq!(result.blocks.len(),192);
    }

    #[test]
    fn dynamic_components_merge_whole_factors_and_circuits() {
        let a=[v(200,&[0,199]),v(200,&[64,199])];
        let b=[v(200,&[0,64])];
        let c=[v(200,&[130])];
        let factors=[DynamicWeight{forms:&a,weights:&[1,1,1,0]},
            DynamicWeight{forms:&b,weights:&[1,2]},
            DynamicWeight{forms:&c,weights:&[1,1]}];
        let plan=independent_blocks(200,&factors).unwrap();
        assert_eq!(plan.len(),2);
        assert!(plan.iter().any(|g|g.factors==vec![0,1] && g.rank==2));
        assert!(plan.iter().any(|g|g.factors==vec![2] && g.rank==1));
    }

    #[test]
    fn dynamic_blockwise_small_maps_match_global() {
        for a in 0..8u64 {
            for b in 0..8u64 {
                for c in 0..8u64 {
                    let forms=[BitVector::from_words(3,vec![a]).unwrap(),
                        BitVector::from_words(3,vec![b]).unwrap()];
                    let last=[BitVector::from_words(3,vec![c]).unwrap()];
                    let factors=[DynamicWeight{forms:&forms,weights:&[1,0,2,4]},
                        DynamicWeight{forms:&last,weights:&[3,1]}];
                    assert_eq!(contract_blockwise(3,&factors,16).unwrap().value,
                        contract(3,&factors,16).unwrap().value);
                }
            }
        }
    }

    #[test]
    fn large_packed_vectors_preserve_parity_and_tail_bits(){
        let width=4099;
        let a=v(width,&[0,63,64,127,128,1024,2048,4098]);
        let b=v(width,&[0,64,129,1024,2049,4098]);
        assert_eq!(a.dot(&b),Ok(false));
        let mut c=a.clone();
        c.xor_assign(&b).unwrap();
        assert_eq!(c,v(width,&[63,127,128,129,2048,2049]));
        assert_eq!(c.dot(&b),Ok(false));
        assert_eq!(c.highest(),Some(2049));
    }
}
