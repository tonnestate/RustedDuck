//! Exact GF(2) execution primitives and rank-adaptive weighted contraction.
//! PNP-001 T270/T271: Fourier cancellation is evaluated over a signed ring,
//! never in the Boolean or natural-number semiring. All arithmetic is checked.
//! Coordinates are explicitly binary; this API does not infer parity from SQL.

pub mod mobius;
pub mod phase;
pub mod recursive;
pub mod branch;
pub mod dynamic;
pub mod ir;
pub mod incremental;
pub mod canonical;
pub mod evolution;
pub mod dynamic_recursive;
pub mod parallel;
pub mod streaming;
pub(crate) mod relational;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Gf2Error {
    InvalidShape,
    StateBudget,
    Overflow,
    NonIntegral,
}

fn mask(width: usize) -> u128 {
    if width == 128 { u128::MAX } else { (1u128 << width) - 1 }
}

fn validate(width: usize, rows: &[u128]) -> Result<(), Gf2Error> {
    if width > 128 || rows.iter().any(|r| r & !mask(width) != 0) {
        return Err(Gf2Error::InvalidShape);
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub struct BinaryBasis {
    width: usize,
    pivots: [u128; 128],
    rank: usize,
}

impl BinaryBasis {
    pub fn new(width: usize) -> Result<Self, Gf2Error> {
        validate(width, &[])?;
        Ok(Self { width, pivots: [0; 128], rank: 0 })
    }

    pub fn from_rows(width: usize, rows: &[u128]) -> Result<Self, Gf2Error> {
        let mut basis = Self::new(width)?;
        for &row in rows { basis.insert(row)?; }
        Ok(basis)
    }

    pub fn rank(&self) -> usize { self.rank }

    pub fn insert(&mut self, mut row: u128) -> Result<bool, Gf2Error> {
        validate(self.width, &[row])?;
        while row != 0 {
            let p = (127 - row.leading_zeros()) as usize;
            if self.pivots[p] == 0 {
                self.pivots[p] = row;
                self.rank += 1;
                return Ok(true);
            }
            row ^= self.pivots[p];
        }
        Ok(false)
    }

    pub fn contains(&self, mut row: u128) -> Result<bool, Gf2Error> {
        validate(self.width, &[row])?;
        while row != 0 {
            let p = (127 - row.leading_zeros()) as usize;
            if self.pivots[p] == 0 { return Ok(false); }
            row ^= self.pivots[p];
        }
        Ok(true)
    }

    pub fn vectors(&self) -> Vec<u128> {
        self.pivots.iter().copied().filter(|v| *v != 0).collect()
    }
}

/// Intrinsic interface dimension, independent of the chosen row bases (T271.4).
pub fn interface_dimension(width: usize, left: &[u128], right: &[u128])
    -> Result<usize, Gf2Error>
{
    let mut a = BinaryBasis::from_rows(width, left)?;
    let b = BinaryBasis::from_rows(width, right)?;
    let sum = a.rank() + b.rank();
    for row in b.vectors() { a.insert(row)?; }
    Ok(sum - a.rank())
}

/// Returns a basis of dependencies among rows: ker(L^T).
/// Every dependent row produces a relation with a unique highest row index.
pub fn left_kernel(width: usize, rows: &[u128]) -> Result<Vec<u128>, Gf2Error> {
    validate(width, rows)?;
    if rows.len() > 128 { return Err(Gf2Error::InvalidShape); }
    let mut pivots = [0u128; 128];
    let mut witnesses = [0u128; 128];
    let mut kernel = Vec::new();
    for (i, &original) in rows.iter().enumerate() {
        let mut row = original;
        let mut witness = 1u128 << i;
        loop {
            if row == 0 {
                kernel.push(witness);
                break;
            }
            let p = (127 - row.leading_zeros()) as usize;
            if pivots[p] == 0 {
                pivots[p] = row;
                witnesses[p] = witness;
                break;
            }
            row ^= pivots[p];
            witness ^= witnesses[p];
        }
    }
    Ok(kernel)
}

/// Image of a linear map L, encoded in its output coordinates.
pub fn image_basis(width: usize, rows: &[u128]) -> Result<BinaryBasis, Gf2Error> {
    validate(width, rows)?;
    let mut basis = BinaryBasis::new(rows.len())?;
    for j in 0..width {
        let mut column = 0u128;
        for (i, &row) in rows.iter().enumerate() {
            if (row >> j) & 1 != 0 { column |= 1u128 << i; }
        }
        basis.insert(column)?;
    }
    Ok(basis)
}

/// Local nonnegative integer function of one to three binary linear forms.
/// The table index uses the first form as the least significant bit.
/// Affine offsets can be represented by permuting the local table.
#[derive(Clone, Debug)]
pub struct BinaryWeight<'a> {
    pub forms: &'a [u128],
    pub weights: &'a [u128],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContractionSide { Primal, Dual }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BinaryContraction {
    pub value: u128,
    pub rank: usize,
    pub dual_dimension: usize,
    pub side: ContractionSide,
    pub states: usize,
}

pub(crate) fn state_count(dimension: usize, limit: usize) -> Result<usize, Gf2Error> {
    let count = if dimension < usize::BITS as usize {
        1usize << dimension
    } else { return Err(Gf2Error::StateBudget); };
    if count > limit { Err(Gf2Error::StateBudget) } else { Ok(count) }
}

fn scale(value: u128, exponent: usize) -> Result<u128, Gf2Error> {
    if value == 0 { return Ok(0); }
    if exponent >= 128 || value > (u128::MAX >> exponent) {
        return Err(Gf2Error::Overflow);
    }
    Ok(value << exponent)
}

fn normalize(value: i128, d: usize, k: usize) -> Result<u128, Gf2Error> {
    let value = u128::try_from(value).map_err(|_| Gf2Error::NonIntegral)?;
    if d >= k { return scale(value, d - k); }
    let shift = k - d;
    if value == 0 { return Ok(0); }
    if shift >= 128 || value & mask(shift) != 0 {
        return Err(Gf2Error::NonIntegral);
    }
    Ok(value >> shift)
}

fn walsh(table: &[u128]) -> Result<Vec<i128>, Gf2Error> {
    let mut values: Vec<i128> = table.iter().map(|&v| {
        i128::try_from(v).map_err(|_| Gf2Error::Overflow)
    }).collect::<Result<_, _>>()?;
    let mut h = 1;
    while h < values.len() {
        for start in (0..values.len()).step_by(2 * h) {
            for j in start..start + h {
                let (a, b) = (values[j], values[j+h]);
                values[j] = a.checked_add(b).ok_or(Gf2Error::Overflow)?;
                values[j+h] = a.checked_sub(b).ok_or(Gf2Error::Overflow)?;
            }
        }
        h *= 2;
    }
    Ok(values)
}

fn primal(width: usize, rank: usize, rows: &[u128], blocks: &[BinaryWeight<'_>],
    states: usize) -> Result<u128, Gf2Error>
{
    let basis = image_basis(width, rows)?.vectors();
    let mut u = 0u128;
    let mut sum = 0u128;
    for i in 0..states {
        if i != 0 { u ^= basis[i.trailing_zeros() as usize]; }
        let mut product = 1u128;
        let mut offset = 0;
        for block in blocks {
            let bits = block.forms.len();
            let index = ((u >> offset) & mask(bits)) as usize;
            product = product.checked_mul(block.weights[index]).ok_or(Gf2Error::Overflow)?;
            if product == 0 { break; }
            offset += bits;
        }
        sum = sum.checked_add(product).ok_or(Gf2Error::Overflow)?;
    }
    scale(sum, width - rank)
}

fn dual(width: usize, k: usize, basis: &[u128], blocks: &[BinaryWeight<'_>],
    states: usize) -> Result<u128, Gf2Error>
{
    let spectra = blocks.iter().map(|b| walsh(b.weights)).collect::<Result<Vec<_>, _>>()?;
    let mut lambda = 0u128;
    let mut sum = 0i128;
    for i in 0..states {
        if i != 0 { lambda ^= basis[i.trailing_zeros() as usize]; }
        let mut product = 1i128;
        let mut offset = 0;
        for (block, spectrum) in blocks.iter().zip(&spectra) {
            let bits = block.forms.len();
            let index = ((lambda >> offset) & mask(bits)) as usize;
            product = product.checked_mul(spectrum[index]).ok_or(Gf2Error::Overflow)?;
            if product == 0 { break; }
            offset += bits;
        }
        sum = sum.checked_add(product).ok_or(Gf2Error::Overflow)?;
    }
    normalize(sum, width, k)
}

/// Compute sum_z product_j g_j(L_j z), exactly, choosing the smaller of
/// im(L) and ker(L^T). The state budget is shared by both attempts, not a
/// wall-clock limit; each state evaluates at most blocks.len() local functions.
/// Construction is bounded by the fixed 128-bit input/output dimensions.
/// If the preferred side overflows, the other side may be attempted only
/// within the remaining state budget. No modular count is reported as exact.
pub fn contract(width: usize, blocks: &[BinaryWeight<'_>], max_states: usize)
    -> Result<BinaryContraction, Gf2Error>
{
    validate(width, &[])?;
    let mut rows = Vec::new();
    for block in blocks {
        let n = block.forms.len();
        if !(1..=3).contains(&n) || block.weights.len() != 1usize << n
            || rows.len() + n > 128
        {
            return Err(Gf2Error::InvalidShape);
        }
        validate(width, block.forms)?;
        rows.extend_from_slice(block.forms);
    }
    let k = rows.len();
    let kernel = left_kernel(width, &rows)?;
    let nullity = kernel.len();
    let rank = k - nullity;
    let order = if rank <= nullity {
        [ContractionSide::Primal, ContractionSide::Dual]
    } else { [ContractionSide::Dual, ContractionSide::Primal] };
    let mut remaining = max_states;
    let mut failure = Gf2Error::StateBudget;
    for side in order {
        let dimension = match side {
            ContractionSide::Primal => rank,
            ContractionSide::Dual => nullity,
        };
        let states = match state_count(dimension, remaining) {
            Ok(s) => s,
            Err(_) => continue,
        };
        remaining -= states;
        let result = match side {
            ContractionSide::Primal => primal(width, rank, &rows, blocks, states),
            ContractionSide::Dual => dual(width, k, &kernel, blocks, states),
        };
        match result {
            Ok(value) => return Ok(BinaryContraction {
                value, rank, dual_dimension: nullity, side, states: max_states - remaining,
            }),
            Err(e) => failure = e,
        }
    }
    Err(failure)
}

/// A certified independent group of complete local weight functions.
/// The union of the group's row spaces is a direct sum across groups.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IndependentBlock {
    pub factors: Vec<usize>,
    pub rank: usize,
    pub coordinates: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlockwiseContraction {
    pub value: u128,
    pub rank: usize,
    pub states: usize,
    pub blocks: Vec<BinaryContraction>,
}

struct Components {
    parent: Vec<usize>,
    size: Vec<usize>,
}

impl Components {
    fn new(n: usize) -> Self {
        Self { parent: (0..n).collect(), size: vec![1; n] }
    }

    fn root(&mut self, mut i: usize) -> usize {
        while self.parent[i] != i {
            let p = self.parent[i];
            self.parent[i] = self.parent[p];
            i = self.parent[i];
        }
        i
    }

    fn join(&mut self, a: usize, b: usize) {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a == b { return; }
        if self.size[a] < self.size[b] { std::mem::swap(&mut a, &mut b); }
        self.parent[b] = a;
        self.size[a] += self.size[b];
    }
}

/// Find row-matroid components, merged by complete weight functions (T271.3).
/// A fundamental circuit joins its dependent row to the independent rows
/// that span it. Each row is owned by its entire local factor, so different
/// forms of one factor cannot accidentally be separated. Zero forms need
/// no circuit. Unlike a coordinate-overlap graph, this handles shared input
/// coordinates that are nevertheless algebraically independent.
///
/// Construction uses at most 128 independent rows, but the total number of
/// output forms is not capped here. Each evaluation group has its own cap.
pub fn independent_blocks(width: usize, blocks: &[BinaryWeight<'_>])
    -> Result<Vec<IndependentBlock>, Gf2Error>
{
    validate(width, &[])?;
    let mut components = Components::new(blocks.len());
    let mut pivots = [0u128; 128];
    let mut witnesses = [0u128; 128];
    let mut owners = Vec::new();

    for (owner, block) in blocks.iter().enumerate() {
        let n = block.forms.len();
        if !(1..=3).contains(&n) || block.weights.len() != 1usize << n {
            return Err(Gf2Error::InvalidShape);
        }
        validate(width, block.forms)?;
        for &original in block.forms {
            let mut row = original;
            let mut support = 0u128;
            while row != 0 {
                let p = (127 - row.leading_zeros()) as usize;
                if pivots[p] == 0 { break; }
                row ^= pivots[p];
                support ^= witnesses[p];
            }
            if row == 0 {
                while support != 0 {
                    let i = support.trailing_zeros() as usize;
                    components.join(owner, owners[i]);
                    support &= support - 1;
                }
            } else {
                // The new original row is independent. Its reduced pivot
                // is that row XOR the previously used independent rows.
                let i = owners.len();
                debug_assert!(i < width);
                owners.push(owner);
                let p = (127 - row.leading_zeros()) as usize;
                pivots[p] = row;
                witnesses[p] = support | (1u128 << i);
            }
        }
    }

    let mut groups = std::collections::BTreeMap::<usize, Vec<usize>>::new();
    for i in 0..blocks.len() {
        groups.entry(components.root(i)).or_default().push(i);
    }

    // Independently certify the direct-sum condition by exact ranks.
    let mut global = BinaryBasis::new(width)?;
    let mut total_rank = 0usize;
    let mut result = Vec::with_capacity(groups.len());
    for (_, factors) in groups {
        let mut basis = BinaryBasis::new(width)?;
        let mut coordinates = 0usize;
        for &i in &factors {
            coordinates = coordinates.checked_add(blocks[i].forms.len())
                .ok_or(Gf2Error::Overflow)?;
            for &row in blocks[i].forms {
                basis.insert(row)?;
                global.insert(row)?;
            }
        }
        total_rank = total_rank.checked_add(basis.rank())
            .ok_or(Gf2Error::Overflow)?;
        result.push(IndependentBlock { factors, rank: basis.rank(), coordinates });
    }
    if total_rank != global.rank() || global.rank() != owners.len() {
        return Err(Gf2Error::NonIntegral);
    }
    Ok(result)
}

/// Re-express a group's forms in exactly rank(L) independent coordinates.
/// The column vectors of a basis for im(L) parameterize every output once.
/// Transposing those basis vectors gives a full-column-rank linear map
/// into the original local table coordinates, without changing any weights.
fn reduced_forms(width: usize, rows: &[u128]) -> Result<(usize, Vec<u128>), Gf2Error> {
    let image = image_basis(width, rows)?;
    let basis = image.vectors();
    let mut forms = vec![0u128; rows.len()];
    for (j, column) in basis.into_iter().enumerate() {
        let mut bits = column;
        while bits != 0 {
            let i = bits.trailing_zeros() as usize;
            forms[i] |= 1u128 << j;
            bits &= bits - 1;
        }
    }
    Ok((image.rank(), forms))
}

/// Exact direct-sum contraction, with a separate primal/dual choice per group.
/// Z = 2^(width - sum rank_i) * product_i Z_i, where Z_i sums over im(L_i).
/// The free-coordinate multiplier is applied only once, globally.
/// max_states is a shared conservative enumeration allowance across groups.
/// A connected group with more than 128 forms declines explicitly.
pub fn contract_blockwise(width: usize, blocks: &[BinaryWeight<'_>], max_states: usize)
    -> Result<BlockwiseContraction, Gf2Error>
{
    let plan = independent_blocks(width, blocks)?;
    execute_block_plan(width, blocks, plan, max_states)
}

fn execute_block_plan(width: usize, blocks: &[BinaryWeight<'_>],
    plan: Vec<IndependentBlock>, max_states: usize)
    -> Result<BlockwiseContraction, Gf2Error>
{
    let rank: usize = plan.iter().map(|b| b.rank).sum();
    let mut remaining = max_states;
    let mut evaluated = Vec::with_capacity(plan.len());

    if plan.is_empty() {
        let scalar = contract(width, blocks, max_states)?;
        return Ok(BlockwiseContraction {
            value: scalar.value, rank: 0, states: scalar.states, blocks: vec![scalar],
        });
    }

    // Preflight all groups before any exponential work.
    let mut minimum = 0usize;
    for group in &plan {
        if group.coordinates > 128 { return Err(Gf2Error::InvalidShape); }
        let dimension = group.rank.min(group.coordinates - group.rank);
        let states = state_count(dimension, max_states)?;
        minimum = minimum.checked_add(states).ok_or(Gf2Error::StateBudget)?;
        if minimum > max_states { return Err(Gf2Error::StateBudget); }
    }

    for group in plan {
        let rows: Vec<u128> = group.factors.iter()
            .flat_map(|&i| blocks[i].forms.iter().copied()).collect();
        let (local_rank, forms) = reduced_forms(width, &rows)?;
        if local_rank != group.rank { return Err(Gf2Error::NonIntegral); }
        let mut local = Vec::with_capacity(group.factors.len());
        let mut offset = 0;
        for i in group.factors {
            let b = &blocks[i];
            let end = offset + b.forms.len();
            local.push(BinaryWeight { forms: &forms[offset..end], weights: b.weights });
            offset = end;
        }
        // Reserve the minimum allowance for the remaining groups; fallback
        // inside this group may consume only its own share plus spare states.
        let local_min = state_count(group.rank.min(group.coordinates - group.rank), remaining)?;
        minimum -= local_min;
        let allowance = remaining.checked_sub(minimum).ok_or(Gf2Error::StateBudget)?;
        let value = contract(local_rank, &local, allowance)?;
        remaining -= value.states;
        evaluated.push(value);
    }

    let value = if evaluated.iter().any(|b| b.value == 0) {
        0
    } else {
        let product = evaluated.iter().try_fold(1u128, |v, b|
            v.checked_mul(b.value).ok_or(Gf2Error::Overflow))?;
        scale(product, width - rank)?
    };
    Ok(BlockwiseContraction {
        value, rank, states: max_states - remaining, blocks: evaluated,
    })
}

/// Strategy selected by the adaptive GF(2) planner.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinaryPlan { Global, IndependentBlocks }

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdaptiveContraction {
    pub plan: BinaryPlan,
    pub result: BlockwiseContraction,
}

fn estimated_work(states: usize, factors: usize) -> u128 {
    (states as u128).saturating_mul(factors.max(1) as u128)
}

/// Compare global and independent-block enumeration before execution.
/// Work estimates count local table evaluations, not measured CPU time.
/// A candidate must fit the shared state allowance and the representation
/// limits. On equal estimates prefer the global path to avoid local
/// reparameterization. This does not claim optimality over other algorithms.
///
/// All returned values are exact. A declined or overflowing candidate is
/// not silently retried here: the underlying evaluator already manages
/// primal/dual retries under its conservative state budget.
pub fn contract_adaptive(width: usize, blocks: &[BinaryWeight<'_>], max_states: usize)
    -> Result<AdaptiveContraction, Gf2Error>
{
    let plan = independent_blocks(width, blocks)?;
    let rank: usize = plan.iter().map(|b| b.rank).sum();
    let coordinates = plan.iter().try_fold(0usize, |n, b|
        n.checked_add(b.coordinates).ok_or(Gf2Error::Overflow))?;
    let global = if coordinates <= 128 {
        state_count(rank.min(coordinates - rank), max_states).ok()
            .map(|states| estimated_work(states, blocks.len()))
    } else { None };

    let mut block_states = 0usize;
    let mut block_work = 0u128;
    let mut block_possible = !plan.is_empty();
    for group in &plan {
        if group.coordinates > 128 {
            block_possible = false;
            break;
        }
        let dimension = group.rank.min(group.coordinates - group.rank);
        let states = match state_count(dimension, max_states) {
            Ok(n) => n,
            Err(_) => { block_possible = false; break; }
        };
        block_states = match block_states.checked_add(states) {
            Some(n) if n <= max_states => n,
            _ => { block_possible = false; break; }
        };
        block_work = block_work.saturating_add(estimated_work(states, group.factors.len()));
    }

    if let Some(work) = global {
        if !block_possible || work <= block_work {
            let value = contract(width, blocks, max_states)?;
            return Ok(AdaptiveContraction {
                plan: BinaryPlan::Global,
                result: BlockwiseContraction {
                    value: value.value, rank: value.rank, states: value.states,
                    blocks: vec![value],
                },
            });
        }
    }
    if block_possible {
        return Ok(AdaptiveContraction {
            plan: BinaryPlan::IndependentBlocks,
            result: execute_block_plan(width, blocks, plan, max_states)?,
        });
    }
    if plan.iter().any(|g| g.coordinates > 128) {
        Err(Gf2Error::InvalidShape)
    } else {
        Err(Gf2Error::StateBudget)
    }
}

/// An owned local factor after exact support reduction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReducedBinaryWeight {
    pub forms: Vec<u128>,
    pub weights: Vec<u128>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SupportReduction {
    pub constant: u128,
    pub factors: Vec<ReducedBinaryWeight>,
    pub original_coordinates: usize,
    pub reduced_coordinates: usize,
}

fn parity_index(forms: &[u128], input: u128) -> usize {
    forms.iter().enumerate().fold(0usize, |index, (j, &form)| {
        index | ((((form & input).count_ones() & 1) as usize) << j)
    })
}

fn xor_subset(forms: &[u128], subset: usize) -> u128 {
    forms.iter().enumerate().fold(0u128, |value, (j, &form)| {
        if (subset >> j) & 1 == 0 { value } else { value ^ form }
    })
}

/// Restrict each local table to its reachable image, then quotient by its
/// entire translation stabilizer. If g(u+t)=g(u) for all u, t is a period.
/// The orthogonal complement of the period space spans exactly the linear
/// characters needed to represent g. This identifies the span of the
/// nonzero Walsh support without signed arithmetic or a Fourier transform.
/// Every local table has at most eight entries, so all checks are exhaustive.
fn reduce_local(width: usize, factor: &BinaryWeight<'_>)
    -> Result<ReducedBinaryWeight, Gf2Error>
{
    let n = factor.forms.len();
    if !(1..=3).contains(&n) || factor.weights.len() != 1usize << n {
        return Err(Gf2Error::InvalidShape);
    }
    validate(width, factor.forms)?;
    let mut basis = BinaryBasis::new(width)?;
    let mut independent = Vec::new();
    for &form in factor.forms {
        if basis.insert(form)? { independent.push(form); }
    }
    let r = independent.len();
    let size = 1usize << r;
    let mut coordinates = Vec::with_capacity(n);
    for &form in factor.forms {
        let c = (0..size).find(|&v| xor_subset(&independent, v) == form)
            .ok_or(Gf2Error::NonIntegral)?;
        coordinates.push(c as u128);
    }
    let reachable: Vec<u128> = (0..size).map(|u|
        factor.weights[parity_index(&coordinates, u as u128)]).collect();

    let periods: Vec<usize> = (0..size).filter(|&t|
        (0..size).all(|u| reachable[u] == reachable[u ^ t])).collect();
    let mut characters = Vec::new();
    let mut span = BinaryBasis::new(r)?;
    for v in 1..size {
        if periods.iter().all(|&t| (v & t).count_ones() & 1 == 0)
            && span.insert(v as u128)?
        {
            characters.push(v as u128);
        }
    }

    // Character values uniquely identify cosets of the stabilizer.
    let mut table = vec![None; 1usize << characters.len()];
    for (u, &weight) in reachable.iter().enumerate() {
        let i = parity_index(&characters, u as u128);
        if let Some(old) = table[i] {
            if old != weight { return Err(Gf2Error::NonIntegral); }
        }
        table[i] = Some(weight);
    }
    let weights = table.into_iter().collect::<Option<Vec<_>>>()
        .ok_or(Gf2Error::NonIntegral)?;
    let forms = characters.iter().map(|&v| xor_subset(&independent, v as usize))
        .collect();
    Ok(ReducedBinaryWeight { forms, weights })
}

/// Exact preprocessing, preserving the pointwise product on every original
/// input, not merely its sum. Removed coordinates never reduce the original
/// summation domain; the downstream evaluator still receives width.
/// Constant zero is detected before multiplying other constant weights.
pub fn reduce_support(width: usize, blocks: &[BinaryWeight<'_>])
    -> Result<SupportReduction, Gf2Error>
{
    validate(width, &[])?;
    let mut constants = Vec::new();
    let mut factors = Vec::new();
    let mut original_coordinates = 0usize;
    let mut reduced_coordinates = 0usize;
    for block in blocks {
        let local = reduce_local(width, block)?;
        original_coordinates = original_coordinates.checked_add(block.forms.len())
            .ok_or(Gf2Error::Overflow)?;
        reduced_coordinates = reduced_coordinates.checked_add(local.forms.len())
            .ok_or(Gf2Error::Overflow)?;
        if local.forms.is_empty() { constants.push(local.weights[0]); }
        else { factors.push(local); }
    }
    let constant = if constants.contains(&0) { 0 } else {
        constants.into_iter().try_fold(1u128, |a, b|
            a.checked_mul(b).ok_or(Gf2Error::Overflow))?
    };
    Ok(SupportReduction { constant, factors, original_coordinates, reduced_coordinates })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReducedContraction {
    pub value: u128,
    pub original_coordinates: usize,
    pub reduced_coordinates: usize,
    pub execution: Option<AdaptiveContraction>,
}

/// Reduce all local supports before applying the existing rank-adaptive
/// planner. A certified zero constant closes the computation without
/// enumeration. An overflowing constant product declines explicitly.
pub fn contract_reduced(width: usize, blocks: &[BinaryWeight<'_>], max_states: usize)
    -> Result<ReducedContraction, Gf2Error>
{
    let reduced = reduce_support(width, blocks)?;
    let factors: Vec<_> = reduced.factors.iter().map(|f|
        BinaryWeight { forms: &f.forms, weights: &f.weights }).collect();
    reduced_execute(width, &reduced, &factors, max_states)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpectralContraction {
    pub value: u128,
    /// Number of candidate frequency products charged to the work budget.
    pub products: usize,
    /// Maximum number of live nonzero coefficients after a merge.
    pub peak_support: usize,
    pub original_coordinates: usize,
    pub reduced_coordinates: usize,
}

type Spectrum = Vec<(u128, i128)>;

fn sparse_spectra(factors: &[ReducedBinaryWeight])
    -> Result<(Vec<Spectrum>, usize), Gf2Error>
{
    let mut spectra = Vec::with_capacity(factors.len());
    let mut exponent = 0usize;
    for factor in factors {
        let local = walsh(&factor.weights)?;
        exponent = exponent.checked_add(factor.forms.len()).ok_or(Gf2Error::Overflow)?;
        let terms = local.into_iter().enumerate().filter(|&(_, w)| w != 0)
            .map(|(i, w)| (xor_subset(&factor.forms, i), w)).collect();
        spectra.push(terms);
    }
    Ok((spectra, exponent))
}

fn add_coefficient(out: &mut std::collections::BTreeMap<u128, i128>,
    frequency: u128, weight: i128) -> Result<(), Gf2Error>
{
    let combined = out.get(&frequency).copied().unwrap_or(0)
        .checked_add(weight).ok_or(Gf2Error::Overflow)?;
    if combined == 0 { out.remove(&frequency); }
    else { out.insert(frequency, combined); }
    Ok(())
}

/// Remove a common power of two from every live coefficient. The exponent
/// is carried separately until the final exact normalization, preventing
/// artificial growth caused by repeated unnormalized transforms.
fn extract_twos(values: &mut std::collections::BTreeMap<u128, i128>,
    extracted: &mut usize) -> Result<(), Gf2Error>
{
    if let Some(shift) = values.values().map(|v| v.unsigned_abs().trailing_zeros()).min() {
        *extracted = extracted.checked_add(shift as usize).ok_or(Gf2Error::Overflow)?;
        if shift > 0 {
            for value in values.values_mut() { *value >>= shift; }
        }
    }
    Ok(())
}

/// Sparse character convolution in the original input coordinates.
/// A frequency that is outside the span of every remaining local spectrum
/// cannot reach zero in the final product. Such terms are safely discarded.
/// Equal frequencies are merged immediately, including exact cancellation.
fn spectral_execute(width: usize, reduced: &SupportReduction, max_products: usize)
    -> Result<SpectralContraction, Gf2Error>
{
    let mut result = SpectralContraction {
        value: 0, products: 0, peak_support: 0,
        original_coordinates: reduced.original_coordinates,
        reduced_coordinates: reduced.reduced_coordinates,
    };
    if reduced.constant == 0 { return Ok(result); }
    if reduced.factors.len() > max_products { return Err(Gf2Error::StateBudget); }
    let (mut spectra, denominator) = sparse_spectra(&reduced.factors)?;

    // Short supports first; deterministic ordering preserves exactness.
    spectra.sort_by_key(|s| s.len());
    let mut suffix = vec![BinaryBasis::new(width)?; spectra.len() + 1];
    for i in (0..spectra.len()).rev() {
        let mut basis = suffix[i+1].clone();
        for &(frequency, _) in &spectra[i] { basis.insert(frequency)?; }
        suffix[i] = basis;
    }

    let mut live = std::collections::BTreeMap::new();
    live.insert(0u128, 1i128);
    result.peak_support = 1;
    let mut extracted = 0usize;
    for (i, spectrum) in spectra.iter().enumerate() {
        // Normalize the local spectrum before multiplying, as well as
        // the accumulated spectrum after merging.
        let shift = spectrum.iter().map(|&(_, v)| v.unsigned_abs().trailing_zeros())
            .min().unwrap_or(0);
        extracted = extracted.checked_add(shift as usize).ok_or(Gf2Error::Overflow)?;
        let mut next = std::collections::BTreeMap::new();
        for (&left_frequency, &left_value) in &live {
            for &(right_frequency, right_value) in spectrum {
                if result.products == max_products { return Err(Gf2Error::StateBudget); }
                result.products += 1;
                let frequency = left_frequency ^ right_frequency;
                if !suffix[i+1].contains(frequency)? { continue; }
                let value = left_value.checked_mul(right_value >> shift)
                    .ok_or(Gf2Error::Overflow)?;
                add_coefficient(&mut next, frequency, value)?;
            }
        }
        extract_twos(&mut next, &mut extracted)?;
        result.peak_support = result.peak_support.max(next.len());
        live = next;
        if live.is_empty() { return Ok(result); }
    }

    let numerator = live.get(&0).copied().unwrap_or(0);
    let exponent = width.checked_add(extracted).ok_or(Gf2Error::Overflow)?;
    result.value = normalize(numerator, exponent, denominator)?
        .checked_mul(reduced.constant).ok_or(Gf2Error::Overflow)?;
    Ok(result)
}

/// Direct effective-support contraction (T270): compute the zero Fourier
/// coefficient of the product, rather than enumerating all primal or dual
/// states. The budget counts candidate products, including rejected terms.
/// Preprocessing, local transforms and suffix bases cost additional work
/// linear in the number of bounded-arity factors for fixed input width.
pub fn contract_spectral(width: usize, blocks: &[BinaryWeight<'_>], max_products: usize)
    -> Result<SpectralContraction, Gf2Error>
{
    spectral_execute(width, &reduce_support(width, blocks)?, max_products)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EffectiveContraction {
    Reduced(ReducedContraction),
    Spectral(SpectralContraction),
}

impl EffectiveContraction {
    pub fn value(&self) -> u128 {
        match self {
            Self::Reduced(r) => r.value,
            Self::Spectral(r) => r.value,
        }
    }
}

/// Estimate candidate products for the sparse route. Before merging stage
/// i, the live support lies in the span of both the prefix and the suffix;
/// its size is also at most the product of the preceding support sizes.
/// This is an upper bound on candidate products, not a CPU-time estimate.
fn spectral_bound(width: usize, spectra: &mut [Spectrum]) -> Result<u128, Gf2Error> {
    spectra.sort_by_key(|s| s.len());
    let mut suffix = vec![BinaryBasis::new(width)?; spectra.len() + 1];
    for i in (0..spectra.len()).rev() {
        let mut basis = suffix[i+1].clone();
        for &(frequency, _) in &spectra[i] { basis.insert(frequency)?; }
        suffix[i] = basis;
    }
    let mut prefix = BinaryBasis::new(width)?;
    let mut live = 1u128;
    let mut cost = 0u128;
    for (i, spectrum) in spectra.iter().enumerate() {
        let products = live.saturating_mul(spectrum.len() as u128);
        cost = cost.saturating_add(products);
        for &(frequency, _) in spectrum { prefix.insert(frequency)?; }
        let mut union = prefix.clone();
        for row in suffix[i+1].vectors() { union.insert(row)?; }
        let dim = prefix.rank() + suffix[i+1].rank() - union.rank();
        let bound = if dim == 128 { u128::MAX } else { 1u128 << dim };
        live = products.min(bound);
    }
    Ok(cost)
}

fn adaptive_bound(width: usize, factors: &[BinaryWeight<'_>], max_states: usize)
    -> Result<Option<u128>, Gf2Error>
{
    let plan = independent_blocks(width, factors)?;
    let rank: usize = plan.iter().map(|g| g.rank).sum();
    let coordinates = plan.iter().try_fold(0usize, |n, g|
        n.checked_add(g.coordinates).ok_or(Gf2Error::Overflow))?;
    let global = if coordinates <= 128 {
        state_count(rank.min(coordinates - rank), max_states).ok()
            .map(|n| estimated_work(n, factors.len()))
    } else { None };
    let mut states = 0usize;
    let mut work = 0u128;
    for g in &plan {
        if g.coordinates > 128 { return Ok(global); }
        let n = match state_count(g.rank.min(g.coordinates - g.rank), max_states) {
            Ok(n) => n,
            Err(_) => return Ok(global),
        };
        states = match states.checked_add(n) {
            Some(s) if s <= max_states => s,
            _ => return Ok(global),
        };
        work = work.saturating_add(estimated_work(n, g.factors.len()));
    }
    if plan.is_empty() { return Ok(global); }
    Ok(Some(global.map_or(work, |g| g.min(work))))
}

fn reduced_execute(width: usize, reduction: &SupportReduction,
    factors: &[BinaryWeight<'_>], max_states: usize)
    -> Result<ReducedContraction, Gf2Error>
{
    let execution = if reduction.constant == 0 { None }
        else { Some(contract_adaptive(width, factors, max_states)?) };
    let value = match &execution {
        Some(e) => e.result.value.checked_mul(reduction.constant).ok_or(Gf2Error::Overflow)?,
        None => 0,
    };
    Ok(ReducedContraction {
        value, original_coordinates: reduction.original_coordinates,
        reduced_coordinates: reduction.reduced_coordinates, execution,
    })
}

/// Select between the reduced rank-adaptive route and sparse Fourier
/// convolution using conservative candidate-operation estimates. State
/// and spectral-product budgets are distinct; either route can decline
/// and the other may then be tried within its own original budget.
/// Estimates are heuristic cross-route comparisons, not timing guarantees.
pub fn contract_effective(width: usize, blocks: &[BinaryWeight<'_>],
    max_states: usize, max_products: usize) -> Result<EffectiveContraction, Gf2Error>
{
    let reduced = reduce_support(width, blocks)?;
    let factors: Vec<_> = reduced.factors.iter().map(|f|
        BinaryWeight { forms: &f.forms, weights: &f.weights }).collect();
    if reduced.constant == 0 {
        return reduced_execute(width, &reduced, &factors, max_states)
            .map(EffectiveContraction::Reduced);
    }
    let direct = adaptive_bound(width, &factors, max_states)?;
    let spectral = if factors.len() <= max_products {
        sparse_spectra(&reduced.factors).ok().and_then(|(mut spectra, _)|
            spectral_bound(width, &mut spectra).ok())
    } else { None };
    let prefer_spectral = match (direct, spectral) {
        (None, Some(_)) => true,
        (Some(d), Some(s)) => s < d && s <= max_products as u128,
        _ => false,
    };
    if prefer_spectral {
        match spectral_execute(width, &reduced, max_products) {
            Ok(value) => return Ok(EffectiveContraction::Spectral(value)),
            Err(e) if direct.is_none() => return Err(e),
            Err(_) => {}
        }
        reduced_execute(width, &reduced, &factors, max_states)
            .map(EffectiveContraction::Reduced)
    } else {
        match reduced_execute(width, &reduced, &factors, max_states) {
            Ok(value) => Ok(EffectiveContraction::Reduced(value)),
            Err(e) => match spectral_execute(width, &reduced, max_products) {
                Ok(value) => Ok(EffectiveContraction::Spectral(value)),
                Err(Gf2Error::StateBudget) => Err(e),
                Err(other) => Err(other),
            },
        }
    }
}

/// Explicit independent allowances for each exact hybrid strategy.
/// Exhaustion of a route never becomes a negative or approximate result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HybridBudget {
    pub states: usize,
    pub spectral_products: usize,
    pub phase_sums: usize,
    pub mobius: mobius::MobiusBudget,
    pub recursive: recursive::RecursiveBudget,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HybridContraction {
    Effective(EffectiveContraction),
    Phase(phase::PhaseContraction),
    RankBranch(branch::RankBranchContraction),
    Mobius(mobius::MobiusContraction),
    Recursive(recursive::RecursiveContraction),
}

impl HybridContraction {
    pub fn value(&self) -> u128 {
        match self {
            Self::Effective(v) => v.value(),
            Self::Phase(v) => v.value,
            Self::RankBranch(v) => v.value,
            Self::Mobius(v) => v.value,
            Self::Recursive(v) => v.value,
        }
    }
}

/// One exact entry point for the existing adaptive direct/spectral planner,
/// quadratic phase sums, canonical affine compensation and recursive rank
/// separators. Routes have separate budgets; the order is a bounded fallback
/// policy, not a claim of globally minimal runtime.
/// NonIntegral indicates an internal invariant failure and stops evaluation.
pub fn contract_hybrid(width: usize, blocks: &[BinaryWeight<'_>], budget: HybridBudget)
    -> Result<HybridContraction, Gf2Error>
{
    hybrid_impl(width, blocks, budget, None)
}

/// Same hybrid policy with an explicit additional rank-branching budget.
/// The existing HybridBudget structure and original entry point are preserved.
/// Try admitted codimension-two branching after the phase route and before
/// the potentially larger affine expansion and recursive interface search.
pub fn contract_hybrid_ranked(width: usize, blocks: &[BinaryWeight<'_>],
    budget: HybridBudget, branching: branch::BranchBudget)
    -> Result<HybridContraction, Gf2Error>
{
    hybrid_impl(width, blocks, budget, Some(branching))
}

fn hybrid_impl(width: usize, blocks: &[BinaryWeight<'_>], budget: HybridBudget,
    branching: Option<branch::BranchBudget>)
    -> Result<HybridContraction, Gf2Error>
{
    validate(width, &[])?;
    for b in blocks {
        let n = b.forms.len();
        if !(1..=3).contains(&n) || b.weights.len() != 1usize << n {
            return Err(Gf2Error::InvalidShape);
        }
        validate(width,b.forms)?;
    }
    match contract_effective(width,blocks,budget.states,budget.spectral_products) {
        Ok(v) => return Ok(HybridContraction::Effective(v)),
        Err(Gf2Error::NonIntegral) => return Err(Gf2Error::NonIntegral),
        Err(_) => {}
    }
    match phase::contract_phases(width,blocks,budget.phase_sums) {
        Ok(Some(v)) => return Ok(HybridContraction::Phase(v)),
        Err(Gf2Error::NonIntegral) => return Err(Gf2Error::NonIntegral),
        _ => {}
    }
    if let Some(branching) = branching {
        match branch::contract_rank_branch(width,blocks,branching) {
            Ok(Some(v)) => return Ok(HybridContraction::RankBranch(v)),
            Err(Gf2Error::NonIntegral) => return Err(Gf2Error::NonIntegral),
            _ => {}
        }
    }
    match mobius::contract_mobius(width,blocks,budget.mobius) {
        Ok(v) => return Ok(HybridContraction::Mobius(v)),
        Err(Gf2Error::NonIntegral) => return Err(Gf2Error::NonIntegral),
        Err(_) => {}
    }
    recursive::contract_recursive(width,blocks,budget.recursive)
        .map(HybridContraction::Recursive)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn brute(width: usize, blocks: &[BinaryWeight<'_>]) -> u128 {
        (0..1u128 << width).map(|z| {
            blocks.iter().map(|b| {
                let index = b.forms.iter().enumerate().fold(0usize, |a, (i, f)| {
                    a | ((((z & f).count_ones() & 1) as usize) << i)
                });
                b.weights[index]
            }).product::<u128>()
        }).sum()
    }

    #[test]
    fn intrinsic_interface_rank() {
        assert_eq!(interface_dimension(4, &[1,2,3], &[3,4,7]), Ok(1));
        assert_eq!(interface_dimension(4, &[3,2], &[7,4]), Ok(1));
        assert_eq!(interface_dimension(128, &[1 << 127], &[1 << 127]), Ok(1));
    }

    #[test]
    fn kernel_relations_and_image_rank() {
        let rows = [1,2,3,0,1];
        let kernel = left_kernel(2, &rows).unwrap();
        assert_eq!(kernel.len(), 3);
        assert_eq!(image_basis(2, &rows).unwrap().rank(), 2);
        for relation in kernel {
            let sum = rows.iter().enumerate().fold(0, |a,(i,r)| {
                if relation & (1 << i) != 0 { a ^ r } else { a }
            });
            assert_eq!(sum, 0);
        }
    }

    #[test]
    fn dual_independent_blocks_and_free_dimensions() {
        let blocks = [
            BinaryWeight { forms: &[1,2], weights: &[1,1,1,0] },
            BinaryWeight { forms: &[4], weights: &[2,3] },
        ];
        let result = contract(5, &blocks, 1).unwrap();
        assert_eq!(result.value, 60);
        assert_eq!(result.side, ContractionSide::Dual);
        assert_eq!(result.states, 1);
    }

    #[test]
    fn all_small_maps_match_direct_enumeration() {
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    let forms = [a,b];
                    let last = [c];
                    let blocks = [
                        BinaryWeight { forms: &forms, weights: &[0,2,3,1] },
                        BinaryWeight { forms: &last, weights: &[1,4] },
                    ];
                    let result = contract(3, &blocks, 16).unwrap();
                    assert_eq!(result.value, brute(3, &blocks));
                    assert_eq!(result.rank + result.dual_dimension, 3);
                }
            }
        }
    }

    #[test]
    fn budget_and_shape_are_explicit() {
        let blocks = [BinaryWeight { forms: &[1,1], weights: &[1,2,3,4] }];
        assert_eq!(contract(1, &blocks, 1), Err(Gf2Error::StateBudget));
        assert_eq!(contract(0, &blocks, 8), Err(Gf2Error::InvalidShape));
        assert_eq!(contract(129, &[], 8), Err(Gf2Error::InvalidShape));
        assert_eq!(contract(128, &[], 1), Err(Gf2Error::Overflow));
    }

    #[test]
    fn signed_overflow_falls_back_to_primal_if_budget_allows() {
        let blocks = [BinaryWeight { forms: &[1], weights: &[u128::MAX,0] }];
        assert_eq!(contract(1, &blocks, 1), Err(Gf2Error::Overflow));
        let result = contract(1, &blocks, 3).unwrap();
        assert_eq!(result.value, u128::MAX);
        assert_eq!(result.side, ContractionSide::Primal);
        assert_eq!(result.states, 3);
    }

    #[test]
    fn blockwise_uses_algebraic_not_coordinate_overlap() {
        let independent = [
            BinaryWeight { forms: &[3], weights: &[1,2] },
            BinaryWeight { forms: &[5], weights: &[3,4] },
        ];
        let plan = independent_blocks(3, &independent).unwrap();
        assert_eq!(plan.len(), 2);
        let result = contract_blockwise(3, &independent, 2).unwrap();
        assert_eq!(result.value, 42);
        assert_eq!(result.states, 2);
        assert_eq!(result.rank, 2);
        let dependent = [
            independent[0].clone(), independent[1].clone(),
            BinaryWeight { forms: &[6], weights: &[2,1] },
        ];
        assert_eq!(independent_blocks(3, &dependent).unwrap().len(), 1);
        assert_eq!(contract_blockwise(3, &dependent, 4).unwrap().value,
                   brute(3, &dependent));
    }

    #[test]
    fn complete_weight_factors_merge_matroid_components() {
        let blocks = [
            BinaryWeight { forms: &[1,2], weights: &[1,1,1,0] },
            BinaryWeight { forms: &[1], weights: &[2,3] },
            BinaryWeight { forms: &[2], weights: &[3,4] },
        ];
        let plan = independent_blocks(2, &blocks).unwrap();
        assert_eq!(plan.len(), 1);
        assert_eq!(plan[0].rank, 2);
        assert_eq!(contract_blockwise(2, &blocks, 4).unwrap().value,
                   brute(2, &blocks));
    }

    #[test]
    fn mixed_primal_dual_groups_and_global_budget() {
        let blocks = [
            BinaryWeight { forms: &[1,1,1], weights: &[2,0,0,0,0,0,0,3] },
            BinaryWeight { forms: &[2,4,8], weights: &[1,2,3,4,5,6,7,8] },
        ];
        let value = contract_blockwise(5, &blocks, 3).unwrap();
        assert_eq!(value.value, 360);
        assert_eq!(value.value, brute(5, &blocks));
        assert_eq!(value.blocks.len(), 2);
        assert_eq!(value.blocks[0].side, ContractionSide::Primal);
        assert_eq!(value.blocks[1].side, ContractionSide::Dual);
        assert_eq!(value.states, 3);
        assert_eq!(contract_blockwise(5, &blocks, 2), Err(Gf2Error::StateBudget));
    }

    #[test]
    fn blockwise_exceeds_global_output_coordinate_limit() {
        let forms: Vec<[u128;3]> = (0..64).map(|i| [1u128 << i; 3]).collect();
        let blocks: Vec<_> = forms.iter().map(|f|
            BinaryWeight { forms: f, weights: &[1,0,0,0,0,0,0,0] }).collect();
        assert_eq!(contract(64, &blocks, 128), Err(Gf2Error::InvalidShape));
        let result = contract_blockwise(64, &blocks, 128).unwrap();
        assert_eq!(result.value, 1);
        assert_eq!(result.rank, 64);
        assert_eq!(result.blocks.len(), 64);
        assert_eq!(result.states, 128);
    }

    #[test]
    fn blockwise_exhaustive_small_maps_match_brute_force() {
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    let forms = [a,b];
                    let last = [c];
                    let blocks = [
                        BinaryWeight { forms: &forms, weights: &[1,2,0,3] },
                        BinaryWeight { forms: &last, weights: &[4,1] },
                    ];
                    let result = contract_blockwise(3, &blocks, 16).unwrap();
                    assert_eq!(result.value, brute(3, &blocks));
                }
            }
        }
    }

    #[test]
    fn blockwise_free_coordinates_zero_and_empty() {
        let zero = [BinaryWeight { forms: &[0], weights: &[0,7] }];
        assert_eq!(contract_blockwise(128, &zero, 1).unwrap().value, 0);
        assert_eq!(contract_blockwise(7, &[], 1).unwrap().value, 128);
        assert_eq!(contract_blockwise(128, &[], 1), Err(Gf2Error::Overflow));
        let constant = [BinaryWeight { forms: &[0], weights: &[3,7] }];
        assert_eq!(contract_blockwise(5, &constant, 1).unwrap().value, 96);
    }

    #[test]
    fn adaptive_avoids_unnecessary_partitioning() {
        let blocks = [
            BinaryWeight { forms: &[1], weights: &[1,2] },
            BinaryWeight { forms: &[2], weights: &[3,4] },
        ];
        let result = contract_adaptive(3, &blocks, 1).unwrap();
        assert_eq!(result.plan, BinaryPlan::Global);
        assert_eq!(result.result.value, 42);
        assert_eq!(result.result.states, 1);
    }

    #[test]
    fn adaptive_selects_factorized_execution() {
        let forms: Vec<[u128;3]> = (0..8).map(|i| [1u128 << i; 3]).collect();
        let blocks: Vec<_> = forms.iter().map(|f|
            BinaryWeight { forms: f, weights: &[1,0,0,0,0,0,0,1] }).collect();
        let result = contract_adaptive(8, &blocks, 16).unwrap();
        assert_eq!(result.plan, BinaryPlan::IndependentBlocks);
        assert_eq!(result.result.value, 256);
        assert_eq!(result.result.states, 16);
        assert_eq!(contract(8, &blocks, 256).unwrap().value, 256);
        assert_eq!(contract_adaptive(8, &blocks, 15), Err(Gf2Error::StateBudget));
    }

    #[test]
    fn adaptive_compares_weighted_work_even_when_global_fits() {
        let blocks = [
            BinaryWeight { forms: &[1,1,1], weights: &[2,0,0,0,0,0,0,3] },
            BinaryWeight { forms: &[2,4,8], weights: &[1,2,3,4,5,6,7,8] },
        ];
        let result = contract_adaptive(5, &blocks, 64).unwrap();
        assert_eq!(result.plan, BinaryPlan::IndependentBlocks);
        assert_eq!(result.result.value, brute(5, &blocks));
        assert_eq!(result.result.states, 3);
    }

    #[test]
    fn adaptive_scalar_and_oversized_connected_group() {
        let scalar = contract_adaptive(4, &[], 1).unwrap();
        assert_eq!(scalar.plan, BinaryPlan::Global);
        assert_eq!(scalar.result.value, 16);
        let blocks = vec![BinaryWeight { forms: &[1], weights: &[1,1] }; 129];
        assert_eq!(contract_adaptive(1, &blocks, 256), Err(Gf2Error::InvalidShape));
    }

    #[test]
    fn support_reduction_removes_unreachable_and_periodic_coordinates() {
        let blocks = [
            BinaryWeight { forms: &[1,1,0], weights: &[2,91,92,3,94,95,96,97] },
            BinaryWeight { forms: &[2,4], weights: &[5,7,7,5] },
            BinaryWeight { forms: &[8], weights: &[3,3] },
        ];
        let reduced = reduce_support(4, &blocks).unwrap();
        assert_eq!(reduced.original_coordinates, 6);
        assert_eq!(reduced.reduced_coordinates, 2);
        assert_eq!(reduced.constant, 3);
        assert_eq!(reduced.factors[0].forms, vec![1]);
        assert_eq!(reduced.factors[0].weights, vec![2,3]);
        assert_eq!(reduced.factors[1].forms, vec![6]);
        assert_eq!(reduced.factors[1].weights, vec![5,7]);
        let result = contract_reduced(4, &blocks, 1).unwrap();
        assert_eq!(result.value, 720);
        assert_eq!(result.value, brute(4, &blocks));
    }

    #[test]
    fn support_reduction_preserves_each_reachable_weight() {
        // Every Boolean truth table on three ports and every map from
        // three binary variables: 256 * 512 local transformations.
        for truth in 0u16..256 {
            let weights: Vec<u128> = (0..8).map(|i| ((truth >> i) & 1) as u128).collect();
            for a in 0..8 {
                for b in 0..8 {
                    for c in 0..8 {
                        let forms = [a,b,c];
                        let local = reduce_local(3, &BinaryWeight {
                            forms: &forms, weights: &weights,
                        }).unwrap();
                        for z in 0..8 {
                            assert_eq!(weights[parity_index(&forms,z)],
                                local.weights[parity_index(&local.forms,z)]);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn support_zero_and_unsigned_weights_need_no_signed_transform() {
        let blocks = [
            BinaryWeight { forms: &[1], weights: &[u128::MAX,u128::MAX] },
            BinaryWeight { forms: &[1], weights: &[2,2] },
            BinaryWeight { forms: &[0], weights: &[0,9] },
        ];
        let result = contract_reduced(128, &blocks, 0).unwrap();
        assert_eq!(result.value, 0);
        assert!(result.execution.is_none());
        let large = [BinaryWeight { forms: &[1], weights: &[u128::MAX,0] }];
        assert_eq!(contract_reduced(1, &large, 3).unwrap().value, u128::MAX);
    }

    #[test]
    fn support_reduction_recovers_oversized_connected_component() {
        let blocks = vec![BinaryWeight { forms: &[1], weights: &[1,1] }; 256];
        assert_eq!(contract_adaptive(1, &blocks, 1), Err(Gf2Error::InvalidShape));
        let result = contract_reduced(1, &blocks, 1).unwrap();
        assert_eq!(result.value, 2);
        assert_eq!(result.original_coordinates, 256);
        assert_eq!(result.reduced_coordinates, 0);
    }

    #[test]
    fn spectral_contraction_matches_all_small_weighted_maps() {
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    let forms = [a,b];
                    let last = [c];
                    let blocks = [
                        BinaryWeight { forms: &forms, weights: &[1,0,2,4] },
                        BinaryWeight { forms: &last, weights: &[3,1] },
                    ];
                    let result = contract_spectral(3, &blocks, 64).unwrap();
                    assert_eq!(result.value, brute(3, &blocks));
                    assert_eq!(contract_effective(3, &blocks, 16, 64).unwrap().value(),
                               result.value);
                }
            }
        }
    }

    #[test]
    fn spectral_exact_cancellation_and_suffix_pruning() {
        let blocks = [
            BinaryWeight { forms: &[1], weights: &[1,0] },
            BinaryWeight { forms: &[1], weights: &[0,1] },
        ];
        let result = contract_spectral(1, &blocks, 6).unwrap();
        assert_eq!(result.value, 0);
        assert_eq!(result.products, 6);
        assert_eq!(result.peak_support, 2);
        assert_eq!(contract_spectral(1, &blocks, 5), Err(Gf2Error::StateBudget));

        let independent = [
            BinaryWeight { forms: &[1], weights: &[1,2] },
            BinaryWeight { forms: &[2], weights: &[3,4] },
        ];
        let result = contract_spectral(2, &independent, 4).unwrap();
        assert_eq!(result.value, 21);
        assert_eq!(result.peak_support, 1);
        assert_eq!(result.products, 4);
    }

    #[test]
    fn spectral_coupled_component_beyond_128_forms() {
        let blocks = vec![BinaryWeight { forms: &[1], weights: &[1,0] }; 256];
        assert_eq!(contract_reduced(1, &blocks, 2), Err(Gf2Error::InvalidShape));
        let result = contract_effective(1, &blocks, 2, 1022).unwrap();
        match result {
            EffectiveContraction::Spectral(s) => {
                assert_eq!(s.value, 1);
                assert_eq!(s.reduced_coordinates, 256);
                assert_eq!(s.peak_support, 2);
                assert_eq!(s.products, 1022);
            }
            _ => panic!("expected sparse spectral route"),
        }
    }

    #[test]
    fn spectral_planner_prefers_cheap_direct_path() {
        let blocks = [
            BinaryWeight { forms: &[1], weights: &[1,2] },
            BinaryWeight { forms: &[2], weights: &[3,4] },
        ];
        let result = contract_effective(3, &blocks, 1, 16).unwrap();
        assert!(matches!(result, EffectiveContraction::Reduced(_)));
        assert_eq!(result.value(), 42);
    }

    #[test]
    fn spectral_planner_recovers_when_enumeration_is_disallowed() {
        let blocks = [
            BinaryWeight { forms: &[1], weights: &[1,2] },
            BinaryWeight { forms: &[2], weights: &[3,4] },
        ];
        let result = contract_effective(3, &blocks, 0, 4).unwrap();
        assert!(matches!(result, EffectiveContraction::Spectral(_)));
        assert_eq!(result.value(), 42);
        assert_eq!(contract_effective(3, &blocks, 0, 3), Err(Gf2Error::StateBudget));
    }

    #[test]
    fn spectral_bound_covers_actual_products() {
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    let forms = [a,b];
                    let last = [c];
                    let blocks = [
                        BinaryWeight { forms: &forms, weights: &[1,3,2,0] },
                        BinaryWeight { forms: &last, weights: &[2,1] },
                    ];
                    let reduced = reduce_support(3, &blocks).unwrap();
                    let (mut spectra, _) = sparse_spectra(&reduced.factors).unwrap();
                    let bound = spectral_bound(3, &mut spectra).unwrap();
                    let value = spectral_execute(3, &reduced, 64).unwrap();
                    assert!(value.products as u128 <= bound);
                }
            }
        }
    }

    #[test]
    fn hybrid_selects_exact_phase_after_other_routes_decline() {
        let factors = [BinaryWeight {forms:&[1,2],weights:&[1,1,1,0]}];
        let budget = HybridBudget {states:0,spectral_products:0,phase_sums:2,
            mobius:mobius::MobiusBudget{intersections:0,terms:0},
            recursive:recursive::RecursiveBudget{nodes:0,interfaces:0}};
        let result=contract_hybrid(3,&factors,budget).unwrap();
        assert!(matches!(result,HybridContraction::Phase(_)));
        assert_eq!(result.value(),6);
    }

    #[test]
    fn hybrid_recursive_fallback_supports_weighted_tables() {
        let factors = [BinaryWeight {forms:&[1,2],weights:&[1,3,2,4]},
            BinaryWeight {forms:&[2,4],weights:&[2,1,5,3]}];
        let budget = HybridBudget {states:0,spectral_products:0,phase_sums:0,
            mobius:mobius::MobiusBudget{intersections:0,terms:0},
            recursive:recursive::RecursiveBudget{nodes:32,interfaces:8}};
        let result=contract_hybrid(3,&factors,budget).unwrap();
        assert!(matches!(result,HybridContraction::Recursive(_)));
        assert_eq!(result.value(),brute(3,&factors));
    }

    #[test]
    fn hybrid_ranked_selects_branching_after_phase_budget_declines() {
        let factors = [BinaryWeight {forms:&[1,2],weights:&[1,1,1,0]},
            BinaryWeight {forms:&[2,4],weights:&[1,1,1,0]}];
        let budget = HybridBudget {states:0,spectral_products:0,phase_sums:0,
            mobius:mobius::MobiusBudget{intersections:0,terms:0},
            recursive:recursive::RecursiveBudget{nodes:0,interfaces:0}};
        let result=contract_hybrid_ranked(3,&factors,budget,
            branch::BranchBudget{nodes:16,intersections:64}).unwrap();
        assert!(matches!(result,HybridContraction::RankBranch(_)));
        assert_eq!(result.value(),5);
    }
}
