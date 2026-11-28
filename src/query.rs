//! First native, block-oriented execution layer. In-memory nullable i64
//! only; no SQL parser, transactions, JIT or persistence is implied.
//! The fast scan path never constructs sparse factors. Mathematical joins
//! lower only observable/linked coordinates into the existing factor engine.
use crate::predicate::{Column, Predicate, PredicateBlock, PredicateError, TruthMask};
use crate::{evaluate_projected, Error, Factor, Key, Var};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub const BLOCK_ROWS: usize = 2048;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueryError {
    BlockTooLarge,
    ColumnCount,
    MissingColumn(usize),
    InvalidBindings,
    MissingVariable(Var),
    NullableRetainedKey(Var),
    Overflow,
    Predicate(PredicateError),
    Factor(Error),
}

impl From<PredicateError> for QueryError {
    fn from(error: PredicateError) -> Self { Self::Predicate(error) }
}
impl From<Error> for QueryError {
    fn from(error: Error) -> Self { Self::Factor(error) }
}

/// Snapshot-local immutable column data; only predicate caches are mutable.
/// A zero-block table retains its schema width.
pub struct Table {
    width: usize,
    blocks: Vec<PredicateBlock>,
}

impl Table {
    pub fn new(width: usize, blocks: Vec<PredicateBlock>) -> Result<Self, QueryError> {
        for block in &blocks {
            if block.row_count() > BLOCK_ROWS { return Err(QueryError::BlockTooLarge); }
            if block.column_count() != width { return Err(QueryError::ColumnCount); }
        }
        Ok(Self { width, blocks })
    }
    pub fn column_count(&self) -> usize { self.width }
    pub fn block_count(&self) -> usize { self.blocks.len() }

    fn validate_column(&self, col: usize) -> Result<(), QueryError> {
        if col < self.width { Ok(()) } else { Err(QueryError::MissingColumn(col)) }
    }

    fn validate_predicate(&self, predicate: Option<&Predicate>) -> Result<(), QueryError> {
        let Some(predicate) = predicate else { return Ok(()); };
        let mut pending = vec![predicate];
        while let Some(p) = pending.pop() {
            match p {
                Predicate::Atom(atom) => self.validate_column(atom.column())?,
                Predicate::And(a, b) | Predicate::Or(a, b) => {
                    pending.push(a.as_ref());
                    pending.push(b.as_ref());
                }
                Predicate::Not(a) => pending.push(a.as_ref()),
            }
        }
        Ok(())
    }

    fn visit<F>(&mut self, predicate: Option<&Predicate>, mut sink: F) -> Result<(), QueryError>
    where F: for<'a> FnMut(&'a PredicateBlock, Selection<'a>) -> Result<(), QueryError> {
        self.validate_predicate(predicate)?;
        for block in &mut self.blocks {
            let mask: Option<Arc<TruthMask>> = match predicate {
                Some(p) => Some(block.evaluate(p)?),
                None => None,
            };
            let selection = Selection {
                count: block.row_count(),
                words: mask.as_ref().map(|m| m.true_words()),
            };
            if selection.selected_count() != 0 {
                sink(block, selection)?;
            }
        }
        Ok(())
    }

    /// Push borrowed, projected block views to the sink. Projection does not
    /// copy or reorder column data. The view cannot outlive this callback.
    /// Input order is preserved; no SQL ORDER BY promise is made.
    pub fn scan<F>(
        &mut self, predicate: Option<&Predicate>, projection: &[usize], mut sink: F,
    ) -> Result<(), QueryError>
    where F: for<'a> FnMut(BatchView<'a>) -> Result<(), QueryError> {
        for &column in projection { self.validate_column(column)?; }
        self.visit(predicate, |block, selection| {
            sink(BatchView { block, projection, selection })
        })
    }

    /// Fused scan/filter/aggregate. Each aggregation has a typed block loop;
    /// no factor conversion, result rows, or per-row operator dispatch.
    pub fn aggregate(
        &mut self, predicate: Option<&Predicate>, aggregates: &[Aggregate],
    ) -> Result<Vec<AggregateValue>, QueryError> {
        for agg in aggregates {
            if let Some(col) = agg.column() { self.validate_column(col)?; }
        }
        let mut out: Vec<AggregateValue> = aggregates.iter().map(|agg| match agg {
            Aggregate::CountRows | Aggregate::Count(_) => AggregateValue::Count(0),
            Aggregate::Sum(_) | Aggregate::Min(_) | Aggregate::Max(_) => AggregateValue::Integer(None),
        }).collect();
        self.visit(predicate, |block, selection| {
            for (agg, state) in aggregates.iter().zip(out.iter_mut()) {
                match (agg, state) {
                    (Aggregate::CountRows, AggregateValue::Count(n)) => {
                        *n = n.checked_add(selection.selected_count() as u128)
                            .ok_or(QueryError::Overflow)?;
                    }
                    (Aggregate::Count(col), AggregateValue::Count(n)) => {
                        let column = block.column(*col).expect("validated column");
                        let added = selection.valid_count(column);
                        *n = n.checked_add(added as u128).ok_or(QueryError::Overflow)?;
                    }
                    (Aggregate::Sum(col), AggregateValue::Integer(value)) => {
                        let column = block.column(*col).expect("validated column");
                        for row in selection.rows() {
                            if let Some(v) = column.get(row) {
                                *value = Some(value.unwrap_or(0).checked_add(v as i128)
                                    .ok_or(QueryError::Overflow)?);
                            }
                        }
                    }
                    (Aggregate::Min(col), AggregateValue::Integer(value)) => {
                        let column = block.column(*col).expect("validated column");
                        for row in selection.rows() {
                            if let Some(v) = column.get(row) {
                                let v = v as i128;
                                *value = Some(value.map_or(v, |old| old.min(v)));
                            }
                        }
                    }
                    (Aggregate::Max(col), AggregateValue::Integer(value)) => {
                        let column = block.column(*col).expect("validated column");
                        for row in selection.rows() {
                            if let Some(v) = column.get(row) {
                                let v = v as i128;
                                *value = Some(value.map_or(v, |old| old.max(v)));
                            }
                        }
                    }
                    _ => unreachable!("aggregate state matches operation"),
                }
            }
            Ok(())
        })?;
        Ok(out)
    }
}

#[derive(Clone, Copy)]
pub struct Selection<'a> {
    count: usize,
    words: Option<&'a [u64]>,
}

impl<'a> Selection<'a> {
    pub fn selected_count(self) -> usize {
        match self.words {
            None => self.count,
            Some(words) => words.iter().map(|w| w.count_ones() as usize).sum(),
        }
    }
    fn valid_count(self, column: &Column) -> usize {
        match (self.words, column.validity_words()) {
            (None, None) => self.count,
            (Some(words), None) | (None, Some(words)) =>
                words.iter().map(|w| w.count_ones() as usize).sum(),
            (Some(a), Some(b)) =>
                a.iter().zip(b).map(|(&x, &y)| (x & y).count_ones() as usize).sum(),
        }
    }
    pub fn rows(self) -> SelectedRows<'a> {
        SelectedRows { selection: self, next: 0, word: 0, pending: 0 }
    }
}

/// For filtered batches, visit only set bits. For an all-row batch, use a
/// simple contiguous index range. Tail bits are zero by construction.
pub struct SelectedRows<'a> {
    selection: Selection<'a>,
    next: usize,
    word: usize,
    pending: u64,
}
impl Iterator for SelectedRows<'_> {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        let Some(words) = self.selection.words else {
            if self.next >= self.selection.count { return None; }
            let row = self.next;
            self.next += 1;
            return Some(row);
        };
        loop {
            if self.pending != 0 {
                let bit = self.pending.trailing_zeros() as usize;
                self.pending &= self.pending - 1;
                return Some((self.word - 1) * 64 + bit);
            }
            self.pending = *words.get(self.word)?;
            self.word += 1;
        }
    }
}

pub struct BatchView<'a> {
    block: &'a PredicateBlock,
    projection: &'a [usize],
    selection: Selection<'a>,
}
impl<'a> BatchView<'a> {
    pub fn column_count(&self) -> usize { self.projection.len() }
    pub fn column(&self, index: usize) -> Option<&Column> {
        self.block.column(*self.projection.get(index)?)
    }
    pub fn selection(&self) -> Selection<'_> { self.selection }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Aggregate { CountRows, Count(usize), Sum(usize), Min(usize), Max(usize) }
impl Aggregate {
    fn column(self) -> Option<usize> {
        match self {
            Self::CountRows => None,
            Self::Count(c) | Self::Sum(c) | Self::Min(c) | Self::Max(c) => Some(c),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AggregateValue { Count(u128), Integer(Option<i128>) }

/// Each occurrence is an independent relation. Bindings must be strictly
/// sorted by variable and unique by variable. Shared variables denote inner
/// equality joins; a repeated column may bind distinct variables.
pub struct JoinInput<'a> {
    pub table: &'a mut Table,
    pub predicate: Option<&'a Predicate>,
    pub bindings: &'a [(Var, usize)],
}

/// Order-preserving bijection over the complete i64 domain, not a hash.
/// No NULL sentinel is reserved and no value is lost.
pub fn encode_i64(value: i64) -> Key { (value as u64) ^ (1u64 << 63) }
pub fn decode_i64(key: Key) -> i64 { (key ^ (1u64 << 63)) as i64 }

/// Restricted relational bridge: exact inner equijoin bag counts, grouped
/// by retained variables. Push predicates and private-coordinate elimination
/// into each scan. Shared NULL keys cannot match. A retained private NULL
/// is not supported by this encoding and is explicitly rejected.
/// Does not materialize joined tuples before invoking the mathematical
/// planner. Does not support outer joins, NULL-safe equality or arbitrary
/// SQL arithmetic. A scalar empty result has implicit multiplicity zero.
pub fn inner_join_counts(
    inputs: &mut [JoinInput<'_>], retained: &[Var],
) -> Result<Factor<u128>, QueryError> {
    if retained.windows(2).any(|p| p[0] >= p[1]) {
        return Err(QueryError::InvalidBindings);
    }
    let mut occurrences: BTreeMap<Var, usize> = BTreeMap::new();
    for input in inputs.iter() {
        if input.bindings.windows(2).any(|p| p[0].0 >= p[1].0) {
            return Err(QueryError::InvalidBindings);
        }
        input.table.validate_predicate(input.predicate)?;
        for &(var, col) in input.bindings {
            input.table.validate_column(col)?;
            *occurrences.entry(var).or_default() += 1;
        }
    }
    for &var in retained {
        if !occurrences.contains_key(&var) { return Err(QueryError::MissingVariable(var)); }
    }
    let retained_set: BTreeSet<Var> = retained.iter().copied().collect();
    let mut factors = Vec::with_capacity(inputs.len());
    for input in inputs.iter_mut() {
        let relevant: Vec<(Var, usize, bool)> = input.bindings.iter()
            .filter_map(|&(var, col)| {
                let shared = occurrences[&var] > 1;
                if shared || retained_set.contains(&var) {
                    Some((var, col, shared))
                } else { None }
            }).collect();
        let scope = relevant.iter().map(|&(var, _, _)| var).collect();
        let mut factor = Factor { scope, rows: BTreeMap::new() };
        // Collapse consecutive equal projected keys across block boundaries.
        // Filtering can remove rows within a run without changing its count.
        let mut last = Vec::with_capacity(relevant.len());
        let mut probe = Vec::with_capacity(relevant.len());
        let mut run = 0u128;
        input.table.visit(input.predicate, |block, selection| {
            if relevant.is_empty() {
                factor.accumulate(Vec::new(), selection.selected_count() as u128)?;
                return Ok(());
            }
            let columns: Vec<&Column> = relevant.iter().map(|&(_, col, _)| {
                block.column(col).expect("validated column")
            }).collect();
            'row: for row in selection.rows() {
                // SQL equality rejects NULL on any shared join coordinate.
                for (i, &(_, _, shared)) in relevant.iter().enumerate() {
                    if shared && columns[i].get(row).is_none() { continue 'row; }
                }
                probe.clear();
                for (i, &(var, _, _)) in relevant.iter().enumerate() {
                    let value = columns[i].get(row).ok_or(QueryError::NullableRetainedKey(var))?;
                    probe.push(encode_i64(value));
                }
                if run != 0 && last == probe {
                    run = run.checked_add(1).ok_or(QueryError::Overflow)?;
                } else {
                    if run != 0 {
                        factor.accumulate(std::mem::take(&mut last), run)?;
                    }
                    std::mem::swap(&mut last, &mut probe);
                    run = 1;
                }
            }
            Ok(())
        })?;
        if run != 0 { factor.accumulate(last, run)?; }
        factors.push(factor);
    }
    Ok(evaluate_projected(factors, retained)?)
}
