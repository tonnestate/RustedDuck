//! Exact predicate reuse for immutable, snapshot-local integer columns.
//! Only deterministic, total integer comparisons and SQL Boolean operations
//! are admitted here. No SQL parser or transaction manager is implied.
use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Truth { True, False, Unknown }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Compare { Eq, Ne, Lt, Le, Gt, Ge }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom {
    Compare { column: usize, op: Compare, value: Option<i64> },
    IsNull { column: usize },
}

impl Atom {
    pub(crate) fn column(self) -> usize {
        match self {
            Self::Compare { column, .. } | Self::IsNull { column } => column,
        }
    }


}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Predicate {
    Atom(Atom),
    Membership{column:usize,values:Arc<[i64]>},
    And(Box<Predicate>, Box<Predicate>),
    Or(Box<Predicate>, Box<Predicate>),
    Not(Box<Predicate>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PredicateError {
    ColumnLength,
    MissingColumn(usize),
    SchemaWidth,
    InvalidDictionaryCode,
    InvalidRowIndex,
    SequenceOverflow,
    ArithmeticOverflow,
}

/// Two disjoint bitmaps: true and false. Unknown is implicit in neither.
/// Padding bits beyond row_count are always zero. Construction is private:
/// masks may only be combined by their originating immutable block.
#[derive(Debug, PartialEq, Eq)]
pub struct TruthMask {
    row_count: usize,
    yes: Box<[u64]>,
    no: Box<[u64]>,
}

impl TruthMask {
    fn scan(atom: Atom, cells: &Column) -> Self {
        let n = cells.len();
        let words = n / 64 + (n % 64 != 0) as usize;
        let mut yes = vec![0u64; words].into_boxed_slice();
        let mut no = vec![0u64; words].into_boxed_slice();
        // Uniform truth on the non-NULL range can be proved without
        // reading a single value. Preserve NULL as UNKNOWN for comparisons.
        let uniform = match atom {
            Atom::IsNull { .. } => {
                for i in 0..words {
                    let live = if i + 1 == words && n % 64 != 0 {
                        (1u64 << (n % 64)) - 1
                    } else { u64::MAX };
                    let valid = cells.validity_words().map_or(live, |v| v[i]);
                    yes[i] = live & !valid;
                    no[i] = valid;
                }
                return Self { row_count: n, yes, no };
            }
            Atom::Compare { value: None, .. } => {
                return Self { row_count: n, yes, no };
            }
            Atom::Compare { op, value: Some(v), .. } => {
                let Some((lo, hi)) = cells.range() else {
                    return Self { row_count: n, yes, no };
                };
                match op {
                    Compare::Eq if v < lo || v > hi => Some(false),
                    Compare::Ne if v < lo || v > hi => Some(true),
                    Compare::Eq if lo == hi => Some(lo == v),
                    Compare::Ne if lo == hi => Some(lo != v),
                    Compare::Lt if hi < v => Some(true),
                    Compare::Lt if lo >= v => Some(false),
                    Compare::Le if hi <= v => Some(true),
                    Compare::Le if lo > v => Some(false),
                    Compare::Gt if lo > v => Some(true),
                    Compare::Gt if hi <= v => Some(false),
                    Compare::Ge if lo >= v => Some(true),
                    Compare::Ge if hi < v => Some(false),
                    _ => None,
                }
            }
        };
        if let Some(truth) = uniform {
            let destination = if truth { &mut yes } else { &mut no };
            for i in 0..words {
                let live = if i + 1 == words && n % 64 != 0 {
                    (1u64 << (n % 64)) - 1
                } else { u64::MAX };
                destination[i] = cells.validity_words().map_or(live, |v| v[i]);
            }
            return Self { row_count: n, yes, no };
        }
        // The remaining case is a nonuniform integer comparison.
        // Select the native monomorphized kernel once, outside the value loop.
        let Atom::Compare { op, value: Some(value), .. } = atom else {
            unreachable!("uniform predicates handled above");
        };
        // Transport the predicate to the common base coordinate.
        // A threshold outside i64 was already resolved by the exact
        // target range above; otherwise retain the base's own kernel.
        if let Some((source,delta))=cells.offset_root(){
            if let Some(rhs)=(value as i128).checked_sub(delta).and_then(|v|i64::try_from(v).ok()){
                return Self::scan(Atom::Compare{column:atom.column(),op,value:Some(rhs)},source);
            }
        }
        // Affine comparisons produce an interval or its complement from
        // monotonic boundaries; no logical value array is needed.
        if cells.affine_mask(op, value, &mut yes, &mut no) {
            return Self { row_count: n, yes, no };
        }
        #[cfg(feature = "explicit-simd")]
        if cells.flat_values().is_some_and(|values| crate::simd::compare(values, value, op, &mut yes)) {
            // Reuse the raw comparison bitmap in place. Validity is the
            // sole authority for UNKNOWN; do not expose NULL placeholders.
            for i in 0..words {
                let live = if i + 1 == words && n % 64 != 0 {
                    (1u64 << (n % 64)) - 1
                } else { u64::MAX };
                let valid = cells.validity_words().map_or(live, |v| v[i]);
                no[i] = !yes[i] & valid;
                yes[i] &= valid;
            }
            return Self { row_count: n, yes, no };
        }
        match op {
            Compare::Eq => Self::compare_values(cells, value, &mut yes, &mut no, |a, b| a == b),
            Compare::Ne => Self::compare_values(cells, value, &mut yes, &mut no, |a, b| a != b),
            Compare::Lt => Self::compare_values(cells, value, &mut yes, &mut no, |a, b| a < b),
            Compare::Le => Self::compare_values(cells, value, &mut yes, &mut no, |a, b| a <= b),
            Compare::Gt => Self::compare_values(cells, value, &mut yes, &mut no, |a, b| a > b),
            Compare::Ge => Self::compare_values(cells, value, &mut yes, &mut no, |a, b| a >= b),
        }
        Self { row_count: n, yes, no }
    }

    // Each closure type is specialized by the Rust compiler. A dense
    // comparison is evaluated independently of NULL validity, then masked.
    // Unknown = neither TRUE nor FALSE. Tail padding never becomes live.
    fn membership(cells:&Column,values:&[i64])->Self{
        let n=cells.len();let words=word_count(n);
        let mut yes=vec![0u64;words].into_boxed_slice();
        let mut no=vec![0u64;words].into_boxed_slice();
        let possible=ColumnSummary::from_column(cells).membership(values);
        if possible&1==0 || possible&2==0{
            let dest=if possible&1!=0{&mut yes}else{&mut no};
            for i in 0..words{
                dest[i]=cells.validity_words().map_or(low_bits((n-i*64).min(64)),|v|v[i]);
            }
        }else{
            Self::compare_values(cells,0,&mut yes,&mut no,|v,_|values.binary_search(&v).is_ok());
        }
        Self{row_count:n,yes,no}
    }
    fn compare_values<F: Fn(i64, i64) -> bool>(
        cells: &Column, value: i64, yes: &mut [u64], no: &mut [u64], compare: F,
    ) {
        // Vortex-style encoding-specific evaluation: a scalar predicate
        // on a dictionary is evaluated over its values, then gathered
        // through codes. Skip the temporary lookup when it is not smaller.
        let lookup = match &cells.storage {
            ColumnStorage::Dictionary { values, .. } if values.len() < cells.len() =>
                Some(values.iter().map(|&v| compare(v, value)).collect::<Vec<bool>>()),
            _ => None,
        };
        if let Some(flat) = cells.flat_values() {
            for (i, chunk) in flat.chunks(64).enumerate() {
                let mut bits = 0u64;
                for (j, &v) in chunk.iter().enumerate() {
                    bits |= u64::from(compare(v, value)) << j;
                }
                let valid = cells.validity_words().map_or(low_bits(chunk.len()), |words| words[i]);
                yes[i] = bits & valid;
                no[i] = !bits & valid;
            }
            return;
        }
        for i in 0..yes.len() {
            let base = i * 64;
            let n = (cells.len() - base).min(64);
            let valid = cells.validity_words().map_or(low_bits(n), |words| words[i]);
            let mut rows = valid;
            let mut bits = 0u64;
            while rows != 0 {
                let j = rows.trailing_zeros() as usize;
                rows &= rows - 1;
                let truth = match (&lookup, &cells.storage) {
                    (Some(table), ColumnStorage::Dictionary { codes, .. }) =>
                        table[usize::from(codes[base + j])],
                    _ => compare(cells.raw_value(base + j), value),
                };
                bits |= u64::from(truth) << j;
            }
            yes[i] = bits;
            no[i] = !bits & valid;
        }
    }

    pub(crate) fn combine(&self, rhs: &Self, conjunction: bool) -> Self {
        debug_assert_eq!(self.row_count, rhs.row_count);
        let yes = self.yes.iter().zip(rhs.yes.iter())
            .map(|(&a, &b)| if conjunction { a & b } else { a | b })
            .collect::<Vec<_>>().into_boxed_slice();
        let no = self.no.iter().zip(rhs.no.iter())
            .map(|(&a, &b)| if conjunction { a | b } else { a & b })
            .collect::<Vec<_>>().into_boxed_slice();
        Self { row_count: self.row_count, yes, no }
    }

    pub(crate) fn negate(&self) -> Self {
        Self { row_count: self.row_count, yes: self.no.clone(), no: self.yes.clone() }
    }

    pub(crate) fn from_boolean(column:&Column)->Self{
        Self::scan(Atom::Compare{column:0,op:Compare::Ne,value:Some(0)},column)
    }

    pub(crate) fn boolean_column(&self)->Column{
        let cells=(0..self.row_count).map(|row|match self.at(row).expect("live mask row"){
            Truth::True=>Some(1),Truth::False=>Some(0),Truth::Unknown=>None,
        }).collect();
        crate::representation::choose(cells)
    }

    fn bitmap_bytes(&self) -> usize {
        self.yes.len().saturating_mul(2 * std::mem::size_of::<u64>())
    }

    pub fn row_count(&self) -> usize { self.row_count }

    /// The selection mask for SQL WHERE: only TRUE survives.
    pub fn true_words(&self) -> &[u64] { &self.yes }

    pub fn false_words(&self) -> &[u64] { &self.no }

    pub fn true_count(&self) -> usize {
        self.yes.iter().map(|w| w.count_ones() as usize).sum()
    }

    pub fn false_count(&self) -> usize {
        self.no.iter().map(|w| w.count_ones() as usize).sum()
    }

    pub fn unknown_count(&self) -> usize {
        self.row_count - self.true_count() - self.false_count()
    }

    pub fn at(&self, row: usize) -> Option<Truth> {
        if row >= self.row_count { return None; }
        let bit = 1u64 << (row % 64);
        Some(if self.yes[row / 64] & bit != 0 { Truth::True }
            else if self.no[row / 64] & bit != 0 { Truth::False }
            else { Truth::Unknown })
    }
}

/// Limits on resident atomic cache entries and their bitmap payload.
/// Not an allocator/RSS bound: input data, map metadata, temporary results,
/// and Arc handles retained by callers are outside this accounting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CacheLimit {
    pub entries: usize,
    pub bitmap_bytes: usize,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CacheStats {
    pub hits: u64,
    pub misses: u64,
    pub entries: usize,
    pub bitmap_bytes: usize,
}

/// Immutable native integer vector. NULL validity is independent of the
/// contiguous value array. All-valid vectors need no validity allocation.
#[derive(Clone)]
pub struct Column {
    storage: ColumnStorage,
    len: usize,
    validity: Option<Validity>,
    range: Option<(i64, i64)>,
}

// Keep original Arrow validity allocations at arbitrary bit offsets.
// A normalized word view is initialized only when a word operator needs it.
#[derive(Clone)]
enum Validity{
    Native(Arc<[u64]>),
    #[cfg(all(feature="arrow",target_endian="little"))]
    Arrow(arrow_buffer::ScalarBuffer<u64>),
    #[cfg(feature="arrow")]
    ArrowBits{bits:arrow_buffer::NullBuffer,words:Arc<std::sync::OnceLock<Vec<u64>>>},
}
impl From<Vec<u64>> for Validity{
    fn from(v:Vec<u64>)->Self{Self::Native(v.into())}
}
impl std::ops::Deref for Validity{
    type Target=[u64];
    fn deref(&self)->&[u64]{
        match self{
            Self::Native(v)=>v.as_ref(),
            #[cfg(all(feature="arrow",target_endian="little"))]
            Self::Arrow(v)=>v.as_ref(),
            #[cfg(feature="arrow")]
            Self::ArrowBits{bits,words}=>words.get_or_init(||{
                let mut out=vec![0u64;word_count(bits.len())];
                for i in 0..bits.len(){if bits.is_valid(i){out[i/64]|=1u64<<(i%64);}}
                out
            }).as_slice(),
        }
    }
}
impl Validity{
    fn contains(&self,row:usize)->bool{
        #[cfg(feature="arrow")]
        if let Self::ArrowBits{bits,..}=self{return bits.is_valid(row);}
        self[row/64]&(1u64<<(row%64))!=0
    }
}
#[cfg(feature="arrow")]
fn retained_arrow_validity(n:&arrow_buffer::NullBuffer)->Validity{
    #[cfg(target_endian="little")]
    if let Some(v)=shared_arrow_validity(n){return v;}
    Validity::ArrowBits{bits:n.clone(),words:Arc::new(std::sync::OnceLock::new())}
}
#[cfg(all(feature="arrow",target_endian="little"))]
fn shared_arrow_validity(n:&arrow_buffer::NullBuffer)->Option<Validity>{
    let bits=n.inner();
    let len=bits.len();let offset=bits.offset();
    if len==0||len%64!=0||offset%64!=0{return None;}
    let buffer=bits.inner();
    let start=offset/8;let bytes=len/8;
    if start.checked_add(bytes)?>buffer.len()||
        !buffer.as_ptr().wrapping_add(start).cast::<u64>().is_aligned(){return None;}
    Some(Validity::Arrow(arrow_buffer::ScalarBuffer::new(buffer.clone(),start/8,len/64)))
}
#[derive(Clone)]
enum ColumnStorage {
    Flat { values: Arc<[i64]>, offset: usize },
    #[cfg(feature="arrow")]
    ArrowFlat(arrow_buffer::ScalarBuffer<i64>),
    #[cfg(feature="arrow")]
    ArrowNative(arrow_array::ArrayRef,crate::types::LogicalType),
    #[cfg(feature="arrow")]
    ArrowWide(arrow_array::ArrayRef,crate::types::LogicalType,u8),
    Constant(i64),
    Affine { base: i64, step: i64 },
    Quadratic { base:i64, first:i64, second:i64 },
    Dictionary { values: Arc<[i64]>, codes: Arc<[u16]> },
    Offset { source:Arc<Column>, delta:i64 },
    Binary { a:Arc<Column>, b:Arc<Column>, op:ViewOp },
}

/// Checked strict binary operators admitted as non-materializing views.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ViewOp { Add, Sub, Mul }
impl ViewOp {
    pub(crate) fn apply(self, x: i64, y: i64) -> Option<i64> {
        match self { Self::Add => x.checked_add(y), Self::Sub => x.checked_sub(y), Self::Mul => x.checked_mul(y) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding { Flat, Constant, Affine, Quadratic, Dictionary, Offset, Binary }

fn extend_range(range: Option<(i64, i64)>, value: i64) -> Option<(i64, i64)> {
    Some(match range {
        None => (value, value),
        Some((lo, hi)) => (lo.min(value), hi.max(value)),
    })
}

fn word_count(n: usize) -> usize { n / 64 + usize::from(n % 64 != 0) }

fn low_bits(n: usize) -> u64 {
    if n >= 64 { u64::MAX } else { (1u64 << n) - 1 }
}

fn interval_word(start: usize, end: usize, word_base: usize) -> u64 {
    let a = start.saturating_sub(word_base).min(64);
    let b = end.saturating_sub(word_base).min(64);
    low_bits(b) & !low_bits(a)
}

impl Column {
    pub fn from_values(values: Vec<i64>) -> Self {
        let len = values.len();
        let range = values.iter().copied().fold(None, extend_range);
        let storage = match range {
            Some((lo, hi)) if lo == hi => ColumnStorage::Constant(lo),
            _ => ColumnStorage::Flat { values: Arc::from(values), offset: 0 },
        };
        Self { storage, len, validity: None, range }
    }

    pub fn from_nullable(cells: Vec<Option<i64>>) -> Self {
        let len = cells.len();
        let mut values = Vec::with_capacity(len);
        let mut valid = vec![0u64; word_count(len)];
        let mut has_null = false;
        let mut range = None;
        for (i, cell) in cells.into_iter().enumerate() {
            match cell {
                Some(v) => { values.push(v); range = extend_range(range, v); valid[i / 64] |= 1u64 << (i % 64); }
                None => { values.push(0); has_null = true; }
            }
        }
        let storage = match range {
            None => ColumnStorage::Constant(0),
            Some((lo, hi)) if lo == hi => ColumnStorage::Constant(lo),
            _ => ColumnStorage::Flat { values: Arc::from(values), offset: 0 },
        };
        Self { storage, len, validity: if has_null { Some(Validity::from(valid)) } else { None }, range }
    }

    /// Retain the producer's immutable signed 64-bit values. The native
    /// validity bitmap is retained, with a lazy native word view.
    /// No Arrow handle or allocator is required by the default feature set.
    #[cfg(feature="arrow")]
    pub(crate) fn from_arrow_i64(values:arrow_buffer::ScalarBuffer<i64>,nulls:Option<&arrow_buffer::NullBuffer>)->Result<Self,PredicateError>{
        let len=values.len();
        if nulls.is_some_and(|n|n.len()!=len){return Err(PredicateError::ColumnLength);}
        let nulls=nulls.filter(|n|n.null_count()!=0);
        let validity=nulls.map(retained_arrow_validity);
        let mut range=None;
        for (i,&v) in values.iter().enumerate(){
            if nulls.map_or(true,|n|n.is_valid(i)){
                range=extend_range(range,v);
            }
        }
        let storage=match range{
            None=>ColumnStorage::Constant(0),
            Some((lo,hi)) if lo==hi=>ColumnStorage::Constant(lo),
            _=>ColumnStorage::ArrowFlat(values),
        };
        Ok(Self{storage,len,validity,range})
    }
    // Retain narrow, unsigned, packed boolean and IEEE producer arrays.
    // Interpret each value in the native ordered coordinate only when
    // consumed by an operator. No widened or transformed value vector.
    #[cfg(feature="arrow")]
    fn arrow_exact_micros(v:i64,unit:&arrow_schema::TimeUnit)->Option<i64>{
        use arrow_schema::TimeUnit::*;
        match unit{Second=>v.checked_mul(1_000_000),Millisecond=>v.checked_mul(1000),Microsecond=>Some(v),Nanosecond if v%1000==0=>Some(v/1000),Nanosecond=>None}
    }
    #[cfg(feature="arrow")]
    fn arrow_decimal_coefficient(a:&dyn arrow_array::Array,row:usize)->Option<i128>{
        use arrow_array::*;
        use arrow_schema::DataType as D;
        Some(match a.data_type(){
            D::Decimal32(..)=>i128::from(a.as_any().downcast_ref::<Decimal32Array>()?.value(row)),
            D::Decimal64(..)=>i128::from(a.as_any().downcast_ref::<Decimal64Array>()?.value(row)),
            D::Decimal128(..)=>a.as_any().downcast_ref::<Decimal128Array>()?.value(row),
            D::Decimal256(..)=>{
                let bytes=a.as_any().downcast_ref::<Decimal256Array>()?.value(row).to_le_bytes();
                let n=i128::from_le_bytes(bytes[..16].try_into().ok()?);
                if bytes[16..].iter().any(|&b|b!=if n<0{255}else{0}){return None;}
                n
            }
            _=>return None,
        })
    }
    #[cfg(feature="arrow")]
    fn arrow_coordinate(a:&dyn arrow_array::Array,t:crate::types::LogicalType,row:usize)->Option<i64>{
        use arrow_array::*;
        use crate::types::LogicalType as T;
        macro_rules! read{($a:ty)=>{a.as_any().downcast_ref::<$a>()?.value(row)};}
        Some(match (t,a.data_type()){
            (T::TinyInt,arrow_schema::DataType::Int8)=>i64::from(read!(Int8Array)),
            (T::SmallInt,arrow_schema::DataType::Int16)=>i64::from(read!(Int16Array)),
            (T::Integer,arrow_schema::DataType::Int32)=>i64::from(read!(Int32Array)),
            (T::UTinyInt,arrow_schema::DataType::UInt8)=>i64::from(read!(UInt8Array)),
            (T::USmallInt,arrow_schema::DataType::UInt16)=>i64::from(read!(UInt16Array)),
            (T::UInteger,arrow_schema::DataType::UInt32)=>i64::from(read!(UInt32Array)),
            (T::UBigInt,arrow_schema::DataType::UInt64)=>(read!(UInt64Array)^ (1u64<<63)) as i64,
            (T::Boolean,arrow_schema::DataType::Boolean)=>i64::from(u8::from(read!(BooleanArray))),
            (T::Date,arrow_schema::DataType::Date32)=>i64::from(read!(Date32Array)),
            (T::Date,arrow_schema::DataType::Date64)=>{let n=read!(Date64Array);if n%86_400_000!=0{return None;}i64::from(i32::try_from(n/86_400_000).ok()?)},
            (T::Float,arrow_schema::DataType::Float16)=>crate::numeric::float_key(read!(Float16Array).to_f32()),
            (T::Time,arrow_schema::DataType::Time32(arrow_schema::TimeUnit::Second))=>i64::from(read!(Time32SecondArray)).checked_mul(1_000_000)?,
            (T::Time,arrow_schema::DataType::Time32(arrow_schema::TimeUnit::Millisecond))=>i64::from(read!(Time32MillisecondArray)).checked_mul(1000)?,
            (T::Time,arrow_schema::DataType::Time64(arrow_schema::TimeUnit::Nanosecond))=>Self::arrow_exact_micros(read!(Time64NanosecondArray),&arrow_schema::TimeUnit::Nanosecond)?,
            (T::TimestampTz,arrow_schema::DataType::Timestamp(unit,Some(_)))=>{
                let n=match unit{arrow_schema::TimeUnit::Second=>read!(TimestampSecondArray),arrow_schema::TimeUnit::Millisecond=>read!(TimestampMillisecondArray),arrow_schema::TimeUnit::Microsecond=>read!(TimestampMicrosecondArray),arrow_schema::TimeUnit::Nanosecond=>read!(TimestampNanosecondArray)};
                Self::arrow_exact_micros(n,unit)?
            },
            (T::Float,arrow_schema::DataType::Float32)=>crate::numeric::float_key(read!(Float32Array)),
            (T::Double,arrow_schema::DataType::Float64)=>crate::numeric::double_key(read!(Float64Array)),
            (T::Decimal(d),arrow_schema::DataType::Decimal32(p,s)|arrow_schema::DataType::Decimal64(p,s)|arrow_schema::DataType::Decimal128(p,s)|arrow_schema::DataType::Decimal256(p,s)) if !t.is_wide()&&d.width()==*p&&i8::try_from(d.scale()).ok()==Some(*s)=>{
                let n=Self::arrow_decimal_coefficient(a,row)?;
                crate::numeric::Decimal::from_scaled(d,n).ok()?;
                i64::try_from(n).ok()?
            },
            _=>return None,
        })
    }
    #[cfg(feature="arrow")]
    pub(crate) fn from_arrow_native(a:arrow_array::ArrayRef,t:crate::types::LogicalType)->Result<Option<Self>,PredicateError>{
        use crate::types::LogicalType as T;
        use arrow_schema::DataType as D;
        let supported=match (t,a.data_type()){
            (T::TinyInt,D::Int8)|(T::SmallInt,D::Int16)|(T::Integer,D::Int32)|
            (T::UTinyInt,D::UInt8)|(T::USmallInt,D::UInt16)|(T::UInteger,D::UInt32)|
            (T::UBigInt,D::UInt64)|(T::Boolean,D::Boolean)|(T::Date,D::Date32|D::Date64)|
            (T::Float,D::Float16|D::Float32)|(T::Double,D::Float64)|
            (T::Time,D::Time32(arrow_schema::TimeUnit::Second|arrow_schema::TimeUnit::Millisecond)|D::Time64(arrow_schema::TimeUnit::Nanosecond))|
            (T::TimestampTz,D::Timestamp(_,Some(_)))=>true,
            (T::Decimal(d),D::Decimal32(p,s)|D::Decimal64(p,s)|D::Decimal128(p,s)|D::Decimal256(p,s))=>!t.is_wide()&&d.width()==*p&&i8::try_from(d.scale()).ok()==Some(*s),
            _=>false,
        };
        if !supported{return Ok(None);}
        let len=a.len();let nulls=a.nulls().filter(|n|n.null_count()!=0);
        let validity=nulls.map(retained_arrow_validity);
        let mut range=None;
        for row in 0..len{
            if a.is_null(row){continue;}
            let v=Self::arrow_coordinate(a.as_ref(),t,row).ok_or(PredicateError::SchemaWidth)?;
            range=extend_range(range,v);
        }
        if !t.accepts(range)||t==T::Time&&range.is_some_and(|(_,hi)|hi>=crate::temporal::MICROS_PER_DAY){return Err(PredicateError::ArithmeticOverflow);}
        let storage=match range{
            None=>ColumnStorage::Constant(0),
            Some((lo,hi)) if lo==hi=>ColumnStorage::Constant(lo),
            _=>ColumnStorage::ArrowNative(a,t),
        };
        Ok(Some(Self{storage,len,validity,range}))
    }
    #[cfg(feature="arrow")]
    pub(crate) fn arrow_native(&self,t:crate::types::LogicalType)->Option<arrow_array::ArrayRef>{
        match &self.storage{
            ColumnStorage::ArrowNative(a,ty) if *ty==t=>Some(a.clone()),
            _=>None,
        }
    }
    // Wide logical values occupy two ordered native lanes, but both
    // lanes can retain the same immutable Arrow allocation. Every
    // non-NULL input is validated before either lane is admitted.
    #[cfg(feature="arrow")]
    fn arrow_wide_pair(a:&dyn arrow_array::Array,t:crate::types::LogicalType,row:usize)->Option<(i64,i64)>{
        use arrow_array::*;
        use arrow_schema::{DataType as D,TimeUnit,IntervalUnit};
        use crate::types::LogicalType as T;
        use crate::wide::{self,Integer};
        macro_rules! read{($a:ty)=>{a.as_any().downcast_ref::<$a>()?.value(row)};}
        match (t,a.data_type()){
            (T::Decimal(d),D::Decimal32(..)|D::Decimal64(..)|D::Decimal128(..)|D::Decimal256(..))=>{
                let n=Self::arrow_decimal_coefficient(a,row)?;
                crate::numeric::Decimal::from_scaled(d,n).ok()?;
                wide::split(T::HugeInt,Integer::Signed(n))
            }
            (T::HugeInt,D::Decimal256(39,0))=>wide::split(t,Integer::Signed(Self::arrow_decimal_coefficient(a,row)?)),
            (T::UHugeInt,D::Decimal256(39,0))=>{
                let bytes=read!(Decimal256Array).to_le_bytes();
                if bytes[16..].iter().any(|&b|b!=0){return None;}
                wide::split(t,Integer::Unsigned(u128::from_le_bytes(bytes[..16].try_into().ok()?)))
            }
            (T::Uuid,D::FixedSizeBinary(16))=>wide::split(t,Integer::Unsigned(u128::from_be_bytes(read!(FixedSizeBinaryArray).try_into().ok()?))),
            (T::Interval,D::Interval(unit))=>{
                use crate::temporal::Interval as I;
                let n=match unit{
                    IntervalUnit::YearMonth=>I{months:read!(IntervalYearMonthArray),days:0,micros:0},
                    IntervalUnit::DayTime=>{let v=read!(IntervalDayTimeArray);I{months:0,days:v.days,micros:i64::from(v.milliseconds)*1000}},
                    IntervalUnit::MonthDayNano=>{let v=read!(IntervalMonthDayNanoArray);I{months:v.months,days:v.days,micros:Self::arrow_exact_micros(v.nanoseconds,&TimeUnit::Nanosecond)?}},
                };
                Some(n.lanes())
            }
            (T::Interval,D::Duration(unit))=>{
                let v=match unit{TimeUnit::Second=>read!(DurationSecondArray),TimeUnit::Millisecond=>read!(DurationMillisecondArray),TimeUnit::Microsecond=>read!(DurationMicrosecondArray),TimeUnit::Nanosecond=>read!(DurationNanosecondArray)};
                Some((0,Self::arrow_exact_micros(v,unit)?))
            }
            _=>None,
        }
    }
    #[cfg(feature="arrow")]
    pub(crate) fn from_arrow_wide(a:arrow_array::ArrayRef,t:crate::types::LogicalType)->Result<Option<[Self;2]>,PredicateError>{
        use arrow_schema::DataType as D;
        use crate::types::LogicalType as T;
        let supported=match (t,a.data_type()){
            (T::Decimal(d),D::Decimal32(p,s)|D::Decimal64(p,s)|D::Decimal128(p,s)|D::Decimal256(p,s))=>t.is_wide()&&d.width()==*p&&i8::try_from(d.scale()).ok()==Some(*s),
            (T::HugeInt|T::UHugeInt,D::Decimal256(39,0))|(T::Uuid,D::FixedSizeBinary(16))|
            (T::Interval,D::Interval(_)|D::Duration(_))=>true,
            _=>false,
        };
        if !supported{return Ok(None);}
        let len=a.len();
        let validity=a.nulls().filter(|n|n.null_count()!=0).map(retained_arrow_validity);
        let mut high=None;let mut low=None;
        for row in 0..len{
            if a.is_null(row){continue;}
            let (h,l)=Self::arrow_wide_pair(a.as_ref(),t,row).ok_or(PredicateError::ArithmeticOverflow)?;
            high=extend_range(high,h);low=extend_range(low,l);
        }
        // Keep both source descriptors even when one lane is constant,
        // so an exact roundtrip can reuse the original wide array.
        Ok(Some([
            Self{storage:ColumnStorage::ArrowWide(a.clone(),t,0),len,validity:validity.clone(),range:high},
            Self{storage:ColumnStorage::ArrowWide(a,t,1),len,validity,range:low},
        ]))
    }
    #[cfg(feature="arrow")]
    pub(crate) fn shared_arrow_wide(&self,other:&Self,t:crate::types::LogicalType)->Option<arrow_array::ArrayRef>{
        match (&self.storage,&other.storage){
            (ColumnStorage::ArrowWide(a,x,0),ColumnStorage::ArrowWide(b,y,1)) if *x==t&&*y==t&&Arc::ptr_eq(a,b)=>Some(a.clone()),
            _=>None,
        }
    }
    /// Construct a constant vector without allocating its logical values.
    pub fn constant(value: Option<i64>, len: usize) -> Self {
        Self {
            storage: ColumnStorage::Constant(value.unwrap_or(0)),
            len,
            validity: if value.is_none() && len != 0 {
                Some(Validity::from(vec![0u64; word_count(len)]))
            } else { None },
            range: if len == 0 { None } else { value.map(|v| (v, v)) },
        }
    }

    /// All-valid, exact signed sequence. Endpoint admission proves every
    /// intermediate value fits i64 by monotonicity. No sequence expansion.
    pub fn affine(base: i64, step: i64, len: usize) -> Result<Self, PredicateError> {
        if len <= 1 || step == 0 { return Ok(Self::constant(Some(base), len)); }
        let i = i128::try_from(len - 1).map_err(|_| PredicateError::SequenceOverflow)?;
        let last = (step as i128).checked_mul(i)
            .and_then(|d| (base as i128).checked_add(d))
            .and_then(|v| i64::try_from(v).ok())
            .ok_or(PredicateError::SequenceOverflow)?;
        Ok(Self {
            storage: ColumnStorage::Affine { base, step },
            len,
            validity: None,
            range: Some((base.min(last), base.max(last))),
        })
    }

    /// Newton finite differences, certified over a bounded native block.
    /// Monotone first differences imply extrema at endpoints or turning point.
    pub fn quadratic(base:i64,first:i64,second:i64,len:usize)->Result<Self,PredicateError>{
        if len>crate::query::BLOCK_ROWS{return Err(PredicateError::ColumnLength);}
        if len<=2 || second==0{return Self::affine(base,first,len);}
        let value=|i:usize|{
            let i=i as i128;
            base as i128+first as i128*i+second as i128*i*(i-1)/2
        };
        let mut low=value(0).min(value(len-1));
        let mut high=value(0).max(value(len-1));
        let (mut l,mut r)=(0,len-1);
        while l<r {
            let m=l+(r-l)/2;
            let delta=first as i128+second as i128*m as i128;
            let crossed=if second>0{delta>=0}else{delta<=0};
            if crossed{r=m;}else{l=m+1;}
        }
        let turning=value(l);
        low=low.min(turning);high=high.max(turning);
        let lo=i64::try_from(low).map_err(|_|PredicateError::SequenceOverflow)?;
        let hi=i64::try_from(high).map_err(|_|PredicateError::SequenceOverflow)?;
        Ok(Self{storage:ColumnStorage::Quadratic{base,first,second},len,
            validity:None,range:Some((lo,hi))})
    }

    /// Adopt caller-provided u16 codes. NULL positions have no semantic code.
    /// No implicit dictionary discovery or performance-optimality claim.
    pub fn dictionary(values: Vec<i64>, codes: Vec<Option<u16>>) -> Result<Self, PredicateError> {
        let len = codes.len();
        let mut packed = Vec::with_capacity(len);
        let mut valid = vec![0u64; word_count(len)];
        let mut has_null = false;
        let mut range = None;
        for (i, code) in codes.into_iter().enumerate() {
            match code {
                Some(code) => {
                    let v = *values.get(usize::from(code)).ok_or(PredicateError::InvalidDictionaryCode)?;
                    range = extend_range(range, v);
                    packed.push(code);
                    valid[i / 64] |= 1u64 << (i % 64);
                }
                None => { packed.push(0); has_null = true; }
            }
        }
        let storage = match range {
            None => ColumnStorage::Constant(0),
            Some((lo, hi)) if lo == hi => ColumnStorage::Constant(lo),
            _ => ColumnStorage::Dictionary { values: Arc::from(values), codes: Arc::from(packed) },
        };
        Ok(Self { storage, len, validity: if has_null { Some(Validity::from(valid)) } else { None }, range })
    }

    /// Strict offset over an immutable logical column. Exact extrema
    /// certify every non-NULL addition, without scanning or allocating
    /// the target values. Validity and source buffers are shared.
    pub(crate) fn offset_view(source:&Self,delta:i64)->Result<Self,PredicateError>{
        let range=match source.range{
            None=>None,
            Some((lo,hi))=>Some((
                lo.checked_add(delta).ok_or(PredicateError::ArithmeticOverflow)?,
                hi.checked_add(delta).ok_or(PredicateError::ArithmeticOverflow)?)),
        };
        // Do not infer a different physical affine encoding here:
        // the residual descriptor was admitted for a flat/dictionary
        // target, and its persisted synopsis does not assert a stride.
        Ok(Self{storage:ColumnStorage::Offset{source:Arc::new(source.clone()),delta},
            len:source.len,validity:source.validity.clone(),range})
    }

    /// Strict checked binary view over two immutable logical columns of equal
    /// length. One streaming pass certifies that no jointly valid row
    /// overflows and records the exact extrema; no target vector is built.
    /// Validity is the intersection of the source masks (one bit per row).
    pub(crate) fn binary_view(a:&Self,b:&Self,op:ViewOp)->Result<Self,PredicateError>{
        if a.len!=b.len{return Err(PredicateError::ColumnLength);}
        let validity:Option<Validity>=match (&a.validity,&b.validity){
            (None,None)=>None,
            (Some(w),None)|(None,Some(w))=>Some(w.clone()),
            (Some(x),Some(y))=>Some(x.iter().zip(y.iter()).map(|(&p,&q)|p&q).collect::<Vec<_>>().into()),
        };
        let mut range=None;
        for row in 0..a.len{
            if let (Some(x),Some(y))=(a.get(row),b.get(row)){
                let v=op.apply(x,y).ok_or(PredicateError::ArithmeticOverflow)?;
                range=extend_range(range,v);
            }
        }
        Ok(Self{storage:ColumnStorage::Binary{a:Arc::new(a.clone()),b:Arc::new(b.clone()),op},
            len:a.len,validity,range})
    }
    pub(crate) fn binary_parts(&self)->Option<(&Self,&Self,ViewOp)>{
        match &self.storage{ColumnStorage::Binary{a,b,op}=>Some((a.as_ref(),b.as_ref(),*op)),_=>None}
    }
    pub(crate) fn offset_parts(&self)->Option<(&Self,i64)>{
        match &self.storage{ColumnStorage::Offset{source,delta}=>Some((source.as_ref(),*delta)),_=>None}
    }
    /// Value of an all-valid constant column, usable as a coefficient.
    pub(crate) fn constant_value(&self)->Option<i64>{
        match (&self.storage,&self.validity){(ColumnStorage::Constant(v),None)=>Some(*v),_=>None}
    }
    /// Identity of the immutable physical source: equal keys imply equal
    /// logical columns (shared buffers or equal parameters, same validity).
    pub(crate) fn leaf_key(&self)->[u64;6]{
        let vk=self.validity.as_ref().map_or(0,|v|v.as_ptr() as u64);
        match &self.storage{
            ColumnStorage::Flat{values,offset}=>[1,values.as_ptr() as u64+8*(*offset as u64),self.len as u64,vk,0,0],
            #[cfg(feature="arrow")]
            ColumnStorage::ArrowFlat(values)=>[1,values.as_ptr() as u64,self.len as u64,vk,0,0],
            #[cfg(feature="arrow")]
            ColumnStorage::ArrowNative(a,t)=>[6,Arc::as_ptr(a) as *const () as u64,self.len as u64,vk,u64::from(t.tag()),0],
            #[cfg(feature="arrow")]
            ColumnStorage::ArrowWide(a,t,l)=>[7,Arc::as_ptr(a) as *const () as u64,self.len as u64,vk,u64::from(t.tag()),u64::from(*l)],
            ColumnStorage::Dictionary{values,codes}=>[2,values.as_ptr() as u64,codes.as_ptr() as u64,vk,self.len as u64,0],
            ColumnStorage::Constant(v)=>[3,*v as u64,self.len as u64,vk,0,0],
            ColumnStorage::Affine{base,step}=>[4,*base as u64,*step as u64,self.len as u64,vk,0],
            ColumnStorage::Quadratic{base,first,second}=>[5,*base as u64,*first as u64,*second as u64,self.len as u64,vk],
            _=>[0,self as *const Self as u64,self.len as u64,vk,0,0],
        }
    }

    /// Compose offsets in a wider integer coordinate. The private
    /// constructor is only used for bounded acyclic disk descriptors.
    pub(crate) fn offset_root(&self)->Option<(&Self,i128)>{
        let ColumnStorage::Offset{..}=&self.storage else{return None;};
        let mut current=self;
        let mut total=0i128;
        while let ColumnStorage::Offset{source,delta}=&current.storage{
            total=total.checked_add(*delta as i128)?;
            current=source.as_ref();
        }
        Some((current,total))
    }

    pub fn encoding(&self) -> Encoding {
        match &self.storage {
            ColumnStorage::Flat { .. } => Encoding::Flat,
            #[cfg(feature="arrow")]
            ColumnStorage::ArrowFlat(_) => Encoding::Flat,
            #[cfg(feature="arrow")]
            ColumnStorage::ArrowNative(..)|ColumnStorage::ArrowWide(..)=>Encoding::Flat,
            ColumnStorage::Constant(_) => Encoding::Constant,
            ColumnStorage::Affine { .. } => Encoding::Affine,
            ColumnStorage::Quadratic { .. } => Encoding::Quadratic,
            ColumnStorage::Dictionary { .. } => Encoding::Dictionary,
            ColumnStorage::Offset { .. } => Encoding::Offset,
            ColumnStorage::Binary { .. } => Encoding::Binary,
        }
    }
    pub fn range(&self) -> Option<(i64, i64)> { self.range }
    pub fn len(&self) -> usize { self.len }
    pub fn is_empty(&self) -> bool { self.len == 0 }
    /// Borrow flat storage only. Compressed vectors are never expanded here.
    pub fn flat_values(&self) -> Option<&[i64]> {
        match &self.storage {
            ColumnStorage::Flat { values, offset } => Some(&values[*offset..*offset + self.len]),
            #[cfg(feature="arrow")]
            ColumnStorage::ArrowFlat(values)=>Some(values.as_ref()),
            _ => None,
        }
    }
    pub fn affine_parameters(&self) -> Option<(i64, i64)> {
        match &self.storage {
            ColumnStorage::Affine { base, step } => Some((*base, *step)),
            _ => None,
        }
    }
    pub fn quadratic_parameters(&self)->Option<(i64,i64,i64)>{
        match &self.storage{
            ColumnStorage::Quadratic{base,first,second}=>Some((*base,*first,*second)),
            _=>None,
        }
    }

    /// Borrow validated dictionary storage for encoding-aware operators.
    /// A code at a NULL position is not semantically valid.
    pub(crate) fn dictionary_parts(&self) -> Option<(&[i64], &[u16])> {
        match &self.storage {
            ColumnStorage::Dictionary { values, codes } => Some((values.as_ref(), codes.as_ref())),
            _ => None,
        }
    }

    /// Explicit materialization boundary for callers needing logical values.
    pub fn materialize(&self) -> Vec<Option<i64>> {
        (0..self.len).map(|row| self.get(row)).collect()
    }
    pub fn validity_words(&self) -> Option<&[u64]> { self.validity.as_deref() }
    #[cfg(feature="arrow")]
    pub(crate) fn original_arrow_nulls(&self)->Option<arrow_buffer::NullBuffer>{
        match self.validity.as_ref()?{
            Validity::ArrowBits{bits,..}=>Some(bits.clone()),
            #[cfg(target_endian="little")]
            Validity::Arrow(words)=>Some(arrow_buffer::NullBuffer::new(
                arrow_buffer::BooleanBuffer::new(words.inner().clone(),0,self.len))),
            _=>None,
        }
    }
    #[cfg(feature="arrow")]
    pub(crate) fn has_nulls(&self)->bool{self.validity.is_some()}

    /// Sufficient (not necessary) certificate of identical native encoding
    /// inputs. Shared immutable allocations, exact scalar parameters and
    /// matching validity representations suffice; no row materialization.
    pub(crate) fn same_immutable_encoding(&self,other:&Self)->bool{
        if self.len!=other.len||self.range!=other.range{return false;}
        match (&self.validity,&other.validity){
            (None,None)=>{},
            (Some(a),Some(b)) if a.as_ptr()==b.as_ptr()=>{},
            _=>return false,
        }
        use ColumnStorage::*;
        match (&self.storage,&other.storage){
            (Flat{values:a,offset:x},Flat{values:b,offset:y})=>x==y&&Arc::ptr_eq(a,b),
            #[cfg(feature="arrow")]
            (ArrowFlat(a),ArrowFlat(b))=>a.as_ptr()==b.as_ptr(),
            #[cfg(feature="arrow")]
            (ArrowNative(a,t),ArrowNative(b,u))=>t==u&&Arc::ptr_eq(a,b),
            #[cfg(feature="arrow")]
            (ArrowWide(a,t,l),ArrowWide(b,u,m))=>t==u&&l==m&&Arc::ptr_eq(a,b),
            (Constant(a),Constant(b))=>a==b,
            (Affine{base:a,step:x},Affine{base:b,step:y})=>a==b&&x==y,
            (Quadratic{base:a,first:x,second:y},Quadratic{base:b,first:u,second:v})=>a==b&&x==u&&y==v,
            (Dictionary{values:a,codes:x},Dictionary{values:b,codes:y})=>Arc::ptr_eq(a,b)&&Arc::ptr_eq(x,y),
            (Offset{source:a,delta:x},Offset{source:b,delta:y})=>x==y&&Arc::ptr_eq(a,b),
            (Binary{a,b,op},Binary{a:x,b:y,op:z})=>op==z&&Arc::ptr_eq(a,x)&&Arc::ptr_eq(b,y),
            _=>false,
        }
    }


    fn raw_value(&self, row: usize) -> i64 {
        match &self.storage {
            ColumnStorage::Flat { values, offset } => values[*offset + row],
            #[cfg(feature="arrow")]
            ColumnStorage::ArrowFlat(values)=>values[row],
            #[cfg(feature="arrow")]
            ColumnStorage::ArrowNative(a,t)=>Self::arrow_coordinate(a.as_ref(),*t,row).expect("validated Arrow coordinate"),
            #[cfg(feature="arrow")]
            ColumnStorage::ArrowWide(a,t,l)=>{let pair=Self::arrow_wide_pair(a.as_ref(),*t,row).expect("validated Arrow wide coordinate");if *l==0{pair.0}else{pair.1}},
            ColumnStorage::Constant(value) => *value,
            ColumnStorage::Affine { base, step } => {
                // Constructor proves endpoint and intermediate bounds.
                (*base as i128 + *step as i128 * row as i128) as i64
            }
            ColumnStorage::Quadratic{base,first,second}=>{
                let i=row as i128;
                (*base as i128+*first as i128*i+*second as i128*i*(i-1)/2) as i64
            }
            ColumnStorage::Dictionary { values, codes } => values[usize::from(codes[row])],
            ColumnStorage::Offset{source,delta}=>source.get(row).map_or(0,|v|
                v.checked_add(*delta).expect("certified offset")),
            ColumnStorage::Binary{a,b,op}=>match (a.get(row),b.get(row)){
                (Some(x),Some(y))=>op.apply(x,y).expect("certified binary view"),
                _=>0,
            },
        }
    }
    pub fn get(&self, row: usize) -> Option<i64> {
        if row >= self.len { return None; }
        if let Some(valid) = &self.validity {
            if !valid.contains(row) { return None; }
        }
        Some(self.raw_value(row))
    }

    /// Evaluate a strict, checked integer operator over equal-length vectors.
    /// Unreferenced dictionary entries and NULL payloads are never evaluated.
    pub fn arithmetic(&self, rhs: &Self, op: crate::expression::Arithmetic) -> Result<Self, PredicateError> {
        use crate::expression::Arithmetic;
        if self.len != rhs.len { return Err(PredicateError::ColumnLength); }
        if self.len == 0 || self.range.is_none() || rhs.range.is_none() {
            return Ok(Self::constant(None, self.len));
        }
        // Only all-valid constant vectors are scalar operands. Nullable
        // constants must retain the intersection of input validity masks.
        let scalar = |c: &Self| match (&c.storage, &c.validity) {
            (ColumnStorage::Constant(v), None) => Some(*v),
            _ => None,
        };
        if let (Some(a), Some(b)) = (scalar(self), scalar(rhs)) {
            return Ok(Self::constant(Some(op.apply(a,b)?), self.len));
        }
        let linear = |c: &Self| c.affine_parameters().or_else(|| scalar(c).map(|v| (v,0)));
        if let (Some((a,b)), Some((c,d))) = (linear(self), linear(rhs)) {
            let slope = match op {
                Arithmetic::Add => (b as i128).checked_add(d as i128),
                Arithmetic::Subtract => (b as i128).checked_sub(d as i128),
                Arithmetic::Multiply if b == 0 => (a as i128).checked_mul(d as i128),
                Arithmetic::Multiply if d == 0 => (b as i128).checked_mul(c as i128),
                _ => None,
            };
            if let Some(slope) = slope.and_then(|v| i64::try_from(v).ok()) {
                // Both inputs are all-valid; the first result is observable.
                let first = op.apply(a,c)?;
                if let Ok(result) = Self::affine(first, slope, self.len) {
                    return Ok(result);
                }
            }
        }
        // Product of affine sequences in Newton coordinates.
        if op==Arithmetic::Multiply {
            if let (Some((a,b)),Some((c,d)))=(self.affine_parameters(),rhs.affine_parameters()){
                let first=(a as i128*d as i128).checked_add(b as i128*c as i128)
                    .and_then(|v|v.checked_add(b as i128*d as i128))
                    .and_then(|v|i64::try_from(v).ok());
                let second=(b as i128*d as i128).checked_mul(2)
                    .and_then(|v|i64::try_from(v).ok());
                if let (Some(first),Some(second),Some(base))=(first,second,a.checked_mul(c)){
                    if let Ok(result)=Self::quadratic(base,first,second,self.len){return Ok(result);}
                }
            }
        }
        if let Some(value) = scalar(rhs) {
            if let Some(result) = self.map_dictionary_scalar(value, op, false)? { return Ok(result); }
        }
        if let Some(value) = scalar(self) {
            if let Some(result) = rhs.map_dictionary_scalar(value, op, true)? { return Ok(result); }
        }
        // Dispatch outside the fallback loop, as in typed binary executors.
        match op {
            Arithmetic::Add => self.zip_checked(rhs, i64::checked_add),
            Arithmetic::Subtract => self.zip_checked(rhs, i64::checked_sub),
            Arithmetic::Multiply => self.zip_checked(rhs, i64::checked_mul),
        }
    }

    fn zip_checked<F: Fn(i64,i64)->Option<i64>>(&self, rhs: &Self, f: F) -> Result<Self, PredicateError> {
        if self.validity.is_none() && rhs.validity.is_none() {
            if let (Some(a),Some(b)) = (self.flat_values(),rhs.flat_values()) {
                let values = a.iter().zip(b).map(|(&x,&y)| f(x,y).ok_or(PredicateError::ArithmeticOverflow))
                    .collect::<Result<Vec<_>,_>>()?;
                return Ok(Self::from_values(values));
            }
        }
        let mut out = Vec::with_capacity(self.len);
        for i in 0..self.len {
            out.push(match (self.get(i),rhs.get(i)) {
                (Some(a),Some(b)) => Some(f(a,b).ok_or(PredicateError::ArithmeticOverflow)?),
                _ => None,
            });
        }
        Ok(Self::from_nullable(out))
    }

    fn map_dictionary_scalar(&self, value: i64, op: crate::expression::Arithmetic, scalar_left: bool)
        -> Result<Option<Self>, PredicateError>
    {
        let ColumnStorage::Dictionary { values, codes } = &self.storage else { return Ok(None); };
        if values.len() >= self.len { return Ok(None); }
        let mut mapped = vec![None; values.len()];
        let mut range = None;
        for (i,&code) in codes.iter().enumerate() {
            if self.validity.as_ref().is_some_and(|v| v[i/64] & (1u64 << (i%64)) == 0) { continue; }
            let slot = usize::from(code);
            let result = match mapped[slot] {
                Some(v) => v,
                None => {
                    let v = if scalar_left { op.apply(value,values[slot])? } else { op.apply(values[slot],value)? };
                    mapped[slot] = Some(v);
                    v
                }
            };
            range = extend_range(range,result);
        }
        let storage = match range {
            None => ColumnStorage::Constant(0),
            Some((lo,hi)) if lo == hi => ColumnStorage::Constant(lo),
            _ => ColumnStorage::Dictionary {
                values: Arc::from(mapped.into_iter().map(|v| v.unwrap_or(0)).collect::<Vec<_>>()),
                codes: codes.clone(),
            }
        };
        Ok(Some(Self { storage, len:self.len, validity:self.validity.clone(), range }))
    }

    /// Gather logical rows, preserving order, repetitions, and NULLs.
    /// Existing flat and dictionary buffers are shared, never mutated.
    /// Dictionary-of-dictionary selections compose their codes directly.
    /// For an arithmetic index sequence, an affine input stays affine.
    pub fn take(&self, rows: &[usize]) -> Result<Self, PredicateError> {
        if rows.iter().any(|&row| row >= self.len) {
            return Err(PredicateError::InvalidRowIndex);
        }
        let len = rows.len();
        if len == 0 { return Ok(Self::constant(None, 0)); }

        // Compose affine maps when the selected index sequence is affine.
        // i128 handles subtraction of signed endpoints without i64 overflow.
        if let Some((_, step)) = self.affine_parameters() {
            let first = self.raw_value(rows[0]);
            if len == 1 { return Ok(Self::constant(Some(first), 1)); }
            let stride = rows[1] as i128 - rows[0] as i128;
            if rows.windows(2).all(|pair| pair[1] as i128 - pair[0] as i128 == stride) {
                if let Some(delta) = (step as i128).checked_mul(stride).and_then(|d| i64::try_from(d).ok()) {
                    if let Ok(result) = Self::affine(first, delta, len) { return Ok(result); }
                }
            }
        }

        // Rebase validity and derive exact extrema of the selected rows.
        // Metadata is recomputed for the new row universe; old predicate
        // cache entries are never transferred to the new block.
        let mut valid = vec![0u64; word_count(len)];
        let mut has_null = false;
        let mut range = None;
        for (i, &row) in rows.iter().enumerate() {
            if let Some(v) = self.get(row) {
                valid[i / 64] |= 1u64 << (i % 64);
                range = extend_range(range, v);
            } else { has_null = true; }
        }
        let validity = if has_null { Some(Validity::from(valid)) } else { None };
        #[cfg(feature="arrow")]
        let validity=if rows.windows(2).all(|w|w[0].checked_add(1)==Some(w[1])){
            self.original_arrow_nulls().map(|n|n.slice(rows[0],len))
                .filter(|n|n.null_count()!=0).map(|n|retained_arrow_validity(&n)).or(validity)
        }else{validity};
        let storage = match range {
            None => ColumnStorage::Constant(0),
            Some((lo, hi)) if lo == hi => ColumnStorage::Constant(lo),
            _ => match &self.storage {
                ColumnStorage::Flat { values, offset } => {
                    let contiguous = rows.windows(2).all(|w| w[0].checked_add(1) == Some(w[1]));
                    if contiguous {
                        ColumnStorage::Flat { values: Arc::clone(values), offset: *offset + rows[0] }
                    } else if rows.iter().all(|&row| u16::try_from(*offset + row).is_ok()) {
                        ColumnStorage::Dictionary {
                            values: Arc::clone(values),
                            codes: Arc::from(rows.iter().map(|&row| (*offset + row) as u16).collect::<Vec<_>>()),
                        }
                    } else {
                        // This dictionary layout has u16 codes. An index
                        // outside that range must not be truncated.
                        ColumnStorage::Flat {
                            values: Arc::from(rows.iter().map(|&row| self.get(row).unwrap_or(0)).collect::<Vec<_>>()),
                            offset: 0,
                        }
                    }
                }
                #[cfg(feature="arrow")]
                ColumnStorage::ArrowFlat(values)=>{
                    if rows.windows(2).all(|w|w[0].checked_add(1)==Some(w[1])){
                        ColumnStorage::ArrowFlat(values.slice(rows[0],len))
                    }else{
                        ColumnStorage::Flat{values:Arc::from(rows.iter().map(|&row|self.get(row).unwrap_or(0)).collect::<Vec<_>>()),offset:0}
                    }
                }
                #[cfg(feature="arrow")]
                ColumnStorage::ArrowNative(a,t)=>{
                    if rows.windows(2).all(|w|w[0].checked_add(1)==Some(w[1])){
                        ColumnStorage::ArrowNative(a.slice(rows[0],len),*t)
                    }else{
                        ColumnStorage::Flat{values:Arc::from(rows.iter().map(|&row|self.get(row).unwrap_or(0)).collect::<Vec<_>>()),offset:0}
                    }
                }
                #[cfg(feature="arrow")]
                ColumnStorage::ArrowWide(a,t,l)=>{
                    if rows.windows(2).all(|w|w[0].checked_add(1)==Some(w[1])){
                        ColumnStorage::ArrowWide(a.slice(rows[0],len),*t,*l)
                    }else{
                        ColumnStorage::Flat{values:Arc::from(rows.iter().map(|&row|self.get(row).unwrap_or(0)).collect::<Vec<_>>()),offset:0}
                    }
                }
                ColumnStorage::Dictionary { values, codes } => ColumnStorage::Dictionary {
                    values: Arc::clone(values),
                    codes: Arc::from(rows.iter().map(|&row| codes[row]).collect::<Vec<_>>()),
                },
                ColumnStorage::Offset{..} | ColumnStorage::Binary{..} => ColumnStorage::Flat {
                    values:Arc::from(rows.iter().map(|&row| self.get(row).unwrap_or(0)).collect::<Vec<_>>()),
                    offset:0,
                },
                ColumnStorage::Affine { .. } | ColumnStorage::Quadratic { .. } => ColumnStorage::Flat {
                    values: Arc::from(rows.iter().map(|&row| self.raw_value(row)).collect::<Vec<_>>()),
                    offset: 0,
                },
                ColumnStorage::Constant(_) => unreachable!("constant range already handled"),
            },
        };
        Ok(Self { storage, len, validity, range })
    }

    /// Take a half-open logical interval. The result shares flat backing
    /// storage and preserves admissible affine and constant encodings.
    pub fn slice(&self, start: usize, end: usize) -> Result<Self, PredicateError> {
        if start > end || end > self.len { return Err(PredicateError::InvalidRowIndex); }
        if start == end { return Ok(Self::constant(None, 0)); }
        if let Some((_, step)) = self.affine_parameters() {
            return Self::affine(self.raw_value(start), step, end - start);
        }
        if let Some((_,first,second))=self.quadratic_parameters(){
            if let Ok(delta)=i64::try_from(first as i128+second as i128*start as i128){
                if let Ok(result)=Self::quadratic(self.raw_value(start),delta,second,end-start){
                    return Ok(result);
                }
            }
        }
        if let ColumnStorage::Constant(value) = &self.storage {
            if self.validity.is_none() { return Ok(Self::constant(Some(*value), end - start)); }
            if self.range.is_none() { return Ok(Self::constant(None, end - start)); }
        }
        self.take(&(start..end).collect::<Vec<_>>())
    }

    /// Find a boundary in the increasing logical order without decoding.
    /// Descending sequences use reversed indices. Only admitted affine
    /// vectors call this helper; equality has at most one matching row.
    fn affine_boundary(&self, value: i64, upper: bool, descending: bool) -> usize {
        let (mut lo, mut hi) = (0, self.len);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let row = if descending { self.len - 1 - mid } else { mid };
            let v = self.raw_value(row);
            if v < value || (upper && v == value) { lo = mid + 1; }
            else { hi = mid; }
        }
        lo
    }

    fn affine_mask(&self, op: Compare, rhs: i64, yes: &mut [u64], no: &mut [u64]) -> bool {
        let Some((_, step)) = self.affine_parameters() else { return false; };
        let descending = step < 0;
        let l = self.affine_boundary(rhs, false, descending);
        let h = self.affine_boundary(rhs, true, descending);
        let (mut start, mut end, invert) = match op {
            Compare::Eq => (l, h, false),
            Compare::Ne => (l, h, true),
            Compare::Lt => (0, l, false),
            Compare::Le => (0, h, false),
            Compare::Gt => (h, self.len, false),
            Compare::Ge => (l, self.len, false),
        };
        if descending { (start, end) = (self.len - end, self.len - start); }
        for i in 0..yes.len() {
            let base = i * 64;
            let live = low_bits(self.len - base);
            let bits = interval_word(start, end, base);
            yes[i] = if invert { !bits & live } else { bits & live };
            no[i] = !yes[i] & live;
        }
        true
    }
}

/// Owns the exact immutable input row universe. The cache cannot be moved
/// to another block or populated by a caller. Build a new block when the
/// input rows or their snapshot visibility change.
/// No MVCC or cross-snapshot reuse is implemented.
pub struct PredicateBlock {
    row_count: usize,
    columns: Vec<Column>,
    limit: CacheLimit,
    cache: BTreeMap<Atom, Arc<TruthMask>>,
    fifo: VecDeque<Atom>,
    stats: CacheStats,
}

impl PredicateBlock {
    pub fn new(
        row_count: usize,
        columns: Vec<Vec<Option<i64>>>,
        limit: CacheLimit,
    ) -> Result<Self, PredicateError> {
        Self::from_columns(row_count, columns.into_iter().map(Column::from_nullable).collect(), limit)
    }

    pub fn from_columns(
        row_count: usize, columns: Vec<Column>, limit: CacheLimit,
    ) -> Result<Self, PredicateError> {
        if columns.iter().any(|column| column.len() != row_count) {
            return Err(PredicateError::ColumnLength);
        }
        Ok(Self {
            row_count, columns, limit,
            cache: BTreeMap::new(), fifo: VecDeque::new(),
            stats: CacheStats::default(),
        })
    }

    pub fn row_count(&self) -> usize { self.row_count }

    pub fn column_count(&self) -> usize { self.columns.len() }
    pub fn column(&self, index: usize) -> Option<&Column> { self.columns.get(index) }
    pub fn cache_stats(&self) -> CacheStats { self.stats }

    pub fn clear_cache(&mut self) {
        self.cache.clear();
        self.fifo.clear();
        self.stats.entries = 0;
        self.stats.bitmap_bytes = 0;
    }

    fn atom(&mut self, atom: Atom) -> Result<Arc<TruthMask>, PredicateError> {
        if let Some(result) = self.cache.get(&atom) {
            self.stats.hits = self.stats.hits.saturating_add(1);
            return Ok(Arc::clone(result));
        }
        let cells = self.columns.get(atom.column())
            .ok_or(PredicateError::MissingColumn(atom.column()))?;
        self.stats.misses = self.stats.misses.saturating_add(1);
        let result = Arc::new(TruthMask::scan(atom, cells));
        let bytes = result.bitmap_bytes();
        if self.limit.entries == 0 || bytes > self.limit.bitmap_bytes {
            return Ok(result);
        }
        while self.cache.len() >= self.limit.entries
            || self.stats.bitmap_bytes > self.limit.bitmap_bytes - bytes
        {
            // fifo and map are updated together, once per insertion/removal.
            let key = self.fifo.pop_front().expect("nonempty cache");
            let old = self.cache.remove(&key).expect("resident entry");
            self.stats.bitmap_bytes -= old.bitmap_bytes();
        }
        self.cache.insert(atom, Arc::clone(&result));
        self.fifo.push_back(atom);
        self.stats.bitmap_bytes += bytes;
        self.stats.entries = self.cache.len();
        Ok(result)
    }

    /// Evaluate a predicate tree from exact atomic masks. Cached atoms avoid
    /// reading their columns again. Composite masks are derived wordwise,
    /// not cached. This is safe only for the admitted total operations;
    /// arbitrary SQL expressions must not be lowered here without checks.
    pub fn evaluate(&mut self, predicate: &Predicate) -> Result<Arc<TruthMask>, PredicateError> {
        match predicate {
            Predicate::Atom(atom) => self.atom(*atom),
            Predicate::Membership{column,values}=>{
                if values.windows(2).any(|p|p[0]>=p[1]){return Err(PredicateError::InvalidRowIndex);}
                let c=self.column(*column).ok_or(PredicateError::MissingColumn(*column))?;
                Ok(Arc::new(TruthMask::membership(c,values)))
            }
            Predicate::And(a, b) | Predicate::Or(a, b) => {
                let left = self.evaluate(a)?;
                let right = self.evaluate(b)?;
                Ok(Arc::new(left.combine(&right, matches!(predicate, Predicate::And(..)))))
            }
            Predicate::Not(inner) => {
                let value = self.evaluate(inner)?;
                Ok(Arc::new(value.negate()))
            }
        }
    }
}

/// A bound, immutable, topologically ordered predicate IR. Its only
/// operations are total deterministic integer predicates and Kleene logic.
/// No block-dependent state or cache ownership is stored in this program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Instruction {
    Atom(Atom),
    Membership(usize,usize),
    And(usize, usize),
    Or(usize, usize),
    Not(usize),
}

/// Exact block statistics. The affine stride is present only for a
/// certified all-valid arithmetic sequence, and is always nonzero.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) struct ColumnSummary {
    pub range:Option<(i64,i64)>,
    pub has_null:bool,
    pub stride:Option<u64>,
    // None on V5 summaries: magnitude known, row orientation unknown.
    pub descending:Option<bool>,
}
impl ColumnSummary {
    pub(crate) fn from_column(c:&Column)->Self {
        let affine=c.affine_parameters().filter(|&(_,step)|step!=0);
        Self{range:c.range(),has_null:c.validity_words().is_some(),
            stride:affine.map(|(_,step)|step.unsigned_abs()),
            descending:affine.map(|(_,step)|step<0)}
    }
    // A legacy summary does not assert an orientation.
    pub(crate) fn agrees_with(self,mut decoded:Self)->bool {
        if self.descending.is_none(){decoded.descending=None;}
        self==decoded
    }
    fn membership(self,values:&[i64])->u8{
        let Some((lo,hi))=self.range else{return 4;};
        let a=values.partition_point(|&v|v<lo);
        let b=values.partition_point(|&v|v<=hi);
        let n=(b-a) as i128;
        (if self.has_null{4}else{0}) |
        (if n>0{1}else{0}) |
        (if n<(hi as i128-lo as i128+1){2}else{0})
    }
    fn possibilities(self,atom:Atom)->u8 {
        const T:u8=1;const F:u8=2;const U:u8=4;
        if matches!(atom,Atom::IsNull{..}){
            return (if self.has_null{T}else{0}) | (if self.range.is_some(){F}else{0});
        }
        let Atom::Compare{op,value:Some(v),..}=atom else{return U;};
        let unknown=if self.has_null{U}else{0};
        let Some((lo,hi))=self.range else{return U;};
        let member=v>=lo && v<=hi && self.stride.map_or(true,|s|
            (v as i128-lo as i128).rem_euclid(s as i128)==0);
        let (yes,no)=match op {
            Compare::Eq=>(member,lo!=hi||lo!=v),
            Compare::Ne=>(lo!=hi||lo!=v,member),
            Compare::Lt=>(lo<v,hi>=v),
            Compare::Le=>(lo<=v,hi>v),
            Compare::Gt=>(hi>v,lo<=v),
            Compare::Ge=>(hi>=v,lo<v),
        };
        unknown | if yes{T}else{0} | if no{F}else{0}
    }
}
/// Lift strong Kleene AND/OR to sets of possible row truth values.
/// Ignoring correlations can add possibilities, never remove them.
fn possible_binary(a:u8,b:u8,and:bool)->u8 {
    let mut out=0;
    for x in [1u8,2,4] {
        if a&x==0{continue;}
        for y in [1u8,2,4] {
            if b&y==0{continue;}
            out|=if and {
                if x==2||y==2{2}else if x==1&&y==1{1}else{4}
            }else{
                if x==1||y==1{1}else if x==2&&y==2{2}else{4}
            };
        }
    }
    out
}

/// Piecewise constant truth possibilities on a common row coordinate.
#[derive(Clone,Copy)]
enum RowTruth {
    Uniform(u8),
    Interval{start:usize,end:usize,inside:u8,outside:u8},
}
impl RowTruth {
    fn at(self,row:usize)->u8 {
        match self {
            Self::Uniform(x)=>x,
            Self::Interval{start,end,inside,outside}=>{
                if start<=row && row<end{inside}else{outside}
            }
        }
    }
    fn from_atom(summary:ColumnSummary,atom:Atom,rows:usize)->Self {
        let fallback=Self::Uniform(summary.possibilities(atom));
        let (Some((lo,hi)),Some(stride),Some(descending))=
            (summary.range,summary.stride,summary.descending) else{return fallback;};
        let Atom::Compare{op,value:Some(v),..}=atom else{return fallback;};
        if summary.has_null || stride==0 || rows==0 ||
            lo as i128+(stride as i128)*(rows as i128-1)!=hi as i128
        {return fallback;}
        // In the increasing value order, lower_bound is ceil(delta/d)
        // and upper_bound is floor(delta/d)+1. Euclidean division handles
        // values below the first term without signed rounding errors.
        let delta=v as i128-lo as i128;
        let d=stride as i128;
        let q=delta.div_euclid(d);
        let clamp=|i:i128|i.clamp(0,rows as i128) as usize;
        let l=clamp(q+if delta.rem_euclid(d)!=0{1}else{0});
        let h=clamp(q+1);
        let (mut start,mut end,invert)=match op {
            Compare::Eq=>(l,h,false),
            Compare::Ne=>(l,h,true),
            Compare::Lt=>(0,l,false),
            Compare::Le=>(0,h,false),
            Compare::Gt=>(h,rows,false),
            Compare::Ge=>(l,rows,false),
        };
        if descending{(start,end)=(rows-end,rows-start);}
        let (inside,outside)=if invert{(2,1)}else{(1,2)};
        if start==end{return Self::Uniform(outside);}
        if start==0 && end==rows{return Self::Uniform(inside);}
        Self::Interval{start,end,inside,outside}
    }
}
const MAX_SYNOPSIS_INSTRUCTIONS:usize=128;
const MAX_SYNOPSIS_CUTS:usize=64;

pub struct FilterProgram {
    width: usize,
    instructions: Vec<Instruction>,
    root: usize,
    sets:Vec<Arc<[i64]>>,
}

impl FilterProgram {
    /// Lower and bind once. Intern exact structural subexpressions, including
    /// commuted AND/OR and idempotence. Do not apply two-valued tautologies:
    /// p OR NOT p is UNKNOWN when p is UNKNOWN.
    pub fn compile(width: usize, predicate: &Predicate) -> Result<Self, PredicateError> {
        enum Task<'a> {
            Visit(&'a Predicate),
            And,
            Or,
            Not,
        }
        let mut tasks = vec![Task::Visit(predicate)];
        let mut values: Vec<usize> = Vec::new();
        let mut instructions = Vec::new();
        let mut intern = BTreeMap::<Instruction, usize>::new();
        let mut sets=Vec::<Arc<[i64]>>::new();
        let mut set_ids=BTreeMap::<Arc<[i64]>,usize>::new();
        while let Some(task) = tasks.pop() {
            let inst = match task {
                Task::Visit(Predicate::Atom(atom)) => {
                    if atom.column() >= width {
                        return Err(PredicateError::MissingColumn(atom.column()));
                    }
                    Instruction::Atom(*atom)
                }
                Task::Visit(Predicate::Membership{column,values})=>{
                    if *column>=width{return Err(PredicateError::MissingColumn(*column));}
                    if values.windows(2).any(|p|p[0]>=p[1]){return Err(PredicateError::InvalidRowIndex);}
                    let id=*set_ids.entry(values.clone()).or_insert_with(||{
                        let id=sets.len();sets.push(values.clone());id
                    });
                    Instruction::Membership(*column,id)
                }
                Task::Visit(Predicate::And(a, b)) => {
                    tasks.push(Task::And);
                    tasks.push(Task::Visit(b.as_ref()));
                    tasks.push(Task::Visit(a.as_ref()));
                    continue;
                }
                Task::Visit(Predicate::Or(a, b)) => {
                    tasks.push(Task::Or);
                    tasks.push(Task::Visit(b.as_ref()));
                    tasks.push(Task::Visit(a.as_ref()));
                    continue;
                }
                Task::Visit(Predicate::Not(a)) => {
                    tasks.push(Task::Not);
                    tasks.push(Task::Visit(a.as_ref()));
                    continue;
                }
                Task::And | Task::Or => {
                    let b = values.pop().expect("right operand");
                    let a = values.pop().expect("left operand");
                    if a == b {
                        values.push(a);
                        continue;
                    }
                    let (a, b) = (a.min(b), a.max(b));
                    let and = matches!(task, Task::And);
                    // Strong Kleene AND/OR form a distributive lattice.
                    // Absorption is valid even for UNKNOWN; excluded
                    // middle and contradiction are NOT Boolean constants.
                    let absorbs = |outer:usize, inner:usize| match (and,instructions[inner]) {
                        (true,Instruction::Or(x,y)) | (false,Instruction::And(x,y)) => outer==x || outer==y,
                        _=>false,
                    };
                    if absorbs(a,b) {values.push(a);continue;}
                    if absorbs(b,a) {values.push(b);continue;}
                    if and {Instruction::And(a,b)} else {Instruction::Or(a,b)}
                }
                Task::Not => {
                    let a=values.pop().expect("operand");
                    if let Instruction::Not(b)=instructions[a] {values.push(b);continue;}
                    Instruction::Not(a)
                },
            };
            let index = *intern.entry(inst).or_insert_with(|| {
                let index = instructions.len();
                instructions.push(inst);
                index
            });
            values.push(index);
        }
        let root = values.pop().expect("predicate root");
        // Remove all unreachable instructions before evaluating any atom.
        // Topological instruction order permits a single reverse walk.
        let mut live=vec![false;instructions.len()];
        live[root]=true;
        for i in (0..instructions.len()).rev() {
            if !live[i] {continue;}
            match instructions[i] {
                Instruction::And(a,b)|Instruction::Or(a,b)=>{live[a]=true;live[b]=true;}
                Instruction::Not(a)=>live[a]=true,
                Instruction::Atom(_)|Instruction::Membership(..)=>{}
            }
        }
        let mut map=vec![0usize;instructions.len()];
        let mut compact=Vec::new();
        for (i,inst) in instructions.into_iter().enumerate(){
            if !live[i] {continue;}
            map[i]=compact.len();
            compact.push(match inst{
                Instruction::And(a,b)=>Instruction::And(map[a],map[b]),
                Instruction::Or(a,b)=>Instruction::Or(map[a],map[b]),
                Instruction::Not(a)=>Instruction::Not(map[a]),
                Instruction::Atom(a)=>Instruction::Atom(a),
                Instruction::Membership(c,s)=>Instruction::Membership(c,s),
            });
        }
        Ok(Self { width, instructions:compact, root:map[root],sets })
    }

    /// A false result certifies that no row can satisfy WHERE.
    /// Missing metadata and unknown correlations remain conservative.
    pub(crate) fn may_match(&self,columns:&[ColumnSummary],rows:usize,scratch:&mut Vec<u8>)->bool {
        if columns.len()!=self.width{return true;}
        scratch.clear();
        for &inst in &self.instructions {
            let value=match inst {
                Instruction::Atom(atom)=>columns[atom.column()].possibilities(atom),
                Instruction::Membership(c,s)=>columns[c].membership(&self.sets[s]),
                Instruction::And(a,b)=>possible_binary(scratch[a],scratch[b],true),
                Instruction::Or(a,b)=>possible_binary(scratch[a],scratch[b],false),
                Instruction::Not(a)=>{
                    let x=scratch[a];((x&1)<<1)|((x&2)>>1)|(x&4)
                }
            };
            scratch.push(value);
        }
        if scratch[self.root]&1==0{return false;}
        self.correlated_may_match(columns,rows,scratch)
    }

    /// Intersect truth intervals on the shared physical row axis.
    /// On any half-open segment each oriented affine atom is constant;
    /// all other atoms remain conservative global possibilities.
    /// No row values or row-sized bitmaps are materialized here.
    fn correlated_may_match(&self,columns:&[ColumnSummary],rows:usize,
        scratch:&mut Vec<u8>)->bool
    {
        if rows==0 || self.instructions.len()>MAX_SYNOPSIS_INSTRUCTIONS{return true;}
        let mut atoms=Vec::with_capacity(self.instructions.len());
        let mut cuts=vec![0,rows];
        let mut varying=0;
        for &inst in &self.instructions {
            let atom=match inst {
                Instruction::Atom(a)=>RowTruth::from_atom(columns[a.column()],a,rows),
                Instruction::Membership(c,s)=>RowTruth::Uniform(columns[c].membership(&self.sets[s])),
                _=>RowTruth::Uniform(7),
            };
            if let RowTruth::Interval{start,end,..}=atom {
                varying+=1;
                cuts.push(start);cuts.push(end);
                if cuts.len()>MAX_SYNOPSIS_CUTS{return true;}
            }
            atoms.push(atom);
        }
        // One varying atom cannot improve the independent abstraction.
        if varying<2{return true;}
        cuts.sort_unstable();cuts.dedup();
        for segment in cuts.windows(2){
            let row=segment[0];
            scratch.clear();
            for (i,&inst) in self.instructions.iter().enumerate(){
                let value=match inst {
                    Instruction::Atom(_)|Instruction::Membership(..)=>atoms[i].at(row),
                    Instruction::And(a,b)=>possible_binary(scratch[a],scratch[b],true),
                    Instruction::Or(a,b)=>possible_binary(scratch[a],scratch[b],false),
                    Instruction::Not(a)=>{
                        let x=scratch[a];((x&1)<<1)|((x&2)>>1)|(x&4)
                    }
                };
                scratch.push(value);
            }
            if scratch[self.root]&1!=0{return true;}
        }
        false
    }

    pub fn instruction_count(&self) -> usize { self.instructions.len() }
    pub fn schema_width(&self) -> usize { self.width }

    /// Necessary closed integer bounds for root TRUE. OR/NOT do not
    /// contribute, and strict endpoints are adjusted without overflow.
    pub(crate) fn required_integer_bounds(&self)->BTreeMap<usize,(i64,i64)>{
        let mut out=BTreeMap::<usize,(i64,i64)>::new();
        let mut seen=vec![false;self.instructions.len()];let mut pending=vec![self.root];
        while let Some(id)=pending.pop(){
            if std::mem::replace(&mut seen[id],true){continue;}
            match self.instructions[id]{
                Instruction::And(a,b)=>{pending.push(a);pending.push(b);}
                Instruction::Atom(Atom::Compare{column,op,value:Some(value)})=>{
                    let bounds=match op{
                        Compare::Eq=>(value,value),
                        Compare::Ge=>(value,i64::MAX),
                        Compare::Le=>(i64::MIN,value),
                        Compare::Gt=>value.checked_add(1).map_or((1,0),|lo|(lo,i64::MAX)),
                        Compare::Lt=>value.checked_sub(1).map_or((1,0),|hi|(i64::MIN,hi)),
                        Compare::Ne=>continue,
                    };
                    let r=out.entry(column).or_insert((i64::MIN,i64::MAX));
                    r.0=r.0.max(bounds.0);r.1=r.1.min(bounds.1);
                }
                _=>{}
            }
        }
        out
    }

    /// Reusable exact program, interpreted per bitmap word rather than per
    /// tuple. Read each distinct atom once (the block cache may satisfy it).
    /// Intermediate composite expressions occupy two words each, not a
    /// complete bitmap per expression. Only the root mask is materialized.
    /// No native machine code generation is performed yet.
    pub fn evaluate(&self, block: &mut PredicateBlock) -> Result<Arc<TruthMask>, PredicateError> {
        if block.column_count() != self.width { return Err(PredicateError::SchemaWidth); }
        if let Instruction::Atom(atom) = self.instructions[self.root] {
            return block.atom(atom);
        }
        let mut atoms = Vec::with_capacity(self.instructions.len());
        for &inst in &self.instructions {
            atoms.push(match inst {
                Instruction::Atom(atom) => Some(block.atom(atom)?),
                Instruction::Membership(c,s)=>Some(Arc::new(TruthMask::membership(block.column(c).expect("bound column"),&self.sets[s]))),
                _ => None,
            });
        }
        let n = block.row_count();
        let words = n / 64 + (n % 64 != 0) as usize;
        let mut yes = vec![0u64; words].into_boxed_slice();
        let mut no = vec![0u64; words].into_boxed_slice();
        // The same topological DAG is lowered to pairs of native bit
        // vectors. A tile contains four words on AVX2. No row expansion
        // and no materialization of intermediate predicate bitmaps.
        #[cfg(feature = "explicit-simd")]
        let start = crate::simd::filter_masks(&self.instructions, self.root,
            &atoms, &mut yes, &mut no);
        #[cfg(not(feature = "explicit-simd"))]
        let start = 0;
        let mut registers = vec![(0u64, 0u64); if start==words {0}else{self.instructions.len()}];
        for word in start..words {
            for (i, &inst) in self.instructions.iter().enumerate() {
                let result = match inst {
                    Instruction::Atom(_)|Instruction::Membership(..) => {
                        let mask = atoms[i].as_ref().expect("bound atomic mask");
                        (mask.yes[word], mask.no[word])
                    }
                    Instruction::And(a, b) => {
                        let (at, af) = registers[a];
                        let (bt, bf) = registers[b];
                        (at & bt, af | bf)
                    }
                    Instruction::Or(a, b) => {
                        let (at, af) = registers[a];
                        let (bt, bf) = registers[b];
                        (at | bt, af & bf)
                    }
                    Instruction::Not(a) => {
                        let (t, f) = registers[a];
                        (f, t)
                    }
                };
                registers[i] = result;
            }
            (yes[word], no[word]) = registers[self.root];
        }
        Ok(Arc::new(TruthMask { row_count: n, yes, no }))
    }
}


#[cfg(test)]
mod native_mask_tests {
    use super::*;
    #[test]
    fn native_tiles_preserve_kleene_logic_and_partial_words() {
        let v = [Some(0),Some(1),None];
        for n in [0,1,63,64,255,256,257,511,512,513,2048] {
            let a=(0..n).map(|i|v[(i/3)%3]).collect();
            let b=(0..n).map(|i|v[i%3]).collect();
            let mut block=PredicateBlock::new(n,vec![a,b],
                CacheLimit{entries:8,bitmap_bytes:32768}).unwrap();
            let p=Predicate::Atom(Atom::Compare{column:0,op:Compare::Eq,value:Some(1)});
            let q=Predicate::Membership{column:1,values:vec![1i64].into()};
            let and=Predicate::And(Box::new(p.clone()),Box::new(q.clone()));
            let or=Predicate::Or(Box::new(p.clone()),Box::new(q.clone()));
            let not=Predicate::Not(Box::new(and.clone()));
            let mixed=Predicate::Or(Box::new(and.clone()),Box::new(Predicate::Not(Box::new(or.clone()))));
            for tree in [and,or,not,mixed] {
                let reference=block.evaluate(&tree).unwrap();
                let lowered=FilterProgram::compile(2,&tree).unwrap().evaluate(&mut block).unwrap();
                assert_eq!(reference.as_ref(),lowered.as_ref(),"length {n}");
                assert_eq!(lowered.true_count()+lowered.false_count()+lowered.unknown_count(),n);
            }
        }
    }
}
