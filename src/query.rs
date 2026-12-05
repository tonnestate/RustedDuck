//! First native, block-oriented execution layer. In-memory nullable i64
//! only; no SQL parser, transactions, JIT or persistence is implied.
//! The fast scan path never constructs sparse factors. Mathematical joins
//! lower only observable/linked coordinates into the existing factor engine.
use crate::predicate::{CacheLimit, Column, FilterProgram, Predicate, PredicateBlock, PredicateError, TruthMask};
use crate::{evaluate_projected, Error, Factor, Key, Var};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc,Mutex};

pub const BLOCK_ROWS: usize = 2048;

// The index is a bounded, derived exact tuple support. A block support
// belongs to its immutable physical lanes, never to a transaction ID or
// a mutable row ordinal. Rebuild only supports whose proofs have expired.
const MAX_INDEX_ROWS:usize=262_144;
const MAX_INDEX_CELLS:usize=1_048_576;
const MAX_INDEX_KEYS:usize=4;
const MAX_MEMOS:usize=2;
type IndexMemo=Arc<Mutex<Vec<Arc<BlockIndex>>>>;
type Tuple=Vec<i64>;
// Physical supports are serialized inside the checksummed catalog
// manifest. No sidecar database or independently committed index file.
pub(crate) struct PersistedIndex{
    pub(crate) lanes:Vec<usize>,
    pub(crate) supports:Vec<Arc<[Vec<i64>]>>,
}
pub(crate) const MAX_PERSISTED_INDEX_BYTES:usize=8*1024*1024;
struct BlockSupport{
    tuples:Arc<[Tuple]>,
}
struct BlockIndex{
    lanes:Vec<usize>,
    disk:Option<crate::database::storage::DiskBlocks>,
    resident:Vec<Vec<Column>>,
    supports:Vec<Arc<BlockSupport>>,
    // Exact posting lists for the full selected prefix; a range over
    // the final lane is answered by ordered tuple bounds.
    postings:BTreeMap<Tuple,Vec<usize>>,
}
impl BlockIndex{
    fn matches(&self,table:&Table,lanes:&[usize])->bool{
        if self.lanes!=lanes||self.resident.len()!=table.blocks.len(){return false;}
        match (&self.disk,&table.disk){
            (None,None)=>{},
            (Some(a),Some(b)) if a.same_directory(b)=>{},
            _=>return false,
        }
        self.resident.iter().zip(&table.blocks).all(|(old,b)|Self::same_lanes(old,b,lanes))
    }
    fn same_lanes(old:&[Column],block:&PredicateBlock,lanes:&[usize])->bool{
        old.len()==lanes.len()&&old.iter().zip(lanes).all(|(column,&lane)|
            block.column(lane).is_some_and(|new|column.same_immutable_encoding(new)))
    }
    fn support(block:&PredicateBlock,lanes:&[usize])->Result<BlockSupport,QueryError>{
        let columns=lanes.iter().map(|&lane|block.column(lane).ok_or(QueryError::MissingColumn(lane)))
            .collect::<Result<Vec<_>,_>>()?;
        let mut tuples=BTreeSet::new();
        // SQL comparisons to NULL never return TRUE. All selected
        // physical coordinates must be present in a candidate tuple.
        for row in 0..block.row_count(){
            if let Some(tuple)=columns.iter().map(|column|column.get(row)).collect::<Option<Tuple>>(){
                tuples.insert(tuple);
            }
        }
        Ok(BlockSupport{tuples:tuples.into_iter().collect::<Vec<_>>().into()})
    }
    fn build(table:&Table,lanes:&[usize],previous:Option<&Self>)->Result<Option<Self>,QueryError>{
        if lanes.is_empty()||lanes.len()>MAX_INDEX_KEYS||table.block_count()<2||
            table.logical_rows()>MAX_INDEX_ROWS||table.logical_rows().saturating_mul(lanes.len())>MAX_INDEX_CELLS{
            return Ok(None);
        }
        let previous=previous.filter(|old|old.lanes==lanes);
        let disk_map=match (previous.and_then(|old|old.disk.as_ref()),table.disk.as_ref()){
            (Some(old),Some(new))=>new.matching_page_ordinals(old),
            _=>Vec::new(),
        };
        let mut resident=Vec::with_capacity(table.blocks.len());
        let mut supports=Vec::with_capacity(table.block_count());
        let mut postings=BTreeMap::<Tuple,Vec<usize>>::new();
        for id in 0..table.block_count(){
            let support=if id<table.disk_count(){
                previous.and_then(|old|disk_map.get(id).copied().flatten()
                    .and_then(|ordinal|old.supports.get(ordinal)).cloned())
            }else{
                let pos=id-table.disk_count();let block=&table.blocks[pos];
                let columns=lanes.iter().map(|&lane|block.column(lane).expect("bound index lane").clone()).collect();
                resident.push(columns);
                previous.and_then(|old|{
                    let old_disk=old.disk.as_ref().map_or(0,|disk|disk.len());
                    // The native executor retains unchanged resident
                    // wrappers in relative order and may move disk pages
                    // to the resident suffix. Try two certified ordinals;
                    // a failed proof simply rebuilds that support.
                    [Some(pos),id.checked_sub(old_disk)].into_iter().flatten()
                        .find(|&n|old.resident.get(n).is_some_and(|cols|Self::same_lanes(cols,block,lanes)))
                        .and_then(|n|old.supports.get(old_disk+n)).cloned()
                })
            };
            let support=match support{
                Some(support)=>support,
                None=>Arc::new(Self::support(&*table.block_at(id)?,lanes)?),
            };
            for tuple in support.tuples.iter(){postings.entry(tuple.clone()).or_default().push(id);}
            supports.push(support);
        }
        Ok(Some(Self{lanes:lanes.to_vec(),disk:table.disk.clone(),resident,supports,postings}))
    }
    fn candidates(&self,lower:&[i64],upper:&[i64])->Vec<bool>{
        let mut bits=vec![false;self.supports.len()];
        if lower>upper{return bits;}
        for (_,ids) in self.postings.range(lower.to_vec()..=upper.to_vec()){
            for &id in ids{bits[id]=true;}
        }
        bits
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueryError {
    BlockTooLarge,
    ColumnCount,
    SchemaWidth,
    MissingColumn(usize),
    InvalidBindings,
    /// Explicit row-local SQL data error eligible for TRY.
    ScalarData(String),
    MissingVariable(Var),
    NullableRetainedKey(Var),
    GroupLimit,
    JoinBuildLimit,
    InputFactorLimit,
    JoinOutputLimit,
    Overflow,
    /// A bounded symbolic representation or range proof was inconclusive.
    UncertifiedExpression,
    Storage(String),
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
    pub(crate) blocks: Vec<PredicateBlock>,
    disk: Option<crate::database::storage::DiskBlocks>,
    index_lanes:Vec<Vec<usize>>,index_memo:IndexMemo,
}

pub(crate) enum BlockRef<'a> {
    Borrowed(&'a PredicateBlock),Owned(PredicateBlock),
}
impl std::ops::Deref for BlockRef<'_> {
    type Target=PredicateBlock;
    fn deref(&self)->&PredicateBlock {
        match self {Self::Borrowed(b)=>b,Self::Owned(b)=>b}
    }
}
impl Table {
    pub fn new(width: usize, blocks: Vec<PredicateBlock>) -> Result<Self, QueryError> {
        for block in &blocks {
            if block.row_count() > BLOCK_ROWS { return Err(QueryError::BlockTooLarge); }
            if block.column_count() != width { return Err(QueryError::ColumnCount); }
        }
        Ok(Self { width, blocks, disk:None,index_lanes:Vec::new(),index_memo:IndexMemo::default() })
    }
    pub fn column_count(&self) -> usize { self.width }
    pub fn block_count(&self) -> usize {self.disk_count()+self.blocks.len()}
    pub(crate) fn disk_count(&self)->usize {self.disk.as_ref().map_or(0,|d|d.len())}
    pub(crate) fn disk_blocks(&self)->Option<&crate::database::storage::DiskBlocks>{self.disk.as_ref()}
    pub(crate) fn from_disk(width:usize,disk:crate::database::storage::DiskBlocks)->Self {
        Self{width,blocks:Vec::new(),disk:Some(disk),index_lanes:Vec::new(),index_memo:IndexMemo::default()}
    }
    pub(crate) fn with_base(width:usize,disk:Option<crate::database::storage::DiskBlocks>,
        blocks:Vec<PredicateBlock>)->Result<Self,QueryError>
    {
        let mut table=Self::new(width,blocks)?;
        table.disk=disk;
        Ok(table)
    }
    pub(crate) fn column_range(&self,col:usize)->Option<(i64,i64)> {
        let mut range=self.disk.as_ref().and_then(|d|d.range(col));
        for block in &self.blocks {
            if let Some((lo,hi))=block.column(col).and_then(|c|c.range()){
                range=Some(range.map_or((lo,hi),|(a,b)|(a.min(lo),b.max(hi))));
            }
        }
        range
    }
    pub(crate) fn logical_rows(&self)->usize {
        self.blocks.iter().fold(self.disk.as_ref().map_or(0,|d|d.rows()),
            |n,b|n.saturating_add(b.row_count()))
    }
    pub(crate) fn query_view(&self,cache:CacheLimit)->Result<Self,QueryError> {
        let mut blocks=Vec::with_capacity(self.blocks.len());
        for b in &self.blocks {
            let columns=(0..b.column_count()).map(|i|b.column(i).expect("bound column").clone()).collect();
            blocks.push(PredicateBlock::from_columns(b.row_count(),columns,cache)?);
        }
        Ok(Self{width:self.width,blocks,disk:self.disk.clone(),index_lanes:self.index_lanes.clone(),index_memo:self.index_memo.clone()})
    }
    pub(crate) fn block_at(&self,index:usize)->Result<BlockRef<'_>,QueryError> {
        let n=self.disk_count();
        if index<n {
            return Ok(BlockRef::Owned(self.disk.as_ref().expect("disk page").load(index)?));
        }
        self.blocks.get(index-n).map(BlockRef::Borrowed).ok_or(QueryError::InvalidBindings)
    }

    pub(crate) fn configure_index_keys(&mut self,mut keys:Vec<Vec<usize>>){
        keys.retain(|lanes|!lanes.is_empty()&&lanes.iter().all(|&lane|lane<self.width));
        keys.sort();keys.dedup();self.index_lanes=keys;
    }
    // A replacement Table can share the previous derived memo without
    // sharing mutable data. All reuse still needs exact lane proofs.
    pub(crate) fn inherit_index_cache(&mut self,old:&Self){
        self.index_lanes=old.index_lanes.clone();self.index_memo=old.index_memo.clone();
    }
    fn index_candidates(&self,program:Option<&FilterProgram>)->Result<Option<Vec<bool>>,QueryError>{
        if self.index_lanes.is_empty(){return Ok(None);}
        let Some(program)=program else{return Ok(None);};
        let constraints=program.required_integer_bounds();
        let mut best=None::<(Vec<usize>,Vec<i64>,Vec<i64>)>;
        for key in &self.index_lanes{
            let mut lanes=Vec::new();let mut lower=Vec::new();let mut upper=Vec::new();
            for &lane in key.iter().take(MAX_INDEX_KEYS){
                let Some(&(lo,hi))=constraints.get(&lane)else{break;};
                lanes.push(lane);lower.push(lo);upper.push(hi);
                if lo!=hi{break;} // ordered equality prefix + final range
            }
            if !lanes.is_empty()&&best.as_ref().map_or(true,|(old,..)|lanes.len()>old.len()){
                best=Some((lanes,lower,upper));
            }
        }
        let Some((lanes,lower,upper))=best else{return Ok(None);};
        let previous=self.index_memo.lock().ok().and_then(|cache|
            cache.iter().find(|index|index.lanes==lanes).cloned());
        if let Some(index)=previous.as_ref().filter(|index|index.matches(self,&lanes)){
            return Ok(Some(index.candidates(&lower,&upper)));
        }
        let Some(index)=BlockIndex::build(self,&lanes,previous.as_deref())?else{return Ok(None);};
        let index=Arc::new(index);let candidates=index.candidates(&lower,&upper);
        if let Ok(mut cache)=self.index_memo.lock(){
            cache.retain(|old|old.lanes!=lanes);cache.insert(0,index);
            cache.truncate(MAX_MEMOS);
        }
        Ok(Some(candidates))
    }

    // Persist at most two hot/declared key prefixes. Charge worst-case
    // bytes before building; a large index retains the ordinary scan
    // fallback rather than expanding the durable catalog without bound.
    pub(crate) fn export_index_supports(&self,keys:&[Vec<usize>],budget:&mut usize)
        ->Result<Vec<PersistedIndex>,QueryError>{
        if self.block_count()<2||self.logical_rows()>MAX_INDEX_ROWS{return Ok(Vec::new());}
        let mut prefixes=Vec::new();
        for key in keys{
            if key.is_empty(){continue;}
            let n=key.len().min(MAX_INDEX_KEYS);
            prefixes.push(key[..n].to_vec());
            if n>1{prefixes.push(vec![key[0]]);}
        }
        let mut seen=BTreeSet::new();
        prefixes.retain(|lanes|seen.insert(lanes.clone())&&lanes.iter().all(|&lane|lane<self.width));
        let cached=self.index_memo.lock().ok().map(|cache|cache.clone()).unwrap_or_default();
        let mut records=Vec::new();
        for lanes in prefixes{
            if records.len()>=MAX_MEMOS{break;}
            let bytes=16usize.saturating_add(8usize.saturating_mul(lanes.len()))
                .saturating_add(8usize.saturating_mul(self.block_count()))
                .saturating_add(8usize.saturating_mul(self.logical_rows()).saturating_mul(lanes.len()));
            if bytes>*budget{continue;}
            let previous=cached.iter().find(|index|index.lanes==lanes);
            let index=if let Some(index)=previous.filter(|index|index.matches(self,&lanes)){
                index.clone()
            }else{
                let Some(index)=BlockIndex::build(self,&lanes,previous.map(|index|index.as_ref()))?else{continue;};
                Arc::new(index)
            };
            *budget-=bytes;
            records.push(PersistedIndex{lanes,supports:index.supports.iter().map(|s|s.tuples.clone()).collect()});
        }
        Ok(records)
    }

    /// Re-admit physical supports only after checking exact coverage
    /// against every decoded block. The persisted ordered tuples need
    /// not be sorted or deduplicated again. No unverified support can
    /// suppress a qualifying row, even in a checksummed malformed file.
    pub(crate) fn install_index_supports(&self,records:Vec<PersistedIndex>)->Result<(),QueryError>{
        if records.is_empty(){return Ok(());}
        if records.len()>MAX_MEMOS||self.logical_rows()>MAX_INDEX_ROWS{return Err(QueryError::InvalidBindings);}
        let mut keys=BTreeSet::new();
        for record in &records{
            if record.lanes.is_empty()||record.lanes.len()>MAX_INDEX_KEYS||
                record.lanes.iter().any(|&lane|lane>=self.width)||
                record.lanes.iter().copied().collect::<BTreeSet<_>>().len()!=record.lanes.len()||
                self.logical_rows().saturating_mul(record.lanes.len())>MAX_INDEX_CELLS||
                !keys.insert(record.lanes.clone())||record.supports.len()!=self.block_count(){
                return Err(QueryError::InvalidBindings);
            }
        }
        // Validate multiple indexes in one page read.
        for id in 0..self.block_count(){
            let block=self.block_at(id)?;
            for record in &records{
                let tuples=&record.supports[id];
                if tuples.len()>block.row_count()||tuples.iter().any(|t|t.len()!=record.lanes.len())||
                    tuples.windows(2).any(|p|p[0]>=p[1]){
                    return Err(QueryError::InvalidBindings);
                }
                let columns=record.lanes.iter().map(|&lane|block.column(lane).expect("bound index lane")).collect::<Vec<_>>();
                let mut covered=vec![false;tuples.len()];
                for row in 0..block.row_count(){
                    if let Some(tuple)=columns.iter().map(|column|column.get(row)).collect::<Option<Tuple>>(){
                        let at=tuples.binary_search(&tuple).map_err(|_|QueryError::InvalidBindings)?;
                        covered[at]=true;
                    }
                }
                if covered.iter().any(|&v|!v){return Err(QueryError::InvalidBindings);}
            }
        }
        let indexes=records.into_iter().map(|record|{
            let mut postings=BTreeMap::<Tuple,Vec<usize>>::new();
            for (id,tuples) in record.supports.iter().enumerate(){
                for tuple in tuples.iter(){postings.entry(tuple.clone()).or_default().push(id);}
            }
            let resident=self.blocks.iter().map(|b|record.lanes.iter()
                .map(|&lane|b.column(lane).expect("bound index lane").clone()).collect()).collect();
            Arc::new(BlockIndex{lanes:record.lanes,disk:self.disk.clone(),resident,
                supports:record.supports.into_iter().map(|tuples|Arc::new(BlockSupport{tuples})).collect(),
                postings})
        }).collect::<Vec<_>>();
        let mut cache=self.index_memo.lock().map_err(|_|QueryError::InvalidBindings)?;
        *cache=indexes;Ok(())
    }

    #[cfg(test)]
    pub(crate) fn cached_index_keys(&self)->Vec<Vec<usize>>{
        self.index_memo.lock().unwrap().iter().map(|index|index.lanes.clone()).collect()
    }
    fn validate_column(&self, col: usize) -> Result<(), QueryError> {
        if col < self.width { Ok(()) } else { Err(QueryError::MissingColumn(col)) }
    }

    fn validate_predicate(&self, predicate: Option<&Predicate>) -> Result<(), QueryError> {
        let Some(predicate) = predicate else { return Ok(()); };
        let mut pending = vec![predicate];
        while let Some(p) = pending.pop() {
            match p {
                Predicate::Atom(atom) => self.validate_column(atom.column())?,
                Predicate::Membership{column,..}=>self.validate_column(*column)?,
                Predicate::And(a, b) | Predicate::Or(a, b) => {
                    pending.push(a.as_ref());
                    pending.push(b.as_ref());
                }
                Predicate::Not(a) => pending.push(a.as_ref()),
            }
        }
        Ok(())
    }

    fn visit<F>(&mut self, predicate: Option<&Predicate>, sink: F) -> Result<(), QueryError>
    where F: for<'a> FnMut(&'a PredicateBlock, Selection<'a>) -> Result<(), QueryError> {
        let program = predicate.map(|p| FilterProgram::compile(self.width, p)).transpose()?;
        self.visit_program(program.as_ref(), sink)
    }

    fn visit_program<F>(&mut self, program: Option<&FilterProgram>, mut sink: F) -> Result<(), QueryError>
    where F: for<'a> FnMut(&'a PredicateBlock, Selection<'a>) -> Result<(), QueryError> {
        self.visit_indexed(program, |_,block,selection| sink(block,selection))
    }

    pub(crate) fn visit_indexed<F>(&mut self, program: Option<&FilterProgram>, sink:F) -> Result<(),QueryError>
    where F: for<'a> FnMut(usize,&'a PredicateBlock,Selection<'a>) -> Result<(),QueryError> {
        self.visit_indexed_pruned(program, |_|true, sink)
    }

    /// An additional conservative metadata-only admission predicate.
    /// Returning false must certify that the page cannot improve the
    /// caller's result. Pages without summaries always take the scan path.
    pub(crate) fn visit_indexed_pruned<F,G>(&mut self,program:Option<&FilterProgram>,
        mut admit:G,mut sink:F)->Result<(),QueryError>
    where F:for<'a> FnMut(usize,&'a PredicateBlock,Selection<'a>)->Result<(),QueryError>,
          G:FnMut(&[crate::predicate::ColumnSummary])->bool
    {
        if program.is_some_and(|p| p.schema_width() != self.width) {
            return Err(QueryError::SchemaWidth);
        }
        fn visit_one<F>(block_id:usize,block:&mut PredicateBlock,program:Option<&FilterProgram>,
            sink:&mut F)->Result<(),QueryError>
        where F:for<'a> FnMut(usize,&'a PredicateBlock,Selection<'a>)->Result<(),QueryError> {
            let mask: Option<Arc<TruthMask>> = match program {
                Some(p) => Some(p.evaluate(block)?),
                None => None,
            };
            let selection = Selection {
                count: block.row_count(),
                words: mask.as_ref().map(|m| m.true_words()),
            };
            let selected = selection.selected_count();
            if selected != 0 {
                // A proven all-true filter is the same physical selection
                // as an unfiltered block, including all live tail bits.
                let selection = if selected == block.row_count() {
                    Selection { count: selected, words: None }
                } else { selection };
                sink(block_id, block, selection)?;
            }
            Ok(())
        }
        let indexed=self.index_candidates(program)?;
        let may_visit=|id:usize|indexed.as_ref().map_or(true,|bits|bits[id]);
        let disk_count=self.disk_count();
        if let Some(disk)=&self.disk {
            let mut scratch=Vec::new();
            for id in 0..disk_count {
                if !may_visit(id){continue;}
                if let Some(summary)=disk.summary(id){
                    if !admit(summary){continue;}
                    if let Some(p)=program{
                        if !p.may_match(summary,disk.page_rows(id).unwrap_or(0),&mut scratch){continue;}
                    }
                }
                let mut block=disk.load(id)?;
                visit_one(id,&mut block,program,&mut sink)?;
            }
        }
        for (i,block) in self.blocks.iter_mut().enumerate() {
            if !may_visit(disk_count+i){continue;}
            visit_one(disk_count+i,block,program,&mut sink)?;
        }
        Ok(())
    }

    /// Push borrowed, projected block views to the sink. Projection does not
    /// copy or reorder column data. The view cannot outlive this callback.
    /// Input order is preserved; no SQL ORDER BY promise is made.
    pub fn scan<F>(
        &mut self, predicate: Option<&Predicate>, projection: &[usize], sink: F,
    ) -> Result<(), QueryError>
    where F: for<'a> FnMut(BatchView<'a>) -> Result<(), QueryError> {
        let plan = PreparedScan::compile(self.width, predicate, projection)?;
        self.scan_prepared(&plan, sink)
    }

    /// Execute a previously bound projection/filter plan on any table with
    /// the same native integer schema width. No filter-tree lowering or
    /// column-binding resolution is repeated for each block or execution.
    pub fn scan_prepared<F>(&mut self, plan: &PreparedScan, mut sink: F) -> Result<(), QueryError>
    where F: for<'a> FnMut(BatchView<'a>) -> Result<(), QueryError> {
        if plan.width != self.width { return Err(QueryError::SchemaWidth); }
        self.visit_program(plan.filter.as_ref(), |block, selection| {
            sink(BatchView { block, projection: &plan.projection, selection })
        })
    }

    /// Execute a bound projection and filter as another in-memory table.
    /// This is a pipeline handoff, not a row-by-row materialization.
    pub fn project_prepared(&mut self, plan: &PreparedScan, limit: CacheLimit) -> Result<Self, QueryError> {
        let mut blocks = Vec::new();
        self.scan_prepared(plan, |batch| {
            blocks.push(batch.to_block(limit)?);
            Ok(())
        })?;
        Self::new(plan.projection.len(), blocks)
    }

    /// Evaluate bound, strict integer expressions on the WHERE-selected
    /// row universe. Only referenced columns are sliced; compressed results
    /// pass to subsequent scans and aggregates without mandatory expansion.
    pub fn evaluate_expressions(
        &mut self, predicate: Option<&Predicate>, program: &crate::expression::ExpressionProgram,
        limit: CacheLimit,
    ) -> Result<Self, QueryError> {
        if program.schema_width() != self.width { return Err(QueryError::SchemaWidth); }
        let filter=predicate.map(|p|FilterProgram::compile(self.width,p)).transpose()?;
        let mut blocks=Vec::new();
        self.visit_program(filter.as_ref(), |block,selection| {
            let rows=selection.words.map(|_|selection.rows().collect::<Vec<_>>());
            let columns=program.execute(block,rows.as_deref())?;
            blocks.push(PredicateBlock::from_columns(selection.selected_count(),columns,limit)?);
            Ok(())
        })?;
        Self::new(program.output_count(),blocks)
    }

    /// Stream computed columns block by block through the same filter
    /// and expression DAG. A filtered-out row is never evaluated.
    pub(crate) fn visit_expressions<F>(&mut self,predicate:Option<&Predicate>,
        program:&crate::expression::ExpressionProgram,limit:CacheLimit,mut sink:F)
        ->Result<(),QueryError>
    where F:FnMut(&PredicateBlock)->Result<(),QueryError>
    {
        if program.schema_width()!=self.width{return Err(QueryError::SchemaWidth);}
        let filter=predicate.map(|p|FilterProgram::compile(self.width,p)).transpose()?;
        self.visit_program(filter.as_ref(),|block,selection|{
            let rows=selection.words.map(|_|selection.rows().collect::<Vec<_>>());
            let columns=program.execute(block,rows.as_deref())?;
            let result=PredicateBlock::from_columns(selection.selected_count(),columns,limit)?;
            sink(&result)
        })
    }

    /// Keep only aggregate states and one computed block, rather than a
    /// temporary table of all expression results.
    pub(crate) fn group_expressions(&mut self,predicate:Option<&Predicate>,
        program:&crate::expression::ExpressionProgram,keys:&[usize],
        aggregates:&[Aggregate],max_groups:usize,limit:CacheLimit)
        ->Result<Vec<GroupRow>,QueryError>
    {
        let plan=PreparedGroupBy::compile(program.output_count(),None,keys,aggregates,max_groups)?;
        let mut groups=GroupTable::new(max_groups);
        // A global aggregate returns one row even on empty input.
        if keys.is_empty(){groups.resolve(&[],&plan.aggregate)?;}
        self.visit_expressions(predicate,program,limit,|block|{
            groups.consume(block,Selection{count:block.row_count(),words:None},&plan)
        })?;
        Ok(groups.finish(&plan.aggregate))
    }

    /// Exact grouped aggregation over nullable integer keys. The caller
    /// provides an explicit cardinality budget, not an allocator/RSS bound.
    pub fn group_by(
        &mut self, predicate: Option<&Predicate>, keys: &[usize],
        aggregates: &[Aggregate], max_groups: usize,
    ) -> Result<Vec<GroupRow>, QueryError> {
        let plan=PreparedGroupBy::compile(self.width,predicate,keys,aggregates,max_groups)?;
        self.group_by_prepared(&plan)
    }

    pub fn group_by_prepared(&mut self, plan:&PreparedGroupBy) -> Result<Vec<GroupRow>,QueryError> {
        if plan.aggregate.width!=self.width { return Err(QueryError::SchemaWidth); }
        // No grouping coordinates denotes the global aggregate, including
        // its single empty-input result.
        if plan.keys.is_empty() {
            if plan.max_groups==0 { return Err(QueryError::GroupLimit); }
            return Ok(vec![GroupRow { keys:Vec::new(), values:self.aggregate_prepared(&plan.aggregate)? }]);
        }
        let mut table=GroupTable::new(plan.max_groups);
        self.visit_program(plan.aggregate.filter.as_ref(), |block,selection| {
            table.consume(block,selection,plan)
        })?;
        Ok(table.finish(&plan.aggregate))
    }

    /// Fused scan/filter/aggregate. Each aggregation has a typed block loop;
    /// no factor conversion, result rows, or per-row operator dispatch.
    pub fn aggregate(
        &mut self, predicate: Option<&Predicate>, aggregates: &[Aggregate],
    ) -> Result<Vec<AggregateValue>, QueryError> {
        let plan = PreparedAggregate::compile(self.width, predicate, aggregates)?;
        self.aggregate_prepared(&plan)
    }

    pub fn aggregate_prepared(
        &mut self, plan: &PreparedAggregate,
    ) -> Result<Vec<AggregateValue>, QueryError> {
        if plan.width != self.width { return Err(QueryError::SchemaWidth); }
        let mut out=empty_aggregate_states(plan);
        self.visit_program(plan.filter.as_ref(), |block,selection| {
            aggregate_selection(block,selection,plan,&mut out)
        })?;
        // Restore the caller's requested order and multiplicity. Identical
        // aggregate operations are evaluated only once.
        Ok(plan.output.iter().map(|&i| out[i]).collect())
    }
}

/// Bound immutable scan plan. In the initial native schema, every column
/// is nullable i64; width therefore identifies the supported physical types.
pub struct PreparedScan {
    width: usize,
    filter: Option<FilterProgram>,
    projection: Vec<usize>,
}
impl PreparedScan {
    pub fn compile(width: usize, predicate: Option<&Predicate>, projection: &[usize])
        -> Result<Self, QueryError>
    {
        for &col in projection {
            if col >= width { return Err(QueryError::MissingColumn(col)); }
        }
        let filter = predicate.map(|p| FilterProgram::compile(width, p)).transpose()?;
        Ok(Self { width, filter, projection: projection.to_vec() })
    }
}

/// Bound aggregate pipeline. Exact duplicate operations share one state.
/// The original output positions are preserved independently.
pub struct PreparedAggregate {
    width: usize,
    filter: Option<FilterProgram>,
    operations: Vec<Aggregate>,
    output: Vec<usize>,
    count_rows: Option<usize>,
    groups: Vec<ColumnGroup>,
}
impl PreparedAggregate {
    pub fn compile(width: usize, predicate: Option<&Predicate>, aggregates: &[Aggregate])
        -> Result<Self, QueryError>
    {
        let filter = predicate.map(|p| FilterProgram::compile(width, p)).transpose()?;
        let mut operations = Vec::new();
        let mut output = Vec::with_capacity(aggregates.len());
        let mut intern = BTreeMap::new();
        for &op in aggregates {
            if let Some(col) = op.column() {
                if col >= width { return Err(QueryError::MissingColumn(col)); }
            }
            let index = *intern.entry(op).or_insert_with(|| {
                let index = operations.len();
                operations.push(op);
                index
            });
            output.push(index);
        }
        let mut count_rows = None;
        let mut groups = BTreeMap::<usize, ColumnGroup>::new();
        for (slot, &op) in operations.iter().enumerate() {
            match op {
                Aggregate::CountRows => count_rows = Some(slot),
                Aggregate::Count(col) => groups.entry(col).or_insert_with(|| ColumnGroup::new(col)).count = Some(slot),
                Aggregate::Sum(col) => groups.entry(col).or_insert_with(|| ColumnGroup::new(col)).sum = Some(slot),
                Aggregate::Min(col) => groups.entry(col).or_insert_with(|| ColumnGroup::new(col)).min = Some(slot),
                Aggregate::Max(col) => groups.entry(col).or_insert_with(|| ColumnGroup::new(col)).max = Some(slot),
            }
        }
        Ok(Self { width, filter, operations, output, count_rows, groups: groups.into_values().collect() })
    }

    pub fn operation_count(&self) -> usize { self.operations.len() }

    /// Reuse the native aggregate kernels for one already-selected
    /// block. No temporary table, filter evaluation, or row expansion.
    pub(crate) fn selected_block(&self,block:&PredicateBlock,selection:Selection<'_>)
        ->Result<Vec<AggregateValue>,QueryError>
    {
        if block.column_count()!=self.width{return Err(QueryError::SchemaWidth);}
        let mut states=empty_aggregate_states(self);
        aggregate_selection(block,selection,self,&mut states)?;
        Ok(self.output.iter().map(|&i|states[i]).collect())
    }
}

/// Bound GROUP BY with reusable aggregate and filter bindings.
/// Key order and repeated output operations are retained.
pub struct PreparedGroupBy {
    keys: Vec<usize>,
    aggregate: PreparedAggregate,
    max_groups: usize,
}
impl PreparedGroupBy {
    pub fn compile(width:usize,predicate:Option<&Predicate>,keys:&[usize],
        aggregates:&[Aggregate],max_groups:usize) -> Result<Self,QueryError>
    {
        for &key in keys {
            if key>=width { return Err(QueryError::MissingColumn(key)); }
        }
        Ok(Self { keys:keys.to_vec(), aggregate:PreparedAggregate::compile(width,predicate,aggregates)?, max_groups })
    }
}

/// A group key uses Option directly, so NULL is one distinct group value
/// and never collides with any i64. Output order is unspecified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupRow {
    pub keys: Vec<Option<i64>>,
    pub values: Vec<AggregateValue>,
}

fn empty_aggregate_states(plan:&PreparedAggregate)->Vec<AggregateValue> {
    plan.operations.iter().map(|op|match op {
        Aggregate::CountRows | Aggregate::Count(_) => AggregateValue::Count(0),
        _ => AggregateValue::Integer(None),
    }).collect()
}

struct GroupTable {
    index: HashMap<Vec<Option<i64>>,usize>,
    states: Vec<Vec<AggregateValue>>,
    limit:usize,
}

impl GroupTable {
    fn new(limit:usize)->Self {
        Self {index:HashMap::new(),states:Vec::new(),limit}
    }

    fn resolve(&mut self,key:&[Option<i64>],plan:&PreparedAggregate)->Result<usize,QueryError> {
        if let Some(&id)=self.index.get(key) { return Ok(id); }
        if self.states.len()>=self.limit { return Err(QueryError::GroupLimit); }
        let id=self.states.len();
        self.index.insert(key.to_vec(),id);
        self.states.push(empty_aggregate_states(plan));
        Ok(id)
    }

    fn consume(&mut self,block:&PredicateBlock,selection:Selection<'_>,plan:&PreparedGroupBy)
        ->Result<(),QueryError>
    {
        let columns:Vec<&Column>=plan.keys.iter().map(|&i|block.column(i).expect("bound grouping key")).collect();
        let aggregate=&plan.aggregate;
        // A whole block with one provable grouping tuple needs one global
        // lookup and no rowwise key evaluation. All-NULL columns are safe;
        // mixed-validity constants are not uniform keys.
        let uniform:Option<Vec<Option<i64>>>=columns.iter().map(|c|match c.range() {
            None=>Some(None),
            Some((lo,hi)) if lo==hi && c.validity_words().is_none()=>Some(Some(lo)),
            _=>None,
        }).collect();
        if let Some(key)=uniform {
            let id=self.resolve(&key,aggregate)?;
            return aggregate_selection(block,selection,aggregate,&mut self.states[id]);
        }

        let n=selection.selected_count();
        let mut assignments=Vec::<(usize,usize)>::with_capacity(n);
        if columns.len()==1 {
            let c=columns[0];
            // Dictionary codes are only block-local. Resolve each observed
            // code once to its actual global group key, including a separate
            // NULL group. Never resolve unreferenced dictionary slots.
            if let Some((dict,codes))=c.dictionary_parts().filter(|(d,_)|d.len()<=n) {
                let mut ids=vec![None;dict.len()];
                let mut null=None;
                for row in selection.rows() {
                    let id=if c.validity_words().is_some_and(|v|v[row/64]&(1u64<<(row%64))==0) {
                        match null {Some(id)=>id,None=>{let id=self.resolve(&[None],aggregate)?;null=Some(id);id}}
                    } else {
                        let code=usize::from(codes[row]);
                        match ids[code] {
                            Some(id)=>id,
                            None=>{let id=self.resolve(&[Some(dict[code])],aggregate)?;ids[code]=Some(id);id}
                        }
                    };
                    assignments.push((row,id));
                }
            } else if let Some((lo,hi))=c.range().filter(|(lo,hi)| {
                let span=*hi as i128-*lo as i128+1;
                span<=4096 && span<=2*n as i128
            }) {
                // Bounded collision-free local direct addressing. The
                // exact signed range is known; use i128 before converting.
                let mut ids=vec![None;(hi as i128-lo as i128+1) as usize];
                let mut null=None;
                for row in selection.rows() {
                    let value=c.get(row);
                    let slot=match value {
                        Some(v)=>&mut ids[(v as i128-lo as i128) as usize],
                        None=>&mut null,
                    };
                    let id=match *slot {
                        Some(id)=>id,
                        None=>{let id=self.resolve(&[value],aggregate)?;*slot=Some(id);id}
                    };
                    assignments.push((row,id));
                }
            } else {
                for row in selection.rows() {
                    assignments.push((row,self.resolve(&[c.get(row)],aggregate)?));
                }
            }
        } else {
            // Composite tuple: reuse probe storage and allocate only for a
            // new global key. Hash collisions still require exact equality.
            let mut probe=Vec::with_capacity(columns.len());
            for row in selection.rows() {
                probe.clear();
                probe.extend(columns.iter().map(|c|c.get(row)));
                assignments.push((row,self.resolve(&probe,aggregate)?));
            }
        }

        // For a small number of observed groups, form their exact disjoint
        // selections. This reuses the established compressed aggregate
        // kernels, including affine moments and constant multiplication.
        // Cap the group-mask work; high-cardinality batches update states
        // in row order without one mask per group.
        const MAX_MASK_GROUPS:usize=16;
        let mut local=HashMap::<usize,usize>::new();
        for &(_,id) in &assignments {
            let next=local.len();
            local.entry(id).or_insert(next);
            if local.len()>MAX_MASK_GROUPS { break; }
        }
        if local.len()<=MAX_MASK_GROUPS {
            let words=block.row_count()/64+usize::from(block.row_count()%64!=0);
            let mut masks=vec![vec![0u64;words];local.len()];
            for &(row,id) in &assignments {
                masks[local[&id]][row/64]|=1u64<<(row%64);
            }
            for (id,slot) in local {
                let group_selection=Selection {count:block.row_count(),words:Some(&masks[slot])};
                aggregate_selection(block,group_selection,aggregate,&mut self.states[id])?;
            }
        } else {
            let payload:Vec<(&ColumnGroup,&Column)>=aggregate.groups.iter().map(|g|
                (g,block.column(g.column).expect("bound aggregate column"))).collect();
            for (row,id) in assignments {
                let out=&mut self.states[id];
                if let Some(slot)=aggregate.count_rows {add_count(&mut out[slot],1)?;}
                for &(group,col) in &payload {
                    if let Some(v)=col.get(row) {
                        if let Some(slot)=group.count {add_count(&mut out[slot],1)?;}
                        if let Some(slot)=group.sum {
                            let old=integer(out[slot]).unwrap_or(0);
                            out[slot]=AggregateValue::Integer(Some(old.checked_add(v as i128).ok_or(QueryError::Overflow)?));
                        }
                        if let Some(slot)=group.min {
                            out[slot]=AggregateValue::Integer(Some(integer(out[slot]).map_or(v as i128,|old|old.min(v as i128))));
                        }
                        if let Some(slot)=group.max {
                            out[slot]=AggregateValue::Integer(Some(integer(out[slot]).map_or(v as i128,|old|old.max(v as i128))));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn finish(self,plan:&PreparedAggregate)->Vec<GroupRow> {
        let Self {index,states,..}=self;
        index.into_iter().map(|(keys,id)|GroupRow {
            keys,values:plan.output.iter().map(|&i|states[id][i]).collect()
        }).collect()
    }
}

fn aggregate_selection(block:&PredicateBlock,selection:Selection<'_>,plan:&PreparedAggregate,
    out:&mut [AggregateValue])->Result<(),QueryError>
{
    if let Some(slot)=plan.count_rows {add_count(&mut out[slot],selection.selected_count())?;}
    let mut moments=None;
    let mut obs=residual::Observations::default();
    for group in &plan.groups {
        group.execute(block.column(group.column).expect("bound aggregate column"),selection,&mut moments,&mut obs,out)?;
    }
    Ok(())
}

// The plan combines all aggregates on the same column into one kernel.
// Three compile-time flags select one of seven value-fold specializations.
// COUNT uses independent bitmap popcount and requires no value loads.
const F_SUM: u8 = 1;
const F_MIN: u8 = 2;
const F_MAX: u8 = 4;

struct ColumnGroup {
    column: usize,
    count: Option<usize>,
    sum: Option<usize>,
    min: Option<usize>,
    max: Option<usize>,
}

fn add_count(state: &mut AggregateValue, count: usize) -> Result<(), QueryError> {
    let AggregateValue::Count(n) = state else { unreachable!("bound count slot") };
    *n = n.checked_add(count as u128).ok_or(QueryError::Overflow)?;
    Ok(())
}

fn integer(state: AggregateValue) -> Option<i128> {
    match state {
        AggregateValue::Integer(value) => value,
        _ => unreachable!("bound integer slot"),
    }
}

struct FoldState {
    sum: Option<i128>,
    min: Option<i128>,
    max: Option<i128>,
}

impl FoldState {
    #[inline]
    fn push<const FLAGS: u8>(&mut self, value: i64) -> Result<(), QueryError> {
        let v = value as i128;
        if FLAGS & F_SUM != 0 {
            self.sum = Some(self.sum.unwrap_or(0).checked_add(v).ok_or(QueryError::Overflow)?);
        }
        if FLAGS & F_MIN != 0 { self.min = Some(self.min.map_or(v, |old| old.min(v))); }
        if FLAGS & F_MAX != 0 { self.max = Some(self.max.map_or(v, |old| old.max(v))); }
        Ok(())
    }
}

fn fold_values<const FLAGS: u8>(
    column: &Column, selection: Selection<'_>, state: &mut FoldState,
) -> Result<(), QueryError> {
    // All-valid, all-selected columns use a tight contiguous slice loop.
    if selection.words.is_none() && column.validity_words().is_none() {
        if let Some(values) = column.flat_values() {
            for &v in values { state.push::<FLAGS>(v)?; }
            return Ok(());
        }
    }
    for row in selection.rows() {
        if let Some(v) = column.get(row) { state.push::<FLAGS>(v)?; }
    }
    Ok(())
}

impl ColumnGroup {
    fn new(column: usize) -> Self {
        Self { column, count: None, sum: None, min: None, max: None }
    }

    fn execute(
        &self, column: &Column, selection: Selection<'_>, moments: &mut Option<SelectionMoments>,
        obs: &mut residual::Observations, out: &mut [AggregateValue],
    ) -> Result<(), QueryError> {
        let count = if self.count.is_some() {
            let count = selection.valid_count(column);
            if let Some(slot) = self.count { add_count(&mut out[slot], count)?; }
            Some(count)
        } else { None };

        let mut flags = (self.sum.is_some() as u8) * F_SUM
            | (self.min.is_some() as u8) * F_MIN
            | (self.max.is_some() as u8) * F_MAX;
        if flags == 0 { return Ok(()); }

        let Some((lo, hi)) = column.range() else { return Ok(()); };
        let mut state = FoldState {
            sum: self.sum.and_then(|i| integer(out[i])),
            min: self.min.and_then(|i| integer(out[i])),
            max: self.max.and_then(|i| integer(out[i])),
        };

        // Exact algebraic shortcut: all selected non-NULL values equal v.
        // SUM = v * count, MIN = MAX = v if and only if count is nonzero.
        // Repeated same-sign checked additions overflow iff their final sum
        // does; the block has at most BLOCK_ROWS i64 values, so v*count fits i128.
        if lo == hi {
            let n = count.unwrap_or_else(|| selection.valid_count(column));
            if n == 0 { return Ok(()); }
            let v = lo as i128;
            if flags & F_SUM != 0 {
                let delta = v.checked_mul(n as i128).ok_or(QueryError::Overflow)?;
                state.sum = Some(state.sum.unwrap_or(0).checked_add(delta).ok_or(QueryError::Overflow)?);
            }
            if flags & F_MIN != 0 { state.min = Some(state.min.map_or(v, |old| old.min(v))); }
            if flags & F_MAX != 0 { state.max = Some(state.max.map_or(v, |old| old.max(v))); }
            flags = 0;
        } else if selection.words.is_none() {
            // With all rows selected, the immutable exact extrema already
            // are the block MIN/MAX, irrespective of NULL positions.
            if flags & F_MIN != 0 {
                let v = lo as i128;
                state.min = Some(state.min.map_or(v, |old| old.min(v)));
            }
            if flags & F_MAX != 0 {
                let v = hi as i128;
                state.max = Some(state.max.map_or(v, |old| old.max(v)));
            }
            flags &= !(F_MIN | F_MAX);
        }

        // Certified residual views (ADD/SUB/MUL over shared sources): SUM from
        // observations shared across all residual columns of this selection.
        // Same absolute-bound guard keeps the checked ordered-SUM semantics.
        if flags & F_SUM!=0 && (column.binary_parts().is_some() || column.offset_root().is_some_and(|(r,_)|r.binary_parts().is_some())){
            let n=count.unwrap_or_else(||selection.valid_count(column));
            let prior=state.sum.unwrap_or(0);
            let bound=(lo as i128).abs().max((hi as i128).abs())*n as i128;
            if n>0 && prior.checked_add(bound).is_some() && prior.checked_sub(bound).is_some(){
                if let Some(delta)=residual::sum(column,selection,obs){
                    state.sum=Some(prior.checked_add(delta).ok_or(QueryError::Overflow)?);
                    flags&=!F_SUM;
                }
            }
        }

        // Transport aggregates through the certified offset. Sum the
        // selected base values once, then add delta * valid count.
        // The guard preserves the original checked ordered SUM semantics;
        // if it cannot prove safety, retain the ordinary row fold.
        if flags!=0 {
            if let Some((base,delta))=column.offset_root(){
                let n=count.unwrap_or_else(||selection.valid_count(column));
                if n>0 {
                    let prior=state.sum.unwrap_or(0);
                    let bound=(lo as i128).abs().max((hi as i128).abs())*n as i128;
                    if flags & F_SUM==0 ||
                        (prior.checked_add(bound).is_some() && prior.checked_sub(bound).is_some())
                    {
                        let mut local=FoldState{sum:None,min:None,max:None};
                        match flags{
                            1=>fold_values::<1>(base,selection,&mut local)?,
                            2=>fold_values::<2>(base,selection,&mut local)?,
                            3=>fold_values::<3>(base,selection,&mut local)?,
                            4=>fold_values::<4>(base,selection,&mut local)?,
                            5=>fold_values::<5>(base,selection,&mut local)?,
                            6=>fold_values::<6>(base,selection,&mut local)?,
                            7=>fold_values::<7>(base,selection,&mut local)?,
                            _=>unreachable!("bound fold flags"),
                        }
                        if flags & F_SUM!=0{
                            let sum=local.sum.expect("selected valid base")+delta*n as i128;
                            state.sum=Some(prior.checked_add(sum).ok_or(QueryError::Overflow)?);
                        }
                        if flags & F_MIN!=0{
                            let v=local.min.expect("selected valid base")+delta;
                            state.min=Some(state.min.map_or(v,|old|old.min(v)));
                        }
                        if flags & F_MAX!=0{
                            let v=local.max.expect("selected valid base")+delta;
                            state.max=Some(state.max.map_or(v,|old|old.max(v)));
                        }
                        flags=0;
                    }
                }
            }
        }

        // Quadratic v_i = a + b*i + c*C(i,2): SUM = a*M0 + b*M1 + c*M2 with
        // shared selection moments (full blocks: M2 = C(n,3)). Quadratic
        // columns carry no NULLs, so selected rows are the valid rows.
        // Preserve checked-fold semantics using the absolute-bound guard.
        if flags==F_SUM{
            if let Some((a,b,d))=column.quadratic_parameters(){
                let m=moments.get_or_insert_with(||selection.moments());
                let prior=state.sum.unwrap_or(0);
                let bound=(lo as i128).abs().max((hi as i128).abs())*m.count as i128;
                if m.count>0 && prior.checked_add(bound).is_some() && prior.checked_sub(bound).is_some(){
                    let m2=*m.pair_sum.get_or_insert_with(||selection.pair_moment(m.index_sum));
                    let delta=a as i128*m.count as i128+b as i128*m.index_sum+d as i128*m2;
                    state.sum=Some(prior.checked_add(delta).ok_or(QueryError::Overflow)?);
                    flags=0;
                }
            }
        }

        // Affine vectors need only the count and first index moment of
        // the selection. Reuse these statistics across all affine columns
        // in this block. Guard intermediate checked-sum semantics: if the
        // absolute bound does not fit around the incoming sum, use the
        // original ordered fold instead.
        if flags != 0 {
            if let Some((base, step)) = column.affine_parameters() {
                let m = *moments.get_or_insert_with(|| selection.moments());
                let prior = state.sum.unwrap_or(0);
                let bound = (lo as i128).abs().max((hi as i128).abs()) * m.count as i128;
                let safe_sum = flags & F_SUM == 0 ||
                    (prior.checked_add(bound).is_some() && prior.checked_sub(bound).is_some());
                if m.count > 0 && safe_sum {
                    if flags & F_SUM != 0 {
                        let delta = base as i128 * m.count as i128 + step as i128 * m.index_sum;
                        state.sum = Some(prior.checked_add(delta).ok_or(QueryError::Overflow)?);
                    }
                    if flags & (F_MIN | F_MAX) != 0 {
                        let a = column.get(m.first).expect("valid affine index") as i128;
                        let b = column.get(m.last).expect("valid affine index") as i128;
                        if flags & F_MIN != 0 {
                            let v = a.min(b);
                            state.min = Some(state.min.map_or(v, |old| old.min(v)));
                        }
                        if flags & F_MAX != 0 {
                            let v = a.max(b);
                            state.max = Some(state.max.map_or(v, |old| old.max(v)));
                        }
                    }
                    flags = 0;
                }
            }
        }

        // Dispatch only once per column/block, not once per input row.
        // Keep checked SUM in input order for nonconstant blocks.
        match flags {
            0 => {},
            1 => fold_values::<1>(column, selection, &mut state)?,
            2 => fold_values::<2>(column, selection, &mut state)?,
            3 => fold_values::<3>(column, selection, &mut state)?,
            4 => fold_values::<4>(column, selection, &mut state)?,
            5 => fold_values::<5>(column, selection, &mut state)?,
            6 => fold_values::<6>(column, selection, &mut state)?,
            7 => fold_values::<7>(column, selection, &mut state)?,
            _ => unreachable!("bound fold flags"),
        }
        if let Some(i) = self.sum { out[i] = AggregateValue::Integer(state.sum); }
        if let Some(i) = self.min { out[i] = AggregateValue::Integer(state.min); }
        if let Some(i) = self.max { out[i] = AggregateValue::Integer(state.max); }
        Ok(())
    }
}

mod residual;
use crate::predicate::ViewOp;

#[derive(Clone, Copy)]
struct SelectionMoments {
    count: usize,
    index_sum: i128,
    first: usize,
    last: usize,
    /// Lazily computed M2 = sum of C(i,2) over selected rows.
    pair_sum: Option<i128>,
}

#[derive(Clone, Copy)]
pub struct Selection<'a> {
    count: usize,
    words: Option<&'a [u64]>,
}

impl<'a> Selection<'a> {
    /// Internal masks are generated from live row positions only.
    pub(crate) fn from_mask(count:usize,words:&'a [u64])->Self{
        debug_assert_eq!(words.len(),(count+63)/64);
        Self{count,words:Some(words)}
    }
    /// Exact selected-index moments over the intersection of two
    /// validity masks and the SQL TRUE selection.
    pub(crate) fn paired_polynomial_moments(self,x:&Column,y:&Column)->(i128,i128,i128){
        if x.range().is_none()||y.range().is_none(){return (0,0,0);}
        let a=x.validity_words();let b=y.validity_words();
        if a.is_none()&&b.is_none(){return self.polynomial_moments();}
        let mut words=(0..(self.count+63)/64).map(|i|{
            self.words.map_or(u64::MAX,|m|m[i]) & a.map_or(u64::MAX,|m|m[i]) & b.map_or(u64::MAX,|m|m[i])
        }).collect::<Vec<_>>();
        if self.count%64!=0{
            if let Some(last)=words.last_mut(){*last&=(1u64<<(self.count%64))-1;}
        }
        // A new local selection borrows the temporary intersection,
        // not the lifetime of the input selection.
        Selection{count:self.count,words:Some(&words)}.polynomial_moments()
    }
    pub fn selected_count(self) -> usize {
        match self.words {
            None => self.count,
            Some(words) => words.iter().map(|w| w.count_ones() as usize).sum(),
        }
    }
    pub(crate) fn valid_count(self, column: &Column) -> usize {
        match (self.words, column.validity_words()) {
            (None, None) => self.count,
            (Some(words), None) | (None, Some(words)) =>
                words.iter().map(|w| w.count_ones() as usize).sum(),
            (Some(a), Some(b)) =>
                a.iter().zip(b).map(|(&x, &y)| (x & y).count_ones() as usize).sum(),
        }
    }
    /// Exact first moment of selected indices, independent of all column
    /// data. For each mask word, binary position weights are counted by
    /// six popcounts. Full blocks need only the arithmetic-series formula.
    /// Table construction bounds the row count by BLOCK_ROWS.
    pub(crate) fn polynomial_moments(self)->(i128,i128,i128){
        let m=self.moments();
        (m.count as i128,m.index_sum,self.pair_moment(m.index_sum))
    }
    fn moments(self) -> SelectionMoments {
        if self.words.is_none() {
            let n = self.count as i128;
            return SelectionMoments {
                count: self.count,
                index_sum: n * (n - 1) / 2,
                first: 0,
                last: self.count.saturating_sub(1),
                pair_sum: None,
            };
        }
        const POS: [u64; 6] = [
            0xaaaa_aaaa_aaaa_aaaa, 0xcccc_cccc_cccc_cccc,
            0xf0f0_f0f0_f0f0_f0f0, 0xff00_ff00_ff00_ff00,
            0xffff_0000_ffff_0000, 0xffff_ffff_0000_0000,
        ];
        let mut m = SelectionMoments { count: 0, index_sum: 0, first: 0, last: 0, pair_sum: None };
        for (i, &bits) in self.words.expect("masked selection").iter().enumerate() {
            if bits == 0 { continue; }
            let n = bits.count_ones() as usize;
            if m.count == 0 { m.first = i * 64 + bits.trailing_zeros() as usize; }
            m.last = i * 64 + 63 - bits.leading_zeros() as usize;
            m.count += n;
            m.index_sum += (i * 64 * n) as i128;
            for (k, mask) in POS.iter().enumerate() {
                m.index_sum += ((bits & *mask).count_ones() as i128) << k;
            }
        }
        m
    }

    /// Exact M2 = sum of C(i,2) over selected rows, independent of column
    /// data. Per word, p^2 = sum_k 4^k b_k + 2 sum_{j<k} 2^(j+k) b_j b_k
    /// over the six position bits, so 21 popcounts give sum p^2; the word
    /// offset is folded in algebraically. Full blocks use C(n,3).
    fn pair_moment(self, index_sum: i128) -> i128 {
        let Some(words) = self.words else {
            let n = self.count as i128;
            return if n < 3 { 0 } else { n * (n - 1) * (n - 2) / 6 };
        };
        const POS: [u64; 6] = [
            0xaaaa_aaaa_aaaa_aaaa, 0xcccc_cccc_cccc_cccc,
            0xf0f0_f0f0_f0f0_f0f0, 0xff00_ff00_ff00_ff00,
            0xffff_0000_ffff_0000, 0xffff_ffff_0000_0000,
        ];
        let mut squares: i128 = 0;
        for (i, &bits) in words.iter().enumerate() {
            if bits == 0 { continue; }
            let n = bits.count_ones() as i128;
            let base = (i * 64) as i128;
            let mut sp: i128 = 0;
            let mut sp2: i128 = 0;
            for (k, mk) in POS.iter().enumerate() {
                let ck = (bits & *mk).count_ones() as i128;
                sp += ck << k;
                sp2 += ck << (2 * k);
                for (j, mj) in POS.iter().enumerate().take(k) {
                    sp2 += ((bits & *mk & *mj).count_ones() as i128) << (j + k + 1);
                }
            }
            squares += n * base * base + 2 * base * sp + sp2;
        }
        (squares - index_sum) / 2
    }

    /// Exact last selected row without enumerating selected values.
    pub(crate) fn last_row(self)->Option<usize>{
        match self.words{
            None=>self.count.checked_sub(1),
            Some(words)=>words.iter().enumerate().rev().find(|(_,w)|**w!=0)
                .map(|(i,&w)|i*64+63-w.leading_zeros() as usize),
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

    /// Produce an independent logical block for downstream operators.
    /// A single selected row map is built for all projected columns;
    /// their immutable backing buffers remain shared where possible.
    /// The new block has fresh snapshot-local predicate caches.
    pub fn to_block(&self, limit: CacheLimit) -> Result<PredicateBlock, QueryError> {
        let count = self.selection.selected_count();
        let rows = self.selection.words.map(|_| self.selection.rows().collect::<Vec<_>>());
        let mut columns = Vec::with_capacity(self.projection.len());
        for &index in self.projection {
            let column = self.block.column(index).expect("bound projection");
            columns.push(match &rows {
                Some(rows) => column.take(rows)?,
                None => column.slice(0, self.selection.count)?,
            });
        }
        Ok(PredicateBlock::from_columns(count, columns, limit)?)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

#[cfg(test)]
mod moment_tests {
    use super::*;

    fn lcg(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }

    /// M2 = sum C(i,2) from popcount formula equals brute force, any mask.
    #[test]
    fn pair_moment_matches_bruteforce() {
        let mut s = 7u64;
        for len in [1usize, 2, 3, 63, 64, 65, 200, 1000] {
            let nw = len.div_ceil(64);
            for density in [0u64, 1, 8, 32, 63, 64] {
                let mut words = vec![0u64; nw];
                for r in 0..len {
                    if density == 64 || (lcg(&mut s) % 64) < density { words[r / 64] |= 1 << (r % 64); }
                }
                let sel = Selection { count: len, words: Some(&words) };
                let m = sel.moments();
                let brute: i128 = sel.rows().map(|i| (i * i.saturating_sub(1) / 2) as i128).sum();
                assert_eq!(sel.pair_moment(m.index_sum), brute, "len {len} density {density}");
            }
            let full = Selection { count: len, words: None };
            let brute: i128 = (0..len).map(|i| (i * i.saturating_sub(1) / 2) as i128).sum();
            assert_eq!(full.pair_moment(full.moments().index_sum), brute);
        }
    }

    /// Masked quadratic SUM through shared moments equals the row-by-row sum,
    /// and one moments cache serves several columns.
    #[test]
    fn masked_quadratic_sum_matches_rowwise() {
        let mut s = 11u64;
        for (a, b, c, len) in [(5i64, -3i64, 2i64, 500usize), (-100, 40, -7, 1000), (0, 0, 1, 64), (9, 1, 3, 3)] {
            let col = Column::quadratic(a, b, c, len).unwrap();
            let col2 = Column::quadratic(a + 1, b, c, len).unwrap();
            let nw = len.div_ceil(64);
            let mut words = vec![0u64; nw];
            for r in 0..len { if lcg(&mut s) % 3 != 0 { words[r / 64] |= 1 << (r % 64); } }
            let sel = Selection { count: len, words: Some(&words) };
            let mut moments = None;
            for c_ in [&col, &col2] {
                let mut g = ColumnGroup::new(0);
                g.sum = Some(0);
                let mut out = [AggregateValue::Integer(None)];
                g.execute(c_, sel, &mut moments, &mut residual::Observations::default(), &mut out).unwrap();
                let want: i128 = sel.rows().map(|i| c_.get(i).unwrap() as i128).sum();
                let got = match out[0] { AggregateValue::Integer(v) => v.unwrap_or(0), _ => unreachable!() };
                assert_eq!(got, want);
            }
            let m = moments.expect("moments computed once and shared");
            assert!(m.pair_sum.is_some(), "M2 path taken, not row fold");
        }
    }

    fn run_sum(c: &Column, sel: Selection<'_>, obs: &mut residual::Observations, init: Option<i128>) -> Result<Option<i128>, QueryError> {
        let mut g = ColumnGroup::new(0);
        g.sum = Some(0);
        let mut out = [AggregateValue::Integer(init)];
        g.execute(c, sel, &mut None, obs, &mut out)?;
        match out[0] { AggregateValue::Integer(v) => Ok(v), _ => unreachable!() }
    }

    /// z1=x+y, z2=x-y, z3=2x+3y+5, z4=x*y and w=z1-y (=x): five residual SUMs
    /// need only M0, SUM(x), SUM(y), SUM(xy) under the joint mask; nothing is
    /// materialized, w's cancelled source is not re-observed, and results equal
    /// the row-by-row SQL sums with different NULL positions in x and y.
    #[test]
    fn shared_residual_observations_match_rowwise() {
        let n = 300usize;
        let mut s = 5u64;
        let x = Column::from_nullable((0..n).map(|i| if lcg(&mut s) % 7 == 0 { None } else { Some(i as i64 * 3 - 100) }).collect());
        let y = Column::from_nullable((0..n).map(|i| if lcg(&mut s) % 5 == 0 { None } else { Some(1000 - (i as i64) * 2 + (i as i64 % 7)) }).collect());
        let two = Column::constant(Some(2), n);
        let three = Column::constant(Some(3), n);
        use crate::predicate::ViewOp::*;
        let z1 = Column::binary_view(&x, &y, Add).unwrap();
        let z2 = Column::binary_view(&x, &y, Sub).unwrap();
        let t2x = Column::binary_view(&two, &x, Mul).unwrap();
        let t3y = Column::binary_view(&three, &y, Mul).unwrap();
        let z3 = Column::offset_view(&Column::binary_view(&t2x, &t3y, Add).unwrap(), 5).unwrap();
        let z4 = Column::binary_view(&x, &y, Mul).unwrap();
        let w = Column::binary_view(&z1, &y, Sub).unwrap();
        for c in [&z1, &z2, &z3, &z4, &w] { assert!(c.binary_parts().is_some() || c.offset_parts().is_some()); }
        let mut words = vec![0u64; n.div_ceil(64)];
        for r in 0..n { if lcg(&mut s) % 4 != 0 { words[r / 64] |= 1 << (r % 64); } }
        let sel = Selection { count: n, words: Some(&words) };
        let mut obs = residual::Observations::default();
        for c in [&z1, &z2, &z3, &z4, &w] {
            let want: i128 = sel.rows().filter_map(|i| c.get(i)).map(|v| v as i128).sum();
            assert_eq!(run_sum(c, sel, &mut obs, None).unwrap().unwrap_or(0), want);
        }
        // M0 (served free from the mask), SUM(x), SUM(y), SUM(xy): 4 observations
        // (cached terms include the empty monomial), each source read once.
        assert_eq!(obs.computed, 4, "observations must be deduplicated across columns");
        let valid = sel.rows().filter(|&i| x.get(i).is_some() && y.get(i).is_some()).count();
        assert_eq!(obs.value_reads, 4 * valid);
    }

    /// If the checked-order guard cannot certify safety the residual path is
    /// declined and the ordinary fold reports the same overflow.
    #[test]
    fn residual_sum_falls_back_when_unsafe() {
        let n = 64usize;
        let x = Column::from_nullable((0..n).map(|i| Some(i as i64 + 1)).collect());
        let y = Column::from_nullable((0..n).map(|i| Some(2 * i as i64 + 1)).collect());
        let z = Column::binary_view(&x, &y, crate::predicate::ViewOp::Add).unwrap();
        let sel = Selection { count: n, words: None };
        let flat = Column::from_nullable(z.materialize());
        let near = Some(i128::MAX - 10);
        let a = run_sum(&z, sel, &mut residual::Observations::default(), near);
        let b = run_sum(&flat, sel, &mut residual::Observations::default(), near);
        assert!(matches!(a, Err(QueryError::Overflow)) && matches!(b, Err(QueryError::Overflow)));
    }

    /// Measurement (cargo test --release residual_bench -- --ignored --nocapture):
    /// five residual SUMs, shared-observation views vs materialized targets.
    #[test]
    #[ignore]
    fn residual_bench() {
        use crate::predicate::ViewOp::*;
        let n = BLOCK_ROWS;
        let mut s = 3u64;
        let x = Column::from_nullable((0..n).map(|_| if lcg(&mut s) % 9 == 0 { None } else { Some((lcg(&mut s) % 1000) as i64) }).collect());
        let y = Column::from_nullable((0..n).map(|_| if lcg(&mut s) % 6 == 0 { None } else { Some((lcg(&mut s) % 1000) as i64) }).collect());
        let two = Column::constant(Some(2), n);
        let three = Column::constant(Some(3), n);
        let z1 = Column::binary_view(&x, &y, Add).unwrap();
        let z2 = Column::binary_view(&x, &y, Sub).unwrap();
        let z3 = Column::offset_view(&Column::binary_view(&Column::binary_view(&two, &x, Mul).unwrap(),
            &Column::binary_view(&three, &y, Mul).unwrap(), Add).unwrap(), 5).unwrap();
        let z4 = Column::binary_view(&x, &y, Mul).unwrap();
        let w = Column::binary_view(&z1, &y, Sub).unwrap();
        let views = [z1, z2, z3, z4, w];
        let flats: Vec<Column> = views.iter().map(|v| Column::from_nullable(v.materialize())).collect();
        let sel = Selection { count: n, words: None };
        let time = |f: &mut dyn FnMut()| { let mut best = u128::MAX; for _ in 0..200 { let t = std::time::Instant::now(); f(); best = best.min(t.elapsed().as_micros()); } best };
        let mut r1 = vec![]; let mut r2 = vec![];
        let tv = time(&mut || { let mut o = residual::Observations::default(); r1 = views.iter().map(|c| run_sum(c, sel, &mut o, None).unwrap()).collect(); });
        let tm = time(&mut || { r2 = flats.iter().map(|c| run_sum(c, sel, &mut residual::Observations::default(), None).unwrap()).collect(); });
        assert_eq!(r1, r2);
        let valid = (0..n).filter(|&i| x.get(i).is_some() && y.get(i).is_some()).count();
        eprintln!("rows {n} jointly valid {valid}");
        // The crate forbids unsafe, so no counting allocator: target bytes are structural.
        let target_bytes: usize = flats.iter().map(|c| 8 * c.len() + c.validity_words().map_or(0, |w| 8 * w.len())).sum();
        eprintln!("view path:    exec {tv} us, persistent target bytes 0 (mask {} B), source reads 4*{valid}", 8 * n.div_ceil(64));
        eprintln!("materialized: exec {tm} us, persistent target bytes {target_bytes}, target reads 5*{valid} per exec (+10*{n} source reads at load)");
    }
}


#[cfg(test)]
mod snapshot_index_tests{
    use super::*;
    use crate::predicate::{Atom,Compare};
    fn block(values:Vec<i64>)->PredicateBlock{
        let n=values.len();
        PredicateBlock::from_columns(n,vec![Column::from_values(values)],CacheLimit{entries:8,bitmap_bytes:4096}).unwrap()
    }
    fn eq(value:i64)->Predicate{Predicate::Atom(Atom::Compare{column:0,op:Compare::Eq,value:Some(value)})}
    fn hit(table:&mut Table,value:i64)->Vec<usize>{
        let program=FilterProgram::compile(1,&eq(value)).unwrap();let mut ids=Vec::new();
        table.visit_indexed(Some(&program),|id,_,_|{ids.push(id);Ok(())}).unwrap();ids
    }
    #[test]
    fn exact_postings_and_snapshot_layout_guard(){
        let mut table=Table::new(1,vec![block(vec![1,3]),block(vec![2,4])]).unwrap();
        table.configure_index_keys(vec![vec![0]]);
        assert_eq!(hit(&mut table,3),vec![0]);
        let old_index=table.index_memo.lock().unwrap()[0].clone();
        assert_eq!(old_index.postings.get(&vec![2]),Some(&vec![1]));
        let mut snapshot=table.query_view(CacheLimit{entries:8,bitmap_bytes:4096}).unwrap();
        assert!(old_index.matches(&snapshot,&[0]));
        table.blocks[0]=block(vec![2,5]);
        assert!(!old_index.matches(&table,&[0]));
        assert_eq!(hit(&mut table,2),vec![0,1]);
        let updated=table.index_memo.lock().unwrap()[0].clone();
        assert!(Arc::ptr_eq(&old_index.supports[1],&updated.supports[1]));
        assert!(!Arc::ptr_eq(&old_index.supports[0],&updated.supports[0]));
        assert_eq!(hit(&mut snapshot,3),vec![0]);
        assert!(hit(&mut table,3).is_empty());
    }
    #[test]
    fn disjunction_and_negation_cannot_prune_by_nonnecessary_atom(){
        let mut table=Table::new(1,vec![block(vec![1]),block(vec![2]),block(vec![3])]).unwrap();
        table.configure_index_keys(vec![vec![0]]);
        let predicate=Predicate::Or(Box::new(eq(1)),Box::new(eq(2)));
        let program=FilterProgram::compile(1,&predicate).unwrap();
        assert!(table.index_candidates(Some(&program)).unwrap().is_none());
        let mut ids=Vec::new();table.visit_indexed(Some(&program),|id,_,_|{ids.push(id);Ok(())}).unwrap();
        assert_eq!(ids,vec![0,1]);
        let program=FilterProgram::compile(1,&Predicate::Not(Box::new(eq(1)))).unwrap();
        assert!(table.index_candidates(Some(&program)).unwrap().is_none());
    }

    #[test]
    fn composite_prefix_and_final_range_preserve_exact_tuple_support(){
        let make=|a:Vec<i64>,b:Vec<i64>|PredicateBlock::from_columns(a.len(),
            vec![Column::from_values(a),Column::from_values(b)],CacheLimit{entries:8,bitmap_bytes:4096}).unwrap();
        let mut table=Table::new(2,vec![make(vec![1,2],vec![8,9]),make(vec![1,2],vec![9,8])]).unwrap();
        table.configure_index_keys(vec![vec![0,1]]);
        let predicate=Predicate::And(Box::new(eq(1)),Box::new(Predicate::Atom(
            Atom::Compare{column:1,op:Compare::Ge,value:Some(9)})));
        let program=FilterProgram::compile(2,&predicate).unwrap();
        assert_eq!(table.index_candidates(Some(&program)).unwrap(),Some(vec![false,true]));
        let mut ids=Vec::new();table.visit_indexed(Some(&program),|id,_,_|{ids.push(id);Ok(())}).unwrap();
        assert_eq!(ids,vec![1]);
        let prefix=FilterProgram::compile(2,&eq(1)).unwrap();
        assert_eq!(table.index_candidates(Some(&prefix)).unwrap(),Some(vec![true,true]));
        let unsupported=FilterProgram::compile(2,&Predicate::Atom(Atom::Compare{
            column:1,op:Compare::Eq,value:Some(9)})).unwrap();
        assert!(table.index_candidates(Some(&unsupported)).unwrap().is_none());
    }
    #[test]
    fn append_reuses_existing_block_supports(){
        let mut table=Table::new(1,vec![block(vec![1,2]),block(vec![3,4])]).unwrap();
        table.configure_index_keys(vec![vec![0]]);
        assert_eq!(hit(&mut table,4),vec![1]);
        let old=table.index_memo.lock().unwrap()[0].clone();
        table.blocks.push(block(vec![4,5]));
        assert_eq!(hit(&mut table,4),vec![1,2]);
        let new=table.index_memo.lock().unwrap()[0].clone();
        assert!(Arc::ptr_eq(&old.supports[0],&new.supports[0]));
        assert!(Arc::ptr_eq(&old.supports[1],&new.supports[1]));
    }

    #[test]
    fn persisted_supports_are_reused_and_invalid_coverage_is_rejected(){
        let mut table=Table::new(1,vec![block(vec![1,3]),block(vec![2,4])]).unwrap();
        table.configure_index_keys(vec![vec![0]]);
        let mut budget=MAX_PERSISTED_INDEX_BYTES;
        let records=table.export_index_supports(&[vec![0]],&mut budget).unwrap();
        assert_eq!(records.len(),1);
        let mut reopened=Table::new(1,vec![block(vec![1,3]),block(vec![2,4])]).unwrap();
        reopened.configure_index_keys(vec![vec![0]]);
        reopened.install_index_supports(records).unwrap();
        let cached=reopened.index_memo.lock().unwrap()[0].clone();
        assert_eq!(hit(&mut reopened,4),vec![1]);
        assert!(Arc::ptr_eq(&cached,&reopened.index_memo.lock().unwrap()[0]));
        let invalid=PersistedIndex{lanes:vec![0],supports:vec![
            Arc::from(vec![vec![1]]),Arc::from(vec![vec![2],vec![4]])]};
        assert!(reopened.install_index_supports(vec![invalid]).is_err());
        assert_eq!(hit(&mut reopened,3),vec![0]);
    }
}
