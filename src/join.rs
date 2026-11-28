//! Physical equality joins over immutable native blocks. Build only keys
//! and row references; gather projected payloads at the output boundary.
//! No SQL binder, concurrent mutation, spill, or residual ON predicates.
use crate::predicate::{CacheLimit, Column, FilterProgram, Predicate, PredicateBlock};
use crate::query::{QueryError, Table, BLOCK_ROWS};
use std::collections::HashMap;
use std::sync::Arc;
use std::cell::Cell;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JoinKind { Inner, Left, Full, Semi, Anti }

/// Limits are counts, not a byte/RSS cap. A streaming sink can observe
/// earlier batches before an error; it must handle partial output.
#[derive(Clone, Copy, Debug)]
pub struct JoinLimits {
    pub max_build_rows: usize,
    pub max_output_rows: u128,
}

pub struct PreparedJoin {
    kind: JoinKind,
    left_width: usize,
    right_width: usize,
    left_keys: Vec<usize>,
    right_keys: Vec<usize>,
    left_maps:Vec<Option<Arc<[i64]>>>,
    right_maps:Vec<Option<Arc<[i64]>>>,
    left_projection: Vec<usize>,
    right_projection: Vec<usize>,
    left_filter: Option<FilterProgram>,
    right_filter: Option<FilterProgram>,
    limits: JoinLimits,
}

impl PreparedJoin {
    /// Input filters are applied to each relation BEFORE the join. In
    /// particular a right filter is not a post-LEFT-JOIN WHERE condition.
    pub fn compile(
        kind: JoinKind, left_width:usize, right_width:usize,
        keys:&[(usize,usize)], left_projection:&[usize],right_projection:&[usize],
        left_filter:Option<&Predicate>,right_filter:Option<&Predicate>,limits:JoinLimits,
    )->Result<Self,QueryError> {
        if keys.is_empty() || (matches!(kind,JoinKind::Semi|JoinKind::Anti) && !right_projection.is_empty()) {
            return Err(QueryError::InvalidBindings);
        }
        for &(l,r) in keys {
            if l>=left_width {return Err(QueryError::MissingColumn(l));}
            if r>=right_width {return Err(QueryError::MissingColumn(r));}
        }
        for &c in left_projection {
            if c>=left_width {return Err(QueryError::MissingColumn(c));}
        }
        for &c in right_projection {
            if c>=right_width {return Err(QueryError::MissingColumn(c));}
        }
        Ok(Self {
            kind,left_width,right_width,
            left_keys:keys.iter().map(|p|p.0).collect(),
            right_keys:keys.iter().map(|p|p.1).collect(),
            left_maps:vec![None;keys.len()],right_maps:vec![None;keys.len()],
            left_projection:left_projection.to_vec(),right_projection:right_projection.to_vec(),
            left_filter:left_filter.map(|p|FilterProgram::compile(left_width,p)).transpose()?,
            right_filter:right_filter.map(|p|FilterProgram::compile(right_width,p)).transpose()?,
            limits,
        })
    }

    // The SQL binder certifies that these maps identify equal logical
    // values. Payloads and local filters keep their original coordinates.
    pub(crate) fn with_recodes(mut self,left:Vec<Option<Arc<[i64]>>>,right:Vec<Option<Arc<[i64]>>>)
        ->Result<Self,QueryError>
    {
        if left.len()!=self.left_keys.len()||right.len()!=self.right_keys.len()||
            left.iter().zip(&right).any(|(a,b)|a.is_some()!=b.is_some()){
            return Err(QueryError::InvalidBindings);
        }
        self.left_maps=left;self.right_maps=right;Ok(self)
    }

    pub fn output_width(&self)->usize {self.left_projection.len()+self.right_projection.len()}

    fn validate(&self,left:&Table,right:&Table)->Result<(),QueryError> {
        if left.column_count()!=self.left_width || right.column_count()!=self.right_width {
            return Err(QueryError::SchemaWidth);
        }
        Ok(())
    }

    /// Build a physical join index and stream projected blocks of at most
    /// BLOCK_ROWS. Output order is not a SQL ORDER BY contract.
    pub fn execute<F>(&self,left:&mut Table,right:&mut Table,cache:CacheLimit,mut sink:F)
        ->Result<(),QueryError>
    where F:FnMut(PredicateBlock)->Result<(),QueryError> {
        self.execute_prefix(left,right,cache,None,&mut sink)
    }

    /// The prefix bound is a requested unordered result prefix, not
    /// a silent relaxation of the hard output limit. Once it is filled
    /// no more pairs or payloads are generated.
    pub(crate) fn execute_prefix<F>(&self,left:&mut Table,right:&mut Table,cache:CacheLimit,
        prefix:Option<u128>,mut sink:F)->Result<(),QueryError>
    where F:FnMut(PredicateBlock)->Result<(),QueryError>{
        self.validate(left,right)?;
        if prefix==Some(0){return Ok(());}
        let index=self.build(right,false)?;
        let mut total=0u128;
        left.visit_indexed(self.left_filter.as_ref(),|_,block,selection| {
            if prefix.is_some_and(|p|total>=p){return Ok(());}
            let keys:Vec<&Column>=self.left_keys.iter().map(|&i|block.column(i).expect("bound key")).collect();
            let mut probe=Probe::new(&keys,&index,&self.left_maps)?;
            let mut batch=Output::new();
            'rows: for row in selection.rows() {
                if prefix.is_some_and(|p|total>=p){break;}
                let found=probe.lookup(row)?;
                match self.kind {
                    JoinKind::Inner|JoinKind::Left|JoinKind::Full => {
                        if let Some(matches)=found {
                            if self.kind==JoinKind::Full{matches.matched.set(true);}
                            for &r in &matches.rows {
                                batch.push(row,Some(r),&mut total,self.limits.max_output_rows)?;
                                if batch.left.len()==BLOCK_ROWS {
                                    batch.flush(block,right,self,cache,&mut sink)?;
                                }
                                if prefix.is_some_and(|p|total>=p){break 'rows;}
                            }
                        } else if matches!(self.kind,JoinKind::Left|JoinKind::Full) {
                            batch.push(row,None,&mut total,self.limits.max_output_rows)?;
                        }
                    }
                    JoinKind::Semi if found.is_some() => batch.push(row,None,&mut total,self.limits.max_output_rows)?,
                    JoinKind::Anti if found.is_none() => batch.push(row,None,&mut total,self.limits.max_output_rows)?,
                    _=>{}
                }
                if batch.left.len()==BLOCK_ROWS {batch.flush(block,right,self,cache,&mut sink)?;}
            }
            batch.flush(block,right,self,cache,&mut sink)
        })?;
        // A pure equality key matches every row in its build bucket or
        // none of them. One bit per distinct key is sufficient; NULL
        // keys never enter the index and are always unmatched.
        if self.kind==JoinKind::Full{
            right.visit_indexed(self.right_filter.as_ref(),|_,block,selection|{
                if prefix.is_some_and(|p|total>=p){return Ok(());}
                let keys:Vec<_>=self.right_keys.iter().map(|&c|block.column(c).expect("bound key")).collect();
                let mut probe=Probe::new(&keys,&index,&self.right_maps)?;
                let mut rows=Vec::new();
                for row in selection.rows(){
                    if prefix.is_some_and(|p|total>=p){break;}
                    if probe.lookup(row)?.is_some_and(|e|e.matched.get()){continue;}
                    add_total(&mut total,1,self.limits.max_output_rows)?;rows.push(row);
                }
                if !rows.is_empty(){
                    let mut columns:Vec<_>=self.left_projection.iter().map(|_|Column::constant(None,rows.len())).collect();
                    for &c in &self.right_projection{columns.push(block.column(c).expect("bound projection").take(&rows)?);}
                    sink(PredicateBlock::from_columns(rows.len(),columns,cache)?)?;
                }
                Ok(())
            })?;
        }
        Ok(())
    }

    /// COUNT(*) over the join without generating joined rows. The
    /// build index stores counts only; probe multiplicities are reduced
    /// per block, then combined with the exact matching build count.
    pub fn count(&self,left:&mut Table,right:&mut Table)->Result<u128,QueryError> {
        self.validate(left,right)?;
        let index=self.build(right,true)?;
        let mut total=0u128;
        left.visit_indexed(self.left_filter.as_ref(),|_,block,selection| {
            let keys:Vec<&Column>=self.left_keys.iter().map(|&i|block.column(i).expect("bound key")).collect();
            let mut probe=Probe::new(&keys,&index,&self.left_maps)?;
            // A uniform tuple (including provably all-NULL keys) needs
            // only one probe and one multiplication for the entire block.
            if let Some(found)=probe.uniform {
                if self.kind==JoinKind::Full{if let Some(e)=found{e.matched.set(true);}}
                let weight=self.weight(found);
                let delta=weight.checked_mul(selection.selected_count() as u128).ok_or(QueryError::Overflow)?;
                return add_total(&mut total,delta,self.limits.max_output_rows);
            }
            // Equal observed build entries have the same continuation
            // weight. Reduce probe rows by that weight before summation.
            // Dictionary resolution is reused by Probe across the block.
            let mut weights=HashMap::<u128,u128>::new();
            for row in selection.rows() {
                let found=probe.lookup(row)?;
                if self.kind==JoinKind::Full{if let Some(e)=found{e.matched.set(true);}}
                let weight=self.weight(found);
                if weight!=0 {*weights.entry(weight).or_default()+=1;}
            }
            for (weight,n) in weights {
                let delta=weight.checked_mul(n).ok_or(QueryError::Overflow)?;
                add_total(&mut total,delta,self.limits.max_output_rows)?;
            }
            Ok(())
        })?;
        if self.kind==JoinKind::Full{
            right.visit_indexed(self.right_filter.as_ref(),|_,block,selection|{
                let keys:Vec<_>=self.right_keys.iter().map(|&c|block.column(c).expect("bound key")).collect();
                let mut probe=Probe::new(&keys,&index,&self.right_maps)?;
                if let Some(found)=probe.uniform{
                    if !found.is_some_and(|e|e.matched.get()){
                        add_total(&mut total,selection.selected_count() as u128,self.limits.max_output_rows)?;
                    }
                    return Ok(());
                }
                let mut n=0u128;
                for row in selection.rows(){if !probe.lookup(row)?.is_some_and(|e|e.matched.get()){n+=1;}}
                add_total(&mut total,n,self.limits.max_output_rows)
            })?;
        }
        Ok(total)
    }

    fn weight(&self,entry:Option<&Entry>)->u128 {
        match (self.kind,entry) {
            (JoinKind::Inner,Some(e))|(JoinKind::Left,Some(e))|(JoinKind::Full,Some(e))=>e.count,
            (JoinKind::Left,None)|(JoinKind::Full,None)|(JoinKind::Semi,Some(_))|(JoinKind::Anti,None)=>1,
            _=>0,
        }
    }

    fn build(&self,right:&mut Table,count_only:bool)->Result<Index,QueryError> {
        let mut index=Index::new(right,&self.right_keys,self.right_maps.iter().any(Option::is_some));
        let mut n=0usize;
        let existence=matches!(self.kind,JoinKind::Semi|JoinKind::Anti);
        let store_rows=!count_only && !existence;
        right.visit_indexed(self.right_filter.as_ref(),|block_id,block,selection| {
            let keys:Vec<&Column>=self.right_keys.iter().map(|&i|block.column(i).expect("bound key")).collect();
            let mut key=Vec::with_capacity(keys.len());
            // Constant key count/existence build: no row references needed.
            if !store_rows {
                if let Some(uniform)=uniform_key(&keys,&self.right_maps)? {
                    if let Some(k)=uniform {
                        let amount=selection.selected_count();
                        let e=index.entry(&k);
                        add_build(e,amount,existence,&mut n,self.limits.max_build_rows)?;
                    }
                    return Ok(());
                }
            }
            for row in selection.rows() {
                if !read_key(&keys,&self.right_maps,row,&mut key)? {continue;}
                let e=index.entry(&key);
                add_build(e,1,existence,&mut n,self.limits.max_build_rows)?;
                if store_rows {e.rows.push(RowRef{block:block_id,row});}
            }
            Ok(())
        })?;
        Ok(index)
    }
}

// For existence joins, collapse all duplicate build keys to a
// single support element. The limit counts distinct keys, not rows.
fn add_build(e:&mut Entry,amount:usize,existence:bool,n:&mut usize,limit:usize)->Result<(),QueryError>{
    let delta=if existence{usize::from(e.count==0)}else{amount};
    *n=n.checked_add(delta).ok_or(QueryError::Overflow)?;
    if *n>limit{return Err(QueryError::JoinBuildLimit);}
    if existence{e.count=1;}else{e.count=e.count.checked_add(amount as u128).ok_or(QueryError::Overflow)?;}
    Ok(())
}
fn add_total(total:&mut u128,delta:u128,limit:u128)->Result<(),QueryError> {
    let next=total.checked_add(delta).ok_or(QueryError::Overflow)?;
    if next>limit {return Err(QueryError::JoinOutputLimit);}
    *total=next;
    Ok(())
}

#[derive(Clone,Copy)]
struct RowRef {block:usize,row:usize}
#[derive(Default)]
struct Entry {count:u128,rows:Vec<RowRef>,matched:Cell<bool>}

enum Index {
    Dense {lo:i64,slots:Vec<Option<Entry>>},
    Single(HashMap<i64,Entry>),
    Composite(HashMap<Vec<i64>,Entry>),
}

impl Index {
    fn new(right:&Table,keys:&[usize],recoded:bool)->Self {
        if keys.len()!=1 {return Self::Composite(HashMap::new());}
        // Exact conservative bounds from all blocks, even when filtered.
        // A sparse or very wide domain uses the normal hash index.
        if recoded{return Self::Single(HashMap::new());}
        let bounds=right.column_range(keys[0]);
        let rows=right.logical_rows();
        if let Some((lo,hi))=bounds {
            let span=hi as i128-lo as i128+1;
            if span<=4096 && span<=2*(rows as i128) {
                return Self::Dense{lo,slots:(0..span as usize).map(|_|None).collect()};
            }
        }
        Self::Single(HashMap::new())
    }

    fn entry(&mut self,key:&[i64])->&mut Entry {
        match self {
            Self::Dense{lo,slots}=>slots[(key[0] as i128-*lo as i128) as usize].get_or_insert_with(Entry::default),
            Self::Single(map)=>map.entry(key[0]).or_default(),
            Self::Composite(map)=>{
                if !map.contains_key(key) {map.insert(key.to_vec(),Entry::default());}
                map.get_mut(key).expect("inserted key")
            }
        }
    }

    fn lookup(&self,key:&[i64])->Option<&Entry> {
        match self {
            Self::Dense{lo,slots}=>{
                let pos=usize::try_from(key[0] as i128-*lo as i128).ok()?;
                slots.get(pos)?.as_ref()
            }
            Self::Single(map)=>map.get(&key[0]),
            Self::Composite(map)=>map.get(key),
        }
    }
}

fn mapped(v:i64,map:&Option<Arc<[i64]>>)->Result<i64,QueryError>{
    match map{
        None=>Ok(v),
        Some(m)=>usize::try_from(v).ok().and_then(|i|m.get(i)).copied().ok_or(QueryError::InvalidBindings),
    }
}
fn read_key(columns:&[&Column],maps:&[Option<Arc<[i64]>>],row:usize,out:&mut Vec<i64>)->Result<bool,QueryError>{
    out.clear();
    for (c,m) in columns.iter().zip(maps){
        match c.get(row){Some(v)=>out.push(mapped(v,m)?),None=>return Ok(false)}
    }
    Ok(true)
}
/// Some(None) means at least one key column is all NULL.
fn uniform_key(columns:&[&Column],maps:&[Option<Arc<[i64]>>])->Result<Option<Option<Vec<i64>>>,QueryError>{
    if columns.iter().any(|c|c.range().is_none()){return Ok(Some(None));}
    let mut tuple=Vec::with_capacity(columns.len());
    for (c,m) in columns.iter().zip(maps){
        match c.range(){
            Some((lo,hi)) if lo==hi && c.validity_words().is_none()=>tuple.push(mapped(lo,m)?),
            _=>return Ok(None),
        }
    }
    Ok(Some(Some(tuple)))
}

struct Probe<'a>{
    columns:&'a [&'a Column],
    maps:&'a [Option<Arc<[i64]>>],
    index:&'a Index,
    uniform:Option<Option<&'a Entry>>,
    dictionary:Option<(&'a [i64],&'a [u16],Vec<Option<Option<&'a Entry>>>)>,
    key:Vec<i64>,
}
impl<'a> Probe<'a>{
    fn new(columns:&'a [&'a Column],index:&'a Index,maps:&'a [Option<Arc<[i64]>>])->Result<Self,QueryError>{
        let uniform=uniform_key(columns,maps)?.map(|k|k.and_then(|k|index.lookup(&k)));
        let dictionary=if uniform.is_none() && columns.len()==1{
            columns[0].dictionary_parts().filter(|(d,_)|d.len()<=columns[0].len())
                .map(|(d,c)|(d,c,vec![None;d.len()]))
        }else{None};
        Ok(Self{columns,maps,index,uniform,dictionary,key:Vec::with_capacity(columns.len())})
    }
    fn lookup(&mut self,row:usize)->Result<Option<&'a Entry>,QueryError>{
        if let Some(found)=self.uniform{return Ok(found);}
        if let Some((dict,codes,cache))=&mut self.dictionary{
            if self.columns[0].validity_words().is_some_and(|v|v[row/64]&(1u64<<(row%64))==0){return Ok(None);}
            let code=usize::from(codes[row]);
            if let Some(found)=cache[code]{return Ok(found);}
            let key=mapped(dict[code],&self.maps[0])?;
            let found=self.index.lookup(&[key]);cache[code]=Some(found);
            return Ok(found);
        }
        if !read_key(self.columns,self.maps,row,&mut self.key)?{return Ok(None);}
        Ok(self.index.lookup(&self.key))
    }
}

struct Output {left:Vec<usize>,right:Vec<Option<RowRef>>}
impl Output {
    fn new()->Self {Self{left:Vec::with_capacity(BLOCK_ROWS),right:Vec::with_capacity(BLOCK_ROWS)}}
    fn push(&mut self,l:usize,r:Option<RowRef>,total:&mut u128,limit:u128)->Result<(),QueryError> {
        add_total(total,1,limit)?;
        self.left.push(l);
        self.right.push(r);
        Ok(())
    }
    fn flush<F>(&mut self,left:&PredicateBlock,right:&Table,plan:&PreparedJoin,cache:CacheLimit,sink:&mut F)->Result<(),QueryError>
    where F:FnMut(PredicateBlock)->Result<(),QueryError> {
        if self.left.is_empty() {return Ok(());}
        let mut columns=Vec::with_capacity(plan.output_width());
        for &c in &plan.left_projection {columns.push(left.column(c).expect("bound projection").take(&self.left)?);}
        // If every build reference is in a single block, retain its
        // encoded storage. Mixed blocks or unmatched rows gather only
        // projected values into the bounded output, not entire payloads.
        let common=self.right[0].filter(|r|self.right.iter().all(|v|v.is_some_and(|v|v.block==r.block)));
        let rows=common.map(|_|self.right.iter().map(|v|v.expect("matched reference").row).collect::<Vec<_>>());
        if !plan.right_projection.is_empty() {
            if let (Some(r),Some(rows))=(common,&rows) {
                let source=right.block_at(r.block)?;
                for &c in &plan.right_projection {
                    columns.push(source.column(c).expect("bound projection").take(rows)?);
                }
            } else {
                // Group references per source page; load one at a time.
                let mut groups=std::collections::BTreeMap::<usize,Vec<(usize,usize)>>::new();
                for (i,r) in self.right.iter().enumerate() {
                    if let Some(r)=r {groups.entry(r.block).or_default().push((i,r.row));}
                }
                let mut gathered=vec![vec![None;self.right.len()];plan.right_projection.len()];
                for (id,refs) in groups {
                    let source=right.block_at(id)?;
                    for (dst,&c) in gathered.iter_mut().zip(&plan.right_projection) {
                        let col=source.column(c).expect("bound projection");
                        for &(out,row) in &refs {dst[out]=col.get(row);}
                    }
                }
                columns.extend(gathered.into_iter().map(Column::from_nullable));
            }
        }
        let block=PredicateBlock::from_columns(self.left.len(),columns,cache)?;
        self.left.clear();self.right.clear();
        sink(block)
    }
}
