//! Store-local exact memoization for deterministic algebraic operations.
//! Never persists trusted results: a reopened archive starts cold.
//! Keys use immutable interned ContentIds, not hash equality. No authorization
//! or revision freshness decision is cached.

use super::*;
use std::collections::VecDeque;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReasonCacheLimits {
    pub max_entries:usize,
    /// Sum of canonical encoded result sizes, excluding allocator overhead.
    pub max_result_bytes:usize,
}
impl Default for ReasonCacheLimits {
    fn default()->Self {Self{max_entries:256,max_result_bytes:16*1024*1024}}
}
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ReasonCacheStats {
    pub hits:u64,
    pub misses:u64,
    pub evictions:u64,
    pub skipped:u64,
    pub entries:usize,
    pub result_bytes:usize,
}
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct CacheKey {
    operation:ReasonOp,
    inputs:Vec<ContentId>,
}
impl CacheKey {
    pub(super) fn new(operation:ReasonOp,mut inputs:Vec<ContentId>)->Self {
        // Only these explicitly symmetric operations may reorder operands.
        // Preserve the caller's original operand order in the receipt.
        match operation {
            ReasonOp::Dot|ReasonOp::Add|ReasonOp::Equal|
            ReasonOp::Gf2Intersection|ReasonOp::Gf2SpanEqual=>inputs.sort_unstable(),
            ReasonOp::Sum|ReasonOp::Gf2Rank=>{},
        }
        Self{operation,inputs}
    }
}
#[derive(Debug)]
struct Entry {
    value:ReasonValue,
    lanes:usize,
    size:usize,
}
#[derive(Debug)]
pub(super) struct ReasonCache {
    limits:ReasonCacheLimits,
    stats:ReasonCacheStats,
    entries:BTreeMap<CacheKey,Entry>,
    fifo:VecDeque<CacheKey>,
}
impl Default for ReasonCache {
    fn default()->Self{Self::new(ReasonCacheLimits::default())}
}
impl ReasonCache {
    pub(super) fn new(limits:ReasonCacheLimits)->Self {
        Self{limits,stats:ReasonCacheStats::default(),entries:BTreeMap::new(),fifo:VecDeque::new()}
    }
    pub(super) fn stats(&self)->ReasonCacheStats{self.stats}
    /// Strict per-call limits apply even to a successful earlier calculation.
    /// Input byte limits and revision audits are enforced before lookup.
    pub(super) fn get(&mut self,key:&CacheKey,limits:ReasonLimits)
        ->Result<Option<ReasonValue>,ReasonError>{
        if let Some(entry)=self.entries.get(key){
            if entry.lanes>limits.max_lanes{return Err(ReasonError::Limit("cached input lanes"));}
            if entry.size>limits.max_output_bytes{return Err(ReasonError::Limit("output bytes"));}
            self.stats.hits=self.stats.hits.saturating_add(1);
            return Ok(Some(entry.value.clone()));
        }
        self.stats.misses=self.stats.misses.saturating_add(1);
        Ok(None)
    }
    pub(super) fn insert(&mut self,key:CacheKey,value:&ReasonValue,lanes:usize,size:usize){
        if self.entries.contains_key(&key){return;}
        if self.limits.max_entries==0||size>self.limits.max_result_bytes{
            self.stats.skipped=self.stats.skipped.saturating_add(1);return;
        }
        // FIFO admission avoids unbounded metadata and timestamp counters.
        while self.entries.len()>=self.limits.max_entries||
            size>self.limits.max_result_bytes-self.stats.result_bytes {
            let Some(old)=self.fifo.pop_front()else{
                self.stats.skipped=self.stats.skipped.saturating_add(1);return;
            };
            let entry=self.entries.remove(&old).expect("cache FIFO invariant");
            self.stats.result_bytes-=entry.size;
            self.stats.evictions=self.stats.evictions.saturating_add(1);
        }
        self.entries.insert(key.clone(),Entry{value:value.clone(),lanes,size});
        self.fifo.push_back(key);
        self.stats.result_bytes+=size;
        self.stats.entries=self.entries.len();
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_key_symmetry_and_operation_separation(){
        let a=ContentId(0);let b=ContentId(1);
        assert_eq!(CacheKey::new(ReasonOp::Dot,vec![a,b]),CacheKey::new(ReasonOp::Dot,vec![b,a]));
        assert_ne!(CacheKey::new(ReasonOp::Dot,vec![a,b]),CacheKey::new(ReasonOp::Add,vec![a,b]));
        assert_ne!(CacheKey::new(ReasonOp::Dot,vec![a,b]),CacheKey::new(ReasonOp::Dot,vec![a,a]));
    }
    #[test]
    fn fifo_eviction_and_byte_limits(){
        let mut c=ReasonCache::new(ReasonCacheLimits{max_entries:2,max_result_bytes:48});
        let key=|i|CacheKey::new(ReasonOp::Sum,vec![ContentId(i)]);
        let l=ReasonLimits::default();
        for i in 0..3{
            c.insert(key(i),&ReasonValue::Integer(i as i128),1,24);
        }
        assert_eq!(c.stats().entries,2);
        assert_eq!(c.stats().result_bytes,48);
        assert_eq!(c.stats().evictions,1);
        assert!(c.get(&key(0),l).unwrap().is_none());
        assert_eq!(c.get(&key(2),l).unwrap(),Some(ReasonValue::Integer(2)));
        assert!(c.get(&key(2),ReasonLimits{max_lanes:0,..l}).is_err());
        assert!(c.get(&key(2),ReasonLimits{max_output_bytes:23,..l}).is_err());
        assert_eq!(c.stats().hits,1);
        c.insert(key(3),&ReasonValue::Vector(vec![0;100]),100,816);
        assert_eq!(c.stats().skipped,1);
        assert_eq!(c.stats().entries,2);
    }
}
