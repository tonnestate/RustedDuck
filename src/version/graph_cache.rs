//! Bounded cross-graph memoization of pure operations on exact payloads.
//! Digests accelerate key ordering but never replace byte equality.
//! Cache entries are not persisted and never carry revision authorization.
use super::*;
use std::collections::VecDeque;

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct GraphCacheLimits {
    pub max_entries:usize,
    /// Conservative sum of operand and result payload bytes per entry.
    /// Shared allocations are charged again; metadata overhead is excluded.
    pub max_bytes:usize,
}
impl Default for GraphCacheLimits{
    fn default()->Self{Self{max_entries:256,max_bytes:32*1024*1024}}
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct GraphCacheStats{
    pub hits:u64,
    pub misses:u64,
    pub evictions:u64,
    pub skipped:u64,
    pub entries:usize,
    pub bytes:usize,
}
#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
pub(super) struct Operand{
    digest:VersionDigest,
    payload:Arc<[u8]>,
}
impl Operand{
    pub(super) fn new(digest:VersionDigest,payload:Arc<[u8]>)->Self{Self{digest,payload}}
}
#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
pub(super) struct GraphCacheKey{
    op:GraphOp,
    operands:Vec<Operand>,
}
impl GraphCacheKey{
    pub(super) fn new(op:GraphOp,mut operands:Vec<Operand>)->Self{
        if op.commutative(){operands.sort_unstable();}
        Self{op,operands}
    }
    fn bytes(&self)->Option<usize>{
        self.operands.iter().try_fold(0usize,|n,p|n.checked_add(p.payload.len()))
    }
}
#[derive(Debug)]
struct Entry{
    payload:Arc<[u8]>,
    digest:VersionDigest,
    lanes:usize,
    bytes:usize,
}
#[derive(Debug)]
pub(super) struct GraphCache{
    limits:GraphCacheLimits,
    stats:GraphCacheStats,
    entries:BTreeMap<GraphCacheKey,Entry>,
    fifo:VecDeque<GraphCacheKey>,
}
impl Default for GraphCache{
    fn default()->Self{Self::new(GraphCacheLimits::default())}
}
impl GraphCache{
    pub(super) fn clear(&mut self){*self=Self::new(self.limits);}
    pub(super) fn new(limits:GraphCacheLimits)->Self{
        Self{limits,stats:GraphCacheStats::default(),entries:BTreeMap::new(),fifo:VecDeque::new()}
    }
    pub(super) fn stats(&self)->GraphCacheStats{self.stats}
    pub(super) fn get(&mut self,key:&GraphCacheKey,limits:ReasonLimits)
        ->Result<Option<(Arc<[u8]>,VersionDigest)>,ReasonError>{
        if let Some(e)=self.entries.get(key){
            if e.lanes>limits.max_lanes{return Err(ReasonError::Limit("cached graph input lanes"));}
            if e.payload.len()>limits.max_output_bytes{return Err(ReasonError::Limit("graph intermediate bytes"));}
            self.stats.hits=self.stats.hits.saturating_add(1);
            return Ok(Some((Arc::clone(&e.payload),e.digest)));
        }
        self.stats.misses=self.stats.misses.saturating_add(1);Ok(None)
    }
    pub(super) fn insert(&mut self,key:GraphCacheKey,payload:Arc<[u8]>,digest:VersionDigest,lanes:usize){
        if self.entries.contains_key(&key){return;}
        let Some(bytes)=key.bytes().and_then(|n|n.checked_add(payload.len()))else{
            self.stats.skipped=self.stats.skipped.saturating_add(1);return;
        };
        if self.limits.max_entries==0||bytes>self.limits.max_bytes{
            self.stats.skipped=self.stats.skipped.saturating_add(1);return;
        }
        while self.entries.len()>=self.limits.max_entries||bytes>self.limits.max_bytes-self.stats.bytes{
            let old=self.fifo.pop_front().expect("graph cache FIFO invariant");
            let entry=self.entries.remove(&old).expect("graph cache entry invariant");
            self.stats.bytes-=entry.bytes;
            self.stats.evictions=self.stats.evictions.saturating_add(1);
        }
        self.fifo.push_back(key.clone());
        self.entries.insert(key,Entry{payload,digest,lanes,bytes});
        self.stats.bytes+=bytes;self.stats.entries=self.entries.len();
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn operand(bytes:&[u8])->Operand{
        Operand::new(VersionStore::payload_digest(bytes),Arc::from(bytes))
    }
    #[test]
    fn exact_key_even_for_forged_equal_digests(){
        let a=operand(b"a");let b=operand(b"b");
        let forged=Operand::new(a.digest,Arc::from(&b"b"[..]));
        assert_ne!(a,forged);
        assert_eq!(GraphCacheKey::new(GraphOp::IntegerAdd,vec![a.clone(),b.clone()]),
            GraphCacheKey::new(GraphOp::IntegerAdd,vec![b.clone(),a.clone()]));
        assert_ne!(GraphCacheKey::new(GraphOp::IntegerSubtract,vec![a.clone(),b.clone()]),
            GraphCacheKey::new(GraphOp::IntegerSubtract,vec![b,a]));
    }
    #[test]
    fn budget_charges_keys_and_values_and_revalidates_lanes(){
        let mut c=GraphCache::new(GraphCacheLimits{max_entries:2,max_bytes:6});
        let key=|v:&[u8]|GraphCacheKey::new(GraphOp::Kernel(ReasonOp::Sum),vec![operand(v)]);
        let result=Arc::<[u8]>::from(&b"12"[..]);let d=VersionStore::payload_digest(&result);
        c.insert(key(b"a"),result.clone(),d,5);
        c.insert(key(b"b"),result.clone(),d,5);
        assert_eq!(c.stats().bytes,6);
        c.insert(key(b"c"),result.clone(),d,5);
        assert_eq!(c.stats().evictions,1);
        assert!(c.get(&key(b"a"),ReasonLimits::default()).unwrap().is_none());
        assert!(c.get(&key(b"c"),ReasonLimits{max_lanes:4,..ReasonLimits::default()}).is_err());
        assert!(c.get(&key(b"c"),ReasonLimits{max_output_bytes:1,..ReasonLimits::default()}).is_err());
        assert_eq!(c.get(&key(b"c"),ReasonLimits::default()).unwrap(),Some((result.clone(),d)));
        c.insert(key(b"12345"),result,d,5);
        assert_eq!(c.stats().skipped,1);assert_eq!(c.stats().entries,2);
    }
}
