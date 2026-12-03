//! Shared, typed cache infrastructure for immutable mathematical
//! execution artifacts. Domain-specific exact keys, admission and
//! revalidation remain the responsibility of the caller.
//! No cache hit is an independent proof of mathematical validity.
use std::sync::{Arc,Mutex};

/// Counters shared by all clones of one cache family. Weight is a
/// caller-defined conservative storage proxy, not process RSS.
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct ExecutionCacheStats{
    pub entries:usize,
    pub resident_weight:usize,
    pub hits:u64,
    pub misses:u64,
    pub inserts:u64,
    pub evictions:u64,
    pub rejected:u64,
}
#[derive(Debug)]
struct Entry<K,V>{key:Arc<K>,value:Arc<V>,weight:usize}
#[derive(Debug)]
struct State<K,V>{entries:Vec<Entry<K,V>>,stats:ExecutionCacheStats}
impl<K,V> Default for State<K,V>{
    fn default()->Self{Self{entries:Vec::new(),stats:ExecutionCacheStats::default()}}
}
/// Separate typed namespaces prevent cross-artifact confusion. The
/// cache retains at most CAP entries and LIMIT total admitted weight.
/// Handles held by active computations can outlive cache eviction.
#[derive(Debug)]
pub(crate) struct ExecutionCache<K,V,const CAP:usize,const LIMIT:usize>{
    state:Arc<Mutex<State<K,V>>>,
}
impl<K,V,const CAP:usize,const LIMIT:usize> Clone for ExecutionCache<K,V,CAP,LIMIT>{
    fn clone(&self)->Self{Self{state:self.state.clone()}}
}
impl<K,V,const CAP:usize,const LIMIT:usize> Default for ExecutionCache<K,V,CAP,LIMIT>{
    fn default()->Self{Self{state:Arc::new(Mutex::new(State::default()))}}
}
impl<K:Eq,V,const CAP:usize,const LIMIT:usize> ExecutionCache<K,V,CAP,LIMIT>{
    pub(crate) fn stats(&self)->ExecutionCacheStats{
        self.state.lock().map_or_else(|_|ExecutionCacheStats::default(),|s|s.stats)
    }
    pub(crate) fn len(&self)->usize{self.stats().entries}
    /// Full key equality, never fingerprint-only matching.
    pub(crate) fn get(&self,key:&K)->Option<Arc<V>>{
        let mut s=self.state.lock().ok()?;
        if let Some(i)=s.entries.iter().position(|e|e.key.as_ref()==key){
            let entry=s.entries.remove(i);
            let value=entry.value.clone();
            s.entries.push(entry);
            s.stats.hits=s.stats.hits.saturating_add(1);
            Some(value)
        }else{
            s.stats.misses=s.stats.misses.saturating_add(1);
            None
        }
    }
    /// Candidate handles in oldest-to-newest order. The mutex is released
    /// before the caller performs any mathematical verification or solve.
    /// These handles are NOT exact-key hits.
    pub(crate) fn candidates(&self)->Vec<(Arc<K>,Arc<V>)>{
        self.state.lock().map_or_else(|_|Vec::new(),|s|{
            s.entries.iter().map(|e|(e.key.clone(),e.value.clone())).collect()
        })
    }
    /// Insert a fully constructed immutable artifact. Concurrent producers
    /// may compute the same key; the later valid insertion replaces it.
    /// Rejected oversized artifacts do not evict existing entries.
    pub(crate) fn insert(&self,key:K,value:V,weight:usize)->bool{
        let Ok(mut s)=self.state.lock()else{return false;};
        if CAP==0||weight==0||weight>LIMIT{
            s.stats.rejected=s.stats.rejected.saturating_add(1);
            return false;
        }
        if let Some(i)=s.entries.iter().position(|e|e.key.as_ref()==&key){
            let e=s.entries.remove(i);
            s.stats.resident_weight-=e.weight;
        }
        while s.entries.len()>=CAP||s.stats.resident_weight>LIMIT-weight{
            let e=s.entries.remove(0);
            s.stats.resident_weight-=e.weight;
            s.stats.evictions=s.stats.evictions.saturating_add(1);
        }
        s.entries.push(Entry{key:Arc::new(key),value:Arc::new(value),weight});
        s.stats.resident_weight+=weight;
        s.stats.entries=s.entries.len();
        s.stats.inserts=s.stats.inserts.saturating_add(1);
        true
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_keys_weighted_lru_and_snapshot_handles(){
        let c=ExecutionCache::<Vec<u64>,String,3,10>::default();
        assert!(c.insert(vec![1],"one".into(),4));
        assert!(c.insert(vec![2],"two".into(),4));
        let hold=c.get(&vec![1]).unwrap();
        assert!(c.insert(vec![3],"three".into(),4));
        assert!(c.get(&vec![2]).is_none());
        assert_eq!(hold.as_str(),"one");
        assert_eq!(c.stats().evictions,1);
        assert_eq!(c.stats().resident_weight,8);
        assert!(!c.insert(vec![4],"oversized".into(),11));
        assert_eq!(c.stats().entries,2);
        let keys=c.candidates().into_iter().map(|(k,_)|k[0]).collect::<Vec<_>>();
        assert_eq!(keys,vec![1,3]);
        assert!(c.insert(vec![1],"new".into(),6));
        assert_eq!(hold.as_str(),"one");
        assert_eq!(c.get(&vec![1]).unwrap().as_str(),"new");
        let s=c.stats();
        assert_eq!((s.entries,s.resident_weight,s.hits,s.misses,s.inserts,s.evictions,s.rejected),(2,10,2,1,4,1,1));
    }
    #[test]
    fn clone_shares_accounting_and_concurrent_admission_is_bounded(){
        let c=ExecutionCache::<u64,u64,4,16>::default();
        let mut threads=Vec::new();
        for thread in 0..4{
            let x=c.clone();
            threads.push(std::thread::spawn(move||{
                for i in 0..100{
                    let key=thread*100+i;
                    assert!(x.insert(key,key*2,4));
                    if let Some(v)=x.get(&key){assert_eq!(*v,key*2);}
                }
            }));
        }
        for t in threads{t.join().unwrap();}
        let s=c.stats();
        assert_eq!(s.entries,4);assert_eq!(s.resident_weight,16);
        assert_eq!(s.inserts,400);assert_eq!(s.evictions,396);
        assert_eq!(s.hits+s.misses,400);
    }
    #[test]
    fn zero_capacity_and_oversized_entry_do_not_publish(){
        let c=ExecutionCache::<u8,u8,0,10>::default();
        assert!(!c.insert(1,1,1));assert_eq!(c.len(),0);
        let c=ExecutionCache::<u8,u8,2,0>::default();
        assert!(!c.insert(1,1,0));assert_eq!(c.stats().rejected,1);
    }
}
