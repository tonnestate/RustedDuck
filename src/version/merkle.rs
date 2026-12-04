//! Persistent compressed binary Merkle trie for version snapshots.
//! Routing uses a domain-separated key hash; leaves retain exact keys.
//! Equal routing hashes are resolved by an ordered collision bucket.
//! Branch depth is at most 256, independent of insertion order.
use super::*;
use sha2::{Digest,Sha256};
mod sync;
pub use sync::{MerkleRecord, MerkleStep, MerklePage, MerkleRequest, MerkleSyncLimits,
    MerkleSyncError, MerkleNodeCache, MerkleLookup};

type Link=Option<Arc<Node>>;
#[derive(Clone,Debug)]
struct Entry{key:ObjectKey,id:ContentId,digest:VersionDigest}
#[derive(Debug)]
enum Body{
    Leaf(Vec<Entry>),
    Branch{bit:u16,left:Arc<Node>,right:Arc<Node>},
}
#[derive(Debug)]
struct Node{
    sample:VersionDigest,
    digest:VersionDigest,
    len:usize,
    nodes:usize,
    body:Body,
}
fn hash_key(key:&ObjectKey)->VersionDigest{
    let mut h=Sha256::new();
    h.update(b"RustedDuck/MVC/snapshot-key/v1\0");
    h.update([reason::key_tag(key.kind)]);
    h.update((key.name.len() as u64).to_le_bytes());
    h.update(key.name.as_bytes());h.finalize().into()
}
fn bit(hash:&VersionDigest,i:u16)->bool{
    hash[usize::from(i)/8]&(0x80>>(i%8))!=0
}
fn differing(a:&VersionDigest,b:&VersionDigest)->u16{
    for i in 0..32{
        let d=a[i]^b[i];
        if d!=0{return (i as u16)*8+d.leading_zeros() as u16;}
    }
    256
}
fn split_bit(node:&Node)->u16{
    match &node.body{Body::Leaf(_)=>256,Body::Branch{bit,..}=>*bit}
}
fn leaf(sample:VersionDigest,entries:Vec<Entry>)->Arc<Node>{
    let mut h=Sha256::new();
    h.update(b"RustedDuck/MVC/snapshot-leaf/v1\0");h.update(sample);
    h.update((entries.len() as u64).to_le_bytes());
    for e in &entries{
        h.update([reason::key_tag(e.key.kind)]);
        h.update((e.key.name.len() as u64).to_le_bytes());
        h.update(e.key.name.as_bytes());h.update(e.digest);
    }
    Arc::new(Node{sample,digest:h.finalize().into(),len:entries.len(),nodes:1,body:Body::Leaf(entries)})
}
fn branch(at:u16,left:Arc<Node>,right:Arc<Node>)->Arc<Node>{
    debug_assert!(!bit(&left.sample,at)&&bit(&right.sample,at));
    let mut h=Sha256::new();h.update(b"RustedDuck/MVC/snapshot-branch/v1\0");
    h.update(at.to_le_bytes());h.update(left.digest);h.update(right.digest);
    Arc::new(Node{sample:left.sample,digest:h.finalize().into(),len:left.len+right.len,
        nodes:1+left.nodes+right.nodes,body:Body::Branch{bit:at,left,right}})
}
fn insert(node:&Arc<Node>,route:VersionDigest,entry:Entry)->(Arc<Node>,Option<ContentId>){
    let d=differing(&node.sample,&route);
    if d<split_bit(node){
        let new=leaf(route,vec![entry]);
        return (if bit(&route,d){branch(d,node.clone(),new)}else{branch(d,new,node.clone())},None);
    }
    match &node.body{
        Body::Leaf(entries)=>{
            debug_assert_eq!(d,256);
            let mut next=entries.clone();
            let old=match next.binary_search_by(|e|e.key.cmp(&entry.key)){
                Ok(i)=>{
                    let old=next[i].id;
                    if old==entry.id{return (node.clone(),Some(old));}
                    next[i]=entry;Some(old)
                }
                Err(i)=>{next.insert(i,entry);None}
            };
            (leaf(route,next),old)
        }
        Body::Branch{bit:at,left,right}=>{
            if bit(&route,*at){
                let (next,old)=insert(right,route,entry);
                if Arc::ptr_eq(&next,right){(node.clone(),old)}
                else{(branch(*at,left.clone(),next),old)}
            }else{
                let (next,old)=insert(left,route,entry);
                if Arc::ptr_eq(&next,left){(node.clone(),old)}
                else{(branch(*at,next,right.clone()),old)}
            }
        }
    }
}
fn remove(node:&Arc<Node>,route:&VersionDigest,key:&ObjectKey)->(Link,Option<ContentId>){
    if differing(&node.sample,route)<split_bit(node){return (Some(node.clone()),None);}
    match &node.body{
        Body::Leaf(entries)=>{
            let Ok(i)=entries.binary_search_by(|e|e.key.cmp(key))else{return (Some(node.clone()),None);};
            let old=entries[i].id;
            if entries.len()==1{return (None,Some(old));}
            let mut next=entries.clone();next.remove(i);
            (Some(leaf(*route,next)),Some(old))
        }
        Body::Branch{bit:at,left,right}=>{
            let (next,old)=if bit(route,*at){remove(right,route,key)}else{remove(left,route,key)};
            if old.is_none(){return (Some(node.clone()),None);}
            let next=if bit(route,*at){
                next.map_or_else(||left.clone(),|r|branch(*at,left.clone(),r))
            }else{
                next.map_or_else(||right.clone(),|l|branch(*at,l,right.clone()))
            };
            (Some(next),old)
        }
    }
}
fn collect<'a>(node:&'a Node,out:&mut Vec<(&'a ObjectKey,&'a ContentId)>){
    match &node.body{
        Body::Leaf(entries)=>out.extend(entries.iter().map(|e|(&e.key,&e.id))),
        Body::Branch{left,right,..}=>{collect(left,out);collect(right,out);}
    }
}

/// Immutable-root snapshot with copy-on-write path updates inside the store.
/// Iteration is in ObjectKey order, with temporary sorted references;
/// point lookup and structural diffs do not materialize a map.
#[derive(Clone,Debug,Default)]
pub struct Snapshot{root:Link}
impl Snapshot{
    pub fn new()->Self{Self::default()}
    pub fn len(&self)->usize{self.root.as_ref().map_or(0,|n|n.len)}
    pub fn is_empty(&self)->bool{self.root.is_none()}
    pub fn node_count(&self)->usize{self.root.as_ref().map_or(0,|n|n.nodes)}
    pub fn get(&self,key:&ObjectKey)->Option<&ContentId>{
        let route=hash_key(key);let mut node=self.root.as_deref()?;
        loop{
            if differing(&node.sample,&route)<split_bit(node){return None;}
            match &node.body{
                Body::Leaf(entries)=>return entries.binary_search_by(|e|e.key.cmp(key)).ok().map(|i|&entries[i].id),
                Body::Branch{bit:at,left,right}=>node=if bit(&route,*at){right}else{left},
            }
        }
    }
    pub fn contains_key(&self,key:&ObjectKey)->bool{self.get(key).is_some()}
    pub fn iter(&self)->impl Iterator<Item=(&ObjectKey,&ContentId)>{
        let mut entries=Vec::with_capacity(self.len());
        if let Some(node)=&self.root{collect(node,&mut entries);}
        entries.sort_unstable_by(|a,b|a.0.cmp(b.0));entries.into_iter()
    }
    pub fn keys(&self)->impl Iterator<Item=&ObjectKey>{self.iter().map(|(k,_)|k)}
    /// Canonical commitment to exact object keys and their content digests,
    /// independent of local ContentIds and insertion/deletion history.
    pub fn merkle_digest(&self)->VersionDigest{
        self.root.as_ref().map_or_else(||{
            let mut h=Sha256::new();h.update(b"RustedDuck/MVC/snapshot-empty/v1\0");h.finalize().into()
        },|n|n.digest)
    }
    pub(super) fn insert(&mut self,key:ObjectKey,id:ContentId,digest:VersionDigest)->Option<ContentId>{
        let route=hash_key(&key);let entry=Entry{key,id,digest};
        let (next,old)=match &self.root{
            Some(node)=>insert(node,route,entry),
            None=>(leaf(route,vec![entry]),None),
        };
        self.root=Some(next);old
    }
    pub(super) fn remove(&mut self,key:&ObjectKey)->Option<ContentId>{
        let (next,old)=remove(self.root.as_ref()?,&hash_key(key),key);
        self.root=next;old
    }
    pub(super) fn changes(&self,other:&Self)->(Vec<Change>,SnapshotDiffStats){
        let mut out=Vec::new();let mut stats=SnapshotDiffStats::default();
        diff(self.root.as_ref(),other.root.as_ref(),&mut out,&mut stats);
        out.sort_unstable_by(|a,b|a.key.cmp(&b.key));(out,stats)
    }
}
impl std::ops::Index<&ObjectKey> for Snapshot{
    type Output=ContentId;
    fn index(&self,key:&ObjectKey)->&ContentId{self.get(key).expect("snapshot key")}
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct SnapshotDiffStats{
    pub compared_subtrees:usize,
    pub shared_subtrees:usize,
    /// Logical entries skipped by exact pointer identity, not hash equality.
    pub skipped_entries:usize,
}
fn emit(node:&Node,added:bool,out:&mut Vec<Change>){
    match &node.body{
        Body::Leaf(entries)=>for e in entries{
            out.push(Change{key:e.key.clone(),before:if added{None}else{Some(e.id)},
                after:if added{Some(e.id)}else{None}});
        },
        Body::Branch{left,right,..}=>{emit(left,added,out);emit(right,added,out);}
    }
}
fn diff(a:Option<&Arc<Node>>,b:Option<&Arc<Node>>,out:&mut Vec<Change>,stats:&mut SnapshotDiffStats){
    stats.compared_subtrees+=1;
    let (a,b)=match(a,b){
        (None,None)=>return,
        (Some(a),None)=>{emit(a,false,out);return;}
        (None,Some(b))=>{emit(b,true,out);return;}
        (Some(a),Some(b))=>(a,b),
    };
    if Arc::ptr_eq(a,b){
        stats.shared_subtrees+=1;stats.skipped_entries+=a.len;return;
    }
    let da=split_bit(a);let db=split_bit(b);
    if differing(&a.sample,&b.sample)<da.min(db){
        emit(a,false,out);emit(b,true,out);return;
    }
    match (&a.body,&b.body){
        (Body::Branch{bit:at,left,right},_) if da<db=>{
            if bit(&b.sample,*at){diff(Some(left),None,out,stats);diff(Some(right),Some(b),out,stats);}
            else{diff(Some(left),Some(b),out,stats);diff(Some(right),None,out,stats);}
        }
        (_,Body::Branch{bit:at,left,right}) if db<da=>{
            if bit(&a.sample,*at){diff(None,Some(left),out,stats);diff(Some(a),Some(right),out,stats);}
            else{diff(Some(a),Some(left),out,stats);diff(None,Some(right),out,stats);}
        }
        (Body::Branch{left:al,right:ar,..},Body::Branch{left:bl,right:br,..})=>{
            diff(Some(al),Some(bl),out,stats);diff(Some(ar),Some(br),out,stats);
        }
        (Body::Leaf(al),Body::Leaf(bl))=>{
            let mut a=al.iter().peekable();let mut b=bl.iter().peekable();
            loop{
                let (old,new)=match(a.peek(),b.peek()){
                    (None,None)=>break,
                    (Some(_),None)=>(a.next(),None),
                    (None,Some(_))=>(None,b.next()),
                    (Some(x),Some(y))=>match x.key.cmp(&y.key){
                        std::cmp::Ordering::Less=>(a.next(),None),
                        std::cmp::Ordering::Greater=>(None,b.next()),
                        std::cmp::Ordering::Equal=>(a.next(),b.next()),
                    },
                };
                let before=old.map(|e|e.id);let after=new.map(|e|e.id);
                if before!=after{
                    let key=old.or(new).expect("one entry").key.clone();
                    out.push(Change{key,before,after});
                }
            }
        }
        _=>unreachable!("compressed trie split ordering"),
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn k(i:usize)->ObjectKey{ObjectKey::new(ObjectKind::Fact,format!("key-{i:04}"))}
    fn d(i:usize)->VersionDigest{VersionStore::payload_digest(&i.to_le_bytes())}
    #[test]
    fn canonical_root_and_exact_path_sharing(){
        let mut a=Snapshot::new();let mut b=Snapshot::new();
        for i in 0..1024{a.insert(k(i),ContentId(i),d(i));}
        for i in (0..1024).rev(){b.insert(k(i),ContentId(i+2048),d(i));}
        assert_eq!(a.merkle_digest(),b.merkle_digest());
        assert_eq!(a.node_count(),2047);
        let mut next=a.clone();next.insert(k(42),ContentId(5000),d(5000));
        let (changes,stats)=a.changes(&next);
        assert_eq!(changes,vec![Change{key:k(42),before:Some(ContentId(42)),after:Some(ContentId(5000))}]);
        assert_eq!(stats.skipped_entries,1023);
        assert_ne!(a.merkle_digest(),next.merkle_digest());
        next.insert(k(42),ContentId(42),d(42));
        assert_eq!(a.merkle_digest(),next.merkle_digest());
        assert!(a.changes(&next).0.is_empty());
    }
    #[test]
    fn randomized_differential_against_ordered_map(){
        let mut state=Snapshot::new();let mut reference=BTreeMap::new();
        let mut seed=17u64;
        for i in 0..2000usize{
            seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let key=k((seed>>32)as usize%200);
            let old=state.clone();let before=reference.clone();
            if seed&3==0{assert_eq!(state.remove(&key),reference.remove(&key));}
            else{assert_eq!(state.insert(key.clone(),ContentId(i),d(i)),reference.insert(key,ContentId(i)));}
            assert_eq!(state.iter().map(|(k,v)|(k.clone(),*v)).collect::<BTreeMap<_,_>>(),reference);
            let keys:BTreeSet<_>=before.keys().chain(reference.keys()).collect();
            let expected:Vec<_>=keys.into_iter().filter_map(|k|{
                let a=before.get(k).copied();let b=reference.get(k).copied();
                (a!=b).then(||Change{key:k.clone(),before:a,after:b})
            }).collect();
            assert_eq!(old.changes(&state).0,expected);
            let mut rebuilt=Snapshot::new();
            for (key,id) in &reference{rebuilt.insert(key.clone(),*id,d(id.0));}
            assert_eq!(rebuilt.merkle_digest(),state.merkle_digest());
        }
    }
    #[test]
    fn equal_routing_hash_collision_keeps_exact_keys(){
        let route=[7;32];
        let a=leaf(route,vec![Entry{key:k(1),id:ContentId(1),digest:d(1)}]);
        let (b,old)=insert(&a,route,Entry{key:k(2),id:ContentId(2),digest:d(2)});
        assert_eq!(old,None);assert_eq!(b.len,2);
        let (c,old)=remove(&b,&route,&k(1));
        assert_eq!(old,Some(ContentId(1)));assert_eq!(c.unwrap().len,1);
        let mut out=Vec::new();diff(Some(&a),Some(&b),&mut out,&mut SnapshotDiffStats::default());
        assert_eq!(out,vec![Change{key:k(2),before:None,after:Some(ContentId(2))}]);
    }
}
