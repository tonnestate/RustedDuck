//! Selective snapshot synchronization against a separately trusted root.
//! No local ContentIds cross the boundary. Pages commit to exact keys and
//! content digests; payloads are fetched separately. No network or ACL layer.
use super::*;

#[derive(Clone,Debug,Eq,PartialEq)]
pub enum MerkleRecord{
    Empty,
    Leaf{route:VersionDigest,entries:Vec<Revision>},
    Branch{bit:u16,left:VersionDigest,right:VersionDigest},
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct MerkleStep{
    pub bit:u16,
    pub right:bool,
    pub sibling:VersionDigest,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct MerklePage{
    pub root:VersionDigest,
    pub record:MerkleRecord,
    /// Root-to-node proof steps, including each branch decision.
    pub proof:Vec<MerkleStep>,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct MerkleRequest{
    pub path:Vec<bool>,
    pub expected:VersionDigest,
}
#[derive(Clone,Copy,Debug)]
pub struct MerkleSyncLimits{
    pub max_nodes:usize,
    pub max_key_bytes:usize,
    pub max_leaf_entries:usize,
    pub max_name_bytes:usize,
    pub max_requests:usize,
    pub max_payload_bytes:usize,
}
impl Default for MerkleSyncLimits{
    fn default()->Self{
        Self{max_nodes:65536,max_key_bytes:32*1024*1024,max_leaf_entries:1024,
            max_name_bytes:64*1024,max_requests:4096,max_payload_bytes:32*1024*1024}
    }
}
#[derive(Debug)]
pub enum MerkleSyncError{
    Version(VersionError),
    Invalid(&'static str),
    Limit(&'static str),
    DigestMismatch,
    MissingObject(ObjectKey),
    Collision,
}
impl From<VersionError> for MerkleSyncError{
    fn from(e:VersionError)->Self{Self::Version(e)}
}
type Result<T>=std::result::Result<T,MerkleSyncError>;
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<()>{
    let next=total.checked_add(n).ok_or(MerkleSyncError::Limit(label))?;
    if next>max{return Err(MerkleSyncError::Limit(label));}
    *total=next;Ok(())
}
fn branch_digest(at:u16,left:VersionDigest,right:VersionDigest)->VersionDigest{
    let mut h=Sha256::new();h.update(b"RustedDuck/MVC/snapshot-branch/v1\0");
    h.update(at.to_le_bytes());h.update(left);h.update(right);h.finalize().into()
}
impl MerkleRecord{
    pub fn digest(&self,limits:MerkleSyncLimits)->Result<VersionDigest>{
        match self{
            Self::Empty=>Ok(Snapshot::new().merkle_digest()),
            Self::Branch{bit,left,right}=>{
                if *bit>=256||left==right{return Err(MerkleSyncError::Invalid("branch"));}
                let empty=Snapshot::new().merkle_digest();
                if *left==empty||*right==empty{return Err(MerkleSyncError::Invalid("empty child"));}
                Ok(branch_digest(*bit,*left,*right))
            }
            Self::Leaf{route,entries}=>{
                if entries.is_empty(){return Err(MerkleSyncError::Invalid("empty leaf"));}
                if entries.len()>limits.max_leaf_entries{return Err(MerkleSyncError::Limit("leaf entries"));}
                let mut h=Sha256::new();h.update(b"RustedDuck/MVC/snapshot-leaf/v1\0");h.update(route);
                h.update((entries.len() as u64).to_le_bytes());
                let mut bytes=0;
                for (i,e) in entries.iter().enumerate(){
                    if e.key.name.len()>limits.max_name_bytes{return Err(MerkleSyncError::Limit("name bytes"));}
                    charge(&mut bytes,e.key.name.len(),limits.max_key_bytes,"key bytes")?;
                    if e.key.name.trim().is_empty()||hash_key(&e.key)!=*route||
                        (i>0&&entries[i-1].key>=e.key){
                        return Err(MerkleSyncError::Invalid("leaf key or route"));
                    }
                    h.update([reason::key_tag(e.key.kind)]);
                    h.update((e.key.name.len() as u64).to_le_bytes());h.update(e.key.name.as_bytes());h.update(e.digest);
                }
                Ok(h.finalize().into())
            }
        }
    }
    fn key_bytes(&self)->usize{
        match self{Self::Leaf{entries,..}=>entries.iter().map(|e|e.key.name.len()).sum(),_=>0}
    }
}
impl MerklePage{
    /// Verify the selected record, ordered proof, requested path and target
    /// digest against the independently supplied root. A root sent by an
    /// untrusted peer is not by itself a trust anchor.
    pub fn verify(&self,trusted:VersionDigest,request:&MerkleRequest,limits:MerkleSyncLimits)
        ->Result<VersionDigest>{
        if self.root!=trusted{return Err(MerkleSyncError::DigestMismatch);}
        if self.proof.len()>256||self.proof.len()!=request.path.len(){
            return Err(MerkleSyncError::Invalid("proof length"));
        }
        let digest=self.record.digest(limits)?;
        if digest!=request.expected{return Err(MerkleSyncError::DigestMismatch);}
        if matches!(&self.record,MerkleRecord::Empty)&&!self.proof.is_empty(){
            return Err(MerkleSyncError::Invalid("nested empty"));
        }
        let mut previous=None;
        let empty=Snapshot::new().merkle_digest();
        for (i,p) in self.proof.iter().enumerate(){
            if p.bit>=256||previous.map_or(false,|b|b>=p.bit)||
                p.right!=request.path[i]||p.sibling==empty{
                return Err(MerkleSyncError::Invalid("proof branch"));
            }
            if let MerkleRecord::Leaf{route,..}=&self.record{
                if bit(route,p.bit)!=p.right{return Err(MerkleSyncError::Invalid("leaf path"));}
            }
            previous=Some(p.bit);
        }
        if let MerkleRecord::Branch{bit,..}=&self.record{
            if previous.map_or(false,|p|p>=*bit){return Err(MerkleSyncError::Invalid("branch order"));}
        }
        let mut current=digest;
        for p in self.proof.iter().rev(){
            if current==p.sibling{return Err(MerkleSyncError::Invalid("duplicate child"));}
            current=if p.right{branch_digest(p.bit,p.sibling,current)}
                else{branch_digest(p.bit,current,p.sibling)};
        }
        if current!=trusted{return Err(MerkleSyncError::DigestMismatch);}
        Ok(digest)
    }
}
impl Snapshot{
    /// Serve one node at a positional path from this immutable root.
    /// Expected digest protects callers against accidentally mixing roots.
    pub fn merkle_page(&self,request:&MerkleRequest,limits:MerkleSyncLimits)->Result<MerklePage>{
        if request.path.len()>256{return Err(MerkleSyncError::Limit("path depth"));}
        let root=self.merkle_digest();
        let mut node=self.root.as_deref();
        let mut proof=Vec::with_capacity(request.path.len());
        for &right_side in &request.path{
            let Some(Node{body:Body::Branch{bit,left,right},..})=node else{
                return Err(MerkleSyncError::Invalid("path outside tree"));
            };
            proof.push(MerkleStep{bit:*bit,right:right_side,sibling:if right_side{left.digest}else{right.digest}});
            node=Some(if right_side{right.as_ref()}else{left.as_ref()});
        }
        let record=match node{
            None=>MerkleRecord::Empty,
            Some(Node{body:Body::Branch{bit,left,right},..})=>
                MerkleRecord::Branch{bit:*bit,left:left.digest,right:right.digest},
            Some(Node{sample,body:Body::Leaf(entries),..})=>{
                if entries.len()>limits.max_leaf_entries{return Err(MerkleSyncError::Limit("leaf entries"));}
                let mut bytes=0;
                for e in entries{
                    if e.key.name.len()>limits.max_name_bytes{return Err(MerkleSyncError::Limit("name bytes"));}
                    charge(&mut bytes,e.key.name.len(),limits.max_key_bytes,"key bytes")?;
                }
                MerkleRecord::Leaf{route:*sample,entries:entries.iter().map(|e|Revision{key:e.key.clone(),digest:e.digest}).collect()}
            }
        };
        let page=MerklePage{root,record,proof};
        page.verify(root,request,limits)?;Ok(page)
    }
}
impl VersionStore{
    pub fn merkle_page(&self,at:CommitId,request:&MerkleRequest,limits:MerkleSyncLimits)->Result<MerklePage>{
        self.get_commit(at)?.snapshot().merkle_page(request,limits)
    }
    /// Exact payload fetch scoped to the requested historical snapshot.
    /// The receiver must validate the bytes against the committed digest.
    pub fn merkle_payload(&self,at:CommitId,revision:&Revision,limits:MerkleSyncLimits)->Result<Arc<[u8]>>{
        let id=*self.get_commit(at)?.snapshot().get(&revision.key)
            .ok_or_else(||MerkleSyncError::MissingObject(revision.key.clone()))?;
        if self.content_digest(id)!=Some(revision.digest){return Err(MerkleSyncError::DigestMismatch);}
        let payload=&self.content[id.0];
        if payload.len()>limits.max_payload_bytes{return Err(MerkleSyncError::Limit("payload bytes"));}
        Ok(payload.clone())
    }
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum MerkleLookup{
    Need(MerkleRequest),
    Found(Revision),
    Absent,
}
#[derive(Debug,Default)]
pub struct MerkleNodeCache{
    records:BTreeMap<VersionDigest,MerkleRecord>,
    key_bytes:usize,
}
impl MerkleNodeCache{
    pub fn len(&self)->usize{self.records.len()}
    pub fn is_empty(&self)->bool{self.records.is_empty()}
    pub fn key_bytes(&self)->usize{self.key_bytes}
    /// Verify and admit one page. No state changes on failure.
    pub fn admit(&mut self,trusted:VersionDigest,request:&MerkleRequest,page:MerklePage,
        limits:MerkleSyncLimits)->Result<()>{
        let digest=page.verify(trusted,request,limits)?;
        if let Some(old)=self.records.get(&digest){
            if old!=&page.record{return Err(MerkleSyncError::Collision);}
            return Ok(());
        }
        if self.records.len()>=limits.max_nodes{return Err(MerkleSyncError::Limit("cache nodes"));}
        let mut bytes=self.key_bytes;
        charge(&mut bytes,page.record.key_bytes(),limits.max_key_bytes,"cache key bytes")?;
        self.records.insert(digest,page.record);self.key_bytes=bytes;Ok(())
    }
    /// Return missing frontier pages, not already admitted nodes. Bound the
    /// traversal and fail explicitly rather than silently omit a request.
    pub fn frontier(&self,root:VersionDigest,limits:MerkleSyncLimits)->Result<Vec<MerkleRequest>>{
        let mut stack=vec![(MerkleRequest{path:Vec::new(),expected:root},None)];
        let mut out=Vec::new();let mut visited=0usize;
        while let Some((request,parent))=stack.pop(){
            charge(&mut visited,1,limits.max_nodes,"traversed nodes")?;
            match self.records.get(&request.expected){
                None=>{
                    if out.len()>=limits.max_requests{return Err(MerkleSyncError::Limit("frontier requests"));}
                    out.push(request);
                }
                Some(MerkleRecord::Branch{bit,left,right})=>{
                    if request.path.len()>=256||parent.map_or(false,|p|p>=*bit){
                        return Err(MerkleSyncError::Invalid("branch order"));
                    }
                    let mut l=request.path.clone();l.push(false);
                    let mut r=request.path;r.push(true);
                    stack.push((MerkleRequest{path:r,expected:*right},Some(*bit)));
                    stack.push((MerkleRequest{path:l,expected:*left},Some(*bit)));
                }
                Some(MerkleRecord::Empty) if !request.path.is_empty()=>
                    return Err(MerkleSyncError::Invalid("nested empty")),
                _=>{}
            }
        }
        Ok(out)
    }
    /// Point lookup fetches only the missing route, never unrelated leaves.
    /// Absence is meaningful for a canonical snapshot commitment.
    pub fn lookup(&self,root:VersionDigest,key:&ObjectKey,limits:MerkleSyncLimits)->Result<MerkleLookup>{
        if key.name.len()>limits.max_name_bytes{return Err(MerkleSyncError::Limit("name bytes"));}
        let route=hash_key(key);let mut path=Vec::new();let mut digest=root;let mut previous=None;
        loop{
            if path.len()>256{return Err(MerkleSyncError::Invalid("path depth"));}
            match self.records.get(&digest){
                None=>return Ok(MerkleLookup::Need(MerkleRequest{path,expected:digest})),
                Some(MerkleRecord::Empty)=>{
                    if !path.is_empty(){return Err(MerkleSyncError::Invalid("nested empty"));}
                    return Ok(MerkleLookup::Absent);
                }
                Some(MerkleRecord::Leaf{entries,..})=>{
                    return Ok(match entries.binary_search_by(|e|e.key.cmp(key)){
                        Ok(i)=>MerkleLookup::Found(entries[i].clone()),Err(_)=>MerkleLookup::Absent,
                    });
                }
                Some(MerkleRecord::Branch{bit:at,left,right})=>{
                    if *at>=256||previous.map_or(false,|p|p>=*at){
                        return Err(MerkleSyncError::Invalid("branch order"));
                    }
                    let r=bit(&route,*at);path.push(r);digest=if r{*right}else{*left};previous=Some(*at);
                }
            }
        }
    }
    /// Complete reconstruction of the logical key/digest index. Rebuild a
    /// canonical trie and compare its root, rejecting malformed routing or
    /// duplicate keys even if a caller supplied a noncanonical root.
    pub fn materialize(&self,root:VersionDigest,limits:MerkleSyncLimits)->Result<BTreeMap<ObjectKey,VersionDigest>>{
        if !self.frontier(root,limits)?.is_empty(){return Err(MerkleSyncError::Invalid("incomplete snapshot"));}
        let mut stack=vec![root];let mut map=BTreeMap::new();let mut bytes=0usize;
        let mut seen=BTreeSet::new();
        while let Some(digest)=stack.pop(){
            if !seen.insert(digest){return Err(MerkleSyncError::Invalid("duplicate node"));}
            match self.records.get(&digest).expect("complete frontier"){
                MerkleRecord::Empty=>{},
                MerkleRecord::Branch{left,right,..}=>{stack.push(*right);stack.push(*left);}
                MerkleRecord::Leaf{entries,..}=>for e in entries{
                    if e.key.name.len()>limits.max_name_bytes{return Err(MerkleSyncError::Limit("name bytes"));}
                    if map.len()>=limits.max_nodes{return Err(MerkleSyncError::Limit("objects"));}
                    charge(&mut bytes,e.key.name.len(),limits.max_key_bytes,"key bytes")?;
                    if map.insert(e.key.clone(),e.digest).is_some(){return Err(MerkleSyncError::Invalid("duplicate key"));}
                }
            }
        }
        let mut rebuilt=Snapshot::new();
        for (i,(key,digest)) in map.iter().enumerate(){rebuilt.insert(key.clone(),ContentId(i),*digest);}
        if rebuilt.merkle_digest()!=root{return Err(MerkleSyncError::DigestMismatch);}
        Ok(map)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn k(i:usize)->ObjectKey{ObjectKey::new(ObjectKind::Fact,format!("fact-{i:04}"))}
    fn fill(s:&VersionStore,at:CommitId,cache:&mut MerkleNodeCache)->usize{
        let l=MerkleSyncLimits::default();let root=s.snapshot_digest(at).unwrap();let mut received=0;
        loop{
            let requests=cache.frontier(root,l).unwrap();
            if requests.is_empty(){return received;}
            for r in requests{
                let p=s.merkle_page(at,&r,l).unwrap();
                cache.admit(root,&r,p,l).unwrap();received+=1;
            }
        }
    }
    #[test]
    fn incremental_sync_reuses_unmodified_nodes(){
        let mut s=VersionStore::new();let g=s.genesis();
        let a=s.commit("main",g,(0..256).map(|i|Edit::Put(k(i),i.to_le_bytes().to_vec())).collect(),"base").unwrap();
        let mut cache=MerkleNodeCache::default();
        assert_eq!(fill(&s,a,&mut cache),511);
        let b=s.commit("main",a,vec![Edit::Put(k(42),b"changed".to_vec())],"edit").unwrap();
        let count=fill(&s,b,&mut cache);
        assert!(count<32);assert!(count>0);
        let root=s.snapshot_digest(b).unwrap();let l=MerkleSyncLimits::default();
        let map=cache.materialize(root,l).unwrap();
        assert_eq!(map.len(),256);
        for (key,id) in s.get_commit(b).unwrap().snapshot().iter(){
            assert_eq!(map[key],s.content_digest(*id).unwrap());
        }
        assert_eq!(fill(&s,b,&mut cache),0);
    }
    #[test]
    fn partial_lookup_and_tampered_proof(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),(0..64).map(|i|Edit::Put(k(i),i.to_le_bytes().to_vec())).collect(),"base").unwrap();
        let l=MerkleSyncLimits::default();let root=s.snapshot_digest(a).unwrap();
        let mut cache=MerkleNodeCache::default();
        loop{
            match cache.lookup(root,&k(17),l).unwrap(){
                MerkleLookup::Need(r)=>{
                    let p=s.merkle_page(a,&r,l).unwrap();
                    let mut bad=p.clone();bad.root[0]^=1;
                    assert!(cache.admit(root,&r,bad,l).is_err());
                    if !p.proof.is_empty(){
                        let mut bad=p.clone();bad.proof[0].sibling[0]^=1;
                        assert!(cache.admit(root,&r,bad,l).is_err());
                    }
                    cache.admit(root,&r,p,l).unwrap();
                }
                MerkleLookup::Found(r)=>{
                    assert_eq!(s.merkle_payload(a,&r,l).unwrap().as_ref(),17usize.to_le_bytes().as_slice());
                    break;
                }
                MerkleLookup::Absent=>panic!("expected key"),
            }
        }
        assert!(cache.len()<127);
        assert!(cache.materialize(root,l).is_err());
        assert!(cache.frontier(root,MerkleSyncLimits{max_requests:0,..l}).is_err());
    }
    #[test]
    fn empty_wrong_root_and_admission_limits(){
        let s=VersionStore::new();let l=MerkleSyncLimits::default();let root=s.snapshot_digest(s.genesis()).unwrap();
        let r=MerkleRequest{path:vec![],expected:root};
        let p=s.merkle_page(s.genesis(),&r,l).unwrap();
        let mut c=MerkleNodeCache::default();
        assert!(c.admit(root,&r,p.clone(),MerkleSyncLimits{max_nodes:0,..l}).is_err());
        assert!(c.is_empty());
        c.admit(root,&r,p,l).unwrap();
        assert!(c.frontier(root,l).unwrap().is_empty());
        assert!(c.materialize(root,l).unwrap().is_empty());
        assert_eq!(c.lookup(root,&k(1),l).unwrap(),MerkleLookup::Absent);
    }
}
