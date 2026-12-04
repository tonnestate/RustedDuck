//! Atomic command batches and detached immutable read views.
//! The store's append-only history permits rollback without cloning old
//! payloads or snapshots. No provisional local ID escapes on batch failure.
use super::*;

#[derive(Clone,Copy,Debug)]
pub struct BatchLimits{
    pub max_commands:usize,
    pub max_request_bytes:usize,
    pub max_response_bytes:usize,
    pub max_new_commits:usize,
    pub max_new_contents:usize,
    pub max_new_payload_bytes:usize,
    pub json:MemoryJsonLimits,
}
impl Default for BatchLimits{
    fn default()->Self{
        Self{max_commands:128,max_request_bytes:16*1024*1024,
            max_response_bytes:32*1024*1024,max_new_commits:4096,
            max_new_contents:65536,max_new_payload_bytes:64*1024*1024,
            json:MemoryJsonLimits::default()}
    }
}
#[derive(Debug)]
pub enum BatchError{
    Limit(&'static str),
    Command{index:usize,error:MemoryJsonError},
}
#[derive(Debug)]
pub(super) struct Savepoint{
    pub(super) contents:usize,
    pub(super) commits:usize,
    pub(super) branches:BTreeMap<String,CommitId>,
}
impl Savepoint{
    pub(super) fn changed(&self,store:&VersionStore)->bool{
        self.contents!=store.content.len()||self.commits!=store.commits.len()||self.branches!=store.branches
    }
}
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<(),BatchError>{
    let next=total.checked_add(n).ok_or(BatchError::Limit(label))?;
    if next>max{return Err(BatchError::Limit(label));}
    *total=next;Ok(())
}
impl VersionStore{
    pub(super) fn savepoint(&self)->Savepoint{
        Savepoint{contents:self.content.len(),commits:self.commits.len(),branches:self.branches.clone()}
    }
    pub(super) fn rollback_to(&mut self,point:Savepoint){
        self.commits.truncate(point.commits);
        for p in &self.content[point.contents..]{self.interned.remove(p.as_ref());}
        self.content.truncate(point.contents);
        self.content_hashes.truncate(point.contents);
        self.branches=point.branches;
        // A later successful commit may reuse a provisional numeric ID.
        // Invalidate all derived caches, preserving their configured caps.
        self.reason_cache.get_mut().unwrap_or_else(|e|e.into_inner()).clear();
        self.graph_cache.get_mut().unwrap_or_else(|e|e.into_inner()).clear();
        self.replica_index=std::sync::Mutex::new(replica::Index::default());
    }

    /// Execute a sequence privately under exclusive access. All commands,
    /// including reads, see earlier commands in this batch. The caller gets
    /// either every response in order or an error; no provisional response
    /// or branch state is exposed on failure.
    pub fn execute_batch_json(&mut self,commands:&[&str],limits:BatchLimits)
        ->Result<Vec<String>,BatchError>{
        if commands.is_empty()||commands.len()>limits.max_commands{
            return Err(BatchError::Limit("batch commands"));
        }
        let mut request_bytes=0;
        for cmd in commands{
            charge(&mut request_bytes,cmd.len(),limits.max_request_bytes,"batch request bytes")?;
            if cmd.len()>limits.json.max_request_bytes{return Err(BatchError::Limit("command request bytes"));}
        }
        let point=self.savepoint();
        let result=(||->Result<Vec<String>,BatchError>{
            let mut replies=Vec::with_capacity(commands.len());
            let mut response_bytes=0;let mut payload_bytes=0;
            let mut indexed=point.contents;
            for (index,cmd) in commands.iter().enumerate(){
                let mut json=limits.json;
                json.max_response_bytes=json.max_response_bytes.min(limits.max_response_bytes-response_bytes);
                let reply=self.execute_memory_json(cmd,json).map_err(|error|BatchError::Command{index,error})?;
                charge(&mut response_bytes,reply.len(),limits.max_response_bytes,"batch response bytes")?;
                if self.commits.len()-point.commits>limits.max_new_commits||
                    self.content.len()-point.contents>limits.max_new_contents{
                    return Err(BatchError::Limit("batch appended records"));
                }
                for p in &self.content[indexed..]{
                    charge(&mut payload_bytes,p.len(),limits.max_new_payload_bytes,"batch payload bytes")?;
                }
                indexed=self.content.len();
                replies.push(reply);
            }
            Ok(replies)
        })();
        if result.is_err(){self.rollback_to(point);}
        result
    }
}
#[derive(Clone,Copy,Debug)]
pub struct ReadViewLimits{
    pub max_objects:usize,
    /// Unique referenced payload bytes, not actual allocation.
    pub max_payload_bytes:usize,
}
impl Default for ReadViewLimits{
    fn default()->Self{Self{max_objects:1_000_000,max_payload_bytes:128*1024*1024}}
}
#[derive(Debug)]
pub enum ReadViewError{
    Version(VersionError),
    Limit(&'static str),
}
impl From<VersionError> for ReadViewError{fn from(e:VersionError)->Self{Self::Version(e)}}

/// A detached historical snapshot. Shared Merkle nodes and payloads stay
/// alive even after the original store is dropped. It cannot mutate the
/// store or access other historical commits.
#[derive(Clone,Debug)]
pub struct ReadView{
    at:CommitId,
    snapshot:Arc<Snapshot>,
    contents:Arc<BTreeMap<ContentId,(VersionDigest,Arc<[u8]>)>>,
    payload_bytes:usize,
}
impl ReadView{
    pub fn at(&self)->CommitId{self.at}
    pub fn len(&self)->usize{self.snapshot.len()}
    pub fn is_empty(&self)->bool{self.snapshot.is_empty()}
    pub fn digest(&self)->VersionDigest{self.snapshot.merkle_digest()}
    pub fn payload_bytes(&self)->usize{self.payload_bytes}
    pub fn get(&self,key:&ObjectKey)->Option<&[u8]>{
        let id=self.snapshot.get(key)?;
        self.contents.get(id).map(|(_,p)|p.as_ref())
    }
    pub fn revision(&self,key:&ObjectKey)->Option<Revision>{
        let id=self.snapshot.get(key)?;
        let (digest,_)=self.contents.get(id)?;
        Some(Revision{key:key.clone(),digest:*digest})
    }
    pub fn keys(&self)->impl Iterator<Item=&ObjectKey>{self.snapshot.keys()}
    /// Fast exact same-store comparison via shared root ownership. A
    /// separately built snapshot is compared byte-for-byte, never by
    /// accepting the Merkle digest alone.
    pub(super) fn matches_store_snapshot(&self,store:&VersionStore,at:CommitId,max_bytes:usize)
        ->Result<bool,ObjectTxError>{
        let snapshot=&store.get_commit(at)?.snapshot;
        if Arc::ptr_eq(&self.snapshot,snapshot){return Ok(true);}
        if self.len()!=snapshot.len()||self.digest()!=snapshot.merkle_digest(){return Ok(false);}
        let mut bytes=0usize;
        for key in self.keys(){
            let expected=self.get(key).expect("view key");
            let Some(actual)=store.get(at,key)?else{return Ok(false);};
            bytes=bytes.checked_add(expected.len()).and_then(|n|n.checked_add(actual.len()))
                .ok_or(ObjectTxError::Limit("snapshot validation bytes"))?;
            if bytes>max_bytes{return Err(ObjectTxError::Limit("snapshot validation bytes"));}
            if expected!=actual{return Ok(false);}
        }
        Ok(true)
    }
}
impl VersionStore{
    pub fn read_view(&self,at:CommitId,limits:ReadViewLimits)->Result<ReadView,ReadViewError>{
        let snapshot=Arc::clone(&self.get_commit(at)?.snapshot);
        if snapshot.len()>limits.max_objects{return Err(ReadViewError::Limit("view objects"));}
        let mut contents=BTreeMap::new();let mut bytes=0usize;
        for (_,id) in snapshot.iter(){
            if contents.contains_key(id){continue;}
            let p=&self.content[id.0];
            bytes=bytes.checked_add(p.len()).ok_or(ReadViewError::Limit("view payload bytes"))?;
            if bytes>limits.max_payload_bytes{return Err(ReadViewError::Limit("view payload bytes"));}
            contents.insert(*id,(self.content_digest(*id).expect("snapshot content"),p.clone()));
        }
        Ok(ReadView{at,snapshot,contents:Arc::new(contents),payload_bytes:bytes})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn remember(expected:usize,value:&str)->String{
        format!(r#"{{"op":"remember","branch":"main","expected":"{expected}","message":"write","edits":[{{"action":"put","key":{{"kind":"fact","name":"x"}},"encoding":"utf8","payload":"{value}"}}]}}"#)
    }
    fn key()->ObjectKey{ObjectKey::new(ObjectKind::Fact,"x")}
    #[test]
    fn batch_reads_own_writes_and_rolls_back_all_on_failure(){
        let mut s=VersionStore::new();let l=BatchLimits::default();
        let a=remember(0,"one");let b=remember(1,"two");
        let before=s.to_archive().unwrap();
        let bad=r#"{"op":"remember","branch":"main","expected":"0","message":"stale","edits":[]}"#;
        assert!(matches!(s.execute_batch_json(&[&a,&b,bad],l),Err(BatchError::Command{index:2,..})));
        assert_eq!(s.to_archive().unwrap(),before);
        let replies=s.execute_batch_json(&[&a,&b,r#"{"op":"head","branch":"main"}"#],l).unwrap();
        assert_eq!(replies.len(),3);
        assert_eq!(replies[2],r#"{"ok":true,"commit":"2"}"#);
        assert_eq!(s.get(CommitId(1),&key()).unwrap(),Some(&b"one"[..]));
        assert_eq!(s.get(CommitId(2),&key()).unwrap(),Some(&b"two"[..]));
    }
    #[test]
    fn rollback_removes_provisional_ids_and_index_entries(){
        let mut s=VersionStore::new();let l=BatchLimits::default();
        let a=remember(0,"first");
        assert!(s.execute_batch_json(&[&a,r#"{"op":"replica_inventory"}"#,r#"{"op":"unknown"}"#],l).is_err());
        assert_eq!(s.commit_count(),1);assert_eq!(s.content_count(),0);
        let b=remember(0,"second");
        s.execute_batch_json(&[&b],l).unwrap();
        let index=s.replica_inventory(ReplicaLimits::default()).unwrap();
        assert!(!index.contents.contains(&VersionStore::payload_digest(b"first")));
        assert!(index.contents.contains(&VersionStore::payload_digest(b"second")));
        assert_eq!(s.get(CommitId(1),&key()).unwrap(),Some(&b"second"[..]));
    }
    #[test]
    fn rollback_cannot_reuse_provisional_reason_cache_results(){
        let mut s=VersionStore::new();let l=BatchLimits::default();
        let write=|lanes:&str|format!(r#"{{"op":"remember","branch":"main","expected":"0","message":"vector","edits":[{{"action":"put","key":{{"kind":"state","name":"v"}},"encoding":"i64_vector","payload":{lanes}}}]}}"#);
        let reason=|lanes:&[i64]|{
            let d=VersionStore::payload_digest(&encode_i64_vector(lanes));
            let hex:String=d.iter().map(|b|format!("{b:02x}")).collect();
            format!(r#"{{"op":"reason","at":"1","operation":"sum","inputs":[{{"key":{{"kind":"state","name":"v"}},"digest":"{hex}"}}]}}"#)
        };
        let a=write(r#"["2","3"]"#);let ra=reason(&[2,3]);
        assert!(s.execute_batch_json(&[&a,&ra,r#"{"op":"unknown"}"#],l).is_err());
        assert_eq!(s.reason_cache_stats().unwrap().entries,0);
        let b=write(r#"["4","5"]"#);let rb=reason(&[4,5]);
        let result=s.execute_batch_json(&[&b,&rb],l).unwrap();
        assert!(result[1].contains(r#""value":{"type":"i128","data":"9"}"#));
    }
    #[test]
    fn aggregate_limits_restore_history_and_branch_refs(){
        let mut s=VersionStore::new();let l=BatchLimits::default();
        let a=remember(0,"one");
        let branch=r#"{"op":"branch","name":"agent","at":"1"}"#;
        let before=s.to_archive().unwrap();
        for limits in [BatchLimits{max_new_payload_bytes:1,..l},
            BatchLimits{max_new_commits:0,..l},BatchLimits{max_response_bytes:128,..l}]{
            assert!(s.execute_batch_json(&[&a,branch],limits).is_err());
            assert_eq!(s.to_archive().unwrap(),before);
        }
    }
    #[test]
    fn detached_view_survives_writes_and_store_drop(){
        let mut s=VersionStore::new();let l=BatchLimits::default();
        s.execute_batch_json(&[&remember(0,"old")],l).unwrap();
        let v=s.read_view(CommitId(1),ReadViewLimits::default()).unwrap();
        assert!(s.read_view(CommitId(1),ReadViewLimits{max_payload_bytes:2,..ReadViewLimits::default()}).is_err());
        s.execute_batch_json(&[&remember(1,"new")],l).unwrap();
        let newer=s.read_view(CommitId(2),ReadViewLimits::default()).unwrap();
        assert_ne!(v.digest(),newer.digest());drop(s);
        let reader=std::thread::spawn(move||{
            assert_eq!(v.get(&key()),Some(&b"old"[..]));
            assert_eq!(v.revision(&key()).unwrap().digest,VersionStore::payload_digest(b"old"));
        });
        assert_eq!(newer.get(&key()),Some(&b"new"[..]));reader.join().unwrap();
    }
}
