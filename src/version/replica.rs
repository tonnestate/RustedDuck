//! Portable logical commit replication; no local numeric identifiers on wire.
//! The caller supplies a trusted tip digest and an explicitly authorized
//! destination branch. Import is staged before publishing any local state.
use super::*;
use sha2::{Digest,Sha256};

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct PortableEdit{
    pub key:ObjectKey,
    pub after:Option<VersionDigest>,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct PortableCommit{
    pub digest:VersionDigest,
    pub parents:Vec<VersionDigest>,
    pub message:String,
    pub edits:Vec<PortableEdit>,
}
impl PortableCommit{
    /// Exactly the V1 logical commit identity used by all archive versions.
    /// No snapshot root, branch name or local numeric ID is hashed.
    pub fn calculated_digest(&self)->VersionDigest{
        let mut h=Sha256::new();
        h.update(b"RustedDuck/MVC/commit/v1\0");
        h.update([self.parents.len() as u8]);
        for p in &self.parents{h.update(p);}
        h.update((self.message.len() as u64).to_le_bytes());h.update(self.message.as_bytes());
        h.update((self.edits.len() as u64).to_le_bytes());
        for e in &self.edits{
            h.update([reason::key_tag(e.key.kind)]);
            h.update((e.key.name.len() as u64).to_le_bytes());h.update(e.key.name.as_bytes());
            match e.after{
                None=>h.update([0]),
                Some(d)=>{h.update([1]);h.update(d);}
            }
        }
        h.finalize().into()
    }
}
#[derive(Clone,Debug,Default,Eq,PartialEq)]
pub struct ReplicaInventory{
    pub commits:BTreeSet<VersionDigest>,
    pub contents:BTreeSet<VersionDigest>,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ReplicaBundle{
    pub tip:VersionDigest,
    pub commits:Vec<PortableCommit>,
    pub payloads:BTreeMap<VersionDigest,Arc<[u8]>>,
}
#[derive(Clone,Copy,Debug)]
pub struct ReplicaLimits{
    pub max_index_records:usize,
    pub max_bundle_bytes:usize,
    pub max_index_bytes:usize,
    pub max_commits:usize,
    pub max_edits:usize,
    pub max_metadata_bytes:usize,
    pub max_payloads:usize,
    pub max_payload_bytes:usize,
    pub max_total_payload_bytes:usize,
    /// Conservative cumulative logical snapshot entries for staged commits.
    pub max_snapshot_entries:usize,
    pub max_snapshot_key_bytes:usize,
}
impl Default for ReplicaLimits{
    fn default()->Self{
        Self{max_index_records:1_000_000,max_bundle_bytes:192*1024*1024,max_index_bytes:512*1024*1024,
            max_commits:4096,max_edits:1_000_000,max_metadata_bytes:64*1024*1024,
            max_payloads:65536,max_payload_bytes:32*1024*1024,
            max_total_payload_bytes:128*1024*1024,max_snapshot_entries:8_000_000,
            max_snapshot_key_bytes:256*1024*1024}
    }
}
#[derive(Debug)]
pub enum ReplicaError{
    Version(VersionError),
    Invalid(&'static str),
    Limit(&'static str),
    DigestMismatch,
    Collision,
    MissingCommit(VersionDigest),
    MissingContent(VersionDigest),
    Diverged,
}
impl From<VersionError> for ReplicaError{
    fn from(e:VersionError)->Self{Self::Version(e)}
}
type Result<T>=std::result::Result<T,ReplicaError>;
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<()>{
    let next=total.checked_add(n).ok_or(ReplicaError::Limit(label))?;
    if next>max{return Err(ReplicaError::Limit(label));}
    *total=next;Ok(())
}
fn metadata_cost(c:&PortableCommit)->Result<usize>{
    let mut n=32usize;
    charge(&mut n,16,usize::MAX,"metadata")?;
    charge(&mut n,c.message.len(),usize::MAX,"metadata")?;
    charge(&mut n,c.parents.len().checked_mul(32).ok_or(ReplicaError::Limit("metadata"))?,usize::MAX,"metadata")?;
    for e in &c.edits{
        charge(&mut n,42,usize::MAX,"metadata")?;
        charge(&mut n,e.key.name.len(),usize::MAX,"metadata")?;
    }
    Ok(n)
}
const MAGIC:&[u8;8]=b"RDRPL001";
fn checksum(bytes:&[u8])->VersionDigest{
    let mut h=Sha256::new();h.update(b"RustedDuck/MVC/replica-bundle/v1\0");h.update(bytes);
    h.finalize().into()
}
struct BundleWriter{bytes:Vec<u8>,max:usize}
impl BundleWriter{
    fn put(&mut self,bytes:&[u8])->Result<()>{
        if bytes.len()>self.max.saturating_sub(self.bytes.len()){return Err(ReplicaError::Limit("bundle bytes"));}
        self.bytes.extend_from_slice(bytes);Ok(())
    }
    fn number(&mut self,n:usize)->Result<()>{self.put(&(n as u64).to_le_bytes())}
    fn blob(&mut self,bytes:&[u8])->Result<()>{self.number(bytes.len())?;self.put(bytes)}
}
struct BundleReader<'a>{bytes:&'a [u8]}
impl<'a> BundleReader<'a>{
    fn take(&mut self,n:usize)->Result<&'a [u8]>{
        if n>self.bytes.len(){return Err(ReplicaError::Invalid("truncated bundle"));}
        let (a,b)=self.bytes.split_at(n);self.bytes=b;Ok(a)
    }
    fn byte(&mut self)->Result<u8>{Ok(self.take(1)?[0])}
    fn digest(&mut self)->Result<VersionDigest>{Ok(self.take(32)?.try_into().expect("digest width"))}
    fn number(&mut self)->Result<usize>{
        usize::try_from(u64::from_le_bytes(self.take(8)?.try_into().expect("integer width")))
            .map_err(|_|ReplicaError::Limit("integer width"))
    }
    fn count(&mut self,max:usize,min:usize)->Result<usize>{
        let n=self.number()?;
        if n>max{return Err(ReplicaError::Limit("bundle records"));}
        if n>self.bytes.len()/min{return Err(ReplicaError::Invalid("record count exceeds input"));}
        Ok(n)
    }
    fn blob(&mut self,max:usize)->Result<&'a [u8]>{
        let n=self.number()?;
        if n>max{return Err(ReplicaError::Limit("bundle blob"));}
        self.take(n)
    }
    fn string(&mut self,max:usize)->Result<String>{
        Ok(std::str::from_utf8(self.blob(max)?).map_err(|_|ReplicaError::Invalid("UTF-8"))?.to_owned())
    }
}
impl ReplicaBundle{
    /// Bounded canonical transport encoding. The footer detects corruption,
    /// not authorship. import_replica still checks the trusted tip and DAG.
    pub fn to_bytes(&self,l:ReplicaLimits)->Result<Vec<u8>>{
        if self.commits.len()>l.max_commits||self.payloads.len()>l.max_payloads{
            return Err(ReplicaError::Limit("bundle records"));
        }
        let mut w=BundleWriter{bytes:Vec::new(),max:l.max_bundle_bytes};
        w.put(MAGIC)?;w.put(&self.tip)?;w.number(self.commits.len())?;
        let mut edits=0;let mut metadata=0;
        for c in &self.commits{
            charge(&mut edits,c.edits.len(),l.max_edits,"bundle edits")?;
            charge(&mut metadata,metadata_cost(c)?,l.max_metadata_bytes,"bundle metadata")?;
            if c.parents.len()>2{return Err(ReplicaError::Invalid("commit parents"));}
            if c.calculated_digest()!=c.digest{return Err(ReplicaError::DigestMismatch);}
            w.put(&c.digest)?;w.put(&[c.parents.len() as u8])?;
            for p in &c.parents{w.put(p)?;}
            w.blob(c.message.as_bytes())?;w.number(c.edits.len())?;
            for e in &c.edits{
                w.put(&[reason::key_tag(e.key.kind)])?;w.blob(e.key.name.as_bytes())?;
                match e.after{None=>w.put(&[0])?,Some(d)=>{w.put(&[1])?;w.put(&d)?;}}
            }
        }
        w.number(self.payloads.len())?;let mut bytes=0;
        for (d,p) in &self.payloads{
            if p.len()>l.max_payload_bytes{return Err(ReplicaError::Limit("payload bytes"));}
            charge(&mut bytes,p.len(),l.max_total_payload_bytes,"bundle payload bytes")?;
            if VersionStore::payload_digest(p)!=*d{return Err(ReplicaError::DigestMismatch);}
            w.put(d)?;w.blob(p)?;
        }
        let digest=checksum(&w.bytes);w.put(&digest)?;Ok(w.bytes)
    }
    /// Decode within explicit expansion limits; no state is installed.
    pub fn from_bytes(input:&[u8],l:ReplicaLimits)->Result<Self>{
        if input.len()>l.max_bundle_bytes{return Err(ReplicaError::Limit("bundle bytes"));}
        let end=input.len().checked_sub(32).ok_or(ReplicaError::Invalid("short bundle"))?;
        let (body,footer)=input.split_at(end);
        if checksum(body).as_slice()!=footer{return Err(ReplicaError::DigestMismatch);}
        let mut r=BundleReader{bytes:body};
        if r.take(8)?!=MAGIC{return Err(ReplicaError::Invalid("bundle version"));}
        let tip=r.digest()?;let n=r.count(l.max_commits,49)?;
        let mut commits=Vec::with_capacity(n);let mut edits_total=0;let mut metadata=0;
        for _ in 0..n{
            let digest=r.digest()?;let p=r.byte()? as usize;
            if p>2{return Err(ReplicaError::Invalid("commit parents"));}
            let mut parents=Vec::with_capacity(p);
            for _ in 0..p{parents.push(r.digest()?);}
            charge(&mut metadata,48+32*p,l.max_metadata_bytes,"bundle metadata")?;
            let message=r.string(l.max_metadata_bytes.saturating_sub(metadata))?;
            charge(&mut metadata,message.len(),l.max_metadata_bytes,"bundle metadata")?;
            let n=r.count(l.max_edits.saturating_sub(edits_total),10)?;
            charge(&mut edits_total,n,l.max_edits,"bundle edits")?;
            let mut edits=Vec::with_capacity(n.min(l.max_metadata_bytes.saturating_sub(metadata)/42));
            for _ in 0..n{
                charge(&mut metadata,42,l.max_metadata_bytes,"bundle metadata")?;
                let kind=reason::key_kind(r.byte()?).map_err(|_|ReplicaError::Invalid("object kind"))?;
                let name=r.string(l.max_metadata_bytes.saturating_sub(metadata))?;
                charge(&mut metadata,name.len(),l.max_metadata_bytes,"bundle metadata")?;
                let after=match r.byte()?{0=>None,1=>Some(r.digest()?),_=>return Err(ReplicaError::Invalid("edit opcode"))};
                edits.push(PortableEdit{key:ObjectKey::new(kind,name),after});
            }
            let c=PortableCommit{digest,parents,message,edits};
            if c.calculated_digest()!=digest{return Err(ReplicaError::DigestMismatch);}
            commits.push(c);
        }
        let n=r.count(l.max_payloads,40)?;let mut payloads=BTreeMap::new();let mut bytes=0;
        for _ in 0..n{
            let digest=r.digest()?;
            if payloads.keys().next_back().map_or(false,|p|p>=&digest){
                return Err(ReplicaError::Invalid("noncanonical payload order"));
            }
            let payload=r.blob(l.max_payload_bytes.min(l.max_total_payload_bytes.saturating_sub(bytes)))?;
            charge(&mut bytes,payload.len(),l.max_total_payload_bytes,"bundle payload bytes")?;
            if VersionStore::payload_digest(payload)!=digest{return Err(ReplicaError::DigestMismatch);}
            payloads.insert(digest,Arc::from(payload));
        }
        if !r.bytes.is_empty(){return Err(ReplicaError::Invalid("trailing bundle bytes"));}
        Ok(Self{tip,commits,payloads})
    }
}
/// Append-only, store-local digest index. Reconstructed lazily after
/// reopening an archive; no trusted index bytes are imported from disk.
/// Exact records remain the authority for collision checks.
#[derive(Debug,Default)]
pub(super) struct Index{
    contents:BTreeMap<VersionDigest,ContentId>,
    records:Vec<PortableCommit>,
    commits:BTreeMap<VersionDigest,CommitId>,
    content_bytes:usize,
    metadata_bytes:usize,
}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ReplicaIndexStats{
    pub contents:usize,
    pub commits:usize,
    pub distinct_commits:usize,
    pub indexed_bytes:usize,
}
impl VersionStore{
    fn replica_index(&self,limits:ReplicaLimits)->Result<std::sync::MutexGuard<'_,Index>>{
        if self.content.len()>limits.max_index_records||self.commits.len()>limits.max_index_records{
            return Err(ReplicaError::Limit("local index records"));
        }
        let mut index=self.replica_index.lock().map_err(|_|ReplicaError::Invalid("replica index poisoned"))?;
        let mut bytes=index.content_bytes.checked_add(index.metadata_bytes)
            .ok_or(ReplicaError::Limit("local index bytes"))?;
        if bytes>limits.max_index_bytes{return Err(ReplicaError::Limit("local index bytes"));}
        for i in index.contents.len()..self.content.len(){
            let id=ContentId(i);let size=self.content[i].len();
            charge(&mut bytes,size,limits.max_index_bytes,"local index bytes")?;
            let digest=self.content_digest(id).expect("content reference");
            if index.contents.contains_key(&digest){return Err(ReplicaError::Collision);}
            index.contents.insert(digest,id);index.content_bytes+=size;
        }
        for i in index.records.len()..self.commits.len(){
            let c=&self.commits[i];
            let parents:Vec<_>=c.parents.iter().map(|p|index.records[p.0].digest).collect();
            // The archive identifies logical commits, not event UUIDs.
            if parents.len()==2&&parents[0]==parents[1]{
                return Err(ReplicaError::Invalid("indistinguishable merge parents"));
            }
            let edits=match c.parents.first(){
                None=>Vec::new(),
                Some(p)=>self.diff(*p,CommitId(i))?.into_iter().map(|e|PortableEdit{
                    key:e.key,after:e.after.map(|id|self.content_digest(id).expect("content reference")),
                }).collect(),
            };
            let mut record=PortableCommit{digest:[0;32],parents,message:c.message.clone(),edits};
            record.digest=record.calculated_digest();
            let size=metadata_cost(&record)?;
            charge(&mut bytes,size,limits.max_index_bytes,"local index bytes")?;
            if let Some(old)=index.commits.get(&record.digest){
                if index.records[old.0]!=record{return Err(ReplicaError::Collision);}
            }else{index.commits.insert(record.digest,CommitId(i));}
            index.records.push(record);index.metadata_bytes+=size;
        }
        Ok(index)
    }

    /// Resolve a portable commit identity to its earliest local representative.
    /// This does not authenticate the commit or authorize branch movement.
    pub fn resolve_replica_commit(&self,digest:VersionDigest,limits:ReplicaLimits)->Result<Option<CommitId>>{
        Ok(self.replica_index(limits)?.commits.get(&digest).copied())
    }
    pub fn portable_commit(&self,id:CommitId,limits:ReplicaLimits)->Result<PortableCommit>{
        self.get_commit(id)?;
        Ok(self.replica_index(limits)?.records[id.0].clone())
    }
    pub fn replica_index_stats(&self,limits:ReplicaLimits)->Result<ReplicaIndexStats>{
        let index=self.replica_index(limits)?;
        Ok(ReplicaIndexStats{contents:index.contents.len(),commits:index.records.len(),
            distinct_commits:index.commits.len(),indexed_bytes:index.content_bytes+index.metadata_bytes})
    }
    pub fn replica_inventory(&self,limits:ReplicaLimits)->Result<ReplicaInventory>{
        let index=self.replica_index(limits)?;
        Ok(ReplicaInventory{commits:index.commits.keys().copied().collect(),contents:index.contents.keys().copied().collect()})
    }
    /// Export the ancestor closure of tip, stopping only at advertised
    /// known commits. Inventories are promises of complete local history;
    /// missing references on import fail rather than silently truncate.
    pub fn export_replica(&self,tip:CommitId,known:&ReplicaInventory,limits:ReplicaLimits)->Result<ReplicaBundle>{
        self.get_commit(tip)?;
        if known.commits.len()>limits.max_index_records||known.contents.len()>limits.max_index_records{
            return Err(ReplicaError::Limit("inventory records"));
        }
        let index=self.replica_index(limits)?;
        // Traverse by logical digest in parent-first order. Duplicate logical
        // events are coalesced; the exact index rejects conflicting records.
        let mut records=Vec::new();let mut done=known.commits.clone();
        let mut active=BTreeSet::new();
        let mut todo=vec![(index.records[tip.0].digest,false)];
        let mut payloads=BTreeMap::new();let mut edits=0;let mut metadata=0;let mut bytes=0;
        while let Some((digest,expanded))=todo.pop(){
            if done.contains(&digest){continue;}
            let id=*index.commits.get(&digest).ok_or(ReplicaError::MissingCommit(digest))?;
            let record=&index.records[id.0];
            if !expanded{
                if !active.insert(digest){return Err(ReplicaError::Invalid("commit cycle"));}
                todo.push((digest,true));
                for p in record.parents.iter().rev(){if !done.contains(p){todo.push((*p,false));}}
                continue;
            }
            active.remove(&digest);
            if records.len()>=limits.max_commits{return Err(ReplicaError::Limit("bundle commits"));}
            charge(&mut edits,record.edits.len(),limits.max_edits,"bundle edits")?;
            charge(&mut metadata,metadata_cost(record)?,limits.max_metadata_bytes,"bundle metadata")?;
            for d in record.edits.iter().filter_map(|e|e.after){
                if known.contents.contains(&d)||payloads.contains_key(&d){continue;}
                let id=*index.contents.get(&d).ok_or(ReplicaError::MissingContent(d))?;
                let p=&self.content[id.0];
                if p.len()>limits.max_payload_bytes||payloads.len()>=limits.max_payloads{
                    return Err(ReplicaError::Limit("bundle payload"));
                }
                charge(&mut bytes,p.len(),limits.max_total_payload_bytes,"bundle payload bytes")?;
                payloads.insert(d,p.clone());
            }
            done.insert(digest);records.push(record.clone());
        }
        Ok(ReplicaBundle{tip:index.records[tip.0].digest,commits:records,payloads})
    }

    /// Atomically import a verified, ancestor-complete bundle into a new
    /// branch or fast-forward an explicitly expected existing branch.
    /// Divergence requires a separate tracking branch and explicit merge.
    pub fn import_replica(&mut self,branch:&str,expected:Option<CommitId>,trusted_tip:VersionDigest,
        bundle:ReplicaBundle,limits:ReplicaLimits)->Result<CommitId>{
        if branch.trim().is_empty(){return Err(VersionError::InvalidName.into());}
        match expected{
            Some(id)=>self.check_head(branch,id)?,
            None=>if self.branches.contains_key(branch){return Err(VersionError::BranchExists.into());},
        }
        if bundle.tip!=trusted_tip{return Err(ReplicaError::DigestMismatch);}
        if bundle.commits.len()>limits.max_commits||bundle.payloads.len()>limits.max_payloads{
            return Err(ReplicaError::Limit("bundle records"));
        }
        let index=self.replica_index(limits)?;
        let mut new_contents=BTreeMap::<VersionDigest,ContentId>::new();
        let mut new_commits=BTreeMap::<VersionDigest,CommitId>::new();
        let mut new_records=Vec::<PortableCommit>::new();
        let base_contents=self.content.len();let base_commits=self.commits.len();
        let mut staged_payloads=Vec::new();let mut bytes=0usize;
        for (digest,payload) in bundle.payloads{
            if payload.len()>limits.max_payload_bytes{return Err(ReplicaError::Limit("payload bytes"));}
            charge(&mut bytes,payload.len(),limits.max_total_payload_bytes,"bundle payload bytes")?;
            if Self::payload_digest(&payload)!=digest{return Err(ReplicaError::DigestMismatch);}
            if let Some(id)=index.contents.get(&digest){
                if self.content[id.0].as_ref()!=payload.as_ref(){return Err(ReplicaError::Collision);}
                // A stale inventory may resend existing exact bytes.
                continue;
            }
            let id=ContentId(base_contents.checked_add(staged_payloads.len()).ok_or(ReplicaError::Limit("content ids"))?);
            new_contents.insert(digest,id);staged_payloads.push((digest,payload));
        }
        let mut staged=Vec::<Commit>::new();
        let mut edits=0;let mut metadata=0;let mut logical_entries=0;let mut logical_keys=0;
        let mut used=BTreeSet::new();
        for record in bundle.commits{
            charge(&mut edits,record.edits.len(),limits.max_edits,"bundle edits")?;
            charge(&mut metadata,metadata_cost(&record)?,limits.max_metadata_bytes,"bundle metadata")?;
            if record.parents.len()>2||record.parents.len()==2&&record.parents[0]==record.parents[1]{
                return Err(ReplicaError::Invalid("commit parents"));
            }
            if record.calculated_digest()!=record.digest{return Err(ReplicaError::DigestMismatch);}
            if let Some(id)=index.commits.get(&record.digest).or_else(||new_commits.get(&record.digest)){
                let old=if id.0<base_commits{&index.records[id.0]}else{&new_records[id.0-base_commits]};
                if old!=&record{return Err(ReplicaError::Collision);}
                continue;
            }
            if record.parents.is_empty(){return Err(ReplicaError::Invalid("foreign genesis"));}
            let parents=record.parents.iter().map(|d|index.commits.get(d).or_else(||new_commits.get(d)).copied()
                .ok_or(ReplicaError::MissingCommit(*d))).collect::<Result<Vec<_>>>()?;
            let parent=parents[0];
            let base=if parent.0<base_commits{&self.commits[parent.0].snapshot}
                else{&staged[parent.0-base_commits].snapshot};
            let mut snapshot=Arc::clone(base);
            // Bound the prospective logical expansion before path copying.
            let mut key_bytes=0usize;
            if !record.edits.is_empty(){
                if base.len()>limits.max_snapshot_entries.saturating_sub(logical_entries){
                    return Err(ReplicaError::Limit("snapshot entries"));
                }
                for k in base.keys(){
                    charge(&mut key_bytes,k.name.len(),limits.max_snapshot_key_bytes,"snapshot key bytes")?;
                }
                if key_bytes>limits.max_snapshot_key_bytes.saturating_sub(logical_keys){
                    return Err(ReplicaError::Limit("snapshot key bytes"));
                }
            }
            let mut peak_entries=base.len();let mut peak_keys=key_bytes;
            let mut previous:Option<&ObjectKey>=None;
            for edit in &record.edits{
                if edit.key.name.trim().is_empty()||previous.map_or(false,|p|p>=&edit.key){
                    return Err(ReplicaError::Invalid("noncanonical edits"));
                }
                previous=Some(&edit.key);
                let before=snapshot.get(&edit.key).copied();
                match edit.after{
                    Some(digest)=>{
                        let id=*index.contents.get(&digest).or_else(||new_contents.get(&digest)).ok_or(ReplicaError::MissingContent(digest))?;
                        if before==Some(id){return Err(ReplicaError::Invalid("redundant edit"));}
                        if before.is_none(){
                            charge(&mut key_bytes,edit.key.name.len(),limits.max_snapshot_key_bytes,"snapshot key bytes")?;
                            peak_keys=peak_keys.max(key_bytes);
                            let next=snapshot.len().checked_add(1).ok_or(ReplicaError::Limit("snapshot entries"))?;
                            peak_entries=peak_entries.max(next);
                            if peak_entries>limits.max_snapshot_entries.saturating_sub(logical_entries)||
                                peak_keys>limits.max_snapshot_key_bytes.saturating_sub(logical_keys){
                                return Err(ReplicaError::Limit("snapshot expansion"));
                            }
                        }
                        if id.0>=base_contents{used.insert(id);}
                        Arc::make_mut(&mut snapshot).insert(edit.key.clone(),id,digest);
                    }
                    None=>{
                        if before.is_none(){return Err(ReplicaError::Invalid("absent deletion"));}
                        key_bytes-=edit.key.name.len();
                        Arc::make_mut(&mut snapshot).remove(&edit.key);
                    }
                }
            }
            if !record.edits.is_empty(){
                charge(&mut logical_entries,peak_entries,limits.max_snapshot_entries,"snapshot entries")?;
                charge(&mut logical_keys,peak_keys,limits.max_snapshot_key_bytes,"snapshot key bytes")?;
            }
            let id=CommitId(base_commits.checked_add(staged.len()).ok_or(ReplicaError::Limit("commit ids"))?);
            staged.push(Commit{parents,message:record.message.clone(),snapshot});
            new_commits.insert(record.digest,id);new_records.push(record);
        }
        if used.len()!=staged_payloads.len(){return Err(ReplicaError::Invalid("unreferenced payload"));}
        let tip=*index.commits.get(&trusted_tip).or_else(||new_commits.get(&trusted_tip)).ok_or(ReplicaError::MissingCommit(trusted_tip))?;
        let mut ancestors=BTreeSet::new();let mut stack=vec![tip];
        while let Some(id)=stack.pop(){
            if !ancestors.insert(id){continue;}
            if ancestors.len()>limits.max_index_records{return Err(ReplicaError::Limit("tip ancestors"));}
            let c=if id.0<base_commits{&self.commits[id.0]}else{&staged[id.0-base_commits]};
            stack.extend(c.parents.iter().copied());
        }
        if (0..staged.len()).any(|i|!ancestors.contains(&CommitId(base_commits+i))){
            return Err(ReplicaError::Invalid("unreachable imported commit"));
        }
        if let Some(expected)=expected{
            // Preserve actual local ancestry; identical logical event
            // aliases are not permission to move a branch sideways.
            if !ancestors.contains(&expected){return Err(ReplicaError::Diverged);}
        }
        // All fallible logical checks are complete. Preserve existing caches
        // and numeric IDs; only append exact new objects and commits.
        drop(index);
        for (i,(digest,payload)) in staged_payloads.into_iter().enumerate(){
            let id=ContentId(base_contents+i);
            assert_eq!(self.intern(payload.to_vec()),id,"validated replica content");
            self.content_hashes[id.0].set(digest).expect("new digest slot");
        }
        self.commits.extend(staged);
        self.branches.insert(branch.to_owned(),tip);
        Ok(tip)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::Fact,s)}
    fn put(k1:&str,v:&[u8])->Edit{Edit::Put(k(k1),v.to_vec())}
    #[test]
    fn incremental_replication_and_different_local_ids(){
        let l=ReplicaLimits::default();let mut a=VersionStore::new();let mut b=VersionStore::new();
        let a1=a.commit("main",a.genesis(),vec![put("a",b"one"),put("b",b"two")],"base").unwrap();
        b.commit("main",b.genesis(),vec![put("local",b"unrelated")],"local").unwrap();
        let bundle=a.export_replica(a1,&b.replica_inventory(l).unwrap(),l).unwrap();
        assert_eq!(bundle.commits.len(),1);assert_eq!(bundle.payloads.len(),2);
        let tip=bundle.tip;assert_eq!(tip,a.commit_digest(a1).unwrap());
        let b1=b.import_replica("remote",None,tip,bundle,l).unwrap();
        assert_ne!(a1,b1);assert_eq!(b.commit_digest(b1).unwrap(),tip);
        assert_eq!(a.snapshot_digest(a1).unwrap(),b.snapshot_digest(b1).unwrap());
        let a2=a.commit("main",a1,vec![put("a",b"two"),Edit::Remove(k("b"))],"change").unwrap();
        let bundle=a.export_replica(a2,&b.replica_inventory(l).unwrap(),l).unwrap();
        assert_eq!(bundle.commits.len(),1);assert!(bundle.payloads.is_empty());
        let tip=bundle.tip;let b2=b.import_replica("remote",Some(b1),tip,bundle,l).unwrap();
        assert_eq!(b.get(b2,&k("a")).unwrap(),Some(&b"two"[..]));
        assert_eq!(b.get(b2,&k("b")).unwrap(),None);
        let reopened=VersionStore::from_archive(&b.to_structural_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.commit_digest(b2).unwrap(),tip);
    }
    #[test]
    fn merge_ancestry_and_divergence_are_preserved(){
        let l=ReplicaLimits::default();let mut a=VersionStore::new();let mut b=VersionStore::new();
        let g=a.genesis();a.create_branch("agent",g).unwrap();
        let x=a.commit("main",g,vec![put("a",b"x")],"a").unwrap();
        let y=a.commit("agent",g,vec![put("b",b"y")],"b").unwrap();
        let m=a.merge("main",x,y,"merge").unwrap();
        let local=b.commit("main",b.genesis(),vec![put("c",b"z")],"local").unwrap();
        let bundle=a.export_replica(m,&b.replica_inventory(l).unwrap(),l).unwrap();
        let tip=bundle.tip;
        assert!(matches!(b.import_replica("main",Some(local),tip,bundle.clone(),l),Err(ReplicaError::Diverged)));
        assert_eq!(b.commit_count(),2);assert_eq!(b.content_count(),1);
        let r=b.import_replica("remote",None,tip,bundle,l).unwrap();
        assert_eq!(b.get_commit(r).unwrap().parents().len(),2);
        let merged=b.merge("main",local,r,"local merge").unwrap();
        assert_eq!(b.get_commit(merged).unwrap().snapshot().len(),3);
    }
    #[test]
    fn index_extends_only_new_records_and_rebuilds_after_reopen(){
        let l=ReplicaLimits::default();let mut s=VersionStore::new();
        let initial=s.replica_index_stats(l).unwrap();
        assert_eq!(initial.commits,1);assert_eq!(initial.contents,0);
        let a=s.commit("main",s.genesis(),vec![put("a",b"one")],"base").unwrap();
        let record=s.portable_commit(a,l).unwrap();
        assert_eq!(record.digest,s.commit_digest(a).unwrap());
        assert_eq!(s.resolve_replica_commit(record.digest,l).unwrap(),Some(a));
        let stats=s.replica_index_stats(l).unwrap();
        assert_eq!(stats.commits,2);assert_eq!(stats.contents,1);
        assert!(s.replica_inventory(ReplicaLimits{max_index_bytes:stats.indexed_bytes-1,..l}).is_err());
        let b=s.commit("main",a,vec![put("b",b"one")],"alias").unwrap();
        let next=s.replica_index_stats(l).unwrap();
        assert_eq!(next.commits,3);assert_eq!(next.contents,1);
        assert_eq!(s.portable_commit(a,l).unwrap(),record);
        assert_eq!(s.portable_commit(b,l).unwrap().digest,s.commit_digest(b).unwrap());
        let reopened=VersionStore::from_archive(&s.to_structural_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.replica_index_stats(l).unwrap(),next);
        assert_eq!(reopened.resolve_replica_commit(record.digest,l).unwrap(),Some(a));
    }

    #[test]
    fn bounded_transport_roundtrip_and_corruption(){
        let l=ReplicaLimits::default();let mut a=VersionStore::new();
        let x=a.commit("main",a.genesis(),vec![put("a",b"data")],"test").unwrap();
        let bundle=a.export_replica(x,&ReplicaInventory::default(),l).unwrap();
        let bytes=bundle.to_bytes(l).unwrap();
        assert_eq!(ReplicaBundle::from_bytes(&bytes,l).unwrap(),bundle);
        for i in [0,7,40,bytes.len()-1]{
            let mut bad=bytes.clone();bad[i]^=1;
            assert!(ReplicaBundle::from_bytes(&bad,l).is_err());
        }
        assert!(ReplicaBundle::from_bytes(&bytes,ReplicaLimits{max_bundle_bytes:10,..l}).is_err());
        assert!(ReplicaBundle::from_bytes(&bytes,ReplicaLimits{max_payload_bytes:1,..l}).is_err());
        let mut b=VersionStore::new();let root=b.genesis();
        let decoded=ReplicaBundle::from_bytes(&bytes,l).unwrap();
        let tip=decoded.tip;
        let y=b.import_replica("main",Some(root),tip,decoded,l).unwrap();
        assert_eq!(b.get(y,&k("a")).unwrap(),Some(&b"data"[..]));
    }
    #[test]
    fn bad_bundle_never_publishes_any_state(){
        let l=ReplicaLimits::default();let mut a=VersionStore::new();let mut b=VersionStore::new();
        let x=a.commit("main",a.genesis(),vec![put("a",b"x")],"a").unwrap();
        let bundle=a.export_replica(x,&b.replica_inventory(l).unwrap(),l).unwrap();
        let tip=bundle.tip;let mut bad=bundle.clone();bad.commits[0].message.push('!');
        assert!(matches!(b.import_replica("main",Some(b.genesis()),tip,bad,l),Err(ReplicaError::DigestMismatch)));
        let mut bad=bundle.clone();bad.payloads.clear();
        assert!(matches!(b.import_replica("main",Some(b.genesis()),tip,bad,l),Err(ReplicaError::MissingContent(_))));
        let mut bad=bundle.clone();bad.payloads.insert(VersionStore::payload_digest(b"unused"),Arc::from(&b"unused"[..]));
        assert!(b.import_replica("main",Some(b.genesis()),tip,bad,l).is_err());
        assert!(b.import_replica("main",Some(b.genesis()),tip,bundle.clone(),ReplicaLimits{max_edits:0,..l}).is_err());
        assert_eq!(b.commit_count(),1);assert_eq!(b.content_count(),0);
        let mut wrong=tip;wrong[0]^=1;
        assert!(b.import_replica("main",Some(b.genesis()),wrong,bundle.clone(),l).is_err());
        assert!(b.import_replica("main",Some(b.genesis()),tip,bundle,l).is_ok());
    }
}
