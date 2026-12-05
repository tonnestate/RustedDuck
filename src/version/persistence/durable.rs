//! Single-owner durable MVC store on Unix.
//! Journal records contain physical append-only logical deltas, not commands.
//! Acknowledgement follows fsync. After an uncertain write the handle is
//! poisoned and must be reopened. Checkpoint publication precedes WAL rotation.
use super::*;
use std::fs::{File,OpenOptions};
use std::io::{Seek,SeekFrom,Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::PathBuf;

const CHECKPOINT:&[u8;8]=b"RDMVCP01";
const WAL:&[u8;8]=b"RDMVCW01";
const FRAME:&[u8;8]=b"RDMVCF01";
const HEADER:usize=96; // magic + id + sequence + chain + checksum
const FRAME_HEADER:usize=88; // magic + sequence + length + previous + checksum
const FOOTER:usize=32;

#[derive(Clone,Copy,Debug)]
pub struct DurableVersionLimits{
    pub archive:ArchiveLimits,
    pub json:MemoryJsonLimits,
    pub max_wal_bytes:usize,
    pub max_frame_bytes:usize,
    /// Rotate before the next request after this many journal bytes.
    /// Zero disables automatic checkpoints.
    pub checkpoint_bytes:usize,
}
impl Default for DurableVersionLimits{
    fn default()->Self{
        Self{archive:ArchiveLimits::default(),json:MemoryJsonLimits::default(),
            max_wal_bytes:256*1024*1024,max_frame_bytes:64*1024*1024,
            checkpoint_bytes:32*1024*1024}
    }
}
#[derive(Debug)]
pub enum DurableVersionError{
    Archive(ArchiveError),
    Json(MemoryJsonError),
    Batch(BatchError),
    ReadView(ReadViewError),
    ObjectTx(ObjectTxError),
    ReviewCertificate(ReviewCertificateError),
    ReviewImpact(ImpactError),
    StaleRevision,
    LockPoisoned,
    Io(io::Error),
    Invalid(&'static str),
    Limit(&'static str),
    Locked,
    Poisoned,
    /// The caller did not receive an acknowledgement. Reopen to determine
    /// whether a complete, synced transaction was published.
    PublicationUncertain,
}
impl From<ArchiveError> for DurableVersionError{fn from(e:ArchiveError)->Self{Self::Archive(e)}}
impl From<MemoryJsonError> for DurableVersionError{fn from(e:MemoryJsonError)->Self{Self::Json(e)}}
impl From<BatchError> for DurableVersionError{fn from(e:BatchError)->Self{Self::Batch(e)}}
impl From<ReadViewError> for DurableVersionError{fn from(e:ReadViewError)->Self{Self::ReadView(e)}}
impl From<ObjectTxError> for DurableVersionError{fn from(e:ObjectTxError)->Self{Self::ObjectTx(e)}}
impl From<ReviewCertificateError> for DurableVersionError{fn from(e:ReviewCertificateError)->Self{Self::ReviewCertificate(e)}}
impl From<ImpactError> for DurableVersionError{fn from(e:ImpactError)->Self{Self::ReviewImpact(e)}}
impl From<io::Error> for DurableVersionError{fn from(e:io::Error)->Self{Self::Io(e)}}
type Result<T>=std::result::Result<T,DurableVersionError>;
fn add(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<()>{
    let next=total.checked_add(n).ok_or(DurableVersionError::Limit(label))?;
    if next>max{return Err(DurableVersionError::Limit(label));}
    *total=next;Ok(())
}
fn u64_at(bytes:&[u8])->u64{u64::from_le_bytes(bytes.try_into().expect("u64 field"))}
fn checkpoint_hash(bytes:&[u8])->VersionDigest{hash(b"RustedDuck/MVC/checkpoint/v1\0",bytes)}
fn header_hash(bytes:&[u8])->VersionDigest{hash(b"RustedDuck/MVC/wal-header/v1\0",bytes)}
fn frame_header_hash(bytes:&[u8])->VersionDigest{hash(b"RustedDuck/MVC/wal-frame-header/v1\0",bytes)}
fn frame_hash(bytes:&[u8])->VersionDigest{hash(b"RustedDuck/MVC/wal-frame/v1\0",bytes)}
fn genesis_chain(id:&[u8;16])->VersionDigest{hash(b"RustedDuck/MVC/wal-genesis/v1\0",id)}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
struct Position{id:[u8;16],sequence:u64,chain:VersionDigest}
fn wal_header(p:Position)->Vec<u8>{
    let mut out=WAL.to_vec();out.extend_from_slice(&p.id);out.extend_from_slice(&p.sequence.to_le_bytes());
    out.extend_from_slice(&p.chain);let h=header_hash(&out);out.extend_from_slice(&h);out
}
fn read_header(bytes:&[u8])->Result<Position>{
    if bytes.len()<HEADER||&bytes[..8]!=WAL||header_hash(&bytes[..64]).as_slice()!=&bytes[64..96]{
        return Err(DurableVersionError::Invalid("journal header"));
    }
    let p=Position{id:bytes[8..24].try_into().expect("id"),sequence:u64_at(&bytes[24..32]),
        chain:bytes[32..64].try_into().expect("chain")};
    if p.sequence==0&&p.chain!=genesis_chain(&p.id){return Err(DurableVersionError::Invalid("genesis chain"));}
    Ok(p)
}
fn checkpoint_bytes(store:&VersionStore,p:Position,l:DurableVersionLimits)->Result<Vec<u8>>{
    // V1 is used as the deterministic, conservatively budgeted checkpoint.
    // The existing V2/V3 standalone archive APIs remain unchanged.
    let archive=store.to_archive()?;
    if archive.len()>l.archive.max_file_bytes{return Err(DurableVersionError::Limit("checkpoint archive"));}
    let mut out=CHECKPOINT.to_vec();out.extend_from_slice(&p.id);out.extend_from_slice(&p.sequence.to_le_bytes());
    out.extend_from_slice(&p.chain);bytes(&mut out,&archive);
    let digest=checkpoint_hash(&out);out.extend_from_slice(&digest);Ok(out)
}
fn read_checkpoint(input:&[u8],l:DurableVersionLimits)->Result<(VersionStore,Position)>{
    if input.len()<104||&input[..8]!=CHECKPOINT{return Err(DurableVersionError::Invalid("checkpoint header"));}
    let end=input.len()-32;
    if checkpoint_hash(&input[..end]).as_slice()!=&input[end..]{return Err(DurableVersionError::Invalid("checkpoint checksum"));}
    let size=usize::try_from(u64_at(&input[64..72])).map_err(|_|DurableVersionError::Limit("checkpoint size"))?;
    if size>l.archive.max_file_bytes||size!=end-72{return Err(DurableVersionError::Invalid("checkpoint size"));}
    let p=Position{id:input[8..24].try_into().expect("id"),sequence:u64_at(&input[24..32]),
        chain:input[32..64].try_into().expect("chain")};
    if p.sequence==0&&p.chain!=genesis_chain(&p.id){return Err(DurableVersionError::Invalid("checkpoint genesis"));}
    Ok((VersionStore::from_archive(&input[72..end],l.archive)?,p))
}
fn read_bounded(path:&Path,max:usize)->Result<Vec<u8>>{
    let file=File::open(path)?;
    if !file.metadata()?.is_file(){return Err(DurableVersionError::Invalid("regular file required"));}
    let mut data=Vec::new();file.take((max as u64).saturating_add(1)).read_to_end(&mut data)?;
    if data.len()>max{return Err(DurableVersionError::Limit("file bytes"));}
    Ok(data)
}
fn open_wal(path:&Path)->Result<File>{
    let f=OpenOptions::new().read(true).write(true).open(path)?;
    if !f.metadata()?.is_file(){return Err(DurableVersionError::Invalid("journal file"));}
    Ok(f)
}
/// Tracks conservative V1 archive admission without reserializing history.
/// Also ensures recovery and checkpoint use the same cumulative limits.
#[derive(Debug,Default)]
struct Budget{
    payload_bytes:usize,
    key_bytes:usize,
    entries:usize,
    snapshot_keys:Vec<usize>,
    contents:usize,
    digests:BTreeSet<VersionDigest>,
    archive_records_bytes:usize,
}
impl Budget{
    fn extend(&mut self,store:&VersionStore,l:ArchiveLimits)->Result<()>{
        if store.content.len()>l.max_records||store.commits.len()>l.max_records||store.branches.len()>l.max_records{
            return Err(DurableVersionError::Limit("archive records"));
        }
        for i in self.contents..store.content.len(){
            let p=&store.content[i];
            if p.len()>l.max_payload_bytes{return Err(DurableVersionError::Limit("payload bytes"));}
            add(&mut self.payload_bytes,p.len(),l.max_decoded_payload_bytes,"decoded payload bytes")?;
            if !self.digests.insert(store.content_digest(ContentId(i)).expect("content digest")){
                return Err(DurableVersionError::Invalid("duplicate content digest"));
            }
            add(&mut self.archive_records_bytes,40,l.max_file_bytes,"archive bytes")?;
            add(&mut self.archive_records_bytes,p.len(),l.max_file_bytes,"archive bytes")?;
            self.contents+=1;
        }
        for i in self.snapshot_keys.len()..store.commits.len(){
            let c=&store.commits[i];
            if c.message.len()>l.max_string_bytes{return Err(DurableVersionError::Limit("message bytes"));}
            let delta=store.commit_delta(CommitId(i))?;
            if delta.len()>l.max_records{return Err(DurableVersionError::Limit("delta records"));}
            let base=c.parents.first().map(|p|&store.commits[p.0].snapshot);
            let base_keys=c.parents.first().map_or(0,|p|self.snapshot_keys[p.0]);
            let mut keys=base_keys;let mut delta_keys=0;
            add(&mut self.archive_records_bytes,49+8*c.parents.len(),l.max_file_bytes,"archive bytes")?;
            add(&mut self.archive_records_bytes,c.message.len(),l.max_file_bytes,"archive bytes")?;
            for e in &delta{
                if e.key.name.len()>l.max_string_bytes{return Err(DurableVersionError::Limit("key name bytes"));}
                add(&mut delta_keys,e.key.name.len(),l.max_snapshot_key_bytes,"delta key bytes")?;
                match (e.before,e.after){
                    (None,Some(_))=>add(&mut keys,e.key.name.len(),l.max_snapshot_key_bytes,"snapshot key bytes")?,
                    (Some(_),None)=>keys-=e.key.name.len(),
                    _=>{},
                }
                add(&mut self.archive_records_bytes,10+if e.after.is_some(){8}else{0},l.max_file_bytes,"archive bytes")?;
                add(&mut self.archive_records_bytes,e.key.name.len(),l.max_file_bytes,"archive bytes")?;
            }
            if !delta.is_empty(){
                add(&mut self.entries,base.map_or(0,|s|s.len()).max(c.snapshot.len()),l.max_snapshot_entries,"snapshot entries")?;
                add(&mut self.key_bytes,keys.max(base_keys),l.max_snapshot_key_bytes,"snapshot key bytes")?;
            }
            self.snapshot_keys.push(keys);
        }
        let mut bytes=64usize;
        add(&mut bytes,self.archive_records_bytes,l.max_file_bytes,"archive bytes")?;
        for name in store.branches.keys(){
            if name.len()>l.max_string_bytes{return Err(DurableVersionError::Limit("branch name bytes"));}
            add(&mut bytes,16,l.max_file_bytes,"archive bytes")?;
            add(&mut bytes,name.len(),l.max_file_bytes,"archive bytes")?;
        }
        Ok(())
    }
}
#[derive(Debug)]
struct DeltaWriter{data:Vec<u8>,max:usize}
impl DeltaWriter{
    fn put(&mut self,p:&[u8])->Result<()>{
        if p.len()>self.max.saturating_sub(self.data.len()){return Err(DurableVersionError::Limit("frame bytes"));}
        self.data.extend_from_slice(p);Ok(())
    }
    fn number(&mut self,n:usize)->Result<()>{self.put(&(n as u64).to_le_bytes())}
    fn blob(&mut self,p:&[u8])->Result<()>{self.number(p.len())?;self.put(p)}
}
fn encode_delta(store:&VersionStore,contents:usize,commits:usize,
    old_branches:&BTreeMap<String,CommitId>,max:usize)->Result<Vec<u8>>{
    let mut w=DeltaWriter{data:Vec::new(),max};
    w.number(contents)?;w.number(commits)?;
    w.number(store.content.len()-contents)?;
    for i in contents..store.content.len(){
        w.put(&store.content_digest(ContentId(i)).expect("content digest"))?;
        w.blob(&store.content[i])?;
    }
    w.number(store.commits.len()-commits)?;
    for i in commits..store.commits.len(){
        let c=&store.commits[i];w.put(&c.snapshot.merkle_digest())?;
        w.put(&[c.parents.len() as u8])?;
        for p in &c.parents{w.number(p.0)?;}
        w.blob(c.message.as_bytes())?;
        let delta=store.commit_delta(CommitId(i))?;w.number(delta.len())?;
        for e in delta{
            w.put(&[tag(e.key.kind)])?;w.blob(e.key.name.as_bytes())?;
            match e.after{None=>w.put(&[0])?,Some(id)=>{w.put(&[1])?;w.number(id.0)?;}}
        }
    }
    // Current public operations never remove branches.
    if old_branches.keys().any(|k|!store.branches.contains_key(k)){
        return Err(DurableVersionError::Invalid("branch deletion not supported"));
    }
    let changed=store.branches.iter().filter(|(k,v)|old_branches.get(*k)!=Some(*v)).count();
    w.number(changed)?;
    for (name,id) in &store.branches{
        if old_branches.get(name)!=Some(id){w.blob(name.as_bytes())?;w.number(id.0)?;}
    }
    Ok(w.data)
}
/// Recovery is private until all records validate. The append-only IDs
/// preserve even duplicate logical commit events and ordered merge parents.
fn apply_delta(store:&mut VersionStore,input:&[u8],budget:&mut Budget,l:DurableVersionLimits)->Result<()>{
    let mut r=Reader{remaining:input,limits:l.archive};
    if r.number()?!=store.content.len()||r.number()?!=store.commits.len(){
        return Err(DurableVersionError::Invalid("delta base counts"));
    }
    let n=r.count(40)?;
    if n>l.archive.max_records.saturating_sub(store.content.len()){return Err(DurableVersionError::Limit("content records"));}
    let mut decoded=budget.payload_bytes;
    for _ in 0..n{
        let d=r.digest()?;let payload=r.blob(l.archive.max_payload_bytes)?;
        add(&mut decoded,payload.len(),l.archive.max_decoded_payload_bytes,"decoded payload bytes")?;
        if VersionStore::payload_digest(payload)!=d||budget.digests.contains(&d)||store.interned.contains_key(payload){
            return Err(DurableVersionError::Invalid("delta payload"));
        }
        let id=store.intern(payload.to_vec());
        store.content_hashes[id.0].set(d).expect("new digest slot");
    }
    // Index payloads and detect duplicate digests within the same frame
    // before constructing its commit snapshots.
    budget.extend(store,l.archive)?;
    let n=r.count(49)?;
    if n>l.archive.max_records.saturating_sub(store.commits.len()){return Err(DurableVersionError::Limit("commit records"));}
    for _ in 0..n{
        let root=r.digest()?;let count=r.byte()? as usize;
        if !(1..=2).contains(&count){return Err(DurableVersionError::Invalid("delta parents"));}
        let mut parents=Vec::with_capacity(count);
        for _ in 0..count{
            let p=CommitId(r.number()?);
            if p.0>=store.commits.len()||parents.contains(&p){return Err(DurableVersionError::Invalid("delta parent order"));}
            parents.push(p);
        }
        let message=r.string()?;
        let mut snapshot=Arc::clone(&store.commits[parents[0].0].snapshot);
        let edits=r.count(10)?;
        let base_len=snapshot.len();let base_keys=budget.snapshot_keys[parents[0].0];
        let mut next_len=base_len;let mut next_keys=base_keys;
        let mut delta:Vec<Change>=Vec::with_capacity(edits.min(4096));
        let mut delta_keys=0;
        for _ in 0..edits{
            let key=ObjectKey{kind:kind(r.byte()?)?,name:r.string()?};
            if key.name.trim().is_empty()||delta.last().map_or(false,|p|p.key>=key){
                return Err(DurableVersionError::Invalid("delta key order"));
            }
            add(&mut delta_keys,key.name.len(),l.archive.max_snapshot_key_bytes,"delta keys")?;
            let old=snapshot.get(&key).copied();
            let after=match r.byte()?{
                0=>None,
                1=>{let id=ContentId(r.number()?);
                    if id.0>=store.content.len(){return Err(DurableVersionError::Invalid("delta content id"));}
                    Some(id)}
                _=>return Err(DurableVersionError::Invalid("delta opcode")),
            };
            if old==after{return Err(DurableVersionError::Invalid("redundant delta"));}
            if old.is_none(){
                add(&mut next_keys,key.name.len(),l.archive.max_snapshot_key_bytes,"snapshot keys")?;
                next_len=next_len.checked_add(1).ok_or(DurableVersionError::Limit("snapshot entries"))?;
            }else if after.is_none(){next_len-=1;next_keys-=key.name.len();}
            delta.push(Change{key,before:old,after});
        }
        if !delta.is_empty()&&(base_len.max(next_len)>l.archive.max_snapshot_entries.saturating_sub(budget.entries)||
            base_keys.max(next_keys)>l.archive.max_snapshot_key_bytes.saturating_sub(budget.key_bytes)){
            return Err(DurableVersionError::Limit("snapshot expansion"));
        }
        // As with archive recovery, delete first so intermediate paths do
        // not exceed the admitted logical snapshot sizes.
        for change in &delta{
            if change.after.is_none(){Arc::make_mut(&mut snapshot).remove(&change.key);}
        }
        for change in delta{
            if let Some(id)=change.after{
                Arc::make_mut(&mut snapshot).insert(change.key,id,store.content_digest(id).expect("content digest"));
            }
        }
        if snapshot.merkle_digest()!=root{return Err(DurableVersionError::Invalid("snapshot root"));}
        store.commits.push(Commit{parents,message,snapshot});
        budget.extend(store,l.archive)?;
    }
    let n=r.count(16)?;let mut previous:Option<String>=None;
    for _ in 0..n{
        let name=r.string()?;let id=CommitId(r.number()?);
        if name.trim().is_empty()||id.0>=store.commits.len()||previous.as_ref().map_or(false,|p|p>=&name)||
            store.branches.get(&name)==Some(&id){
            return Err(DurableVersionError::Invalid("delta branch"));
        }
        previous=Some(name.clone());store.branches.insert(name,id);
    }
    if !r.remaining.is_empty(){return Err(DurableVersionError::Invalid("delta trailing bytes"));}
    budget.extend(store,l.archive)?;Ok(())
}
// The paired-store coordinator uses the existing WAL body codec without
// a second mutation grammar, frame protocol, or independent publication.
pub(in crate::version) struct PairedDeltaBudget(Budget);
impl PairedDeltaBudget{
    pub(in crate::version) fn new(store:&VersionStore,limits:ArchiveLimits)->Result<Self>{
        let mut budget=Budget::default();
        budget.extend(store,limits)?;
        Ok(Self(budget))
    }
    pub(in crate::version) fn apply(&mut self,store:&mut VersionStore,bytes:&[u8],
        limits:ArchiveLimits,max:usize)->Result<()>{
        if bytes.len()>max{return Err(DurableVersionError::Limit("paired delta bytes"));}
        apply_delta(store,bytes,&mut self.0,DurableVersionLimits{archive:limits,max_frame_bytes:max,..DurableVersionLimits::default()})
    }
}
pub(in crate::version) fn encode_paired_delta(store:&VersionStore,
    point:&crate::version::transaction::Savepoint,limits:ArchiveLimits,max:usize)->Result<Vec<u8>>{
    if point.contents>store.content.len()||point.commits>store.commits.len(){
        return Err(DurableVersionError::Invalid("paired delta base"));
    }
    PairedDeltaBudget::new(store,limits)?;
    encode_delta(store,point.contents,point.commits,&point.branches,max)
}

fn frame(p:Position,body:&[u8],l:DurableVersionLimits)->Result<(Vec<u8>,Position)>{
    if body.len()>l.max_frame_bytes{return Err(DurableVersionError::Limit("frame bytes"));}
    let sequence=p.sequence.checked_add(1).ok_or(DurableVersionError::Limit("sequence"))?;
    let mut out=FRAME.to_vec();out.extend_from_slice(&sequence.to_le_bytes());
    out.extend_from_slice(&(body.len() as u64).to_le_bytes());out.extend_from_slice(&p.chain);
    let h=frame_header_hash(&out);out.extend_from_slice(&h);out.extend_from_slice(body);
    let chain=frame_hash(&out);out.extend_from_slice(&chain);
    Ok((out,Position{id:p.id,sequence,chain}))
}
/// Scan the entire log, including the prefix already covered by a
/// checkpoint. A complete invalid frame is corruption, never a torn tail.
fn recover(store:&mut VersionStore,checkpoint:Position,log:&[u8],budget:&mut Budget,
    l:DurableVersionLimits)->Result<(Position,usize)>{
    let mut p=read_header(log)?;
    if p.id!=checkpoint.id||p.sequence>checkpoint.sequence||
        p.sequence==checkpoint.sequence&&p.chain!=checkpoint.chain{
        return Err(DurableVersionError::Invalid("journal/checkpoint mismatch"));
    }
    let mut offset=HEADER;
    while offset<log.len(){
        let remaining=&log[offset..];
        if remaining.len()<FRAME_HEADER{break;}
        let h=&remaining[..FRAME_HEADER];
        if &h[..8]!=FRAME||frame_header_hash(&h[..56]).as_slice()!=&h[56..88]||
            h[24..56]!=p.chain||Some(u64_at(&h[8..16]))!=p.sequence.checked_add(1){
            return Err(DurableVersionError::Invalid("frame header"));
        }
        let len=usize::try_from(u64_at(&h[16..24])).map_err(|_|DurableVersionError::Limit("frame size"))?;
        if len>l.max_frame_bytes{return Err(DurableVersionError::Limit("frame size"));}
        let end=FRAME_HEADER.checked_add(len).and_then(|n|n.checked_add(FOOTER))
            .ok_or(DurableVersionError::Limit("frame size"))?;
        if remaining.len()<end{break;}
        let chain=frame_hash(&remaining[..end-FOOTER]);
        if chain.as_slice()!=&remaining[end-FOOTER..end]{return Err(DurableVersionError::Invalid("frame checksum"));}
        p=Position{id:p.id,sequence:u64_at(&h[8..16]),chain};
        if p.sequence==checkpoint.sequence&&p.chain!=checkpoint.chain{
            return Err(DurableVersionError::Invalid("checkpoint chain"));
        }
        if p.sequence>checkpoint.sequence{
            apply_delta(store,&remaining[FRAME_HEADER..end-FOOTER],budget,l)?;
        }
        offset+=end;
    }
    if p.sequence<checkpoint.sequence{return Err(DurableVersionError::Invalid("journal ends before checkpoint"));}
    Ok((p,offset))
}

#[derive(Debug)]
pub struct DurableVersionStore{
    store:VersionStore,
    _owner:File,
    journal:File,
    directory:PathBuf,
    position:Position,
    journal_bytes:usize,
    budget:Budget,
    limits:DurableVersionLimits,
    poisoned:bool,
}
impl DurableVersionStore{
    /// Directory must exist and be private to the application. The stable
    /// lock file must not be deleted or replaced while any handle is open.
    /// Uses the standard-library file lock (Rust 1.89 or newer).
    pub fn open(directory:impl AsRef<Path>,limits:DurableVersionLimits)->Result<Self>{
        let directory=directory.as_ref().to_owned();
        if limits.max_wal_bytes<HEADER||limits.max_frame_bytes==0{
            return Err(DurableVersionError::Limit("journal configuration"));
        }
        let owner=OpenOptions::new().read(true).write(true).create(true).mode(0o600).open(directory.join("owner.lock"))?;
        owner.try_lock().map_err(|_|DurableVersionError::Locked)?;
        let checkpoint_path=directory.join("checkpoint.mvc");
        let wal_path=directory.join("journal.mvc");
        let checkpoint_exists=checkpoint_path.try_exists()?;
        let wal_exists=wal_path.try_exists()?;
        if checkpoint_exists&&!wal_exists{return Err(DurableVersionError::Invalid("missing journal"));}
        if !wal_exists{
            let store=VersionStore::new();let mut id=[0;16];
            getrandom::getrandom(&mut id).map_err(|_|DurableVersionError::Invalid("store identity entropy"))?;
            let p=Position{id,sequence:0,chain:genesis_chain(&id)};
            store.save_encoded_archive(&wal_path,wal_header(p))?;
        }
        let log=read_bounded(&wal_path,limits.max_wal_bytes)?;
        let header=read_header(&log)?;
        let (mut store,checkpoint)=if checkpoint_exists{
            let max=limits.archive.max_file_bytes.checked_add(104).ok_or(DurableVersionError::Limit("checkpoint bytes"))?;
            read_checkpoint(&read_bounded(&checkpoint_path,max)?,limits)?
        }else{
            if header.sequence!=0{return Err(DurableVersionError::Invalid("missing checkpoint"));}
            (VersionStore::new(),header)
        };
        let mut budget=Budget::default();budget.extend(&store,limits.archive)?;
        let (position,valid)=recover(&mut store,checkpoint,&log,&mut budget,limits)?;
        let mut journal=open_wal(&wal_path)?;
        if valid!=log.len(){
            journal.set_len(valid as u64)?;journal.sync_all()?;
        }
        journal.seek(SeekFrom::Start(valid as u64))?;
        Ok(Self{store,_owner:owner,journal,directory,position,journal_bytes:valid,budget,limits,poisoned:false})
    }
    pub fn sequence(&self)->u64{self.position.sequence}
    pub fn journal_bytes(&self)->usize{self.journal_bytes}
    pub fn is_poisoned(&self)->bool{self.poisoned}
    /// Read-only access is withheld after uncertain publication.
    pub fn store(&self)->Result<&VersionStore>{
        if self.poisoned{return Err(DurableVersionError::Poisoned);}Ok(&self.store)
    }
    /// Persist a verified review witness for any available historical
    /// revision. This cache is separate from the authoritative WAL.
    /// Failure cannot invalidate or advance the durable transaction chain.
    pub fn save_review_checkpoint(&self,index:&ReviewIndex,limits:ReviewCertificateLimits)->Result<()>{
        let store=self.store()?;
        let witness=index.to_certificate(store,limits)?;
        let mut bytes=b"RDMVCR01".to_vec();
        bytes.extend_from_slice(&self.position.id);
        bytes.extend_from_slice(&(index.at().0 as u64).to_le_bytes());
        bytes.extend_from_slice(&witness);
        store.save_encoded_archive(&self.directory.join("review.mvc"),bytes)?;
        Ok(())
    }

    /// Restore the persisted witness against the exact recovered snapshot,
    /// then incrementally advance to the requested branch head. Missing
    /// cache files return None; malformed or foreign caches fail explicitly.
    /// No cached state is allowed to bypass rank or revision validation.
    pub fn restore_review_checkpoint(&self,branch:&str,limits:ReviewLimits,cert:ReviewCertificateLimits)
        ->Result<Option<(ReviewIndex,Option<ReviewAdvance>)>>{
        let store=self.store()?;
        let head=store.head(branch).map_err(ImpactError::from)?;
        let path=self.directory.join("review.mvc");
        if !path.try_exists()?{return Ok(None);}
        let max=cert.max_bytes.checked_add(32).ok_or(DurableVersionError::Limit("review checkpoint bytes"))?;
        let bytes=read_bounded(&path,max)?;
        if bytes.len()<32||&bytes[..8]!=b"RDMVCR01"||bytes[8..24]!=self.position.id{
            return Err(DurableVersionError::Invalid("review checkpoint identity"));
        }
        let at=CommitId(usize::try_from(u64_at(&bytes[24..32]))
            .map_err(|_|DurableVersionError::Limit("review checkpoint commit"))?);
        let mut index=store.review_from_certificate(at,&bytes[32..],limits,cert)?;
        let advance=if at==head{None}else{Some(index.advance(store,head)?)};
        Ok(Some((index,advance)))
    }

    /// Run one existing JSON operation. Only actual logical changes are
    /// journaled. Response construction finishes before durable publication.
    /// No mutable access to the underlying store is exposed.
    pub fn execute_json(&mut self,input:&str)->Result<String>{
        if self.poisoned{return Err(DurableVersionError::Poisoned);}
        if self.limits.checkpoint_bytes!=0&&self.journal_bytes.saturating_sub(HEADER)>=self.limits.checkpoint_bytes{
            self.checkpoint()?;
        }
        let contents=self.store.content.len();let commits=self.store.commits.len();
        let branches=self.store.branches.clone();
        let response=self.store.execute_memory_json(input,self.limits.json);
        let changed=contents!=self.store.content.len()||commits!=self.store.commits.len()||branches!=self.store.branches;
        let response=match response{
            Ok(response)=>response,
            Err(e)=>{
                if changed{self.poisoned=true;return Err(DurableVersionError::PublicationUncertain);}
                return Err(e.into());
            }
        };
        if !changed{return Ok(response);}
        // Any subsequent error leaves the in-memory state private. A
        // successful frame is the sole durable publication boundary.
        let result=(||->Result<()>{
            self.budget.extend(&self.store,self.limits.archive)?;
            let body=encode_delta(&self.store,contents,commits,&branches,self.limits.max_frame_bytes)?;
            let (bytes,next)=frame(self.position,&body,self.limits)?;
            if bytes.len()>self.limits.max_wal_bytes.saturating_sub(HEADER){
                return Err(DurableVersionError::Limit("transaction exceeds journal capacity"));
            }
            if bytes.len()>self.limits.max_wal_bytes.saturating_sub(self.journal_bytes){
                // Cannot checkpoint the unacknowledged state. Reopen and
                // checkpoint the old state before retrying this operation.
                return Err(DurableVersionError::Limit("journal capacity"));
            }
            self.journal.write_all(&bytes).and_then(|_|self.journal.sync_all())
                .map_err(|_|DurableVersionError::PublicationUncertain)?;
            self.position=next;self.journal_bytes+=bytes.len();Ok(())
        })();
        if let Err(e)=result{self.poisoned=true;return Err(e);}
        Ok(response)
    }
    /// One batch, one durable publication frame. Commands observe earlier
    /// writes in the same batch. Before an append begins, a rejected batch
    /// restores the previous logical state and archive admission counters.
    pub fn execute_batch(&mut self,commands:&[&str],mut limits:BatchLimits)->Result<Vec<String>>{
        if self.poisoned{return Err(DurableVersionError::Poisoned);}
        if self.limits.checkpoint_bytes!=0&&self.journal_bytes.saturating_sub(HEADER)>=self.limits.checkpoint_bytes{
            self.checkpoint()?;
        }
        // The store's configured per-command bounds are authoritative.
        limits.json.max_request_bytes=limits.json.max_request_bytes.min(self.limits.json.max_request_bytes);
        limits.json.max_response_bytes=limits.json.max_response_bytes.min(self.limits.json.max_response_bytes);
        limits.json.max_edits=limits.json.max_edits.min(self.limits.json.max_edits);
        // Intersect every nested limit; callers may tighten but not
        // enlarge the durable owner's configured resource budgets.
        let cap=self.limits.json.context;
        let c=&mut limits.json.context;
        c.max_objects=c.max_objects.min(cap.max_objects);
        c.max_edges=c.max_edges.min(cap.max_edges);
        c.max_key_bytes=c.max_key_bytes.min(cap.max_key_bytes);
        c.max_logical_payload_bytes=c.max_logical_payload_bytes.min(cap.max_logical_payload_bytes);
        c.max_transfer_bytes=c.max_transfer_bytes.min(cap.max_transfer_bytes);
        c.max_inventory=c.max_inventory.min(cap.max_inventory);
        c.knowledge.max_objects=c.knowledge.max_objects.min(cap.knowledge.max_objects);
        c.knowledge.max_edges=c.knowledge.max_edges.min(cap.knowledge.max_edges);
        c.knowledge.max_metadata_bytes=c.knowledge.max_metadata_bytes.min(cap.knowledge.max_metadata_bytes);
        c.knowledge.max_hashed_payload_bytes=c.knowledge.max_hashed_payload_bytes.min(cap.knowledge.max_hashed_payload_bytes);
        let point=self.store.savepoint();
        let replies=self.store.execute_batch_json(commands,limits)?;
        if !point.changed(&self.store){return Ok(replies);}
        self.publish_prepared(point)?;
        Ok(replies)
    }

    /// Capture a branch for independent point-read/write preparation.
    pub fn begin_object_transaction(&self,branch:&str,view:ReadViewLimits,limits:ObjectTxLimits)
        ->Result<DurableObjectTransaction>{
        let db=self.store()?;
        Ok(DurableObjectTransaction{owner:self.position.id,inner:db.begin_object_transaction(branch,view,limits)?})
    }

    /// Validate only the recorded dependencies against the current branch.
    /// No whole-store sequence equality is required. Publication uses one
    /// synced journal frame; failures before append restore the old state.
    pub fn commit_object_transaction(&mut self,tx:DurableObjectTransaction,
        message:impl Into<String>,mut cap:ObjectTxLimits)->Result<ObjectTxReceipt>{
        if self.poisoned{return Err(DurableVersionError::Poisoned);}
        if tx.owner!=self.position.id{return Err(ObjectTxError::ForeignSnapshot.into());}
        if self.limits.checkpoint_bytes!=0&&self.journal_bytes.saturating_sub(HEADER)>=self.limits.checkpoint_bytes{
            self.checkpoint()?;
        }
        cap.max_keys=cap.max_keys.min(self.limits.json.max_edits);
        cap.max_message_bytes=cap.max_message_bytes.min(self.limits.archive.max_string_bytes);
        cap.max_key_bytes=cap.max_key_bytes.min(self.limits.archive.max_snapshot_key_bytes);
        cap.max_write_bytes=cap.max_write_bytes.min(self.limits.archive.max_decoded_payload_bytes);
        let point=self.store.savepoint();
        let receipt=self.store.commit_object_transaction(tx.inner,message,cap)?;
        if !point.changed(&self.store){return Ok(receipt);}
        self.publish_prepared(point)?;
        Ok(receipt)
    }

    fn publish_prepared(&mut self,point:super::super::transaction::Savepoint)->Result<()>{
        let prepare=(||->Result<(Vec<u8>,Position)>{
            self.budget.extend(&self.store,self.limits.archive)?;
            let body=encode_delta(&self.store,point.contents,point.commits,&point.branches,self.limits.max_frame_bytes)?;
            let (bytes,next)=frame(self.position,&body,self.limits)?;
            if bytes.len()>self.limits.max_wal_bytes.saturating_sub(self.journal_bytes){
                return Err(DurableVersionError::Limit("journal capacity"));
            }
            Ok((bytes,next))
        })();
        let (bytes,next)=match prepare{
            Ok(v)=>v,
            Err(e)=>{
                self.store.rollback_to(point);
                let mut budget=Budget::default();
                if budget.extend(&self.store,self.limits.archive).is_err(){
                    self.poisoned=true;return Err(DurableVersionError::Poisoned);
                }
                self.budget=budget;
                return Err(e);
            }
        };
        if self.journal.write_all(&bytes).and_then(|_|self.journal.sync_all()).is_err(){
            self.poisoned=true;return Err(DurableVersionError::PublicationUncertain);
        }
        self.position=next;self.journal_bytes+=bytes.len();Ok(())
    }

    pub fn revision_token(&self)->Result<DurableRevision>{
        self.store()?;Ok(DurableRevision(self.position))
    }

    /// Optimistic, whole-store compare-and-set. The token binds both
    /// store identity and the exact durable publication chain position.
    pub fn execute_batch_if(&mut self,expected:DurableRevision,commands:&[&str],limits:BatchLimits)->Result<Vec<String>>{
        if self.revision_token()?!=expected{return Err(DurableVersionError::StaleRevision);}
        self.execute_batch(commands,limits)
    }

    /// Publish checkpoint first, then replace the WAL with its new base.
    /// Recovery accepts the old log if the crash occurs between these steps.
    pub fn checkpoint(&mut self)->Result<()>{
        if self.poisoned{return Err(DurableVersionError::Poisoned);}
        let data=checkpoint_bytes(&self.store,self.position,self.limits)?;
        let result=(||->Result<()>{
            self.store.save_encoded_archive(&self.directory.join("checkpoint.mvc"),data)?;
            let wal=self.directory.join("journal.mvc");
            self.store.save_encoded_archive(&wal,wal_header(self.position))?;
            let mut journal=open_wal(&wal)?;journal.seek(SeekFrom::Start(HEADER as u64))?;
            self.journal=journal;self.journal_bytes=HEADER;Ok(())
        })();
        if let Err(e)=result{self.poisoned=true;return Err(e);}
        Ok(())
    }
}

/// Prepared transaction bound to the identity of its durable owner.
/// Dereferencing exposes only the staged object transaction, not the store.
#[derive(Debug)]
pub struct DurableObjectTransaction{
    owner:[u8;16],
    inner:ObjectTransaction,
}
impl std::ops::Deref for DurableObjectTransaction{
    type Target=ObjectTransaction;
    fn deref(&self)->&ObjectTransaction{&self.inner}
}
impl DurableObjectTransaction{
    pub fn get(&mut self,key:&ObjectKey)->std::result::Result<Option<&[u8]>,ObjectTxError>{
        self.inner.get(key)
    }
    pub fn put(&mut self,key:ObjectKey,value:Vec<u8>)->std::result::Result<(),ObjectTxError>{
        self.inner.put(key,value)
    }
    pub fn remove(&mut self,key:ObjectKey)->std::result::Result<(),ObjectTxError>{
        self.inner.remove(key)
    }
    pub fn guard_snapshot(&mut self){self.inner.guard_snapshot();}
    pub fn keys(&mut self,max:usize)->std::result::Result<Vec<ObjectKey>,ObjectTxError>{
        self.inner.keys(max)
    }
    pub fn keys_with_prefix(&mut self,kind:ObjectKind,prefix:&str,max:usize)
        ->std::result::Result<Vec<ObjectKey>,ObjectTxError>{
        self.inner.keys_with_prefix(kind,prefix,max)
    }
}

/// Opaque token for optimistic transactions. Not an authentication token.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct DurableRevision(Position);
impl DurableRevision{
    pub fn sequence(&self)->u64{self.0.sequence}
}

#[derive(Clone,Debug)]
pub struct AgentReadView{
    pub revision:DurableRevision,
    pub view:ReadView,
}

/// Share one durable owner across threads. Writers are serialized; a
/// captured immutable read view can be used after the owner lock is
/// released, including while another thread commits or checkpoints.
#[derive(Clone,Debug)]
pub struct SharedDurableVersionStore{
    inner:Arc<std::sync::Mutex<DurableVersionStore>>,
}
impl SharedDurableVersionStore{
    pub fn new(store:DurableVersionStore)->Self{
        Self{inner:Arc::new(std::sync::Mutex::new(store))}
    }
    fn lock(&self)->Result<std::sync::MutexGuard<'_,DurableVersionStore>>{
        self.inner.lock().map_err(|_|DurableVersionError::LockPoisoned)
    }
    pub fn read_branch(&self,branch:&str,limits:ReadViewLimits)->Result<AgentReadView>{
        let db=self.lock()?;
        let revision=db.revision_token()?;
        let store=db.store()?;
        let at=store.head(branch).map_err(ReadViewError::from)?;
        Ok(AgentReadView{revision,view:store.read_view(at,limits)?})
    }
    pub fn begin_object_transaction(&self,branch:&str,view:ReadViewLimits,limits:ObjectTxLimits)
        ->Result<DurableObjectTransaction>{
        self.lock()?.begin_object_transaction(branch,view,limits)
    }
    pub fn commit_object_transaction(&self,tx:DurableObjectTransaction,message:impl Into<String>,limits:ObjectTxLimits)
        ->Result<ObjectTxReceipt>{
        self.lock()?.commit_object_transaction(tx,message,limits)
    }
    pub fn execute_batch_if(&self,expected:DurableRevision,commands:&[&str],limits:BatchLimits)->Result<Vec<String>>{
        self.lock()?.execute_batch_if(expected,commands,limits)
    }
    pub fn checkpoint(&self)->Result<()>{
        self.lock()?.checkpoint()
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use std::sync::atomic::{AtomicU64,Ordering};
    static NEXT:AtomicU64=AtomicU64::new(0);
    struct Directory(PathBuf);
    impl Directory{
        fn new()->Self{
            let p=std::env::temp_dir().join(format!("rd-mvc-wal-{}-{}",std::process::id(),NEXT.fetch_add(1,Ordering::Relaxed)));
            std::fs::create_dir(&p).unwrap();Self(p)
        }
    }
    impl Drop for Directory{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
    fn write_fact(db:&mut DurableVersionStore,expected:usize,value:&str)->String{
        db.execute_json(&format!(r#"{{"op":"remember","branch":"main","expected":"{expected}","message":"write","edits":[{{"action":"put","key":{{"kind":"fact","name":"x"}},"encoding":"utf8","payload":"{value}"}}]}}"#)).unwrap()
    }
    fn value(db:&DurableVersionStore)->Vec<u8>{
        let s=db.store().unwrap();s.get(s.head("main").unwrap(),&ObjectKey::new(ObjectKind::Fact,"x")).unwrap().unwrap().to_vec()
    }
    #[test]
    fn durable_replay_preserves_ids_branches_and_exact_history(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(write_fact(&mut db,0,"one"),r#"{"ok":true,"commit":"1"}"#);
        db.execute_json(r#"{"op":"branch","name":"agent","at":"1"}"#).unwrap();
        write_fact(&mut db,1,"two");
        assert_eq!(db.sequence(),3);
        let archive=db.store().unwrap().to_archive().unwrap();
        assert!(matches!(DurableVersionStore::open(&d.0,l),Err(DurableVersionError::Locked)));
        drop(db);
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.store().unwrap().to_archive().unwrap(),archive);
        assert_eq!(db.sequence(),3);assert_eq!(value(&db),b"two");
        db.checkpoint().unwrap();assert_eq!(db.journal_bytes(),HEADER);
        drop(db);
        let db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.store().unwrap().to_archive().unwrap(),archive);
        assert_eq!(db.sequence(),3);
    }
    #[test]
    fn checkpoint_ahead_of_unrotated_journal_recovers(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        write_fact(&mut db,0,"one");
        let archive=db.store.to_archive().unwrap();
        // Simulate interruption after the checkpoint rename and before WAL rotation.
        let checkpoint=checkpoint_bytes(&db.store,db.position,l).unwrap();
        db.store.save_encoded_archive(&d.0.join("checkpoint.mvc"),checkpoint).unwrap();
        drop(db);
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.store.to_archive().unwrap(),archive);
        write_fact(&mut db,1,"two");drop(db);
        let db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.sequence(),2);assert_eq!(value(&db),b"two");
    }
    #[test]
    fn incomplete_tail_is_truncated_but_complete_corruption_is_rejected(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        write_fact(&mut db,0,"one");
        let good=db.journal_bytes();
        let (next,_)=frame(db.position,b"not a complete transaction",l).unwrap();
        drop(db);
        let path=d.0.join("journal.mvc");
        for cut in [1,FRAME_HEADER-1,FRAME_HEADER+1,next.len()-1]{
            let mut f=OpenOptions::new().append(true).open(&path).unwrap();
            f.write_all(&next[..cut]).unwrap();f.sync_all().unwrap();drop(f);
            let db=DurableVersionStore::open(&d.0,l).unwrap();
            assert_eq!(db.sequence(),1);assert_eq!(db.journal_bytes(),good);
            assert_eq!(value(&db),b"one");drop(db);
        }
        let mut bytes=std::fs::read(&path).unwrap();
        let end=bytes.len()-1;bytes[end]^=1;std::fs::write(&path,bytes).unwrap();
        assert!(DurableVersionStore::open(&d.0,l).is_err());
    }
    #[test]
    fn native_factor_graph_survives_durable_recovery_and_refresh(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        let put=r#"{"op":"put_factor","branch":"main","expected":"0","key":{"kind":"source","name":"edges"},"factor":{"scope":["0","1"],"rows":[{"key":["1","2"],"weight":"3"},{"key":["2","3"],"weight":"5"}]}}"#;
        db.execute_json(put).unwrap();
        let source=ObjectKey::new(ObjectKind::Source,"edges");
        let output=ObjectKey::new(ObjectKind::State,"edge-count");
        let pin=db.store().unwrap().revision(CommitId(1),&source).unwrap().digest
            .iter().map(|b|format!("{b:02x}")).collect::<Vec<_>>().join("");
        let graph=format!(r#"{{"op":"materialize_factor_graph","branch":"main","expected":"1","output":{{"kind":"state","name":"edge-count"}},"graph":{{"nodes":[{{"type":"input","revision":{{"key":{{"kind":"source","name":"edges"}},"digest":"{pin}"}}}},{{"type":"project","input":"0","retained":[]}}],"output":"1"}}}}"#);
        db.execute_json(&graph).unwrap();
        assert_eq!(db.sequence(),2);
        let before=db.store().unwrap().to_archive().unwrap();
        drop(db);
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.store().unwrap().to_archive().unwrap(),before);
        let old=db.store().unwrap().verify_factor_graph(CommitId(2),&output,crate::version::FactorGraphLimits::default()).unwrap();
        assert_eq!(old.graph_version,0);
        let update=put.replace(r#""expected":"0""#,r#""expected":"2""#).replace(r#""weight":"5""#,r#""weight":"7""#);
        db.execute_json(&update).unwrap();
        let refresh=r#"{"op":"refresh_factor_graph","branch":"main","expected":"3","baseline":"2","output":{"kind":"state","name":"edge-count"}}"#;
        let sequence=db.sequence();
        assert!(db.execute_batch(&[refresh,r#"{"op":"unknown"}"#],BatchLimits::default()).is_err());
        assert_eq!(db.sequence(),sequence);
        assert_eq!(db.store().unwrap().head("main").unwrap(),CommitId(3));
        db.execute_json(refresh).unwrap();
        let bytes=db.store().unwrap().to_archive().unwrap();drop(db);
        let db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.store().unwrap().to_archive().unwrap(),bytes);
        let store=db.store().unwrap();
        let old=store.verify_factor_graph(CommitId(2),&output,crate::version::FactorGraphLimits::default()).unwrap();
        let new=store.verify_factor_graph(CommitId(4),&output,crate::version::FactorGraphLimits::default()).unwrap();
        assert_ne!(old.result,new.result);assert_eq!(new.graph_version,1);
        assert_eq!(crate::dependency::decode_factor_payload(store.get(CommitId(4),&output).unwrap().unwrap()).unwrap(),
            crate::Factor::scalar(10u128));
    }
    #[test]
    fn automatic_checkpoint_and_read_only_requests(){
        let d=Directory::new();let l=DurableVersionLimits{checkpoint_bytes:1,..DurableVersionLimits::default()};
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        write_fact(&mut db,0,"one");
        let response=db.execute_json(r#"{"op":"head","branch":"main"}"#).unwrap();
        assert_eq!(response,r#"{"ok":true,"commit":"1"}"#);
        assert_eq!(db.sequence(),1);assert_eq!(db.journal_bytes(),HEADER);
        assert!(db.execute_json(r#"{"op":"remember","branch":"main","expected":"0","message":"stale","edits":[]}"#).is_err());
        assert!(!db.is_poisoned());assert_eq!(db.sequence(),1);
    }
    #[test]
    fn unpublishable_mutation_poisoned_and_not_recovered(){
        let d=Directory::new();let l=DurableVersionLimits{max_frame_bytes:16,..DurableVersionLimits::default()};
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        let result=db.execute_json(r#"{"op":"branch","name":"agent","at":"0"}"#);
        assert!(matches!(result,Err(DurableVersionError::Limit(_))));
        assert!(db.is_poisoned());assert!(db.store().is_err());drop(db);
        let db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.sequence(),0);
        assert!(db.store().unwrap().head("agent").is_err());
    }
    #[test]
    fn multi_command_transaction_has_one_frame_and_no_partial_publication(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        let a=r#"{"op":"remember","branch":"main","expected":"0","message":"one","edits":[{"action":"put","key":{"kind":"fact","name":"x"},"encoding":"utf8","payload":"one"}]}"#;
        let b=r#"{"op":"remember","branch":"main","expected":"1","message":"two","edits":[{"action":"put","key":{"kind":"fact","name":"x"},"encoding":"utf8","payload":"two"}]}"#;
        let initial=db.store().unwrap().to_archive().unwrap();
        assert!(db.execute_batch(&[a,b,r#"{"op":"unknown"}"#],BatchLimits::default()).is_err());
        assert_eq!(db.store().unwrap().to_archive().unwrap(),initial);
        assert_eq!(db.journal_bytes(),HEADER);assert_eq!(db.sequence(),0);
        let replies=db.execute_batch(&[a,b],BatchLimits::default()).unwrap();
        assert_eq!(replies.len(),2);assert_eq!(db.sequence(),1);
        assert_eq!(db.store().unwrap().commit_count(),3);
        let archive=db.store().unwrap().to_archive().unwrap();drop(db);
        let db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.sequence(),1);assert_eq!(db.store().unwrap().to_archive().unwrap(),archive);
    }

    #[test]
    fn batch_prepublication_limits_allow_retry_without_poison(){
        let d=Directory::new();let l=DurableVersionLimits{max_frame_bytes:16,..DurableVersionLimits::default()};
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        let token=db.revision_token().unwrap();
        let branch=r#"{"op":"branch","name":"agent","at":"0"}"#;
        assert!(matches!(db.execute_batch(&[branch],BatchLimits::default()),Err(DurableVersionError::Limit(_))));
        assert!(!db.is_poisoned());assert_eq!(db.revision_token().unwrap(),token);
        assert!(db.store().unwrap().head("agent").is_err());
        assert_eq!(db.execute_batch(&[r#"{"op":"head","branch":"main"}"#],BatchLimits::default()).unwrap().len(),1);
    }

    #[test]
    fn optimistic_tokens_are_scoped_to_store_identity(){
        let a=Directory::new();let b=Directory::new();let l=DurableVersionLimits::default();
        let db=DurableVersionStore::open(&a.0,l).unwrap();
        let mut other=DurableVersionStore::open(&b.0,l).unwrap();
        assert_eq!(db.sequence(),other.sequence());
        assert!(matches!(other.execute_batch_if(db.revision_token().unwrap(),
            &[r#"{"op":"branch","name":"wrong","at":"0"}"#],BatchLimits::default()),
            Err(DurableVersionError::StaleRevision)));
        assert_eq!(other.sequence(),0);
    }

    #[test]
    fn parallel_agents_have_detached_views_and_exact_optimistic_tokens(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        write_fact(&mut db,0,"old");
        let shared=SharedDurableVersionStore::new(db);
        let a=shared.read_branch("main",ReadViewLimits::default()).unwrap();
        let b=shared.read_branch("main",ReadViewLimits::default()).unwrap();
        assert_eq!(a.revision,b.revision);
        let writer=shared.clone();
        let thread=std::thread::spawn(move||{
            writer.execute_batch_if(a.revision,&[r#"{"op":"remember","branch":"main","expected":"1","message":"new","edits":[{"action":"put","key":{"kind":"fact","name":"x"},"encoding":"utf8","payload":"new"}]}"#],BatchLimits::default()).unwrap()
        });
        thread.join().unwrap();
        let key=ObjectKey::new(ObjectKind::Fact,"x");
        assert_eq!(b.view.get(&key),Some(&b"old"[..]));
        assert!(matches!(shared.execute_batch_if(b.revision,&[r#"{"op":"branch","name":"stale","at":"1"}"#],BatchLimits::default()),Err(DurableVersionError::StaleRevision)));
        let current=shared.read_branch("main",ReadViewLimits::default()).unwrap();
        assert_eq!(current.view.get(&key),Some(&b"new"[..]));
        assert_eq!(current.revision.sequence(),2);
        shared.checkpoint().unwrap();
        assert_eq!(shared.read_branch("main",ReadViewLimits::default()).unwrap().revision,current.revision);
    }

    #[test]
    fn disjoint_agent_transactions_rebase_and_recover(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let shared=SharedDurableVersionStore::new(DurableVersionStore::open(&d.0,l).unwrap());
        let limits=ObjectTxLimits::default();
        let mut a=shared.begin_object_transaction("main",ReadViewLimits::default(),limits).unwrap();
        let mut b=shared.begin_object_transaction("main",ReadViewLimits::default(),limits).unwrap();
        a.put(ObjectKey::new(ObjectKind::Fact,"a"),b"one".to_vec()).unwrap();
        b.put(ObjectKey::new(ObjectKind::Fact,"b"),b"two".to_vec()).unwrap();
        let writer=shared.clone();
        let thread=std::thread::spawn(move||writer.commit_object_transaction(a,"a",limits).unwrap());
        let first=thread.join().unwrap();
        let second=shared.commit_object_transaction(b,"b",limits).unwrap();
        assert!(second.rebased);assert_eq!(second.parent,first.commit);
        let current=shared.read_branch("main",ReadViewLimits::default()).unwrap();
        assert_eq!(current.revision.sequence(),2);
        let digest=current.view.digest();drop(shared);
        let db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.store().unwrap().snapshot_digest(second.commit).unwrap(),digest);
        assert_eq!(db.store().unwrap().get(second.commit,&ObjectKey::new(ObjectKind::Fact,"b")).unwrap(),Some(&b"two"[..]));
    }
    #[test]
    fn object_transaction_conflicts_and_wal_limits_do_not_publish(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        let cap=ObjectTxLimits::default();let v=ReadViewLimits::default();
        let mut a=db.begin_object_transaction("main",v,cap).unwrap();
        let mut b=db.begin_object_transaction("main",v,cap).unwrap();
        let key=ObjectKey::new(ObjectKind::Fact,"x");
        assert!(b.get(&key).unwrap().is_none());
        a.put(key.clone(),b"a".to_vec()).unwrap();
        db.commit_object_transaction(a,"a",cap).unwrap();
        assert!(matches!(db.commit_object_transaction(b,"stale",cap),
            Err(DurableVersionError::ObjectTx(ObjectTxError::Conflicts(_)))));
        let token=db.revision_token().unwrap();let archive=db.store().unwrap().to_archive().unwrap();
        let mut c=db.begin_object_transaction("main",v,cap).unwrap();
        c.put(key,b"b".to_vec()).unwrap();
        db.limits.max_frame_bytes=16;
        assert!(matches!(db.commit_object_transaction(c,"too large",cap),Err(DurableVersionError::Limit(_))));
        assert!(!db.is_poisoned());assert_eq!(db.revision_token().unwrap(),token);
        assert_eq!(db.store().unwrap().to_archive().unwrap(),archive);
    }

    #[test]
    fn review_checkpoint_restores_across_wal_replay_and_rotation(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let review=ReviewLimits::default();let cert=ReviewCertificateLimits::default();
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        assert!(db.restore_review_checkpoint("main",review,cert).unwrap().is_none());
        write_fact(&mut db,0,"old");
        let index=db.store().unwrap().review_index(CommitId(1),review).unwrap();
        db.save_review_checkpoint(&index,cert).unwrap();
        assert_eq!(db.sequence(),1);
        write_fact(&mut db,1,"new");
        let seq=db.sequence();db.checkpoint().unwrap();drop(db);
        let db=DurableVersionStore::open(&d.0,l).unwrap();
        let (index,advance)=db.restore_review_checkpoint("main",review,cert).unwrap().unwrap();
        assert_eq!(index.at(),CommitId(2));assert!(advance.is_some());
        assert_eq!(index.states(),&db.store().unwrap().audit_knowledge(CommitId(2),review.knowledge).unwrap().states);
        db.save_review_checkpoint(&index,cert).unwrap();
        assert!(db.restore_review_checkpoint("main",review,cert).unwrap().unwrap().1.is_none());
        assert_eq!(db.sequence(),seq);
        let path=d.0.join("review.mvc");
        let mut bytes=std::fs::read(&path).unwrap();bytes[8]^=1;std::fs::write(&path,bytes).unwrap();
        assert!(db.restore_review_checkpoint("main",review,cert).is_err());
        assert_eq!(db.sequence(),seq);assert_eq!(value(&db),b"new");
        drop(db);
        let db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(value(&db),b"new");
    }

    #[test]
    fn graph_result_recovery_does_not_execute_recipe(){
        let d=Directory::new();let l=DurableVersionLimits::default();
        let mut db=DurableVersionStore::open(&d.0,l).unwrap();
        db.execute_json(r#"{"op":"reason_graph_store","branch":"main","expected":"0","graph":{"nodes":[{"type":"integer","value":"7"},{"type":"integer","value":"9"},{"type":"apply","operation":"integer_multiply","operands":["0","1"]}],"outputs":["2"]},"output":{"kind":"state","name":"result"},"message":"derive"}"#).unwrap();
        let expected=db.store.to_archive().unwrap();drop(db);
        let db=DurableVersionStore::open(&d.0,l).unwrap();
        assert_eq!(db.store.to_archive().unwrap(),expected);
        assert_eq!(db.store.graph_cache_stats().unwrap(),GraphCacheStats::default());
        assert!(db.store.verify_stored_graph(CommitId(1),&ObjectKey::new(ObjectKind::State,"result"),GraphLimits::default()).unwrap());
    }
}
