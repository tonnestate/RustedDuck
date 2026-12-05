//! Atomic publication of a SQL snapshot and a version-store archive.
//! Single owner on Unix, in a dedicated directory. Reuses both native
//! codecs and executors. The authoritative HEAD references one immutable
//! generation pair; no independent SQL/MVC WAL commit can leak half a batch.
//! SQL mutations and physical knowledge deltas can use bounded immutable
//! chains. Unchanged files are shared across generations.
use super::*;
use crate::database::{Database,DatabaseError,Limits,ResultSet};
use sha2::{Digest,Sha256};
use std::fs::{self,File,OpenOptions};
use std::io::{self,Read,Write};
use std::os::unix::fs::{DirBuilderExt,OpenOptionsExt};
use std::path::{Path,PathBuf};
use std::fmt::Write as _;

mod delta;
mod sql_delta;
mod bridge;
mod freshness;
mod lane_memo;
mod result_memo;
pub use freshness::{SqlObservationStatus,SqlAffectedObject,SqlFreshnessReport,SqlObservationCheck};
use crate::version::transaction::Savepoint;

const MAGIC:&[u8;8]=b"RDPAIR01";
const HEAD_BYTES:usize=144;
#[derive(Clone,Copy)]
pub struct UnifiedLimits{
    pub sql:Limits,
    pub archive:ArchiveLimits,
    pub batch:BatchLimits,
    pub max_sql_file_bytes:u64,
    pub max_sql_delta_segments:usize,
    pub max_sql_delta_segment_bytes:usize,
    pub max_sql_delta_bytes:usize,
    pub max_delta_segments:usize,
    pub max_delta_segment_bytes:usize,
    pub max_delta_bytes:usize,
}
impl Default for UnifiedLimits{
    fn default()->Self{
        Self{sql:Limits::default(),archive:ArchiveLimits::default(),
            batch:BatchLimits::default(),max_sql_file_bytes:512*1024*1024,
            max_sql_delta_segments:32,max_sql_delta_segment_bytes:1024*1024,max_sql_delta_bytes:16*1024*1024,
            max_delta_segments:32,max_delta_segment_bytes:8*1024*1024,max_delta_bytes:32*1024*1024}
    }
}
#[derive(Debug)]
pub enum UnifiedError{
    Io(io::Error),Sql(DatabaseError),Archive(ArchiveError),Json(MemoryJsonError),
    Invalid(&'static str),Limit(&'static str),Locked,StaleRevision,
    Poisoned,PublicationUncertain,
}
impl From<io::Error> for UnifiedError{fn from(e:io::Error)->Self{Self::Io(e)}}
impl From<DatabaseError> for UnifiedError{fn from(e:DatabaseError)->Self{Self::Sql(e)}}
impl From<ArchiveError> for UnifiedError{fn from(e:ArchiveError)->Self{Self::Archive(e)}}
impl From<MemoryJsonError> for UnifiedError{fn from(e:MemoryJsonError)->Self{Self::Json(e)}}
type Result<T>=std::result::Result<T,UnifiedError>;
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct UnifiedRevision{
    pub sequence:u64,
    pub generation:[u8;16],
}
#[derive(Clone,Copy,Debug)]
struct Head{
    revision:UnifiedRevision,
    sql_bytes:u64,archive_bytes:u64,sql_digest:VersionDigest,archive_digest:VersionDigest,
}
fn sha(bytes:&[u8])->VersionDigest{Sha256::digest(bytes).into()}
fn hex(bytes:&[u8])->String{
    let mut s=String::with_capacity(bytes.len()*2);
    for b in bytes{write!(&mut s,"{b:02x}").expect("String write");}
    s
}
fn directory(root:&Path,id:&[u8;16])->PathBuf{root.join(format!("gen-{}",hex(id)))}
impl Head{
    fn encode(self)->[u8;HEAD_BYTES]{
        let mut b=[0u8;HEAD_BYTES];
        b[..8].copy_from_slice(MAGIC);
        b[8..16].copy_from_slice(&self.revision.sequence.to_le_bytes());
        b[16..32].copy_from_slice(&self.revision.generation);
        b[32..40].copy_from_slice(&self.sql_bytes.to_le_bytes());
        b[40..48].copy_from_slice(&self.archive_bytes.to_le_bytes());
        b[48..80].copy_from_slice(&self.sql_digest);
        b[80..112].copy_from_slice(&self.archive_digest);
        let digest=sha(&b[..112]);b[112..].copy_from_slice(&digest);b
    }
    fn decode(b:&[u8])->Result<Self>{
        if b.len()!=HEAD_BYTES||&b[..8]!=MAGIC||sha(&b[..112]).as_slice()!=&b[112..]{
            return Err(UnifiedError::Invalid("unified HEAD checksum or format"));
        }
        let number=|i:usize|u64::from_le_bytes(b[i..i+8].try_into().unwrap());
        Ok(Self{revision:UnifiedRevision{sequence:number(8),generation:b[16..32].try_into().unwrap()},
            sql_bytes:number(32),archive_bytes:number(40),sql_digest:b[48..80].try_into().unwrap(),
            archive_digest:b[80..112].try_into().unwrap()})
    }
}
fn read_head(root:&Path)->Result<Head>{
    let mut bytes=Vec::new();
    File::open(root.join("HEAD"))?.take((HEAD_BYTES+1) as u64).read_to_end(&mut bytes)?;
    Head::decode(&bytes)
}
fn hash_file(path:&Path,max:u64)->Result<(u64,VersionDigest)>{
    let mut f=File::open(path)?;
    let meta=f.metadata()?;
    if !meta.is_file(){return Err(UnifiedError::Invalid("generation file"));}
    if meta.len()>max{return Err(UnifiedError::Limit("generation file bytes"));}
    let mut h=Sha256::new();let mut total=0u64;let mut buf=[0u8;64*1024];
    loop{
        let n=f.read(&mut buf)?;if n==0{break;}
        total=total.checked_add(n as u64).ok_or(UnifiedError::Limit("generation file bytes"))?;
        if total>max{return Err(UnifiedError::Limit("generation file bytes"));}
        h.update(&buf[..n]);
    }
    if total!=meta.len(){return Err(UnifiedError::Invalid("generation file changed"));}
    Ok((total,h.finalize().into()))
}
fn load_sql(root:&Path,head:Head,l:UnifiedLimits)->Result<Database>{
    sql_delta::load(root,head,l)
}
fn load_knowledge(root:&Path,head:Head,l:UnifiedLimits)->Result<VersionStore>{
    delta::load(root,head,l)
}
fn load_pair(root:&Path,head:Head,l:UnifiedLimits)->Result<(Database,VersionStore)>{
    Ok((load_sql(root,head,l)?,load_knowledge(root,head,l)?))
}
struct Unpublished{dir:PathBuf,temp:PathBuf,armed:bool}
impl Drop for Unpublished{
    fn drop(&mut self){
        if self.armed{let _=fs::remove_file(&self.temp);let _=fs::remove_dir_all(&self.dir);}
    }
}
/// Logical data-file bytes, excluding metadata, filesystem allocation and
/// temporary codec buffers. Hard links share the immutable file inode.
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct UnifiedWriteStats{
    pub sql_written_bytes:u64,
    pub knowledge_written_bytes:u64,
    pub sql_reused_bytes:u64,
    pub knowledge_reused_bytes:u64,
}
fn publish(root:&Path,sequence:u64,previous:Option<Head>,db:Option<&Database>,
    store:Option<&VersionStore>,point:Option<&Savepoint>,sql_body:Option<&[u8]>,l:UnifiedLimits)->Result<(Head,UnifiedWriteStats)>{
    if db.is_some_and(Database::in_transaction){return Err(UnifiedError::Invalid("nested SQL transaction"));}
    if previous.is_none()&&(db.is_none()||store.is_none()){
        return Err(UnifiedError::Invalid("initial generation requires both domains"));
    }
    let mut generation=[0u8;16];
    getrandom::getrandom(&mut generation).map_err(|_|UnifiedError::Invalid("generation entropy"))?;
    let dir=directory(root,&generation);
    let mut builder=fs::DirBuilder::new();builder.mode(0o700);builder.create(&dir)?;
    let temp=root.join(format!(".head-{}.tmp",hex(&generation)));
    let mut guard=Unpublished{dir:dir.clone(),temp:temp.clone(),armed:true};
    let mut stats=UnifiedWriteStats::default();
    let (sql_bytes,sql_digest)=sql_delta::publish(root,&dir,previous,db,sql_body,l,&mut stats)?;
    let (archive_bytes,archive_digest)=delta::publish(root,&dir,previous,store,point,l,&mut stats)?;
    let head=Head{revision:UnifiedRevision{sequence,generation},sql_bytes,archive_bytes,sql_digest,archive_digest};
    if let Some(expected)=db{
        let recovered=sql_delta::load(root,head,l)?;
        if recovered.paired_snapshot_digest(l.max_sql_file_bytes)?!=expected.paired_snapshot_digest(l.max_sql_file_bytes)?{
            return Err(UnifiedError::Invalid("SQL reconstruction mismatch"));
        }
    }
    // Replay the staged chain before HEAD publication; no provisional
    // branch or content ID can escape if reconstruction fails.
    if let Some(expected)=store{
        let recovered=delta::load(root,head,l)?;
        if recovered.branches!=expected.branches||recovered.content.len()!=expected.content.len()||
            recovered.commits.len()!=expected.commits.len(){
            return Err(UnifiedError::Invalid("knowledge reconstruction counts"));
        }
        let start=point.map_or(0,|p|p.commits);
        for i in start..expected.commits.len(){
            if recovered.commits[i].parents!=expected.commits[i].parents||
                recovered.commits[i].message!=expected.commits[i].message||
                recovered.commits[i].snapshot.merkle_digest()!=expected.commits[i].snapshot.merkle_digest(){
                return Err(UnifiedError::Invalid("knowledge reconstruction mismatch"));
            }
        }
        let start=point.map_or(0,|p|p.contents);
        for i in start..expected.content.len(){
            if recovered.content[i].as_ref()!=expected.content[i].as_ref(){
                return Err(UnifiedError::Invalid("knowledge reconstruction payload"));
            }
        }
    }
    File::open(&dir)?.sync_all()?;
    let parent=File::open(root)?;
    // Ensure the generation directory is durable before publishing HEAD.
    parent.sync_all()?;
    let mut next=OpenOptions::new().write(true).create_new(true).mode(0o600).open(&temp)?;
    next.write_all(&head.encode())?;next.sync_all()?;drop(next);
    fs::rename(&temp,root.join("HEAD"))?;
    // Never delete a possibly published generation after this point.
    guard.armed=false;
    parent.sync_all().map_err(|_|UnifiedError::PublicationUncertain)?;
    Ok((head,stats))
}
#[derive(Clone,Copy,Debug)]
pub enum UnifiedCommand<'a>{
    /// DDL/DML only, no RETURNING or nested transaction control.
    Sql(&'a str),
    /// Existing strict JSON memory command.
    Knowledge(&'a str),
    /// Capture one staged SQL SELECT as immutable historical evidence.
    CaptureSql{sql:&'a str,branch:&'a str,expected:CommitId},
    /// Explicit source refresh request using the native JSON revision schema.
    RefreshSql(&'a str),
}
#[derive(Debug)]
pub enum UnifiedReply{SqlAffected(usize),Knowledge(String)}
#[derive(Debug)]
pub struct UnifiedReceipt{pub revision:UnifiedRevision,pub replies:Vec<UnifiedReply>,pub writes:UnifiedWriteStats}
pub struct UnifiedDatabase{
    root:PathBuf,_owner:File,head:Head,limits:UnifiedLimits,poisoned:bool,
    lane_memo:std::sync::Mutex<lane_memo::PersistentMemo>,
    result_memo:std::sync::Mutex<result_memo::PersistentResults>,
}
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<()>{
    let next=total.checked_add(n).ok_or(UnifiedError::Limit(label))?;
    if next>max{return Err(UnifiedError::Limit(label));}
    *total=next;Ok(())
}
/// Metadata accounting over complete generation pairs. A hard-linked
/// file is counted once by device/inode. These are logical file lengths,
/// not allocated disk blocks, filesystem quotas or process memory.
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct UnifiedStorageStats{
    pub complete_generations:usize,
    pub obsolete_generations:usize,
    pub referenced_bytes:u64,
    pub unique_file_bytes:u64,
    pub active_file_bytes:u64,
    pub obsolete_only_file_bytes:u64,
    pub shared_file_bytes:u64,
}
fn complete_generation(entry:&fs::DirEntry)->Result<Option<PathBuf>>{
    if !entry.file_type()?.is_dir(){return Ok(None);}
    let name=entry.file_name();
    let Some(name)=name.to_str().and_then(|n|n.strip_prefix("gen-"))else{return Ok(None);};
    if name.len()!=32||!name.bytes().all(|b|matches!(b,b'0'..=b'9'|b'a'..=b'f')){return Ok(None);}
    let path=entry.path();
    let manifest=match fs::symlink_metadata(path.join("knowledge.mvc")){
        Ok(m)=>m,Err(e) if e.kind()==io::ErrorKind::NotFound=>return Ok(None),Err(e)=>return Err(e.into()),
    };
    if !manifest.is_file(){return Ok(None);}
    let names=match delta::names(&path){
        Ok(names)=>names,
        Err(UnifiedError::Invalid(_)|UnifiedError::Limit(_))=>return Ok(None),
        Err(UnifiedError::Io(e)) if e.kind()==io::ErrorKind::UnexpectedEof=>return Ok(None),
        Err(e)=>return Err(e),
    };
    let mut expected:BTreeSet<_>=names.into_iter().map(std::ffi::OsString::from).collect();
    let sql_meta=match fs::symlink_metadata(path.join("sql.rdb")){
        Ok(m)=>m,Err(e) if e.kind()==io::ErrorKind::NotFound=>return Ok(None),Err(e)=>return Err(e.into()),
    };
    if !sql_meta.is_file(){return Ok(None);}
    let sql_names=match sql_delta::names(&path){
        Ok(names)=>names,
        Err(UnifiedError::Invalid(_)|UnifiedError::Limit(_))=>return Ok(None),
        Err(UnifiedError::Io(e)) if e.kind()==io::ErrorKind::UnexpectedEof=>return Ok(None),
        Err(e)=>return Err(e),
    };
    expected.extend(sql_names.into_iter().map(std::ffi::OsString::from));
    let mut files=BTreeSet::new();
    for child in fs::read_dir(&path)?{
        let child=child?;
        if !child.file_type()?.is_file(){return Ok(None);}
        let name=child.file_name();
        if !expected.contains(&name){return Ok(None);}
        files.insert(name);
    }
    if files!=expected{return Ok(None);}
    Ok(Some(path))
}
fn add_bytes(total:&mut u64,n:u64)->Result<()>{
    *total=total.checked_add(n).ok_or(UnifiedError::Limit("storage accounting bytes"))?;
    Ok(())
}

impl UnifiedDatabase{
    /// Open an existing pair or initialize an otherwise empty dedicated
    /// directory. A missing HEAD next to existing generations fails closed.
    /// The caller must not directly open or modify private generation files.
    pub fn open(root:impl AsRef<Path>,limits:UnifiedLimits)->Result<Self>{
        let root=root.as_ref().to_owned();
        let owner=OpenOptions::new().read(true).write(true).create(true).mode(0o600).open(root.join("owner.lock"))?;
        owner.try_lock().map_err(|_|UnifiedError::Locked)?;
        let head=if root.join("HEAD").try_exists()?{
            let head=read_head(&root)?;drop(load_pair(&root,head,limits)?);head
        }else{
            for entry in fs::read_dir(&root)?{
                if entry?.file_name()!=std::ffi::OsStr::new("owner.lock"){
                    return Err(UnifiedError::Invalid("missing HEAD in nonempty unified directory"));
                }
            }
            publish(&root,0,None,Some(&Database::new(limits.sql)),Some(&VersionStore::new()),None,None,limits)?.0
        };
        let lane_memo=lane_memo::PersistentMemo::restore(&root,head);
        let result_memo=result_memo::PersistentResults::restore(&root,head,limits.sql);
        Ok(Self{root,_owner:owner,head,limits,poisoned:false,lane_memo:std::sync::Mutex::new(lane_memo),result_memo:std::sync::Mutex::new(result_memo)})
    }
    pub fn revision(&self)->Result<UnifiedRevision>{
        if self.poisoned{return Err(UnifiedError::Poisoned);}
        Ok(self.head.revision)
    }
    /// Detached pair from the same authoritative generation. Changes to
    /// either returned value are private and cannot publish a transaction.
    pub fn read_pair(&self)->Result<(Database,VersionStore)>{
        self.revision()?;
        load_pair(&self.root,self.head,self.limits)
    }
    /// Load only the requested domain. The other domain is not decoded.
    /// Use read_pair when both files must be validated together.
    pub fn read_sql(&self)->Result<Database>{
        self.revision()?;load_sql(&self.root,self.head,self.limits)
    }
    pub fn read_knowledge(&self)->Result<VersionStore>{
        self.revision()?;load_knowledge(&self.root,self.head,self.limits)
    }
    pub fn query_sql(&self,statement:&str)->Result<ResultSet>{
        Ok(self.query_incremental_sql(statement)?.0)
    }
    /// Exact native results with diagnostic counts of executed and reused
    /// blocks. The full SQL executor remains the authoritative fallback.
    pub fn query_incremental_sql(&self,statement:&str)->Result<(ResultSet,crate::database::PairedResultStats)>{
        self.revision()?;
        let mut db=load_sql(&self.root,self.head,self.limits)?;
        self.evaluate_verified_sql(&mut db,statement)
    }
    pub(super) fn evaluate_verified_sql(&self,db:&mut Database,statement:&str)
        ->Result<(ResultSet,crate::database::PairedResultStats)>{
        // A fingerprint budget failure must never reject a valid ordinary
        // SELECT. The optional acceleration simply falls back to native SQL.
        let pins={
            let warm=self.lane_memo.lock().unwrap_or_else(|e|e.into_inner());
            if db.paired_select_columns(statement).is_some(){
                freshness::observation_tables(db,statement,self.limits,&warm.memo).ok().and_then(|(_,_,pins)|pins)
            }else{None}
        };
        let mut memo=self.result_memo.lock().unwrap_or_else(|e|e.into_inner());
        let mut next=memo.memo.clone();
        let (result,stats)=db.paired_incremental_select(statement,pins.as_ref(),&mut next)?;
        if stats.incremental{memo.replace(&self.root,self.head,self.limits.sql,next);}
        Ok((result,stats))
    }
    /// Whether the current nonempty result memo was successfully stored
    /// for the active SQL identity. Does not verify external file edits.
    pub fn result_memo_persisted(&self)->Result<bool>{
        self.revision()?;
        Ok(self.result_memo.lock().unwrap_or_else(|e|e.into_inner()).persisted(self.head))
    }
    /// Discard derived SQL partials, without changing either data domain.
    /// This does not erase historical generation files or observations.
    pub fn clear_result_memo(&mut self,expected:UnifiedRevision)->Result<()>{
        if self.revision()?!=expected{return Err(UnifiedError::StaleRevision);}
        self.result_memo.get_mut().unwrap_or_else(|e|e.into_inner()).clear(&self.root)?;
        Ok(())
    }
    /// Ordered mixed batch with generation compare-and-set. All execution
    /// occurs in private native stores; replies are released only after
    /// the pair's durable publication. Failed members discard staging.
    pub fn execute(&mut self,expected:UnifiedRevision,commands:&[UnifiedCommand<'_>])->Result<UnifiedReceipt>{
        let max=self.limits.batch.max_response_bytes;
        self.execute_bounded(expected,commands,max)
    }
    pub(super) fn limits(&self)->UnifiedLimits{self.limits}
    /// Transport adapters can tighten reply admission before publication,
    /// reserving space for their own envelope independently of payloads.
    pub(super) fn execute_bounded(&mut self,expected:UnifiedRevision,commands:&[UnifiedCommand<'_>],
        max_response_bytes:usize)->Result<UnifiedReceipt>{
        if self.revision()?!=expected{return Err(UnifiedError::StaleRevision);}
        let l=self.limits;let mut b=l.batch;
        b.max_response_bytes=b.max_response_bytes.min(max_response_bytes);
        if commands.is_empty()||commands.len()>b.max_commands{return Err(UnifiedError::Limit("unified commands"));}
        let mut request_bytes=0usize;
        for cmd in commands{
            let text=match cmd{
                UnifiedCommand::Sql(s)|UnifiedCommand::Knowledge(s)|UnifiedCommand::RefreshSql(s)=>s,
                UnifiedCommand::CaptureSql{sql,branch,..}=>{
                    charge(&mut request_bytes,branch.len(),b.max_request_bytes,"unified request bytes")?;
                    if branch.len()>l.archive.max_string_bytes{return Err(UnifiedError::Limit("branch name"));}
                    sql
                }
            };
            charge(&mut request_bytes,text.len(),b.max_request_bytes,"unified request bytes")?;
            if text.len()>b.json.max_request_bytes{return Err(UnifiedError::Limit("unified member bytes"));}
        }
        let sequence=expected.sequence.checked_add(1).ok_or(UnifiedError::Limit("unified sequence"))?;
        let has_sql=commands.iter().any(|c|matches!(c,UnifiedCommand::Sql(_)|UnifiedCommand::CaptureSql{..}|UnifiedCommand::RefreshSql(_)));
        let has_knowledge=commands.iter().any(|c|matches!(c,UnifiedCommand::Knowledge(_)|UnifiedCommand::CaptureSql{..}|UnifiedCommand::RefreshSql(_)));
        let mut db=if has_sql{Some(load_sql(&self.root,self.head,l)?)}else{None};
        let mut store=if has_knowledge{Some(load_knowledge(&self.root,self.head,l)?)}else{None};
        let point=store.as_ref().map(VersionStore::savepoint);
        let mut indexed=point.as_ref().map_or(0,|p|p.contents);
        let mut payload_bytes=0usize;let mut response_bytes=0usize;
        let mut replies=Vec::with_capacity(commands.len());
        let mut sql_changed=false;
        let mut staged_memo=if has_sql{Some(self.lane_memo.get_mut().unwrap_or_else(|e|e.into_inner()).memo.clone())}else{None};
        let mut staged_results=if has_sql{Some(self.result_memo.get_mut().unwrap_or_else(|e|e.into_inner()).memo.clone())}else{None};
        let mut sql_body=Some(Vec::new());
        for cmd in commands{
            let reply=match cmd{
                UnifiedCommand::Sql(sql)=>{
                    let staged=db.as_mut().expect("SQL staging");
                    let footprint=staged.paired_mutation_table(sql);
                    let memo=staged_memo.as_mut().expect("SQL memo staging");
                    let before=footprint.as_ref().and_then(|table|memo.prepare_table(staged,table));
                    let (n,record)=staged.execute_paired_mutation(sql)?;
                    if record.as_ref().map_or(true,|r|!r.is_empty()){
                        match footprint{
                            Some(table)=>memo.advance_table(staged,&table,before),
                            None=>memo.invalidate(None),
                        }
                    }
                    sql_changed|=record.as_ref().map_or(true,|r|!r.is_empty());
                    sql_delta::capture(&mut sql_body,record,l.max_sql_delta_segment_bytes);
                    charge(&mut response_bytes,64,b.max_response_bytes,"unified response bytes")?;
                    UnifiedReply::SqlAffected(n)
                }
                UnifiedCommand::CaptureSql{sql,branch,expected}=>{
                    let response=bridge::capture(db.as_mut().expect("SQL staging"),store.as_mut().expect("knowledge staging"),
                        branch,*expected,sql,l,staged_memo.as_ref().expect("SQL memo staging"),
                        staged_results.as_mut().expect("SQL result staging"),b.max_new_payload_bytes-payload_bytes,
                        b.json.max_response_bytes.min(b.max_response_bytes-response_bytes))?;
                    charge(&mut response_bytes,response.len(),b.max_response_bytes,"unified response bytes")?;
                    UnifiedReply::Knowledge(response)
                }
                UnifiedCommand::RefreshSql(request)=>{
                    let response=freshness::refresh(db.as_mut().expect("SQL staging"),store.as_mut().expect("knowledge staging"),
                        request,l,staged_memo.as_ref().expect("SQL memo staging"),
                        staged_results.as_mut().expect("SQL result staging"),b.max_new_payload_bytes-payload_bytes,
                        b.json.max_response_bytes.min(b.max_response_bytes-response_bytes))?;
                    charge(&mut response_bytes,response.len(),b.max_response_bytes,"unified response bytes")?;
                    UnifiedReply::Knowledge(response)
                }
                UnifiedCommand::Knowledge(json)=>{
                    let mut caps=b.json;
                    caps.max_response_bytes=caps.max_response_bytes.min(b.max_response_bytes-response_bytes);
                    let response=store.as_mut().expect("knowledge staging").execute_memory_json(json,caps)?;
                    charge(&mut response_bytes,response.len(),b.max_response_bytes,"unified response bytes")?;
                    UnifiedReply::Knowledge(response)
                }
            };
            if let (Some(store),Some(point))=(&store,&point){
                if store.commits.len()-point.commits>b.max_new_commits||
                    store.content.len()-point.contents>b.max_new_contents{
                    return Err(UnifiedError::Limit("unified appended records"));
                }
                for p in &store.content[indexed..]{
                    charge(&mut payload_bytes,p.len(),b.max_new_payload_bytes,"unified appended payload bytes")?;
                }
                indexed=store.content.len();
            }
            replies.push(reply);
        }
        let knowledge_changed=match (&store,&point){(Some(s),Some(p))=>p.changed(s),_=>false};
        if !sql_changed&&!knowledge_changed{
            if let Some(next)=staged_results.take(){self.result_memo.get_mut().unwrap_or_else(|e|e.into_inner()).replace(&self.root,self.head,l.sql,next);}
            return Ok(UnifiedReceipt{revision:expected,replies,writes:UnifiedWriteStats::default()});
        }
        let sql=if sql_changed{db.as_ref()}else{None};
        let knowledge=if knowledge_changed{store.as_ref()}else{None};
        match publish(&self.root,sequence,Some(self.head),sql,knowledge,point.as_ref(),sql_body.as_deref(),l){
            Ok((head,writes))=>{
                // Only a published, verified mutation may advance the
                // warm-cache provenance. Unknown footprints clear all pins.
                if sql_changed{
                    self.lane_memo.get_mut().unwrap_or_else(|e|e.into_inner()).advance(&self.root,head,staged_memo.take().expect("SQL memo staging"));
                }
                // Old partials may stay in the derived memo; every use
                // still requires an exact current block pin. Rebind only
                // after the authoritative SQL generation has committed.
                if let Some(next)=staged_results.take(){
                    self.result_memo.get_mut().unwrap_or_else(|e|e.into_inner()).replace(&self.root,head,l.sql,next);
                }
                self.head=head;Ok(UnifiedReceipt{revision:head.revision,replies,writes})
            }
            Err(UnifiedError::PublicationUncertain)=>{self.poisoned=true;Err(UnifiedError::PublicationUncertain)}
            Err(e)=>Err(e),
        }
    }
    /// Inspect logical storage use without opening or decoding payloads.
    /// The caller bounds directory entries, including unrelated artifacts.
    pub fn storage_stats(&self,max_entries:usize)->Result<UnifiedStorageStats>{
        use std::os::unix::fs::MetadataExt;
        self.revision()?;
        let active=directory(&self.root,&self.head.revision.generation);
        // device/inode -> (length, number of references, active reference)
        let mut files=BTreeMap::<(u64,u64),(u64,usize,bool)>::new();
        let mut stats=UnifiedStorageStats::default();
        let mut found_active=false;
        for (i,entry) in fs::read_dir(&self.root)?.enumerate(){
            if i>=max_entries{return Err(UnifiedError::Limit("generation directory entries"));}
            let Some(path)=complete_generation(&entry?)?else{continue;};
            let is_active=path==active;
            found_active|=is_active;
            stats.complete_generations+=1;
            if !is_active{stats.obsolete_generations+=1;}
            let mut names=delta::names(&path)?;
            names.extend(sql_delta::names(&path)?);
            for file in names{
                let m=fs::symlink_metadata(path.join(file))?;
                if !m.is_file(){return Err(UnifiedError::Invalid("generation file changed"));}
                let e=files.entry((m.dev(),m.ino())).or_insert((m.len(),0,false));
                if e.0!=m.len(){return Err(UnifiedError::Invalid("shared file length changed"));}
                e.1+=1;e.2|=is_active;
                add_bytes(&mut stats.referenced_bytes,m.len())?;
            }
        }
        if !found_active{return Err(UnifiedError::Invalid("incomplete active generation"));}
        for (_, (bytes,refs,active)) in files{
            add_bytes(&mut stats.unique_file_bytes,bytes)?;
            if active{add_bytes(&mut stats.active_file_bytes,bytes)?;}
            else{add_bytes(&mut stats.obsolete_only_file_bytes,bytes)?;}
            if refs>1{add_bytes(&mut stats.shared_file_bytes,bytes)?;}
        }
        Ok(stats)
    }
    /// Explicitly reclaim complete, non-active generation pairs. Unknown
    /// files, malformed directory names and partial crash artifacts are
    /// preserved for operator inspection. No implicit cleanup on commit.
    pub fn prune_obsolete(&self)->Result<usize>{
        self.revision()?;
        // Never prune another generation if the active pair fails its
        // integrity check. Do not recover from obsolete files by guessing.
        let active=directory(&self.root,&self.head.revision.generation);
        sql_delta::validate(&self.root,self.head,self.limits)?;
        delta::validate(&self.root,self.head,self.limits)?;
        let mut removed=0usize;
        for entry in fs::read_dir(&self.root)?{
            let Some(path)=complete_generation(&entry?)?else{continue;};
            if path==active{continue;}
            fs::remove_dir_all(&path)?;removed+=1;
        }
        if removed>0{File::open(&self.root)?.sync_all()?;}
        Ok(removed)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    struct Temp(PathBuf);
    impl Temp{
        fn new()->Self{
            let mut id=[0;16];getrandom::getrandom(&mut id).unwrap();
            let p=std::env::temp_dir().join(format!("rd-pair-{}",hex(&id)));
            fs::create_dir(&p).unwrap();Self(p)
        }
    }
    impl Drop for Temp{fn drop(&mut self){let _=fs::remove_dir_all(&self.0);}}
    const PUT:&str=r#"{"op":"remember","branch":"main","expected":"0","message":"fact","edits":[{"action":"put","key":{"kind":"fact","name":"x"},"encoding":"utf8","payload":"evidence"}]}"#;
    fn fact(store:&VersionStore)->Option<&[u8]>{
        store.get(store.head("main").unwrap(),&ObjectKey::new(ObjectKind::Fact,"x")).unwrap()
    }
    #[test]
    fn mixed_atomic_commit_reopen_and_compare_and_set(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();let zero=db.revision().unwrap();
        assert!(matches!(UnifiedDatabase::open(&t.0,l),Err(UnifiedError::Locked)));
        let r=db.execute(zero,&[UnifiedCommand::Sql("CREATE TABLE evidence (id BIGINT)"),
            UnifiedCommand::Knowledge(PUT),UnifiedCommand::Sql("INSERT INTO evidence VALUES (7)")]).unwrap();
        assert_eq!(r.revision.sequence,1);assert_eq!(r.replies.len(),3);
        assert!(matches!(db.execute(zero,&[UnifiedCommand::Sql("DROP TABLE evidence")]),Err(UnifiedError::StaleRevision)));
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();assert_eq!(db.revision().unwrap(),r.revision);
        let (mut sql,mvc)=db.read_pair().unwrap();
        assert_eq!(fact(&mvc),Some(b"evidence".as_slice()));
        assert_eq!(sql.execute("SELECT id FROM evidence").unwrap(),ResultSet::Rows{
            columns:vec!["id".into()],rows:vec![vec![crate::database::Value::Integer(7)]]});
        assert_eq!(db.prune_obsolete().unwrap(),1);
        assert!(db.read_pair().is_ok());
    }
    #[test]
    fn rejected_members_leave_both_domains_unchanged(){
        let t=Temp::new();let l=UnifiedLimits::default();let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let zero=db.revision().unwrap();
        assert!(db.execute(zero,&[UnifiedCommand::Knowledge(PUT),UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO missing VALUES (1)")]).is_err());
        assert_eq!(db.revision().unwrap(),zero);
        assert!(db.query_sql("SELECT x FROM t").is_err());
        assert_eq!(fact(&db.read_pair().unwrap().1),None);
        assert!(db.execute(zero,&[UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)"),UnifiedCommand::Knowledge("{}")]).is_err());
        assert!(db.query_sql("SELECT x FROM t").is_err());
        assert!(db.execute(zero,&[UnifiedCommand::Sql("BEGIN")]).is_err());
        assert_eq!(db.revision().unwrap(),zero);
    }
    #[test]
    fn missing_or_corrupt_active_generation_fails_closed(){
        let t=Temp::new();let l=UnifiedLimits::default();let db=UnifiedDatabase::open(&t.0,l).unwrap();
        let active=directory(&t.0,&db.revision().unwrap().generation);drop(db);
        let mut f=OpenOptions::new().append(true).open(active.join("knowledge.mvc")).unwrap();f.write_all(b"corrupt").unwrap();drop(f);
        assert!(matches!(UnifiedDatabase::open(&t.0,l),Err(UnifiedError::Invalid(_))));
        fs::remove_file(t.0.join("HEAD")).unwrap();
        assert!(matches!(UnifiedDatabase::open(&t.0,l),Err(UnifiedError::Invalid(_))));
    }

    #[test]
    fn unchanged_domains_share_inodes_and_survive_pruning(){
        use std::os::unix::fs::MetadataExt;
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();let zero=db.revision().unwrap();
        let first=directory(&t.0,&zero.generation);
        let sql0=fs::metadata(first.join("sql.rdb")).unwrap();
        let mvc0=fs::metadata(first.join("knowledge.mvc")).unwrap();
        let r=db.execute(zero,&[UnifiedCommand::Knowledge(PUT)]).unwrap();
        assert_eq!(r.writes.sql_written_bytes,0);
        assert_eq!(r.writes.sql_reused_bytes,sql0.len());
        assert!(r.writes.knowledge_written_bytes>0);
        let second=directory(&t.0,&r.revision.generation);
        let sql1=fs::metadata(second.join("sql.rdb")).unwrap();
        let mvc1=fs::metadata(second.join("knowledge.mvc")).unwrap();
        assert_eq!((sql0.dev(),sql0.ino()),(sql1.dev(),sql1.ino()));
        assert_ne!(mvc0.ino(),mvc1.ino());
        let next=db.execute(r.revision,&[UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)"),
            UnifiedCommand::Knowledge(r#"{"op":"head","branch":"main"}"#)]).unwrap();
        assert!(next.writes.sql_written_bytes>0);
        assert_eq!(next.writes.knowledge_written_bytes,0);
        assert_eq!(next.writes.knowledge_reused_bytes,delta::names(&second).unwrap().iter()
            .map(|n|fs::metadata(second.join(n)).unwrap().len()).sum::<u64>());
        let third=directory(&t.0,&next.revision.generation);
        let mvc2=fs::metadata(third.join("knowledge.mvc")).unwrap();
        assert_eq!((mvc1.dev(),mvc1.ino()),(mvc2.dev(),mvc2.ino()));
        let read=db.execute(next.revision,&[UnifiedCommand::Knowledge(r#"{"op":"head","branch":"main"}"#)]).unwrap();
        assert_eq!(read.revision,next.revision);assert_eq!(read.writes,UnifiedWriteStats::default());
        let before=db.storage_stats(16).unwrap();
        assert_eq!(before.complete_generations,3);
        assert_eq!(before.obsolete_generations,2);
        assert!(before.referenced_bytes>before.unique_file_bytes);
        assert_eq!(before.active_file_bytes,sql_delta::names(&third).unwrap().iter()
            .map(|n|fs::metadata(third.join(n)).unwrap().len()).sum::<u64>()+next.writes.knowledge_reused_bytes);
        assert_eq!(before.unique_file_bytes,before.active_file_bytes+before.obsolete_only_file_bytes);
        assert!(matches!(db.storage_stats(0),Err(UnifiedError::Limit(_))));
        let detached=db.read_sql().unwrap();
        assert_eq!(db.prune_obsolete().unwrap(),2);
        drop(detached);
        let after=db.storage_stats(16).unwrap();
        assert_eq!(after.complete_generations,1);
        assert_eq!(after.unique_file_bytes,before.active_file_bytes);
        assert_eq!(after.referenced_bytes,after.unique_file_bytes);
        assert_eq!(after.shared_file_bytes,0);
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(fact(&db.read_pair().unwrap().1),Some(b"evidence".as_slice()));
        assert!(db.query_sql("SELECT x FROM t").is_ok());
    }
    #[test]
    fn corrupt_untouched_domain_prevents_reuse_publication(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let zero=db.revision().unwrap();
        let dir=directory(&t.0,&zero.generation);
        let mut f=OpenOptions::new().append(true).open(dir.join("sql.rdb")).unwrap();
        f.write_all(b"corrupt").unwrap();drop(f);
        assert!(matches!(db.execute(zero,&[UnifiedCommand::Knowledge(PUT)]),Err(UnifiedError::Invalid(_))));
        assert_eq!(db.revision().unwrap(),zero);
        assert_eq!(read_head(&t.0).unwrap().revision,zero);
        assert!(db.prune_obsolete().is_err());
    }


    #[test]
    fn delta_chain_reuses_base_and_compacts_at_bound(){
        use std::os::unix::fs::MetadataExt;
        let t=Temp::new();let l=UnifiedLimits{max_delta_segments:2,..UnifiedLimits::default()};
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();let zero=db.revision().unwrap();
        let base=fs::metadata(directory(&t.0,&zero.generation).join("knowledge.mvc")).unwrap();
        let first=db.execute(zero,&[UnifiedCommand::Knowledge(PUT)]).unwrap();
        let one=directory(&t.0,&first.revision.generation);
        assert_eq!(fs::metadata(one.join("knowledge.base.mvc")).unwrap().ino(),base.ino());
        assert_eq!(first.writes.knowledge_reused_bytes,base.len());
        let next=PUT.replace(r#""expected":"0""#,r#""expected":"1""#).replace("evidence","second");
        let second=db.execute(first.revision,&[UnifiedCommand::Knowledge(&next)]).unwrap();
        let two=directory(&t.0,&second.revision.generation);
        assert_eq!(fs::metadata(two.join("knowledge.delta.0000")).unwrap().ino(),
            fs::metadata(one.join("knowledge.delta.0000")).unwrap().ino());
        let store=db.read_knowledge().unwrap();
        assert_eq!(fact(&store),Some(b"second".as_slice()));
        assert_eq!(store.get(CommitId(1),&ObjectKey::new(ObjectKind::Fact,"x")).unwrap(),Some(b"evidence".as_slice()));
        let next=PUT.replace(r#""expected":"0""#,r#""expected":"2""#).replace("evidence","third");
        let third=db.execute(second.revision,&[UnifiedCommand::Knowledge(&next)]).unwrap();
        let three=directory(&t.0,&third.revision.generation);
        assert!(!three.join("knowledge.base.mvc").exists());
        assert_eq!(third.writes.knowledge_reused_bytes,0);
        assert_eq!(db.prune_obsolete().unwrap(),3);
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(fact(&db.read_knowledge().unwrap()),Some(b"third".as_slice()));
        assert_eq!(db.read_knowledge().unwrap().commit_count(),4);
    }
    #[test]
    fn corrupted_delta_fails_closed_even_for_sql_only_publication(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let first=db.execute(db.revision().unwrap(),&[UnifiedCommand::Knowledge(PUT)]).unwrap();
        let path=directory(&t.0,&first.revision.generation).join("knowledge.delta.0000");
        let mut f=OpenOptions::new().append(true).open(path).unwrap();f.write_all(b"bad").unwrap();drop(f);
        assert!(db.read_knowledge().is_err());
        assert!(db.execute(first.revision,&[UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)")]).is_err());
        assert!(db.prune_obsolete().is_err());
        assert_eq!(read_head(&t.0).unwrap().revision,first.revision);
        drop(db);
        assert!(UnifiedDatabase::open(&t.0,l).is_err());
    }


    #[test]
    fn sql_chain_replays_mutations_and_reuses_base_after_pruning(){
        use std::os::unix::fs::MetadataExt;
        let t=Temp::new();let l=UnifiedLimits{max_sql_delta_segments:2,..UnifiedLimits::default()};
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();let zero=db.revision().unwrap();
        let base=fs::metadata(directory(&t.0,&zero.generation).join("sql.rdb")).unwrap();
        let one=db.execute(zero,&[UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7)")]).unwrap();
        let path=directory(&t.0,&one.revision.generation);
        assert_eq!(fs::metadata(path.join("sql.base.rdb")).unwrap().ino(),base.ino());
        assert_eq!(one.writes.sql_reused_bytes,base.len());
        let two=db.execute(one.revision,&[UnifiedCommand::Sql("UPDATE t SET x = 8"),UnifiedCommand::Knowledge(PUT)]).unwrap();
        let path2=directory(&t.0,&two.revision.generation);
        assert_eq!(fs::metadata(path2.join("sql.delta.0000")).unwrap().ino(),
            fs::metadata(path.join("sql.delta.0000")).unwrap().ino());
        assert_eq!(db.prune_obsolete().unwrap(),2);drop(db);
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.query_sql("SELECT x FROM t").unwrap(),ResultSet::Rows{
            columns:vec!["x".into()],rows:vec![vec![crate::database::Value::Integer(8)]]});
        let three=db.execute(two.revision,&[UnifiedCommand::Sql("INSERT INTO t VALUES (9)")]).unwrap();
        assert_eq!(three.writes.sql_reused_bytes,0);
        assert!(!directory(&t.0,&three.revision.generation).join("sql.base.rdb").exists());
        assert_eq!(fact(&db.read_knowledge().unwrap()),Some(b"evidence".as_slice()));
    }
    #[test]
    fn query_derived_sql_uses_checkpoint_and_noop_keeps_revision(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let one=db.execute(db.revision().unwrap(),&[UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7)")]).unwrap();
        let noop=db.execute(one.revision,&[UnifiedCommand::Sql("CREATE TABLE IF NOT EXISTS t (x BIGINT)")]).unwrap();
        assert_eq!(noop.revision,one.revision);assert_eq!(noop.writes,UnifiedWriteStats::default());
        let two=db.execute(one.revision,&[UnifiedCommand::Sql("CREATE TABLE copied AS SELECT x FROM t")]).unwrap();
        assert_eq!(two.writes.sql_reused_bytes,0);
        assert!(!directory(&t.0,&two.revision.generation).join("sql.base.rdb").exists());
        drop(db);let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.query_sql("SELECT x FROM copied").unwrap(),ResultSet::Rows{
            columns:vec!["x".into()],rows:vec![vec![crate::database::Value::Integer(7)]]});
    }
    #[test]
    fn damaged_sql_segment_blocks_knowledge_commit_and_prune(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let one=db.execute(db.revision().unwrap(),&[UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)")]).unwrap();
        let path=directory(&t.0,&one.revision.generation).join("sql.delta.0000");
        let mut file=OpenOptions::new().append(true).open(path).unwrap();file.write_all(b"bad").unwrap();drop(file);
        assert!(db.query_sql("SELECT x FROM t").is_err());
        assert!(db.execute(one.revision,&[UnifiedCommand::Knowledge(PUT)]).is_err());
        assert!(db.prune_obsolete().is_err());
        assert_eq!(read_head(&t.0).unwrap().revision,one.revision);
    }


    #[test]
    fn captured_staged_sql_can_be_joined_to_live_rows(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let result=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7)"),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t",branch:"main",expected:CommitId(0)}
        ]).unwrap();
        assert_eq!(result.replies.len(),3);
        let store=db.read_knowledge().unwrap();let at=store.head("main").unwrap();
        assert_eq!(at,CommitId(1));
        let snapshot=store.get_commit(at).unwrap().snapshot();
        let source=snapshot.keys().find(|k|k.kind==ObjectKind::Source).unwrap();
        let payload=store.get(at,source).unwrap().unwrap();
        let payload=std::str::from_utf8(payload).unwrap();
        assert!(payload.contains(r#""rows":[[{"integer":"7"}]]"#));
        let (rows,stats)=db.query_federated_sql(at,false,
            "SELECT t.x, k.object_kind FROM t JOIN knowledge_objects k ON k.object_kind = 'source'").unwrap();
        assert_eq!(stats.objects,1);
        assert_eq!(rows,ResultSet::Rows{columns:vec!["x".into(),"object_kind".into()],
            rows:vec![vec![crate::database::Value::Integer(7),crate::database::Value::Text("source".into())]]});
        let same=db.execute(result.revision,&[UnifiedCommand::CaptureSql{
            sql:"SELECT x FROM t",branch:"main",expected:at}]).unwrap();
        assert_eq!(same.revision,result.revision);
        let changed=db.execute(same.revision,&[UnifiedCommand::Sql("UPDATE t SET x = 8")]).unwrap();
        assert_ne!(changed.revision,same.revision);
        assert_eq!(db.read_knowledge().unwrap().head("main").unwrap(),at);
        assert!(db.query_federated_sql(at,false,"DROP TABLE t").is_err());
    }
    #[test]
    fn capture_failure_and_projection_collision_leave_pair_unchanged(){
        let t=Temp::new();let mut l=UnifiedLimits::default();l.batch.max_new_payload_bytes=16;
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();let zero=db.revision().unwrap();
        assert!(db.execute(zero,&[UnifiedCommand::Sql("CREATE TABLE t(x BIGINT)"),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t",branch:"main",expected:CommitId(0)}]).is_err());
        assert_eq!(db.revision().unwrap(),zero);
        assert!(db.query_sql("SELECT x FROM t").is_err());
        let next=db.execute(zero,&[UnifiedCommand::Sql("CREATE TABLE knowledge_objects (x BIGINT)")]).unwrap();
        assert!(db.query_federated_sql(CommitId(0),false,"SELECT x FROM knowledge_objects").is_err());
        assert_eq!(db.revision().unwrap(),next.revision);
    }


    #[test]
    fn sql_freshness_propagates_only_declared_dependencies_and_rechecks_results(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let one=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7)"),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t",branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let store=db.read_knowledge().unwrap();
        let at=store.head("main").unwrap();
        let source_key=store.get_commit(at).unwrap().snapshot().keys()
            .find(|key|key.kind==ObjectKind::Source).unwrap().clone();
        let source=store.revision(at,&source_key).unwrap();
        let claim=ObjectKey::new(ObjectKind::Fact,"claim");
        let target=Revision::from_payload(claim.clone(),b"observed value").unwrap();
        let derived=format!(r#"{{"op":"remember","branch":"main","expected":"1","message":"derived","edits":[{{"action":"put","key":{{"kind":"fact","name":"claim"}},"encoding":"utf8","payload":"observed value"}},{{"action":"put","key":{{"kind":"fact","name":"independent"}},"encoding":"utf8","payload":"other"}},{{"action":"derive","target":{{"key":{{"kind":"fact","name":"claim"}},"digest":"{}"}},"premises":[{{"key":{{"kind":"source","name":"{}"}},"digest":"{}"}}]}}]}}"#,
            hex(&target.digest),source.key.name,hex(&source.digest));
        let two=db.execute(one.revision,&[UnifiedCommand::Knowledge(&derived)]).unwrap();
        let at=CommitId(2);
        let before=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(before.observations.len(),1);
        assert!(before.observations[0].snapshot_matches);
        assert!(before.affected.is_empty());
        let three=db.execute(two.revision,&[UnifiedCommand::Sql("CREATE TABLE unrelated (x BIGINT)")]).unwrap();
        let after=db.audit_sql_freshness(at,10).unwrap();
        assert!(!after.observations[0].snapshot_matches);
        assert_eq!(after.affected.len(),2);
        assert!(after.affected.iter().any(|o|o.key==claim&&o.review_state==ReviewState::Current));
        assert!(db.audit_sql_freshness(at,1).is_err());
        let same=db.recheck_sql_observation(at,&source,"SELECT x FROM t").unwrap();
        assert!(same.result_matches);
        assert_ne!(same.current_snapshot,same.captured_snapshot);
        assert!(db.recheck_sql_observation(at,&source,"SELECT x FROM unrelated").is_err());
        let (rows,_)=db.query_federated_sql(at,false,
            "SELECT object_name FROM knowledge_sql_freshness WHERE needs_sql_review = TRUE AND object_kind = 'fact'").unwrap();
        assert_eq!(rows,ResultSet::Rows{columns:vec!["object_name".into()],
            rows:vec![vec![crate::database::Value::Text("claim".into())]]});
        let four=db.execute(three.revision,&[UnifiedCommand::Sql("UPDATE t SET x = 8")]).unwrap();
        assert!(!db.recheck_sql_observation(at,&source,"SELECT x FROM t").unwrap().result_matches);
        assert_eq!(db.revision().unwrap(),four.revision);
        assert_eq!(db.read_knowledge().unwrap().head("main").unwrap(),at);
    }

    #[test]
    fn forged_observation_key_fails_closed_without_executing_stored_sql(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let forged=r#"{"op":"remember","branch":"main","expected":"0","message":"fake","edits":[{"action":"put","key":{"kind":"source","name":"sql-observation:fake"},"encoding":"utf8","payload":"DROP TABLE t"}]}"#;
        let receipt=db.execute(db.revision().unwrap(),&[UnifiedCommand::Sql("CREATE TABLE t(x BIGINT)"),UnifiedCommand::Knowledge(forged)]).unwrap();
        assert!(db.audit_sql_freshness(CommitId(1),10).is_err());
        assert!(db.query_federated_sql(CommitId(1),false,"SELECT object_name FROM knowledge_objects").is_err());
        assert_eq!(db.revision().unwrap(),receipt.revision);
        assert!(db.query_sql("SELECT x FROM t").is_ok());
    }


    fn refresh_request(at:usize,source:&Revision,targets:&str)->String{
        format!(r#"{{"branch":"main","expected":"{at}","sql":"SELECT x FROM t","source":{{"key":{{"kind":"source","name":"{}"}},"digest":"{}"}},"targets":{targets}}}"#,
            source.key.name,hex(&source.digest))
    }
    #[test]
    fn exact_sql_refresh_rebinds_selected_fact_and_preserves_history(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t (x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7)"),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t",branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let store=db.read_knowledge().unwrap();
        let old_key=store.get_commit(CommitId(1)).unwrap().snapshot().keys()
            .find(|key|key.kind==ObjectKind::Source).unwrap().clone();
        let old=store.revision(CommitId(1),&old_key).unwrap();
        let claim=ObjectKey::new(ObjectKind::Fact,"claim");
        let other=ObjectKey::new(ObjectKind::Fact,"other");
        let downstream=ObjectKey::new(ObjectKind::Fact,"downstream");
        let claim_pin=Revision::from_payload(claim.clone(),b"claim").unwrap();
        let other_pin=Revision::from_payload(other.clone(),b"other").unwrap();
        let down_pin=Revision::from_payload(downstream.clone(),b"downstream").unwrap();
        let pin=|r:&Revision,kind:&str|format!(r#"{{"key":{{"kind":"{kind}","name":"{}"}},"digest":"{}"}}"#,r.key.name,hex(&r.digest));
        let cp=pin(&claim_pin,"fact");let op=pin(&other_pin,"fact");let dp=pin(&down_pin,"fact");
        let sp=pin(&old,"source");
        let derive=format!(r#"{{"op":"remember","branch":"main","expected":"1","message":"derive facts","edits":[{{"action":"put","key":{{"kind":"fact","name":"claim"}},"encoding":"utf8","payload":"claim"}},{{"action":"put","key":{{"kind":"fact","name":"other"}},"encoding":"utf8","payload":"other"}},{{"action":"put","key":{{"kind":"fact","name":"downstream"}},"encoding":"utf8","payload":"downstream"}},{{"action":"derive","target":{cp},"premises":[{sp}]}},{{"action":"derive","target":{op},"premises":[{sp}]}},{{"action":"derive","target":{dp},"premises":[{cp}]}}]}}"#);
        let second=db.execute(first.revision,&[UnifiedCommand::Knowledge(&derive)]).unwrap();
        let third=db.execute(second.revision,&[UnifiedCommand::Sql("CREATE TABLE unrelated (x BIGINT)")]).unwrap();
        let request=refresh_request(2,&old,&format!("[{cp}]"));
        let fourth=db.execute(third.revision,&[UnifiedCommand::RefreshSql(&request)]).unwrap();
        assert_ne!(fourth.revision,third.revision);
        let report=db.audit_sql_freshness(CommitId(3),20).unwrap();
        assert_eq!(report.observations.len(),2);
        assert!(report.affected.iter().any(|o|o.key==other));
        assert!(!report.affected.iter().any(|o|o.key==claim||o.key==downstream));
        let store=db.read_knowledge().unwrap();
        assert_eq!(store.revision(CommitId(3),&claim).unwrap(),claim_pin);
        assert_eq!(store.revision(CommitId(3),&old.key).unwrap(),old);
        let meta=knowledge::metadata_key(0,&claim);
        assert_ne!(store.get(CommitId(2),&meta).unwrap(),store.get(CommitId(3),&meta).unwrap());
        let current=report.observations.iter().find(|o|o.snapshot_matches).unwrap().source.clone();
        let request=refresh_request(3,&current,&format!("[{cp}]"));
        let repeat=db.execute(fourth.revision,&[UnifiedCommand::RefreshSql(&request)]).unwrap();
        assert_eq!(repeat.revision,fourth.revision);
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.audit_sql_freshness(CommitId(3),20).unwrap().affected.len(),2);
    }

    #[test]
    fn changed_sql_refresh_never_rebinds_existing_claims(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7)"),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t",branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let store=db.read_knowledge().unwrap();
        let key=store.get_commit(CommitId(1)).unwrap().snapshot().keys().find(|k|k.kind==ObjectKind::Source).unwrap().clone();
        let old=store.revision(CommitId(1),&key).unwrap();
        let request=refresh_request(1,&old,r#"[{"key":{"kind":"fact","name":"claim"},"digest":"0000000000000000000000000000000000000000000000000000000000000000"}]"#);
        assert!(db.execute(first.revision,&[UnifiedCommand::Sql("UPDATE t SET x = 9"),UnifiedCommand::RefreshSql(&request)]).is_err());
        assert_eq!(db.revision().unwrap(),first.revision);
        assert!(db.recheck_sql_observation(CommitId(1),&old,"SELECT x FROM t").unwrap().result_matches);
        let request=refresh_request(1,&old,"[]");
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("UPDATE t SET x = 9"),UnifiedCommand::RefreshSql(&request)]).unwrap();
        let UnifiedReply::Knowledge(reply)=&second.replies[1] else{panic!("refresh reply")};
        assert!(reply.contains(r#""result_matches":false"#));
        assert!(reply.contains(r#""rebound":[]"#));
        assert_eq!(db.read_knowledge().unwrap().head("main").unwrap(),CommitId(2));
        assert_eq!(db.audit_sql_freshness(CommitId(2),10).unwrap().observations.len(),2);
        assert!(!db.recheck_sql_observation(CommitId(2),&old,"SELECT x FROM t").unwrap().result_matches);
    }


    #[test]
    fn scoped_sql_observations_ignore_unrelated_changes_and_share_table_hashes(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7)"),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t ORDER BY x",branch:"main",expected:CommitId(0)},
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t WHERE x = 7 ORDER BY x",branch:"main",expected:CommitId(1)},
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t",branch:"main",expected:CommitId(2)}
        ]).unwrap();
        let at=CommitId(3);
        let before=db.audit_sql_freshness(at,20).unwrap();
        assert_eq!(before.observations.len(),3);
        assert_eq!(before.observations.iter().filter(|o|o.table_scoped).count(),2);
        assert_eq!(before.checked_tables,1);
        assert!(before.hashed_table_bytes>0);
        assert!(before.affected.is_empty());
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("CREATE TABLE unrelated (y VARCHAR)")]).unwrap();
        let after=db.audit_sql_freshness(at,20).unwrap();
        assert_eq!(after.checked_tables,1);
        assert!(after.observations.iter().all(|o|!o.snapshot_matches));
        assert_eq!(after.affected.len(),1);
        assert!(after.observations.iter().filter(|o|o.table_scoped).all(|o|o.dependencies_match&&o.table_count==1));
        assert!(after.observations.iter().filter(|o|!o.table_scoped).all(|o|!o.dependencies_match));
        let store=db.read_knowledge().unwrap();
        let source=after.observations.iter().find(|o|o.table_scoped&&
            std::str::from_utf8(store.get(at,&o.source.key).unwrap().unwrap()).unwrap().contains(r#""sql":"SELECT x FROM t ORDER BY x""#))
            .unwrap().source.clone();
        assert!(db.recheck_sql_observation(at,&source,"SELECT x FROM t ORDER BY x").unwrap().result_matches);
        let third=db.execute(second.revision,&[UnifiedCommand::Sql("UPDATE t SET x = 8")]).unwrap();
        let after=db.audit_sql_freshness(at,20).unwrap();
        assert_eq!(after.affected.len(),3);
        assert!(after.observations.iter().all(|o|!o.dependencies_match));
        assert!(!db.recheck_sql_observation(at,&source,"SELECT x FROM t ORDER BY x").unwrap().result_matches);
        let fourth=db.execute(third.revision,&[UnifiedCommand::Sql("DROP TABLE t")]).unwrap();
        assert_eq!(db.audit_sql_freshness(at,20).unwrap().affected.len(),3);
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.revision().unwrap(),fourth.revision);
        assert_eq!(db.audit_sql_freshness(at,20).unwrap().affected.len(),3);
    }

    #[test]
    fn scoped_refresh_preserves_historical_encoding_and_detects_schema_changes(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let sql="SELECT x FROM t ORDER BY x";
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7)"),
            UnifiedCommand::CaptureSql{sql,branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let before=db.audit_sql_freshness(CommitId(1),10).unwrap();
        let old=before.observations[0].source.clone();
        assert!(before.observations[0].table_scoped);
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("ALTER TABLE t ADD COLUMN y BIGINT")]).unwrap();
        assert!(!db.audit_sql_freshness(CommitId(1),10).unwrap().observations[0].dependencies_match);
        assert!(db.recheck_sql_observation(CommitId(1),&old,sql).unwrap().result_matches);
        let request=format!(r#"{{"branch":"main","expected":"1","sql":"{sql}","source":{{"key":{{"kind":"source","name":"{}"}},"digest":"{}"}},"targets":[]}}"#,old.key.name,hex(&old.digest));
        let third=db.execute(second.revision,&[UnifiedCommand::RefreshSql(&request)]).unwrap();
        let UnifiedReply::Knowledge(reply)=&third.replies[0]else{panic!("refresh reply")};
        assert!(reply.contains(r#""result_matches":true"#));
        let after=db.audit_sql_freshness(CommitId(2),10).unwrap();
        assert_eq!(after.observations.len(),2);
        assert_eq!(after.observations.iter().filter(|o|o.dependencies_match).count(),1);
        assert!(after.observations.iter().all(|o|o.table_scoped));
    }


    #[test]
    fn column_scopes_ignore_unreferenced_values_but_detect_filter_order_and_rows(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let sql="SELECT x FROM t WHERE predicate = 1 ORDER BY ordering";
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT, predicate BIGINT, ordering BIGINT, noise BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7,1,1,100),(8,1,2,200)"),
            UnifiedCommand::CaptureSql{sql,branch:"main",expected:CommitId(0)},
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t WHERE predicate = 1 ORDER BY ordering DESC",branch:"main",expected:CommitId(1)},
            UnifiedCommand::CaptureSql{sql:"SELECT * FROM t ORDER BY ordering",branch:"main",expected:CommitId(2)}
        ]).unwrap();
        let at=CommitId(3);
        let before=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(before.observations.len(),3);
        assert_eq!(before.observations.iter().filter(|o|o.column_scoped).count(),2);
        assert!(before.observations.iter().filter(|o|o.column_scoped).all(|o|o.column_count==3));
        assert_eq!(before.checked_column_scopes,1);
        assert_eq!(before.checked_tables,1);
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("UPDATE t SET noise = 999")]).unwrap();
        let report=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(report.affected.len(),1);
        assert!(report.observations.iter().filter(|o|o.column_scoped).all(|o|o.dependencies_match));
        assert!(report.observations.iter().filter(|o|!o.column_scoped).all(|o|!o.dependencies_match));
        let third=db.execute(second.revision,&[UnifiedCommand::Sql("UPDATE t SET ordering = 3 WHERE x = 7")]).unwrap();
        assert_eq!(db.audit_sql_freshness(at,10).unwrap().affected.len(),3);
        let fourth=db.execute(third.revision,&[UnifiedCommand::Sql("UPDATE t SET ordering = 1 WHERE x = 7")]).unwrap();
        assert!(db.audit_sql_freshness(at,10).unwrap().observations.iter().filter(|o|o.column_scoped).all(|o|o.dependencies_match));
        let fifth=db.execute(fourth.revision,&[UnifiedCommand::Sql("UPDATE t SET predicate = NULL WHERE x = 7")]).unwrap();
        assert_eq!(db.audit_sql_freshness(at,10).unwrap().affected.len(),3);
        let sixth=db.execute(fifth.revision,&[UnifiedCommand::Sql("UPDATE t SET predicate = 1 WHERE x = 7")]).unwrap();
        let seventh=db.execute(sixth.revision,&[UnifiedCommand::Sql("INSERT INTO t VALUES (9,0,3,300)")]).unwrap();
        assert_eq!(db.audit_sql_freshness(at,10).unwrap().affected.len(),3);
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.revision().unwrap(),seventh.revision);
        assert_eq!(db.audit_sql_freshness(at,10).unwrap().affected.len(),3);
    }

    #[test]
    fn column_scope_keeps_exact_observation_recheck_and_schema_fallback(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let sql="SELECT x FROM t ORDER BY x";
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT, y BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (7,1)"),
            UnifiedCommand::CaptureSql{sql,branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let at=CommitId(1);
        let before=db.audit_sql_freshness(at,10).unwrap();
        assert!(before.observations[0].column_scoped);
        let source=before.observations[0].source.clone();
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("UPDATE t SET y = 2")]).unwrap();
        assert!(db.audit_sql_freshness(at,10).unwrap().observations[0].dependencies_match);
        assert!(db.recheck_sql_observation(at,&source,sql).unwrap().result_matches);
        let third=db.execute(second.revision,&[UnifiedCommand::Sql("ALTER TABLE t ADD COLUMN z VARCHAR")]).unwrap();
        assert!(!db.audit_sql_freshness(at,10).unwrap().observations[0].dependencies_match);
        assert!(db.recheck_sql_observation(at,&source,sql).unwrap().result_matches);
        let request=format!(r#"{{"branch":"main","expected":"1","sql":"{sql}","source":{{"key":{{"kind":"source","name":"{}"}},"digest":"{}"}},"targets":[]}}"#,source.key.name,hex(&source.digest));
        let fourth=db.execute(third.revision,&[UnifiedCommand::RefreshSql(&request)]).unwrap();
        let UnifiedReply::Knowledge(reply)=&fourth.replies[0]else{panic!("refresh reply")};
        assert!(reply.contains(r#""result_matches":true"#));
        let after=db.audit_sql_freshness(CommitId(2),10).unwrap();
        assert_eq!(after.observations.len(),2);
        assert_eq!(after.observations.iter().filter(|o|o.column_scoped).count(),1);
        assert!(after.observations.iter().any(|o|o.table_scoped&&!o.column_scoped&&o.dependencies_match));
    }


    #[test]
    fn block_freshness_locates_changed_blocks_and_reuses_overlapping_lanes(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let rows=(0..(crate::query::BLOCK_ROWS*2+1)).map(|i|format!("({i},{i},0)"))
            .collect::<Vec<_>>().join(",");
        let insert=format!("INSERT INTO t VALUES {rows}");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT, y BIGINT, z BIGINT)"),
            UnifiedCommand::Sql(&insert),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM t ORDER BY x",branch:"main",expected:CommitId(0)},
            UnifiedCommand::CaptureSql{sql:"SELECT y FROM t ORDER BY x",branch:"main",expected:CommitId(1)}
        ]).unwrap();
        let at=CommitId(2);
        let before=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(before.observations.len(),2);
        assert!(before.observations.iter().all(|o|o.block_scoped&&o.schema_matches==Some(true)&&
            o.changed_blocks.as_deref()==Some(&[][..])));
        assert_eq!(before.hashed_lane_blocks,6);
        assert_eq!(before.reused_lane_blocks,3);
        let update=format!("UPDATE t SET y = -1 WHERE x = {}",crate::query::BLOCK_ROWS);
        let second=db.execute(first.revision,&[UnifiedCommand::Sql(&update)]).unwrap();
        let after=db.audit_sql_freshness(at,10).unwrap();
        let x=after.observations.iter().find(|o|o.column_count==1).unwrap();
        let y=after.observations.iter().find(|o|o.column_count==2).unwrap();
        assert!(x.dependencies_match);
        assert!(!y.dependencies_match);
        assert_eq!(y.schema_matches,Some(true));
        assert_eq!(y.changed_blocks.as_deref(),Some(&[1][..]));
        assert_eq!(after.affected.len(),1);
        assert!(!db.recheck_sql_observation(at,&y.source,"SELECT y FROM t ORDER BY x").unwrap().result_matches);
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.revision().unwrap(),second.revision);
        let after=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(after.observations.iter().find(|o|o.column_count==2).unwrap().changed_blocks.as_deref(),Some(&[1][..]));
    }


    #[test]
    fn warm_lane_memo_survives_knowledge_commit_and_evicts_only_mutated_table(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(x BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO a VALUES (1),(2)"),
            UnifiedCommand::Sql("INSERT INTO b VALUES (3),(4)"),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM a ORDER BY x",branch:"main",expected:CommitId(0)},
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM b ORDER BY x",branch:"main",expected:CommitId(1)}
        ]).unwrap();
        let at=CommitId(2);
        let cold=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(cold.hashed_lane_blocks,2);
        assert_eq!(cold.warm_lane_blocks,0);
        let again=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(again.hashed_lane_blocks,0);
        assert_eq!(again.warm_lane_blocks,2);
        let put=PUT.replace(r#""expected":"0""#,r#""expected":"2""#);
        let second=db.execute(first.revision,&[UnifiedCommand::Knowledge(&put)]).unwrap();
        assert_ne!(first.revision,second.revision);
        let after_knowledge=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(after_knowledge.hashed_lane_blocks,0);
        assert_eq!(after_knowledge.warm_lane_blocks,2);
        assert!(after_knowledge.affected.is_empty());
        assert!(db.execute(second.revision,&[UnifiedCommand::Sql("UPDATE a SET x = 7"),
            UnifiedCommand::Sql("INSERT INTO missing VALUES (1)")]).is_err());
        let after_failure=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(after_failure.hashed_lane_blocks,0);
        assert_eq!(after_failure.warm_lane_blocks,2);
        assert!(after_failure.affected.is_empty());
        let third=db.execute(second.revision,&[UnifiedCommand::Sql("UPDATE a SET x = 7")]).unwrap();
        let changed=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(changed.hashed_lane_blocks,1);
        assert_eq!(changed.warm_lane_blocks,1);
        assert_eq!(changed.affected.len(),1);
        let fourth=db.execute(third.revision,&[UnifiedCommand::Sql("ALTER TABLE a ADD COLUMN y BIGINT")]).unwrap();
        let cleared=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(cleared.warm_lane_blocks,0);
        assert_eq!(cleared.hashed_lane_blocks,2);
        let warm=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(warm.warm_lane_blocks,2);
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.revision().unwrap(),fourth.revision);
        let reopened=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(reopened.warm_lane_blocks,2);
        assert_eq!(reopened.hashed_lane_blocks,0);
        assert_eq!(reopened.affected.len(),warm.affected.len());
        assert_eq!(reopened.observations.iter().map(|o|(&o.source,o.dependencies_match,&o.changed_blocks)).collect::<Vec<_>>(),
            warm.observations.iter().map(|o|(&o.source,o.dependencies_match,&o.changed_blocks)).collect::<Vec<_>>());
    }


    #[test]
    fn persistent_lane_memo_rejects_stale_binding_and_corruption(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(x BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO a VALUES (1)"),
            UnifiedCommand::Sql("INSERT INTO b VALUES (2)"),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM a ORDER BY x",branch:"main",expected:CommitId(0)},
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM b ORDER BY x",branch:"main",expected:CommitId(1)}
        ]).unwrap();
        let at=CommitId(2);
        let before=db.audit_sql_freshness(at,10).unwrap();
        assert!(before.lane_memo_persisted);
        assert_eq!(before.hashed_lane_blocks,2);
        let path=t.0.join("lane.memo");
        let stale=fs::read(&path).unwrap();
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("UPDATE a SET x = 9")]).unwrap();
        // The successful SQL commit evicts only a, retaining b across reopen.
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        let recovered=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(recovered.warm_lane_blocks,1);
        assert_eq!(recovered.hashed_lane_blocks,1);
        assert_eq!(recovered.affected.len(),1);
        assert!(recovered.lane_memo_persisted);
        let valid=fs::read(&path).unwrap();
        drop(db);
        // Simulate a crash before cache rebinding by restoring the old file.
        fs::write(&path,&stale).unwrap();
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.revision().unwrap(),second.revision);
        let cold=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(cold.warm_lane_blocks,0);
        assert_eq!(cold.hashed_lane_blocks,2);
        assert_eq!(cold.affected.len(),1);
        assert_eq!(cold.observations.iter().map(|o|(&o.source,o.dependencies_match)).collect::<Vec<_>>(),
            recovered.observations.iter().map(|o|(&o.source,o.dependencies_match)).collect::<Vec<_>>());
        drop(db);
        let mut corrupted=valid;
        let pos=corrupted.len()-1;corrupted[pos]^=1;
        fs::write(&path,&corrupted).unwrap();
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        let repaired=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(repaired.warm_lane_blocks,0);
        assert_eq!(repaired.hashed_lane_blocks,2);
        assert_eq!(repaired.affected.len(),1);
        assert!(repaired.lane_memo_persisted);
    }

    #[test]
    fn unavailable_lane_memo_does_not_block_commit_or_audit(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO a VALUES (1)"),
            UnifiedCommand::CaptureSql{sql:"SELECT x FROM a ORDER BY x",branch:"main",expected:CommitId(0)}
        ]).unwrap();
        // A directory cannot be replaced by the cache's atomic file rename.
        fs::create_dir(t.0.join("lane.memo")).unwrap();
        let report=db.audit_sql_freshness(CommitId(1),10).unwrap();
        assert!(!report.lane_memo_persisted);
        assert!(report.affected.is_empty());
        let next=db.execute(first.revision,&[UnifiedCommand::Sql("CREATE TABLE b(y BIGINT)")]).unwrap();
        assert_ne!(next.revision,first.revision);
        let report=db.audit_sql_freshness(CommitId(1),10).unwrap();
        assert!(!report.lane_memo_persisted);
        assert_eq!(report.warm_lane_blocks,1);
        assert!(report.affected.is_empty());
        assert_eq!(db.revision().unwrap(),next.revision);
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        let report=db.audit_sql_freshness(CommitId(1),10).unwrap();
        assert_eq!(report.warm_lane_blocks,0);
        assert_eq!(report.hashed_lane_blocks,1);
        assert!(report.affected.is_empty());
        assert!(!report.lane_memo_persisted);
    }


    #[test]
    fn sparse_lane_memo_rehashes_only_changed_resident_lane_after_restart(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let rows=(0..(crate::query::BLOCK_ROWS*2+1)).map(|i|format!("({i},{i})"))
            .collect::<Vec<_>>().join(",");
        let insert=format!("INSERT INTO t VALUES {rows}");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT, y BIGINT)"),
            UnifiedCommand::Sql(&insert),
            UnifiedCommand::CaptureSql{sql:"SELECT x,y FROM t ORDER BY x",branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let at=CommitId(1);
        let cold=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(cold.hashed_lane_blocks,6);
        assert!(cold.lane_memo_persisted);
        let update=format!("UPDATE t SET y = -1 WHERE x = {}",crate::query::BLOCK_ROWS);
        assert!(db.execute(first.revision,&[UnifiedCommand::Sql(&update),
            UnifiedCommand::Sql("INSERT INTO absent VALUES (1)")]).is_err());
        let rollback=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(rollback.warm_lane_blocks,6);
        assert!(rollback.affected.is_empty());
        let second=db.execute(first.revision,&[UnifiedCommand::Sql(&update)]).unwrap();
        // Reopen before any fresh audit: sparse holes must survive disk
        // serialization and cannot masquerade as valid old digests.
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.revision().unwrap(),second.revision);
        let changed=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(changed.hashed_lane_blocks,1);
        assert_eq!(changed.warm_lane_blocks,5);
        assert_eq!(changed.observations[0].changed_blocks.as_deref(),Some(&[1][..]));
        assert!(!changed.observations[0].dependencies_match);
        assert!(changed.lane_memo_persisted);
        let warm=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(warm.hashed_lane_blocks,0);
        assert_eq!(warm.warm_lane_blocks,6);
        drop(db);
        fs::remove_file(t.0.join("lane.memo")).unwrap();
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        let reference=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(reference.hashed_lane_blocks,6);
        assert_eq!(reference.observations[0].changed_blocks,changed.observations[0].changed_blocks);
        assert_eq!(reference.observations[0].dependencies_match,changed.observations[0].dependencies_match);
    }

    #[test]
    fn sparse_lane_memo_preserves_only_same_position_disk_pages(){
        let t=Temp::new();let l=UnifiedLimits{max_sql_delta_segments:0,..UnifiedLimits::default()};
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let last=crate::query::BLOCK_ROWS*2;
        let rows=(0..=last).map(|i|format!("({i},{i})")).collect::<Vec<_>>().join(",");
        let insert=format!("INSERT INTO t VALUES {rows}");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT, y BIGINT)"),
            UnifiedCommand::Sql(&insert),
            UnifiedCommand::CaptureSql{sql:"SELECT x,y FROM t ORDER BY x",branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let at=CommitId(1);
        assert_eq!(db.audit_sql_freshness(at,10).unwrap().hashed_lane_blocks,6);
        let update=format!("UPDATE t SET y = -1 WHERE x = {last}");
        let second=db.execute(first.revision,&[UnifiedCommand::Sql(&update)]).unwrap();
        let report=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(report.warm_lane_blocks,4);
        assert_eq!(report.hashed_lane_blocks,2);
        assert_eq!(report.observations[0].changed_blocks.as_deref(),Some(&[2][..]));
        // Changing the first disk page can move it to the resident suffix.
        // Old ordinal-bound hashes must not follow the relocated pages.
        db.execute(second.revision,&[UnifiedCommand::Sql("UPDATE t SET y = -2 WHERE x = 0")]).unwrap();
        let report=db.audit_sql_freshness(at,10).unwrap();
        assert!(!report.observations[0].dependencies_match);
        drop(db);
        fs::remove_file(t.0.join("lane.memo")).unwrap();
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        let cold=db.audit_sql_freshness(at,10).unwrap();
        assert_eq!(cold.observations[0].changed_blocks,report.observations[0].changed_blocks);
        assert_eq!(cold.observations[0].schema_matches,report.observations[0].schema_matches);
        assert_eq!(cold.observations[0].dependencies_match,report.observations[0].dependencies_match);
    }


    #[test]
    fn incremental_results_match_native_aggregates_groups_and_ordered_rows(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let rows=(0..crate::query::BLOCK_ROWS*2+1).map(|i|{
            let x=if i%17==0{"NULL".to_owned()}else{format!("{}",i as i64-1000)};
            let g=if i%11==0{"NULL".to_owned()}else{format!("{}",i%5)};
            format!("({i},{x},{g})")
        }).collect::<Vec<_>>().join(",");
        let insert=format!("INSERT INTO t VALUES {rows}");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(id BIGINT, x BIGINT, g BIGINT)"),
            UnifiedCommand::Sql(&insert)
        ]).unwrap();
        let queries=[
            "SELECT COUNT(*), COUNT(x), SUM(x), MIN(x), MAX(x), AVG(x) FROM t WHERE id >= 0",
            "SELECT g, COUNT(*), SUM(x), MIN(x), MAX(x), AVG(x) FROM t GROUP BY g ORDER BY g NULLS FIRST",
            "SELECT id,x FROM t WHERE id >= 0 ORDER BY id DESC,x NULLS LAST LIMIT 20 OFFSET 7",
            "SELECT COUNT(*) FROM t",
            "SELECT COUNT(x), SUM(x), MIN(x), MAX(x), AVG(x) FROM t WHERE id < 0",
        ];
        for sql in queries{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (result,cold)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(result,expected,"{sql}");
            assert!(cold.incremental,"{sql}");
            assert_eq!(cold.executed_blocks,3,"{sql}");
            let (result,warm)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(result,expected,"{sql}");
            assert_eq!(warm.executed_blocks,0,"{sql}");
            assert_eq!(warm.reused_blocks,3,"{sql}");
        }
        let update=format!("UPDATE t SET x = NULL WHERE id = {}",crate::query::BLOCK_ROWS);
        let second=db.execute(first.revision,&[UnifiedCommand::Sql(&update)]).unwrap();
        for sql in queries{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (result,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(result,expected,"{sql}");
            assert!(stats.incremental,"{sql}");
            assert_eq!(stats.executed_blocks+stats.reused_blocks,3,"{sql}");
            assert!(stats.reused_blocks>=2,"{sql}");
        }
        let third=db.execute(second.revision,&[UnifiedCommand::Sql("INSERT INTO t VALUES (9000,9,7)")]).unwrap();
        for sql in queries{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (result,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(result,expected,"{sql}");
            assert!(stats.incremental&&stats.reused_blocks>=2,"{sql}");
        }
        let fallback="SELECT id,x FROM t ORDER BY x LIMIT 5";
        let expected=db.read_sql().unwrap().execute(fallback).unwrap();
        let (actual,stats)=db.query_incremental_sql(fallback).unwrap();
        assert_eq!(actual,expected);
        assert!(!stats.incremental);
        assert_eq!(db.revision().unwrap(),third.revision);
    }

    #[test]
    fn incremental_capture_refresh_and_failed_batch_preserve_result_provenance(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let sql="SELECT COUNT(x), SUM(x), AVG(x) FROM t";
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT, ignored BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (1,9),(NULL,8),(3,7)"),
            UnifiedCommand::CaptureSql{sql,branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let UnifiedReply::Knowledge(receipt)=&first.replies[2]else{panic!("capture reply")};
        assert!(receipt.contains(r#""incremental":true"#));
        let at=CommitId(1);let source=db.audit_sql_freshness(at,10).unwrap().observations[0].source.clone();
        let (baseline,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(stats.executed_blocks,0);
        let request=format!(r#"{{"branch":"main","expected":"1","sql":"{sql}","source":{{"key":{{"kind":"source","name":"{}"}},"digest":"{}"}},"targets":[]}}"#,source.key.name,hex(&source.digest));
        assert!(db.execute(first.revision,&[
            UnifiedCommand::Sql("UPDATE t SET x = 20"),
            UnifiedCommand::RefreshSql(&request),
            UnifiedCommand::Sql("INSERT INTO absent VALUES (1)")
        ]).is_err());
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,baseline);
        assert_eq!(stats.executed_blocks,0);
        let second=db.execute(first.revision,&[
            UnifiedCommand::Sql("UPDATE t SET ignored = 77"),
            UnifiedCommand::RefreshSql(&request)
        ]).unwrap();
        let UnifiedReply::Knowledge(receipt)=&second.replies[1]else{panic!("refresh reply")};
        assert!(receipt.contains(r#""result_matches":true"#));
        assert!(receipt.contains(r#""executed_blocks":"0""#));
        let check=db.recheck_sql_observation(at,&source,sql).unwrap();
        assert!(check.result_matches&&check.result_stats.incremental);
        assert_eq!(check.result_stats.executed_blocks,0);
        let third=db.execute(second.revision,&[UnifiedCommand::Sql("UPDATE t SET x = 7 WHERE x = 1")]).unwrap();
        let check=db.recheck_sql_observation(at,&source,sql).unwrap();
        assert!(!check.result_matches);
        assert!(check.result_stats.incremental&&check.result_stats.executed_blocks>0);
        assert_eq!(db.revision().unwrap(),third.revision);
    }

    #[test]
    fn incremental_empty_input_and_bounded_fallback_preserve_native_sql(){
        let t=Temp::new();
        let mut l=UnifiedLimits::default();l.sql.max_result_rows=2;
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let first=db.execute(db.revision().unwrap(),&[UnifiedCommand::Sql("CREATE TABLE t(x BIGINT)")]).unwrap();
        for sql in [
            "SELECT COUNT(*), SUM(x), AVG(x) FROM t",
            "SELECT x, SUM(x) FROM t GROUP BY x ORDER BY x",
            "SELECT x FROM t ORDER BY x LIMIT 0",
        ]{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");
            assert!(stats.incremental,"{sql}");
            assert_eq!(stats.executed_blocks,0);
        }
        db.execute(first.revision,&[UnifiedCommand::Sql("INSERT INTO t VALUES (1),(2),(3),(4)")]).unwrap();
        let sql="SELECT x FROM t ORDER BY x DESC LIMIT 2";
        let expected=db.read_sql().unwrap().execute(sql).unwrap();
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);
        assert!(!stats.incremental); // complete per-block projection exceeds max_result_rows
        assert!(db.query_sql("SELECT x FROM t ORDER BY x").is_err());
    }


    #[test]
    fn persistent_result_memo_reuses_exact_partials_after_reopen_and_sql_change(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let rows=(0..crate::query::BLOCK_ROWS*2+1).map(|i|format!("({i},{i})"))
            .collect::<Vec<_>>().join(",");
        let insert=format!("INSERT INTO t VALUES {rows}");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(id BIGINT, x BIGINT)"),
            UnifiedCommand::Sql(&insert)
        ]).unwrap();
        let sql="SELECT COUNT(x),SUM(x),MIN(x),MAX(x),AVG(x) FROM t";
        let expected=db.read_sql().unwrap().execute(sql).unwrap();
        let (actual,cold)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);
        assert!(cold.incremental&&cold.executed_blocks==3);
        assert!(db.result_memo_persisted().unwrap());
        let path=t.0.join("result.memo");let old=fs::read(&path).unwrap();
        drop(db);
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert!(db.result_memo_persisted().unwrap());
        let (actual,warm)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);assert_eq!(warm.reused_blocks,3);assert_eq!(warm.executed_blocks,0);
        let update=format!("UPDATE t SET x = NULL WHERE id = {}",crate::query::BLOCK_ROWS);
        let second=db.execute(first.revision,&[UnifiedCommand::Sql(&update)]).unwrap();
        assert!(db.result_memo_persisted().unwrap());
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.revision().unwrap(),second.revision);
        let expected=db.read_sql().unwrap().execute(sql).unwrap();
        let (actual,partial)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);assert_eq!(partial.reused_blocks,2);assert_eq!(partial.executed_blocks,1);
        let valid=fs::read(&path).unwrap();drop(db);
        // Crash before sidecar rebinding: the old SQL binding is rejected.
        fs::write(&path,&old).unwrap();
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert!(!db.result_memo_persisted().unwrap());
        let (actual,cold)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);assert_eq!(cold.reused_blocks,0);assert_eq!(cold.executed_blocks,3);
        drop(db);
        let mut corrupt=valid;let last=corrupt.len()-1;corrupt[last]^=1;
        fs::write(&path,&corrupt).unwrap();
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert!(!db.result_memo_persisted().unwrap());
        assert_eq!(db.query_incremental_sql(sql).unwrap().0,expected);
        assert!(db.result_memo_persisted().unwrap());
        drop(db);
        let mut tighter=l;tighter.sql.max_result_rows=1;
        let db=UnifiedDatabase::open(&t.0,tighter).unwrap();
        assert!(!db.result_memo_persisted().unwrap());
        let (actual,cold)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);assert_eq!(cold.reused_blocks,0);
    }

    #[test]
    fn persistent_result_memo_failure_is_advisory_and_rollback_preserves_file(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (1),(NULL),(3)")
        ]).unwrap();
        let sql="SELECT SUM(x) FROM t";
        let expected=db.query_sql(sql).unwrap();let path=t.0.join("result.memo");
        let before=fs::read(&path).unwrap();
        assert!(db.execute(first.revision,&[
            UnifiedCommand::Sql("UPDATE t SET x = 9"),
            UnifiedCommand::CaptureSql{sql,branch:"main",expected:CommitId(0)},
            UnifiedCommand::Sql("INSERT INTO absent VALUES (1)")
        ]).is_err());
        assert_eq!(fs::read(&path).unwrap(),before);
        assert_eq!(db.query_sql(sql).unwrap(),expected);
        assert_eq!(fs::read(&path).unwrap(),before);
        fs::remove_file(&path).unwrap();fs::create_dir(&path).unwrap();
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("UPDATE t SET x = 2")]).unwrap();
        assert_eq!(db.revision().unwrap(),second.revision);
        assert!(!db.result_memo_persisted().unwrap());
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap());
        assert!(stats.incremental);assert!(!db.result_memo_persisted().unwrap());
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert!(!db.result_memo_persisted().unwrap());
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap());
        assert_eq!(stats.reused_blocks,0);
    }


    #[test]
    fn result_memo_clear_is_revision_guarded_and_leaves_authoritative_pair_unchanged(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();let zero=db.revision().unwrap();
        let first=db.execute(zero,&[
            UnifiedCommand::Sql("CREATE TABLE t(x BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO t VALUES (1),(2)")
        ]).unwrap();
        let sql="SELECT SUM(x) FROM t";
        let expected=db.query_sql(sql).unwrap();
        assert!(db.result_memo_persisted().unwrap());
        assert!(db.clear_result_memo(zero).is_err());
        assert!(t.0.join("result.memo").exists());
        db.clear_result_memo(first.revision).unwrap();
        assert!(!db.result_memo_persisted().unwrap());
        assert!(!t.0.join("result.memo").exists());
        assert_eq!(db.revision().unwrap(),first.revision);
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert!(!db.result_memo_persisted().unwrap());
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);
        assert!(stats.incremental);assert_eq!(stats.reused_blocks,0);
    }


    #[test]
    fn incremental_join_count_reuses_unaffected_pairs_across_reopen(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let last=crate::query::BLOCK_ROWS*2;
        let values=(0..=last).map(|i|format!("({i},{})",i%19))
            .collect::<Vec<_>>().join(",");
        let a=format!("INSERT INTO a VALUES {values}");
        let b=format!("INSERT INTO b VALUES {values}");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(id BIGINT, k BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(id BIGINT, k BIGINT)"),
            UnifiedCommand::Sql(&a),UnifiedCommand::Sql(&b)
        ]).unwrap();
        let sql="SELECT COUNT(*) FROM a JOIN b ON a.k = b.k WHERE a.id >= 0";
        let expected=db.read_sql().unwrap().execute(sql).unwrap();
        let (actual,cold)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);
        assert!(cold.incremental&&cold.join_pairs);
        assert_eq!(cold.executed_blocks,9);assert_eq!(cold.reused_blocks,0);
        let (actual,warm)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);assert_eq!(warm.reused_blocks,9);
        let update=format!("UPDATE a SET k = NULL WHERE id = {last}");
        let second=db.execute(first.revision,&[UnifiedCommand::Sql(&update)]).unwrap();
        drop(db);
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.revision().unwrap(),second.revision);
        let expected=db.read_sql().unwrap().execute(sql).unwrap();
        let (actual,partial)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);assert!(partial.join_pairs);
        assert_eq!(partial.executed_blocks,3);assert_eq!(partial.reused_blocks,6);
        // Right-side change exercises pair identity independently.
        let update=format!("UPDATE b SET k = 99 WHERE id = {last}");
        let third=db.execute(second.revision,&[UnifiedCommand::Sql(&update)]).unwrap();
        let (actual,partial)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap());
        assert_eq!(partial.executed_blocks,3);assert_eq!(partial.reused_blocks,6);
        // A non-key column that is not referenced does not invalidate
        // this query. The right id is deliberately absent from its filter.
        let fourth=db.execute(third.revision,&[UnifiedCommand::Sql("UPDATE b SET id = 12")]).unwrap();
        let (actual,partial)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap());
        assert!(partial.join_pairs);
        // A structural block rewrite may conservatively lose pins.
        assert_eq!(partial.executed_blocks+partial.reused_blocks,9);
        assert_eq!(db.revision().unwrap(),fourth.revision);
    }

    #[test]
    fn incremental_join_aggregates_groups_projection_and_fallback_match_native(){
        let t=Temp::new();let mut l=UnifiedLimits::default();
        l.sql.max_factor_rows=50_000_000;
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let last=crate::query::BLOCK_ROWS;
        let a=(0..=last).map(|i|{
            let x=if i%17==0{"NULL".to_owned()}else{format!("{}",i as i64-1000)};
            let g=if i%11==0{"NULL".to_owned()}else{format!("{}",i%5)};
            format!("({i},{x},{g})")
        }).collect::<Vec<_>>().join(",");
        let b=(0..=last).map(|i|{
            let y=if i%13==0{"NULL".to_owned()}else{i.to_string()};
            format!("({i},{y})")
        }).collect::<Vec<_>>().join(",");
        let a=format!("INSERT INTO a VALUES {a}");let b=format!("INSERT INTO b VALUES {b}");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(id BIGINT, x BIGINT, g BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(id BIGINT, y BIGINT)"),
            UnifiedCommand::Sql(&a),UnifiedCommand::Sql(&b)
        ]).unwrap();
        let queries=[
            "SELECT COUNT(*),COUNT(a.x),SUM(a.x),MIN(b.y),MAX(b.y),AVG(a.x) FROM a JOIN b ON a.id=b.id",
            "SELECT a.g,COUNT(*),SUM(b.y),AVG(a.x) FROM a JOIN b ON a.id=b.id GROUP BY a.g ORDER BY a.g NULLS FIRST",
            "SELECT a.id,a.x,b.y FROM a JOIN b ON a.id=b.id ORDER BY a.id DESC,a.x,b.y LIMIT 15 OFFSET 3",
            "SELECT COUNT(*),SUM(a.x),AVG(b.y) FROM a JOIN b ON a.id=b.id WHERE a.id < 0",
        ];
        for sql in queries{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");assert!(stats.incremental&&stats.join_pairs,"{sql}");
            assert_eq!(stats.executed_blocks,4);
            let (actual,warm)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected);assert_eq!(warm.reused_blocks,4);
        }
        let update=format!("UPDATE b SET y = -1 WHERE id = {last}");
        let second=db.execute(first.revision,&[UnifiedCommand::Sql(&update)]).unwrap();
        for sql in queries{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");
            assert!(stats.incremental&&stats.join_pairs);
            assert!(stats.reused_blocks>=2);
        }
        for sql in [
            "SELECT AVG(a.x) FROM a LEFT JOIN b ON a.id=b.id WHERE a.id >= 0",
            "SELECT COUNT(*) FROM a JOIN a aa ON a.id=aa.id",
            "SELECT a.id,b.y FROM a JOIN b ON a.id=b.id ORDER BY a.id LIMIT 2",
        ]{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");assert!(!stats.incremental);
        }
        assert_eq!(db.revision().unwrap(),second.revision);
    }

    #[test]
    fn incremental_join_composite_keys_nulls_and_capture_refresh_are_exact(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let sql="SELECT COUNT(*),SUM(a.x),AVG(a.x) FROM a JOIN b ON a.k=b.k AND a.q=b.q";
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(k BIGINT,q BIGINT,x BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(k BIGINT,q BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO a VALUES (1,1,7),(1,1,NULL),(1,2,-3),(NULL,1,9),(1,NULL,12)"),
            UnifiedCommand::Sql("INSERT INTO b VALUES (1,1),(1,1),(1,2),(NULL,1),(1,NULL)"),
            UnifiedCommand::CaptureSql{sql,branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let UnifiedReply::Knowledge(receipt)=&first.replies[4]else{panic!("capture reply")};
        assert!(receipt.contains(r#""join_pairs":true"#));
        let (baseline,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(baseline,db.read_sql().unwrap().execute(sql).unwrap());
        assert_eq!(stats.reused_blocks,1);
        let source=db.audit_sql_freshness(CommitId(1),10).unwrap().observations[0].source.clone();
        let request=format!(r#"{{"branch":"main","expected":"1","sql":"{sql}","source":{{"key":{{"kind":"source","name":"{}"}},"digest":"{}"}},"targets":[]}}"#,source.key.name,hex(&source.digest));
        assert!(db.execute(first.revision,&[
            UnifiedCommand::Sql("DELETE FROM b WHERE k = 1"),
            UnifiedCommand::RefreshSql(&request),
            UnifiedCommand::Sql("INSERT INTO absent VALUES (1)")
        ]).is_err());
        let (after,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(after,baseline);assert_eq!(stats.reused_blocks,1);
        let second=db.execute(first.revision,&[
            UnifiedCommand::Sql("DELETE FROM b WHERE k = 1"),
            UnifiedCommand::RefreshSql(&request)
        ]).unwrap();
        let UnifiedReply::Knowledge(receipt)=&second.replies[1]else{panic!("refresh reply")};
        assert!(receipt.contains(r#""result_matches":false"#));
        assert!(receipt.contains(r#""join_pairs":true"#));
        let check=db.recheck_sql_observation(CommitId(1),&source,sql).unwrap();
        assert!(!check.result_matches);assert!(check.result_stats.join_pairs);
        let expected=db.read_sql().unwrap().execute(sql).unwrap();
        assert_eq!(db.query_sql(sql).unwrap(),expected);
    }


    #[test]
    fn incremental_join_append_keeps_old_pair_identity_after_stride_change(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let n=crate::query::BLOCK_ROWS;
        let a=(0..=n).map(|i|format!("({i})")).collect::<Vec<_>>().join(",");
        let b=(0..n).map(|i|format!("({i})")).collect::<Vec<_>>().join(",");
        let a=format!("INSERT INTO a VALUES {a}");let b=format!("INSERT INTO b VALUES {b}");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(k BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(k BIGINT)"),
            UnifiedCommand::Sql(&a),UnifiedCommand::Sql(&b)
        ]).unwrap();
        let sql="SELECT COUNT(*) FROM a JOIN b ON a.k=b.k";
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap());
        assert_eq!(stats.executed_blocks,2);
        let insert=format!("INSERT INTO b VALUES ({n})");
        db.execute(first.revision,&[UnifiedCommand::Sql(&insert)]).unwrap();
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap());
        assert!(stats.join_pairs);
        assert_eq!(stats.reused_blocks,2);assert_eq!(stats.executed_blocks,2);
    }


    #[test]
    fn partitioned_joins_reuse_only_unchanged_complete_key_buckets(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let a=(0..64).map(|k|format!("({k},{k})")).collect::<Vec<_>>().join(",");
        let b=(0..32).flat_map(|k|[format!("({k},1)"),format!("({k},2)")])
            .collect::<Vec<_>>().join(",");
        let a=format!("INSERT INTO a VALUES {a},(7,NULL),(NULL,4)");
        let b=format!("INSERT INTO b VALUES {b},(NULL,9)");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(k BIGINT,x BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(k BIGINT,y BIGINT)"),
            UnifiedCommand::Sql(&a),UnifiedCommand::Sql(&b)
        ]).unwrap();
        let queries=[
            "SELECT COUNT(*),COUNT(b.y),SUM(a.x),AVG(a.x) FROM a LEFT JOIN b ON a.k=b.k",
            "SELECT COUNT(*),SUM(b.y) FROM a RIGHT JOIN b ON a.k=b.k",
            "SELECT COUNT(*),COUNT(a.x),COUNT(b.y),SUM(b.y) FROM a FULL JOIN b ON a.k=b.k",
            "SELECT COUNT(*),SUM(a.x) FROM a SEMI JOIN b ON a.k=b.k",
            "SELECT COUNT(*),SUM(a.x) FROM a ANTI JOIN b ON a.k=b.k",
            "SELECT a.k,a.x,b.y FROM a FULL JOIN b ON a.k=b.k ORDER BY a.k,a.x,b.y LIMIT 15 OFFSET 3",
            "SELECT a.k,COUNT(*),SUM(b.y) FROM a LEFT JOIN b ON a.k=b.k GROUP BY a.k ORDER BY a.k",
            "SELECT COUNT(*) FROM a LEFT JOIN b ON a.k=b.k WHERE b.y IS NULL",
        ];
        let mut units=Vec::new();
        for sql in queries{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,cold)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");
            assert!(cold.incremental&&cold.join_partitions&&!cold.join_pairs,"{sql}");
            assert!(cold.executed_blocks>1&&cold.executed_blocks<=16);
            units.push(cold.executed_blocks);
            let (actual,warm)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected);assert_eq!(warm.reused_blocks,cold.executed_blocks);
            assert_eq!(warm.executed_blocks,0);
        }
        // Removing the final matching right row turns all left rows
        // with key 7 into unmatched/anti rows, exactly once.
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("DELETE FROM b WHERE k = 7")]).unwrap();
        drop(db);
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        for (sql,units) in queries.into_iter().zip(&units){
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");
            assert!(stats.join_partitions);
            assert_eq!(stats.executed_blocks,1,"{sql}");assert_eq!(stats.reused_blocks,*units-1,"{sql}");
        }
        let third=db.execute(second.revision,&[UnifiedCommand::Sql("INSERT INTO b VALUES (7,3)")]).unwrap();
        for sql in queries{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");assert_eq!(stats.executed_blocks,1,"{sql}");
        }
        assert_eq!(db.revision().unwrap(),third.revision);
    }

    #[test]
    fn partitioned_joins_composite_keys_nulls_duplicates_and_empty_inputs_match_native(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(k BIGINT,q BIGINT,x BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(k BIGINT,q BIGINT,y BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO a VALUES (1,1,7),(1,1,8),(1,2,-3),(NULL,1,9),(1,NULL,12)"),
            UnifiedCommand::Sql("INSERT INTO b VALUES (1,1,2),(1,1,3),(1,2,NULL),(NULL,1,4),(1,NULL,5),(9,9,6)")
        ]).unwrap();
        let queries=[
            "SELECT COUNT(*),COUNT(b.y),SUM(a.x),AVG(b.y) FROM a FULL JOIN b ON a.k=b.k AND a.q=b.q",
            "SELECT COUNT(*) FROM a SEMI JOIN b ON a.k=b.k AND a.q=b.q",
            "SELECT COUNT(*) FROM a ANTI JOIN b ON a.k=b.k AND a.q=b.q",
            "SELECT a.k,a.q,a.x,b.y FROM a FULL JOIN b ON a.k=b.k AND a.q=b.q ORDER BY a.k,a.q,a.x,b.y",
        ];
        for sql in queries{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");assert!(stats.join_partitions,"{sql}");
        }
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("DELETE FROM b")]).unwrap();
        for sql in queries{
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap(),"{sql}");
            assert!(stats.join_partitions,"{sql}");
        }
        db.execute(second.revision,&[UnifiedCommand::Sql("DELETE FROM a")]).unwrap();
        for sql in queries{
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap(),"{sql}");
            assert!(stats.join_partitions,"{sql}");
            assert_eq!(stats.executed_blocks,0);
        }
    }

    #[test]
    fn partitioned_join_refresh_rollback_and_persistent_cache_are_exact(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let sql="SELECT COUNT(*) FROM a ANTI JOIN b ON a.k=b.k";
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(k BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(k BIGINT)"),
            UnifiedCommand::Sql("INSERT INTO a VALUES (1),(1),(2),(NULL)"),
            UnifiedCommand::Sql("INSERT INTO b VALUES (1),(1)"),
            UnifiedCommand::CaptureSql{sql,branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let UnifiedReply::Knowledge(receipt)=&first.replies[4]else{panic!("capture reply")};
        assert!(receipt.contains(r#""join_partitions":true"#));
        let baseline=db.query_sql(sql).unwrap();
        let source=db.audit_sql_freshness(CommitId(1),10).unwrap().observations[0].source.clone();
        let request=format!(r#"{{"branch":"main","expected":"1","sql":"{sql}","source":{{"key":{{"kind":"source","name":"{}"}},"digest":"{}"}},"targets":[]}}"#,source.key.name,hex(&source.digest));
        let file=fs::read(t.0.join("result.memo")).unwrap();
        assert!(db.execute(first.revision,&[
            UnifiedCommand::Sql("DELETE FROM b WHERE k = 1"),
            UnifiedCommand::RefreshSql(&request),
            UnifiedCommand::Sql("INSERT INTO absent VALUES (1)")
        ]).is_err());
        assert_eq!(fs::read(t.0.join("result.memo")).unwrap(),file);
        assert_eq!(db.query_sql(sql).unwrap(),baseline);
        let second=db.execute(first.revision,&[
            UnifiedCommand::Sql("DELETE FROM b WHERE k = 1"),
            UnifiedCommand::RefreshSql(&request)
        ]).unwrap();
        let UnifiedReply::Knowledge(receipt)=&second.replies[1]else{panic!("refresh reply")};
        assert!(receipt.contains(r#""join_partitions":true"#));
        assert!(receipt.contains(r#""result_matches":false"#));
        drop(db);
        let db=UnifiedDatabase::open(&t.0,l).unwrap();
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap());
        assert_eq!(stats.executed_blocks,0);
        let check=db.recheck_sql_observation(CommitId(1),&source,sql).unwrap();
        assert!(!check.result_matches&&check.result_stats.join_partitions);
    }


    #[test]
    fn multiway_key_partitions_reuse_unchanged_contractions_across_restart(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let rows=(0..48).map(|k|format!("({k},{})",if k%7==0{"NULL".to_owned()}else{k.to_string()}))
            .collect::<Vec<_>>().join(",");
        let a=format!("INSERT INTO a VALUES {rows}");
        let b=format!("INSERT INTO b VALUES {rows}");
        let c=format!("INSERT INTO c VALUES {rows}");
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(k BIGINT,x BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(k BIGINT,x BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE c(k BIGINT,x BIGINT)"),
            UnifiedCommand::Sql(&a),UnifiedCommand::Sql(&b),UnifiedCommand::Sql(&c),
            UnifiedCommand::Sql("INSERT INTO a VALUES (7,3),(7,NULL),(NULL,1)"),
            UnifiedCommand::Sql("INSERT INTO b VALUES (7,2),(NULL,4)"),
            UnifiedCommand::Sql("INSERT INTO c VALUES (NULL,9)")
        ]).unwrap();
        let queries=[
            "SELECT COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k",
            "SELECT COUNT(*),COUNT(a.x),SUM(b.x),AVG(c.x) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k",
            "SELECT a.k,COUNT(*),SUM(b.x),AVG(c.x) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k GROUP BY a.k ORDER BY a.k",
            "SELECT a.k,a.x,b.x,c.x FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k ORDER BY 1,2,3,4 LIMIT 20 OFFSET 3",
        ];
        let mut counts=Vec::new();
        for sql in queries{
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,cold)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");
            assert!(cold.incremental&&cold.join_partitions&&!cold.join_pairs,"{sql}");
            assert_eq!(cold.join_arity,3);
            assert!(cold.executed_blocks>1&&cold.executed_blocks<=16);
            counts.push(cold.executed_blocks);
            let (actual,warm)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected);
            assert_eq!(warm.reused_blocks,cold.executed_blocks);
        }
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("DELETE FROM b WHERE k = 7")]).unwrap();
        drop(db);
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        assert_eq!(db.revision().unwrap(),second.revision);
        for (sql,units) in queries.into_iter().zip(&counts){
            let expected=db.read_sql().unwrap().execute(sql).unwrap();
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,expected,"{sql}");
            assert!(stats.join_partitions);assert_eq!(stats.join_arity,3);
            assert_eq!(stats.executed_blocks,1,"{sql}");
            assert_eq!(stats.reused_blocks,*units-1,"{sql}");
        }
        let third=db.execute(second.revision,&[UnifiedCommand::Sql("DELETE FROM c")]).unwrap();
        for sql in queries{
            let (actual,stats)=db.query_incremental_sql(sql).unwrap();
            assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap(),"{sql}");
            assert_eq!(stats.join_arity,3);assert_eq!(stats.executed_blocks,0);
        }
        assert_eq!(db.revision().unwrap(),third.revision);
    }

    #[test]
    fn multiway_chain_without_universal_key_uses_bounded_block_tuples(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let n=crate::query::BLOCK_ROWS;
        let a=(0..=n).map(|i|format!("({i})")).collect::<Vec<_>>().join(",");
        let b=(0..=n).map(|i|format!("({i},{})",i%2)).collect::<Vec<_>>().join(",");
        let a=format!("INSERT INTO a VALUES {a}");let b=format!("INSERT INTO b VALUES {b}");
        let sql="SELECT COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.q=c.q";
        let first=db.execute(db.revision().unwrap(),&[
            UnifiedCommand::Sql("CREATE TABLE a(k BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE b(k BIGINT,q BIGINT)"),
            UnifiedCommand::Sql("CREATE TABLE c(q BIGINT)"),
            UnifiedCommand::Sql(&a),UnifiedCommand::Sql(&b),
            UnifiedCommand::Sql("INSERT INTO c VALUES (0),(1),(1)"),
            UnifiedCommand::CaptureSql{sql,branch:"main",expected:CommitId(0)}
        ]).unwrap();
        let UnifiedReply::Knowledge(receipt)=&first.replies[6]else{panic!("capture reply")};
        assert!(receipt.contains(r#""join_arity":"3""#));
        assert!(receipt.contains(r#""join_pairs":true"#));
        let (baseline,warm)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(baseline,db.read_sql().unwrap().execute(sql).unwrap());
        assert_eq!(warm.reused_blocks,4);
        let source=db.audit_sql_freshness(CommitId(1),10).unwrap().observations[0].source.clone();
        let request=format!(r#"{{"branch":"main","expected":"1","sql":"{sql}","source":{{"key":{{"kind":"source","name":"{}"}},"digest":"{}"}},"targets":[]}}"#,source.key.name,hex(&source.digest));
        let update=format!("UPDATE b SET q = NULL WHERE k = {n}");
        assert!(db.execute(first.revision,&[
            UnifiedCommand::Sql(&update),UnifiedCommand::RefreshSql(&request),
            UnifiedCommand::Sql("INSERT INTO missing VALUES (1)")
        ]).is_err());
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,baseline);assert_eq!(stats.reused_blocks,4);
        let second=db.execute(first.revision,&[UnifiedCommand::Sql(&update)]).unwrap();
        drop(db);
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap());
        assert_eq!(stats.join_arity,3);assert!(stats.join_pairs&&!stats.join_partitions);
        assert_eq!(stats.executed_blocks,2);assert_eq!(stats.reused_blocks,2);
        let third=db.execute(second.revision,&[UnifiedCommand::RefreshSql(&request)]).unwrap();
        let UnifiedReply::Knowledge(reply)=&third.replies[0]else{panic!("refresh reply")};
        assert!(reply.contains(r#""result_matches":false"#));
        assert!(reply.contains(r#""executed_blocks":"0""#));
        let check=db.recheck_sql_observation(CommitId(1),&source,sql).unwrap();
        assert!(!check.result_matches);assert_eq!(check.result_stats.join_arity,3);
    }

    #[test]
    fn multiway_composite_cycles_and_non_inner_fallback_match_native(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let mut commands=Vec::new();
        for sql in [
            "CREATE TABLE a(k BIGINT,q BIGINT,x BIGINT)",
            "CREATE TABLE b(k BIGINT,q BIGINT,x BIGINT)",
            "CREATE TABLE c(k BIGINT,q BIGINT,x BIGINT)",
            "CREATE TABLE d(k BIGINT,q BIGINT,x BIGINT)",
            "INSERT INTO a VALUES (1,1,7),(1,2,3),(NULL,1,9),(1,NULL,12)",
            "INSERT INTO b VALUES (1,1,2),(1,1,3),(1,2,NULL),(NULL,1,4)",
            "INSERT INTO c VALUES (1,1,3),(1,2,5),(1,NULL,6)",
            "INSERT INTO d VALUES (1,1,4),(1,2,7),(NULL,1,9)"
        ]{commands.push(UnifiedCommand::Sql(sql));}
        let first=db.execute(db.revision().unwrap(),&commands).unwrap();
        let sql="SELECT COUNT(*),SUM(a.x),AVG(b.x) FROM a JOIN b ON a.k=b.k AND a.q=b.q JOIN c ON b.k=c.k AND b.q=c.q JOIN d ON c.k=d.k AND c.q=d.q AND d.k=a.k";
        let expected=db.read_sql().unwrap().execute(sql).unwrap();
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,expected);assert!(stats.join_partitions);assert_eq!(stats.join_arity,4);
        let second=db.execute(first.revision,&[UnifiedCommand::Sql("INSERT INTO d VALUES (1,1,9)")]).unwrap();
        let (actual,stats)=db.query_incremental_sql(sql).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(sql).unwrap());
        assert_eq!(stats.join_arity,4);assert_eq!(stats.executed_blocks,1);
        // Multiway outer chains remain on the existing native path.
        let fallback="SELECT COUNT(*) FROM a LEFT JOIN b ON a.k=b.k LEFT JOIN c ON b.k=c.k";
        let (actual,stats)=db.query_incremental_sql(fallback).unwrap();
        assert_eq!(actual,db.read_sql().unwrap().execute(fallback).unwrap());assert!(!stats.incremental);
        assert_eq!(db.revision().unwrap(),second.revision);
    }

}
