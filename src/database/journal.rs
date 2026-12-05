//! Single-owner durable SQL database on Unix.
//! Snapshot + append-only statement journal. The journal is written
//! before acknowledging a mutation and before any data checkpoint.
//! The private in-memory catalog is inaccessible after a log I/O error.
use super::{error,Database,DatabaseError,Limits,ResultSet};
use super::storage::{self,SnapshotMeta,OFFSET,hash,invalid};
use crate::sql::{self,Statement};
use std::fs::{File,OpenOptions};
use std::io::{self,Read,Write,Seek,SeekFrom};
use std::path::{Path,PathBuf};
use std::collections::BTreeSet;
use super::storage::mvcc_wal;

const MAGIC:&[u8;8]=b"RDWAL001";
const HEADER:u64=40;
const FRAME_HEADER:u64=16;
const FRAME_OVERHEAD:u64=24;
const MAX_RECORD:usize=1_048_576;
// NUL cannot begin any valid legacy SQL journal record.
const BATCH_MAGIC:&[u8;7]=b"\0RDTX01";
const MAX_JOURNAL:u64=256*1024*1024;
// A large transaction uses a durable no-op watermark before atomic
// checkpoint publication. An interrupted, unacknowledged fence is safe.
const MVCC_FENCE:&[u8;8]=b"\0RDMVCF1";

fn journal_path(path:&Path)->PathBuf {
    let mut name=path.as_os_str().to_os_string();name.push(".wal");PathBuf::from(name)
}
// Query INSERTs are lowered to literal VALUES before admission. This
// is a bounded writer: no expanded query result can create an oversized
// journal string or bypass the existing SQL replay grammar.
struct JournalSql(String);
impl std::fmt::Write for JournalSql{
    fn write_str(&mut self,s:&str)->std::fmt::Result{
        if s.len()>MAX_RECORD.saturating_sub(self.0.len()){return Err(std::fmt::Error);}
        self.0.push_str(s);Ok(())
    }
}
fn materialized_insert(stmt:&Statement)->Result<String,DatabaseError>{
    use std::fmt::Write;
    let Statement::Insert(name,columns,rows,conflict)=stmt else{return Err(error("expected materialized INSERT"));};
    let name=sql::object_sql(name);
    let mut out=JournalSql(String::new());
    let result=(||->std::fmt::Result{
        if matches!(conflict,sql::ConflictAction::Replace){write!(&mut out,"INSERT OR REPLACE INTO {name}")?;}
        else{write!(&mut out,"INSERT INTO {name}")?;}
        if let Some(columns)=columns{
            out.write_char('(')?;
            for (i,c) in columns.iter().enumerate(){if i>0{out.write_char(',')?;}out.write_str(&sql::delimited_identifier(c))?;}
            out.write_char(')')?;
        }
        out.write_str(" VALUES ")?;
        for (i,row) in rows.iter().enumerate(){
            if i>0{out.write_char(',')?;}
            out.write_char('(')?;
            for (j,value) in row.iter().enumerate(){
                if j>0{out.write_char(',')?;}
                match value{
                    sql::InsertCell::Default=>out.write_str("DEFAULT")?,
                    sql::InsertCell::Value(None)=>out.write_str("NULL")?,
                    sql::InsertCell::Value(Some(sql::Input::Number(n)))=>write!(&mut out,"{n}")?,
                    sql::InsertCell::Value(Some(sql::Input::Real(n)))=>write!(&mut out,"{n}")?,
                    sql::InsertCell::Value(Some(sql::Input::Structured(p)))=>out.write_str(&p.sql_literal())?,
                    sql::InsertCell::Value(Some(sql::Input::Text(s)))=>{
                        out.write_char('\'')?;
                        for part in s.split_inclusive('\''){
                            out.write_str(part)?;
                            if part.ends_with('\''){out.write_char('\'')?;}
                        }
                        out.write_char('\'')?;
                    }
                }
            }
            out.write_char(')')?;
        }
        let target=match conflict{
            sql::ConflictAction::Ignore(target)|sql::ConflictAction::Update(target,..)=>Some(target),
            _=>None,
        };
        if let Some(target)=target{
            out.write_str(" ON CONFLICT")?;
            if let Some(columns)=target{
                out.write_char('(')?;
                // The parser captured a complete canonical scalar
                // expression, with quoted identifiers and literals.
                for (i,c) in columns.iter().enumerate(){if i>0{out.write_char(',')?;}out.write_str(c)?;}
                out.write_char(')')?;
            }
            match conflict{
                sql::ConflictAction::Ignore(_)=>out.write_str(" DO NOTHING")?,
                sql::ConflictAction::Update(_,assignments,guard)=>{
                    out.write_str(" DO UPDATE SET ")?;
                    for (i,(name,value)) in assignments.iter().enumerate(){
                        if i>0{out.write_char(',')?;}
                        write!(&mut out,"{}=",sql::delimited_identifier(name))?;
                        match value{
                            sql::UpsertValue::Excluded(name)=>write!(&mut out,"EXCLUDED.{}",sql::delimited_identifier(name))?,
                            sql::UpsertValue::Default=>out.write_str("DEFAULT")?,
                            sql::UpsertValue::Expression(source)=>out.write_str(source)?,
                            sql::UpsertValue::Literal(None)=>out.write_str("NULL")?,
                            sql::UpsertValue::Literal(Some(sql::Input::Number(n)))=>write!(&mut out,"{n}")?,
                            sql::UpsertValue::Literal(Some(sql::Input::Real(n)))=>write!(&mut out,"{n}")?,
                            sql::UpsertValue::Literal(Some(sql::Input::Structured(p)))=>out.write_str(&p.sql_literal())?,
                            sql::UpsertValue::Literal(Some(sql::Input::Text(s)))=>{
                                out.write_char('\'')?;
                                for part in s.split_inclusive('\''){
                                    out.write_str(part)?;
                                    if part.ends_with('\''){out.write_char('\'')?;}
                                }
                                out.write_char('\'')?;
                            }
                        }
                    }
                    if let Some(source)=guard{out.write_str(" WHERE ")?;out.write_str(source)?;}
                }
                _=>return Err(std::fmt::Error),
            }
        }
        Ok(())
    })();
    result.map_err(|_|invalid("materialized INSERT exceeds journal record limit"))?;
    Ok(out.0)
}
fn materialized_create(stmt:&Statement)->Result<String,DatabaseError>{
    use std::fmt::Write;
    let Statement::Create(name,columns,checks,keys,foreign)=stmt else{return Err(error("expected materialized CREATE"));};
    if !checks.is_empty()||!keys.is_empty()||!foreign.is_empty(){return Err(error("CTAS must not copy constraints"));}
    let mut out=JournalSql(String::new());
    let result=(||->std::fmt::Result{
        write!(&mut out,"CREATE TABLE {} (",sql::object_sql(name))?;
        for (i,(name,ty,default,required)) in columns.iter().enumerate(){
            // CTAS deliberately copies only names and types.
            if default.is_some()||*required{return Err(std::fmt::Error);}
            if i!=0{out.write_char(',')?;}
            let name=sql::delimited_identifier(name);
            if ty.is_nested()||ty.is_map(){
                write!(&mut out,"{name} {}",crate::nested::catalog_sql_type(*ty).map_err(|_|std::fmt::Error)?)?;
            }else if let super::LogicalType::Decimal(d)=ty{
                write!(&mut out,"{name} DECIMAL({},{})",d.width(),d.scale())?;
            }else if let crate::types::LogicalType::DecimalList(d)=ty{write!(&mut out,"{name} DECIMAL({},{})[]",d.width(),d.scale())?;
            }else if let crate::types::LogicalType::DecimalArray(d,n)=ty{write!(&mut out,"{name} DECIMAL({},{})[{n}]",d.width(),d.scale())?;
            }else if let crate::types::LogicalType::FloatArray(n)=ty{write!(&mut out,"{name} FLOAT[{n}]")?;
            }else if let crate::types::LogicalType::DoubleArray(n)=ty{write!(&mut out,"{name} DOUBLE[{n}]")?;
            }else if let crate::types::LogicalType::BoolArray(n)=ty{write!(&mut out,"{name} BOOLEAN[{n}]")?;
            }else if let crate::types::LogicalType::TextArray(n)=ty{write!(&mut out,"{name} VARCHAR[{n}]")?;
            }else if let crate::types::LogicalType::UBigIntArray(n)=ty{write!(&mut out,"{name} UBIGINT[{n}]")?;
            }else if let crate::types::LogicalType::BigIntArray(n)=ty{write!(&mut out,"{name} BIGINT[{n}]")?;
            }else if let Some(spelling)=match ty{crate::types::LogicalType::TimestampS=>Some("TIMESTAMP_S"),crate::types::LogicalType::TimestampMs=>Some("TIMESTAMP_MS"),crate::types::LogicalType::TimestampNs=>Some("TIMESTAMP_NS"),crate::types::LogicalType::TimestampTz=>Some("TIMESTAMPTZ"),crate::types::LogicalType::TimeTz=>Some("TIMETZ"),crate::types::LogicalType::BigIntList=>Some("BIGINT[]"),crate::types::LogicalType::UBigIntList=>Some("UBIGINT[]"),crate::types::LogicalType::TextList=>Some("VARCHAR[]"),crate::types::LogicalType::BoolList=>Some("BOOLEAN[]"),crate::types::LogicalType::FloatList=>Some("FLOAT[]"),crate::types::LogicalType::DoubleList=>Some("DOUBLE[]"),_=>None}{write!(&mut out,"{name} {spelling}")?;}else{write!(&mut out,"{name} {ty:?}")?;}
        }
        out.write_char(')')
    })();
    result.map_err(|_|invalid("materialized CREATE exceeds journal record limit"))?;
    Ok(out.0)
}
fn mutation(s:&Statement)->bool {
    match s{
        Statement::Returning(inner,_)|Statement::ConditionalDdl(inner)=>mutation(inner),
        Statement::Merge(_,spec)=>matches!(&spec.source,sql::MergeSource::Table(_)),
        _=>matches!(s,Statement::Create(..)|Statement::Drop(..)|Statement::CreateType(..)|Statement::DropType(..)|Statement::CreateSchema(..)|Statement::DropSchema(..)|Statement::CreateIndex(..)|Statement::DropIndex(..)|Statement::Insert(..)|Statement::Update(..)|Statement::Delete(..)|Statement::Alter(..)),
    }
}
fn u64_at(bytes:&[u8])->u64 {
    u64::from_le_bytes(bytes.try_into().expect("fixed u64 field"))
}
fn u32_at(bytes:&[u8])->u32 {
    u32::from_le_bytes(bytes.try_into().expect("fixed u32 field"))
}
fn checksum(header:&[u8],payload:&[u8])->u64 {hash(hash(OFFSET,header),payload)}
fn header(meta:SnapshotMeta)->[u8;40] {
    let mut h=[0;40];h[..8].copy_from_slice(MAGIC);
    h[8..24].copy_from_slice(&meta.id);
    h[24..32].copy_from_slice(&meta.sequence.to_le_bytes());
    let digest=hash(OFFSET,&h[..32]);
    h[32..].copy_from_slice(&digest.to_le_bytes());h
}
fn publish_journal(path:&Path,meta:SnapshotMeta)->Result<(),DatabaseError> {
    storage::atomic_write(path,|mut f|{f.write_all(&header(meta))?;Ok(())})
}
fn open_log(path:&Path)->io::Result<File> {
    let f=OpenOptions::new().read(true).write(true).open(path)?;
    if !f.metadata()?.is_file(){return Err(invalid("journal must be a regular file"));}
    Ok(f)
}
fn new_identity()->io::Result<[u8;16]> {
    let mut id=[0;16];File::open("/dev/urandom")?.read_exact(&mut id)?;Ok(id)
}

/// Decode a single legacy SQL mutation or a complete transaction frame.
/// Validate member frame lengths first; parse in replay order because
/// CREATE TYPE may introduce aliases used by subsequent members.
fn decode_mutation(db:&Database,bytes:&[u8])->Result<Statement,DatabaseError>{
    let text=std::str::from_utf8(bytes).map_err(|_|invalid("journal statement UTF-8"))?;
    let stmt=sql::parse_with_types(text,&db.type_aliases).map_err(|_|invalid("journal statement cannot be parsed"))?;
    if !mutation(&stmt){return Err(invalid("non-mutation journal record").into());}
    // Projection and its client result budget are not durable state.
    Ok(match stmt{Statement::Returning(inner,_)=>*inner,stmt=>stmt})
}
fn replay(db:&mut Database,bytes:&[u8])->Result<(),DatabaseError>{
    if let Some(mut rest)=bytes.strip_prefix(BATCH_MAGIC){
        let mut statements=Vec::new();
        while !rest.is_empty(){
            if rest.len()<4{return Err(invalid("truncated transaction member length").into());}
            let n=u32_at(&rest[..4]) as usize;
            rest=&rest[4..];
            if n==0 || n>rest.len(){return Err(invalid("invalid transaction member length").into());}
            statements.push(&rest[..n]);
            rest=&rest[n..];
        }
        if statements.is_empty(){return Err(invalid("empty transaction frame").into());}
        // Recovery is private until the entire log has validated. If
        // a member fails, open fails and the partial catalog is dropped.
        db.begin()?;
        let applied=(||->Result<(),DatabaseError>{
            for member in statements{let stmt=decode_mutation(db,member)?;db.execute_statement(stmt)?;}
            db.commit()
        })();
        if applied.is_err()&&db.in_transaction(){db.rollback()?;}
        applied?;
    }else{let stmt=decode_mutation(db,bytes)?;db.execute_statement(stmt)?;}
    Ok(())
}

/// Validate the complete published header and all complete frames.
/// An incomplete final frame is an interrupted append; truncate only
/// after all prior records have been validated/replayed successfully.
/// A complete invalid frame, identity mismatch or sequence gap is fatal.
// Capture the existing WAL replay body while applying a SQL mutation
// exactly once. Query-derived mutations use the full-checkpoint fallback
// rather than re-running a potentially volatile SELECT during recovery.
// The coordinator owns all staging and publication; this does not append
// to the standalone SQL WAL.
impl Database{
    pub(crate) fn execute_paired_mutation(&mut self,sql_text:&str)->Result<(usize,Option<Vec<u8>>),DatabaseError>{
        let stmt=sql::parse_with_types(sql_text,&self.type_aliases).map_err(DatabaseError::Sql)?;
        match &stmt{
            Statement::Begin|Statement::Commit|Statement::Rollback|Statement::Select(_)|Statement::Returning(..)=>
                return Err(error("mixed transaction requires SQL mutation without RETURNING")),
            _=>{}
        }
        let Some(stmt)=self.resolve_conditional_ddl(stmt)? else{return Ok((0,Some(Vec::new())));};
        // Only statements accepted by the standalone journal replay
        // decoder may become incremental segments. CTAS/INSERT SELECT
        // and oversized records are executed once and checkpointed.
        let record=if mutation(&stmt)&&sql_text.len()<=MAX_RECORD{
            Some(sql_text.as_bytes().to_vec())
        }else{None};
        let result=self.execute_statement(stmt)?;
        match result{
            ResultSet::Affected(n) if !self.in_transaction()=>Ok((n,record)),
            _=>Err(error("mixed transaction requires affected row count")),
        }
    }

    pub(crate) fn replay_paired_sql(&mut self,body:&[u8])->Result<(),DatabaseError>{
        if body.len()>MAX_RECORD||body.is_empty(){return Err(invalid("paired SQL record limit").into());}
        // No nested batch envelopes from untrusted or corrupted files.
        if body.starts_with(BATCH_MAGIC){return Err(invalid("unexpected paired SQL batch").into());}
        replay(self,body)
    }
}

fn recover(db:&mut Database,file:&mut File,meta:SnapshotMeta)->Result<(u64,u64),DatabaseError> {
    let size=file.metadata()?.len();
    if size<HEADER || size>MAX_JOURNAL{return Err(invalid("journal size").into());}
    let mut h=[0;40];file.read_exact(&mut h)?;
    if &h[..8]!=MAGIC || h[8..24]!=meta.id[..] ||
        u64_at(&h[32..])!=hash(OFFSET,&h[..32])
    {return Err(invalid("journal header or database identity mismatch").into());}
    let mut last=u64_at(&h[24..32]);
    if last>meta.sequence{return Err(invalid("journal starts after snapshot").into());}
    let mut offset=HEADER;
    while offset<size {
        let remaining=size-offset;
        if remaining<FRAME_HEADER {break;}
        let mut h=[0;16];file.read_exact(&mut h)?;
        let length=u32_at(&h[..4]);
        if u32_at(&h[4..8])!=!length || length==0 || length as usize>mvcc_wal::MAX_RECORD {
            return Err(invalid("invalid journal frame header").into());
        }
        let sequence=u64_at(&h[8..16]);
        if last.checked_add(1)!=Some(sequence) {
            return Err(invalid("journal sequence gap").into());
        }
        let frame=FRAME_OVERHEAD+u64::from(length);
        if frame>remaining {break;}
        let mut bytes=vec![0;length as usize];
        file.read_exact(&mut bytes)?;
        let mut digest=[0;8];file.read_exact(&mut digest)?;
        if u64::from_le_bytes(digest)!=checksum(&h,&bytes) {
            return Err(invalid("journal checksum mismatch").into());
        }
        let physical=mvcc_wal::is_record(&bytes);
        if !physical&&bytes.len()>MAX_RECORD{return Err(invalid("legacy journal record limit").into());}
        if sequence>meta.sequence{
            if physical{mvcc_wal::apply(db,&bytes)?;}
            else if bytes.as_slice()!=MVCC_FENCE{replay(db,&bytes)?;}
        }
        last=sequence;offset+=frame;
    }
    if last<meta.sequence {
        return Err(invalid("journal ends before snapshot sequence").into());
    }
    if offset<size {
        file.set_len(offset)?;
        file.sync_all()?;
    }
    file.seek(SeekFrom::Start(offset))?;
    Ok((last,offset))
}

/// The native durable owner holds an OS-exclusive sidecar lock for
/// recovery, all writes and checkpoint publication. Concurrent SQL
/// sessions share this owner through MvccDatabase.
// The first successful query-derived MERGE promotes the entire
// transaction. Discard its SQL transcript, not its staged changes.
// The original BEGIN backup remains the physical WAL base.
enum PendingTransaction{
    Sql(Vec<u8>),
    Physical,
}
pub struct DurableDatabase {
    db:Database,
    path:PathBuf,
    log:File,
    meta:SnapshotMeta,
    bytes:u64,
    poisoned:bool,
    pending:Option<PendingTransaction>,
    _owner_lock:File,
}
impl DurableDatabase {
    // The shared SQL coordinator is the sole durable owner. It builds a
    // private candidate, then publishes using the existing atomic page
    // manifest and WAL-watermark protocol. Do not replay volatile SQL.
    pub(super) fn mvcc_committed(&self)->Result<&Database,DatabaseError>{
        self.healthy()?;
        if self.in_transaction(){return Err(error("durable transaction already active"));}
        Ok(&self.db)
    }
    pub(super) fn mvcc_sequence(&self)->Result<u64,DatabaseError>{
        self.mvcc_committed()?;Ok(self.meta.sequence)
    }
    pub(super) fn mvcc_publish(&mut self,candidate:Database,names:&BTreeSet<String>)->Result<(),DatabaseError>{
        self.mvcc_publish_limited(candidate,names,mvcc_wal::MAX_RECORD)
    }
    fn mvcc_publish_limited(&mut self,candidate:Database,names:&BTreeSet<String>,limit:usize)->Result<(),DatabaseError>{
        self.mvcc_committed()?;
        if candidate.in_transaction(){return Err(error("active candidate transaction"));}
        let mut record=mvcc_wal::encode(&self.db,&candidate,names,limit)?;
        let len=record.as_ref().map_or(MVCC_FENCE.len(),Vec::len);
        if self.bytes.saturating_add(FRAME_OVERHEAD+len as u64)>MAX_JOURNAL{
            // Rotate only the already committed state. Its reloaded
            // encoding is the new base for the next physical record.
            self.publish(false)?;
            record=mvcc_wal::encode(&self.db,&candidate,names,limit)?;
        }
        if let Some(record)=record{
            self.append_limited(&record,mvcc_wal::MAX_RECORD)?;
            // Acknowledgement follows the WAL fsync. No SQL reexecution
            // and no per-transaction snapshot/manifest rewrite.
            self.db=candidate;Ok(())
        }else{
            self.append(MVCC_FENCE)?;
            self.db=candidate;
            // Large bounded fallback: the watermark and atomic manifest
            // publication remain crash safe. A failed publication poisons
            // the owner; recovery decides the uncertain outcome.
            self.publish(false)
        }
    }

    /// Open/recover a native snapshot, or create a new empty database.
    /// Legacy standalone V1 snapshots are upgraded atomically first.
    /// Unix directory fsync is required for the durability protocol.
    pub fn open(path:impl AsRef<Path>,limits:Limits)->Result<Self,DatabaseError> {
        if !cfg!(unix){return Err(io::Error::new(io::ErrorKind::Unsupported,
            "durable journal currently requires Unix").into());}
        // Resolve existing aliases and relative paths before locking.
        // Never unlink the lock inode: dropping File releases the lock,
        // including on process exit or crash.
        let requested=path.as_ref();
        let path=match std::fs::canonicalize(requested){
            Ok(p)=>p,
            Err(e) if e.kind()==io::ErrorKind::NotFound=>{
                if std::fs::symlink_metadata(requested).is_ok(){return Err(e.into());}
                let parent=requested.parent().filter(|p|!p.as_os_str().is_empty())
                    .unwrap_or_else(||Path::new("."));
                let name=requested.file_name().ok_or_else(||invalid("invalid database filename"))?;
                std::fs::canonicalize(parent)?.join(name)
            }
            Err(e)=>return Err(e.into()),
        };
        let mut lock_path=path.as_os_str().to_os_string();lock_path.push(".lock");
        let owner_lock=OpenOptions::new().read(true).write(true).create(true).truncate(false)
            .open(PathBuf::from(lock_path))?;
        if !owner_lock.metadata()?.is_file(){return Err(invalid("database lock must be a regular file").into());}
        owner_lock.try_lock().map_err(|e|match e{
            std::fs::TryLockError::WouldBlock=>io::Error::new(io::ErrorKind::WouldBlock,"database already has a durable owner"),
            std::fs::TryLockError::Error(e)=>e,
        })?;
        let wal=journal_path(&path);
        let wal_exists=wal.try_exists()?;
        let (mut db,meta)=match storage::read_snapshot(&path,limits) {
            Ok((db,Some(meta)))=>(db,meta),
            Ok((db,None))=>{
                if wal_exists{return Err(invalid("journal next to legacy snapshot").into());}
                let meta=SnapshotMeta{id:new_identity()?,sequence:0};
                storage::write_snapshot(&db,&path,Some(meta))?;
                (db,meta)
            }
            Err(DatabaseError::Io(e)) if e.kind()==io::ErrorKind::NotFound && !wal_exists=>{
                // A missing companion page store is not a missing database.
                // Never overwrite an existing manifest or orphan page data.
                let mut pages=path.as_os_str().to_os_string();pages.push(".pages");
                let mut alternate=path.as_os_str().to_os_string();alternate.push(".pages.alt");
                if path.try_exists()? || PathBuf::from(pages).try_exists()? ||
                    PathBuf::from(alternate).try_exists()? {
                    return Err(e.into());
                }
                let db=Database::new(limits);
                let meta=SnapshotMeta{id:new_identity()?,sequence:0};
                storage::write_snapshot(&db,&path,Some(meta))?;
                (db,meta)
            }
            Err(e)=>return Err(e),
        };
        // At creation or after an explicit checkpoint the snapshot can
        // be newer than the log header. A missing WAL is accepted only
        // as a new sequence-zero database: never silently lose history
        // from an already journaled nonzero checkpoint.
        if !wal_exists {
            if meta.sequence!=0{return Err(invalid("missing journal for existing database").into());}
            publish_journal(&wal,meta)?;
        }
        let mut log=open_log(&wal)?;
        let (sequence,bytes)=recover(&mut db,&mut log,meta)?;
        Ok(Self{db,path,log,meta:SnapshotMeta{sequence,..meta},bytes,poisoned:false,pending:None,_owner_lock:owner_lock})
    }

    fn healthy(&self)->Result<(),DatabaseError> {
        if self.poisoned {
            Err(io::Error::other("journal state uncertain; close and reopen database").into())
        }else{Ok(())}
    }

    pub fn in_transaction(&self)->bool{self.pending.is_some()}
    pub fn column_types(&self,name:&str)->Option<&[super::LogicalType]>{self.db.column_types(name)}
    #[cfg(feature="arrow")]
    pub fn arrow_table(&self,schema:&str,table:&str)->Result<super::arrow::ArrowTableReader<'_>,DatabaseError>{
        self.healthy()?;self.db.arrow_table(schema,table)
    }
    #[cfg(feature="arrow")]
    pub fn query_arrow(&mut self,query:&str)->Result<super::arrow::RecordBatch,DatabaseError>{
        self.healthy()?;self.db.query_arrow(query)
    }
    /// Standalone durable imports are physical autocommit mutations.
    /// Use SqlConnection for Arrow imports inside explicit transactions.
    #[cfg(feature="arrow")]
    pub fn import_arrow<R:super::arrow::RecordBatchReader>(&mut self,schema:&str,table:&str,reader:R,mode:super::arrow::ImportMode)->Result<usize,DatabaseError>{
        let mut candidate=super::mvcc::snapshot(self.mvcc_committed()?)?;
        let n=candidate.import_arrow(schema,table,reader,mode)?;
        if n!=0||mode==super::arrow::ImportMode::Create{
            let name=sql::object_key(&schema.to_ascii_lowercase(),&table.to_ascii_lowercase());
            self.mvcc_publish(candidate,&BTreeSet::from([name]))?;
        }
        Ok(n)
    }

    /// Explicit transactions use a single framed commit record. Failed
    /// statements do not enter the batch; successful preceding members
    /// remain pending until COMMIT or ROLLBACK.
    pub fn execute(&mut self,sql_text:&str)->Result<ResultSet,DatabaseError> {
        self.healthy()?;
        let stmt=sql::parse_with_types(sql_text,&self.db.type_aliases).map_err(DatabaseError::Sql)?;
        let Some(stmt)=self.db.resolve_conditional_ddl(stmt)? else{return Ok(ResultSet::Affected(0));};
        // Once promoted, all subsequent statements operate on the
        // private catalog. In particular INSERT SELECT and CTAS need
        // neither a literal SQL expansion nor a legacy frame budget.
        if matches!(self.pending.as_ref(),Some(PendingTransaction::Physical))&&
            !matches!(&stmt,Statement::Begin|Statement::Commit|Statement::Rollback){
            return self.db.execute_statement(stmt);
        }
        let stmt=match stmt{
            Statement::CreateAs(name,source)=>return self.execute_ctas(name,source),
            other=>other,
        };
        let (stmt,returning)=match stmt{
            Statement::Returning(inner,items)=>(*inner,Some(items)),
            stmt=>(stmt,None),
        };
        // A derived MERGE source may be volatile. It must execute once.
        // A failed statement leaves the SQL batch intact; a successful
        // statement switches its whole transaction to physical commit.
        let stmt=match stmt{
            Statement::Merge(name,spec) if matches!(&spec.source,sql::MergeSource::Query(_))=>{
                if self.pending.is_some(){
                    let (result,trace,inserted)=self.db.execute_merge(name,spec,returning)?;
                    if !trace.selected.is_empty()||inserted!=0{
                        self.pending=Some(PendingTransaction::Physical);
                    }
                    return Ok(result);
                }
                let mut candidate=super::mvcc::snapshot(self.mvcc_committed()?)?;
                candidate.random_state=self.db.random_state.clone();
                let (result,trace,inserted)=candidate.execute_merge(name.clone(),spec,returning)?;
                if !trace.selected.is_empty()||inserted!=0{
                    self.mvcc_publish(candidate,&BTreeSet::from([name]))?;
                }
                return Ok(result);
            }
            other=>other,
        };
        // Persist the selected values, not the query: recovery never
        // re-runs a SELECT with potentially different row ordering.
        let materialized;
        let (stmt,sql_text)=match stmt{
            Statement::InsertSelect(name,columns,by_name,source,conflict)=>{
                let lowered=self.db.prepare_insert_select(name,columns,by_name,source,conflict)?;
                if matches!(&lowered,Statement::Insert(_,_,rows,_) if rows.is_empty()){
                    // Bind RETURNING even on an empty source; nothing
                    // needs to be journaled or serialized as VALUES.
                    return self.db.execute_with_returning(lowered,returning);
                }
                materialized=materialized_insert(&lowered)?;
                // Check token/statement limits before mutation. Replay
                // consumes exactly this already validated literal SQL.
                let stmt=sql::parse(&materialized).map_err(DatabaseError::Sql)?;
                (stmt,materialized.as_str())
            }
            stmt=>(stmt,sql_text),
        };
        let stmt=match returning{
            Some(items)=>Statement::Returning(Box::new(stmt),items),
            None=>stmt,
        };
        match stmt {
            Statement::Begin=>{
                self.db.begin()?;
                self.pending=Some(PendingTransaction::Sql(BATCH_MAGIC.to_vec()));
                return Ok(ResultSet::Affected(0));
            }
            Statement::Rollback=>{
                self.db.rollback()?;
                self.pending=None;
                return Ok(ResultSet::Affected(0));
            }
            Statement::Commit=>{
                self.db.validate_commit()?;
                let len=match self.pending.as_ref().ok_or_else(||error("no active transaction"))?{
                    PendingTransaction::Physical=>return self.commit_physical(mvcc_wal::MAX_RECORD),
                    PendingTransaction::Sql(batch)=>batch.len(),
                };
                if len>BATCH_MAGIC.len(){
                    // Admission failure leaves the transaction intact.
                    self.admit(len)?;
                    let Some(PendingTransaction::Sql(payload))=self.pending.take()else{unreachable!()};
                    self.append(&payload)?;
                }else{self.pending=None;}
                self.db.transaction.take();
                return Ok(ResultSet::Affected(0));
            }
            stmt=>{
                if !mutation(&stmt){return self.db.execute_statement(stmt);}
                let payload=sql_text.as_bytes();
                if let Some(PendingTransaction::Sql(batch))=&self.pending{
                    let len=batch.len().checked_add(4).and_then(|n|n.checked_add(payload.len()))
                        .ok_or_else(||invalid("transaction frame overflow"))?;
                    // Reserve the entire potential commit before any
                    // mutation, including remaining on-disk WAL space.
                    self.admit(len)?;
                    let result=self.db.execute_statement(stmt)?;
                    let Some(PendingTransaction::Sql(batch))=self.pending.as_mut()else{unreachable!()};
                    batch.extend_from_slice(&(payload.len() as u32).to_le_bytes());
                    batch.extend_from_slice(payload);
                    return Ok(result);
                }
                self.admit(payload.len())?;
                let result=self.db.execute_statement(stmt)?;
                self.append(payload)?;
                Ok(result)
            }
        }
    }

    // Publish the full promoted transaction in one physical record,
    // reusing the normal block/dictionary delta and large-frame fence
    // protocol. A failed pre-publication admission restores the open
    // transaction; uncertain I/O failures poison the durable owner.
    fn commit_physical(&mut self,limit:usize)->Result<ResultSet,DatabaseError>{
        if !matches!(self.pending.as_ref(),Some(PendingTransaction::Physical)){
            return Err(error("no promoted physical transaction"));
        }
        self.db.validate_commit()?;
        super::foreign::validate_catalog(&self.db.catalog)?;
        let mut candidate=super::mvcc::snapshot(&self.db)?;
        candidate.random_state=self.db.random_state.clone();
        let (catalog,aliases,timestamp,schemas)=self.db.transaction.take()
            .ok_or_else(||error("missing physical transaction backup"))?;
        // Include all pre/post names, even DDL before the promotion.
        // Reused immutable blocks are encoded by ordinal, not copied.
        let names=catalog.keys().chain(candidate.catalog.keys()).cloned().collect::<BTreeSet<_>>();
        let mut base=Database::new(self.db.limits);
        base.catalog=catalog;base.type_aliases=aliases;base.schemas=schemas;
        base.random_state=self.db.random_state.clone();
        let mut staged=std::mem::replace(&mut self.db,base);
        self.pending=None;
        match self.mvcc_publish_limited(candidate,&names,limit){
            Ok(())=>{
                // Checkpoint rotation reconstructs the Database wrapper.
                // Preserve session random state across this publication.
                self.db.random_state=staged.random_state;
                Ok(ResultSet::Affected(0))
            }
            Err(e)=>{
                if !self.poisoned{
                    // The base may have been checkpointed/rotated, but
                    // its logical state remains exactly the BEGIN backup.
                    staged.transaction=Some((std::mem::take(&mut self.db.catalog),
                        std::mem::take(&mut self.db.type_aliases),timestamp,
                        std::mem::take(&mut self.db.schemas)));
                    self.db=staged;
                    self.pending=Some(PendingTransaction::Physical);
                }
                Err(e)
            }
        }
    }

    fn execute_ctas(&mut self,name:String,source:sql::Select)->Result<ResultSet,DatabaseError>{
        let (create,insert)=self.db.prepare_ctas(name,source)?;
        let schema=materialized_create(&create)?;
        sql::parse(&schema).map_err(DatabaseError::Sql)?;
        let mut records=vec![schema];
        if matches!(&insert,Statement::Insert(_,_,rows,_) if !rows.is_empty()){
            let data=materialized_insert(&insert)?;
            sql::parse(&data).map_err(DatabaseError::Sql)?;
            records.push(data);
        }
        // A CTAS is one atomic WAL frame in autocommit, or two ordinary
        // members of the enclosing transaction. No new WAL format.
        let base=match &self.pending{
            Some(PendingTransaction::Sql(batch))=>batch.len(),
            None=>BATCH_MAGIC.len(),
            Some(PendingTransaction::Physical)=>return Err(error("unexpected physical CTAS journal path")),
        };
        let length=records.iter().try_fold(base,|n,s|n.checked_add(4)?.checked_add(s.len()))
            .ok_or_else(||invalid("CTAS journal length overflow"))?;
        self.admit(length)?;
        let result=self.db.install_ctas(create,insert)?;
        if let Some(PendingTransaction::Sql(batch))=&mut self.pending{
            for record in records{
                batch.extend_from_slice(&(record.len() as u32).to_le_bytes());
                batch.extend_from_slice(record.as_bytes());
            }
        }else{
            let mut batch=Vec::with_capacity(length);batch.extend_from_slice(BATCH_MAGIC);
            for record in records{
                batch.extend_from_slice(&(record.len() as u32).to_le_bytes());
                batch.extend_from_slice(record.as_bytes());
            }
            self.append(&batch)?;
        }
        Ok(result)
    }

    fn admit(&self,len:usize)->Result<(u64,u64),DatabaseError>{self.admit_limited(len,MAX_RECORD)}
    fn admit_limited(&self,len:usize,limit:usize)->Result<(u64,u64),DatabaseError>{
        if len==0 || len>limit{return Err(invalid("journal record or transaction byte limit").into());}
        let sequence=self.meta.sequence.checked_add(1).ok_or_else(||invalid("journal sequence overflow"))?;
        let next=self.bytes.checked_add(FRAME_OVERHEAD+len as u64)
            .ok_or_else(||invalid("journal size overflow"))?;
        if next>MAX_JOURNAL{return Err(io::Error::other("journal full; rollback active transaction and checkpoint").into());}
        Ok((sequence,next))
    }
    fn append(&mut self,payload:&[u8])->Result<(),DatabaseError>{self.append_limited(payload,MAX_RECORD)}
    fn append_limited(&mut self,payload:&[u8],limit:usize)->Result<(),DatabaseError>{
        let (sequence,next)=self.admit_limited(payload.len(),limit)?;
        let len=payload.len() as u32;
        let mut h=[0;16];h[..4].copy_from_slice(&len.to_le_bytes());
        h[4..8].copy_from_slice(&(!len).to_le_bytes());
        h[8..].copy_from_slice(&sequence.to_le_bytes());
        let digest=checksum(&h,payload);
        let written=(||->io::Result<()>{
            self.log.write_all(&h)?;
            self.log.write_all(payload)?;
            self.log.write_all(&digest.to_le_bytes())?;
            self.log.sync_all()
        })();
        if let Err(e)=written {
            self.poisoned=true;
            return Err(io::Error::new(e.kind(),format!("journal commit uncertain: {e}; reopen required")).into());
        }
        self.meta.sequence=sequence;self.bytes=next;
        Ok(())
    }

    /// First durably publish the snapshot watermark, then atomically
    /// replace the log with a new header starting at that watermark.
    /// A crash between publications leaves the old log safe to replay:
    /// recovery validates it but skips incorporated sequence numbers.
    pub fn checkpoint(&mut self)->Result<(),DatabaseError> {
        self.publish(false)
    }

    /// Reclaim unreferenced committed pages and checkpoint all pending
    /// mutations. Requires temporary space for the new live page store.
    pub fn compact(&mut self)->Result<(),DatabaseError> {
        self.publish(true)
    }

    fn publish(&mut self,compact:bool)->Result<(),DatabaseError> {
        self.healthy()?;
        if self.in_transaction(){return Err(error("checkpoint or compaction during active transaction"));}
        let result=(||->Result<(Database,File),DatabaseError>{
            if compact {
                storage::compact_pages(&self.db,&self.path,self.meta)?;
            }else{
                match storage::incremental_checkpoint(&self.db,&self.path,self.meta){
                    Ok(())=>{},
                    // Only the explicit capacity rejection permits a
                    // retry. Real I/O or publication failures poison the
                    // owner rather than risking a second publication.
                    Err(e) if storage::page_store_full(&e)=>{
                        storage::compact_pages(&self.db,&self.path,self.meta)?;
                    }
                    Err(e)=>return Err(e),
                }
            }
            let (paged,meta)=storage::read_snapshot(&self.path,self.db.limits)?;
            if meta!=Some(self.meta){return Err(invalid("checkpoint identity changed").into());}
            let wal=journal_path(&self.path);
            publish_journal(&wal,self.meta)?;
            let mut f=open_log(&wal)?;
            f.seek(SeekFrom::Start(HEADER))?;
            Ok((paged,f))
        })();
        match result {
            Ok((paged,f))=>{self.log=f;self.bytes=HEADER;self.db=paged;Ok(())}
            // Publication might already have succeeded. Never retry
            // against the old in-memory page directory.
            Err(e)=>{self.poisoned=true;Err(e)}
        }
    }
}

#[cfg(all(test,unix))]
mod tests {
    use super::*;
    use std::fs;
    use super::super::Value;
    struct Temp(PathBuf);
    impl Temp {
        fn new()->Self {
            let id=new_identity().unwrap().iter().map(|x|format!("{x:02x}")).collect::<Vec<_>>().join("");
            let dir=std::env::temp_dir().join(format!("rustedduck-journal-{id}"));
            fs::create_dir(&dir).unwrap();Self(dir)
        }
        fn path(&self)->PathBuf {self.0.join("db")}
    }
    impl Drop for Temp{fn drop(&mut self){let _=fs::remove_dir_all(&self.0);}}
    fn count(db:&mut DurableDatabase)->u128 {
        match db.execute("SELECT COUNT(*) FROM t").unwrap(){
            ResultSet::Rows{rows,..}=>match &rows[0][0]{Value::Count(n)=>*n,_=>panic!("count type")},
            _=>panic!("count result"),
        }
    }


    #[test]
    fn legacy_deferred_batch_validates_before_wal_and_replays_atomically(){
        let temp=Temp::new();let path=temp.path();
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT UNIQUE DEFERRED,v BIGINT)").unwrap();
            db.execute("INSERT INTO t VALUES (1,10),(2,20)").unwrap();
            db.execute("BEGIN").unwrap();db.execute("UPDATE t SET id=2 WHERE v=10").unwrap();
            let sequence=db.meta.sequence;
            assert!(db.execute("COMMIT").is_err());assert_eq!(db.meta.sequence,sequence);
            db.execute("UPDATE t SET id=1 WHERE v=20").unwrap();db.execute("COMMIT").unwrap();
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM t ORDER BY v").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(2)],vec![Value::Integer(1)]]);
    }
    #[test]
    fn promoted_merge_volatile_source_is_never_reexecuted_in_recovery(){
        let temp=Temp::new();let path=temp.path();
        let expected;
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v DOUBLE)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT)").unwrap();
            db.execute("INSERT INTO s VALUES (1),(2)").unwrap();
            db.execute("BEGIN").unwrap();
            db.execute("SELECT setseed(0.25)").unwrap();
            db.execute("MERGE INTO t USING (SELECT id,random() AS v FROM s) q ON t.id=q.id WHEN NOT MATCHED THEN INSERT").unwrap();
            expected=db.execute("SELECT * FROM t ORDER BY id").unwrap();
            db.execute("SELECT setseed(0.75)").unwrap();
            db.execute("COMMIT").unwrap();
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.execute("SELECT * FROM t ORDER BY id").unwrap(),expected);
    }
    #[test]
    fn promoted_merge_rejected_physical_admission_preserves_begin_backup(){
        let temp=Temp::new();let path=temp.path();
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            db.execute("INSERT INTO s VALUES (1,10)").unwrap();
            db.execute("BEGIN").unwrap();
            db.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN NOT MATCHED THEN INSERT").unwrap();
            let seq=db.meta.sequence;
            let limits=db.db.limits;
            // Deliberately tighten the encoding admission limit after
            // staging: this fails before a WAL append, not after fsync.
            db.db.limits.max_tables=1;
            assert!(db.execute("COMMIT").is_err());
            assert!(!db.poisoned);
            assert!(matches!(db.pending.as_ref(),Some(PendingTransaction::Physical)));
            assert!(db.db.in_transaction());
            assert_eq!(db.meta.sequence,seq);
            db.db.limits=limits;
            assert_eq!(count(&mut db),1);
            db.execute("ROLLBACK").unwrap();
            assert_eq!(count(&mut db),0);
            assert!(db.execute("SELECT * FROM s").is_ok());
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),0);
    }
    #[test]
    fn failed_or_noop_derived_merge_preserves_ordinary_sql_batch(){
        let temp=Temp::new();let path=temp.path();
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v BIGINT)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            db.execute("BEGIN").unwrap();
            db.execute("INSERT INTO t VALUES (1,10)").unwrap();
            db.execute("INSERT INTO s VALUES (1,11),(1,12)").unwrap();
            let before=match db.pending.as_ref().unwrap(){
                PendingTransaction::Sql(bytes)=>bytes.clone(),_=>panic!("SQL batch"),
            };
            assert!(db.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN MATCHED THEN UPDATE").is_err());
            db.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN MATCHED THEN DO NOTHING").unwrap();
            assert!(matches!(db.pending.as_ref(),Some(PendingTransaction::Sql(bytes)) if *bytes==before));
            db.execute("COMMIT").unwrap();
            let bytes=fs::read(journal_path(&path)).unwrap();
            assert!(bytes.windows(BATCH_MAGIC.len()).any(|w|w==BATCH_MAGIC));
            assert!(!bytes.windows(mvcc_wal::MAGIC.len()).any(|w|w==mvcc_wal::MAGIC));
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),1);
    }
    #[test]
    fn promoted_merge_commit_includes_preceding_and_following_sql(){
        let temp=Temp::new();let path=temp.path();
        let seq;let expected;
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v BIGINT)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            db.execute("INSERT INTO t VALUES (1,10),(3,30)").unwrap();
            db.execute("BEGIN").unwrap();
            db.execute("INSERT INTO s VALUES (1,11),(2,22)").unwrap();
            db.execute("CREATE SCHEMA extra").unwrap();
            db.execute("CREATE TABLE extra.before_merge(x BIGINT)").unwrap();
            db.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN MATCHED THEN UPDATE WHEN NOT MATCHED THEN INSERT WHEN NOT MATCHED BY SOURCE THEN DELETE").unwrap();
            assert!(matches!(db.pending.as_ref(),Some(PendingTransaction::Physical)));
            db.execute("CREATE TABLE extra.after_merge AS SELECT * FROM t").unwrap();
            db.execute("DELETE FROM s").unwrap();
            db.execute("UPDATE t SET v=99 WHERE id=2").unwrap();
            expected=db.execute("SELECT * FROM t ORDER BY id").unwrap();
            seq=db.meta.sequence;
            db.execute("COMMIT").unwrap();
            assert_eq!(db.meta.sequence,seq+1);
            let bytes=fs::read(journal_path(&path)).unwrap();
            assert!(bytes.windows(mvcc_wal::MAGIC.len()).any(|w|w==mvcc_wal::MAGIC));
            assert!(!bytes.windows(b"MERGE INTO".len()).any(|w|w==b"MERGE INTO"));
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.meta.sequence,seq+1);
        assert_eq!(db.execute("SELECT * FROM t ORDER BY id").unwrap(),expected);
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM s").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(0)]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT v FROM extra.after_merge ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(11)],vec![Value::Integer(22)]]);
        db.execute("INSERT INTO extra.before_merge VALUES (1)").unwrap();
    }
    #[test]
    fn promoted_merge_rollback_and_uncommitted_drop_are_not_replayed(){
        let temp=Temp::new();let path=temp.path();
        let seq;
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            db.execute("INSERT INTO s VALUES (1,10)").unwrap();
            seq=db.meta.sequence;
            for rollback in [true,false]{
                db.execute("BEGIN").unwrap();
                db.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN NOT MATCHED THEN INSERT").unwrap();
                db.execute("DROP TABLE s").unwrap();
                assert!(matches!(db.pending.as_ref(),Some(PendingTransaction::Physical)));
                if rollback{
                    db.execute("ROLLBACK").unwrap();
                    assert_eq!(count(&mut db),0);
                    assert_eq!(db.meta.sequence,seq);
                }
            }
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),0);assert_eq!(db.meta.sequence,seq);
        assert!(db.execute("SELECT * FROM s").is_ok());
    }
    #[test]
    fn promoted_merge_failed_deferred_commit_remains_repairable(){
        let temp=Temp::new();let path=temp.path();
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT,v BIGINT UNIQUE DEFERRED)").unwrap();
            db.execute("INSERT INTO t VALUES (1,10)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            db.execute("INSERT INTO s VALUES (2,10)").unwrap();
            db.execute("BEGIN").unwrap();
            db.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN NOT MATCHED THEN INSERT").unwrap();
            let seq=db.meta.sequence;
            assert!(db.execute("COMMIT").is_err());
            assert!(db.in_transaction());assert_eq!(db.meta.sequence,seq);
            db.execute("UPDATE t SET v=20 WHERE id=2").unwrap();
            db.execute("COMMIT").unwrap();
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT v FROM t ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(10)],vec![Value::Integer(20)]]);
    }
    #[test]
    fn promoted_merge_large_frame_fallback_uses_atomic_checkpoint(){
        let temp=Temp::new();let path=temp.path();
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            db.execute("INSERT INTO s VALUES (1,10)").unwrap();
            let seq=db.meta.sequence;
            db.execute("BEGIN").unwrap();
            db.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN NOT MATCHED THEN INSERT").unwrap();
            db.commit_physical(8).unwrap();
            assert_eq!(db.meta.sequence,seq+1);
            assert_eq!(fs::metadata(journal_path(&path)).unwrap().len(),HEADER);
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),1);
    }
    #[test]
    fn promoted_merge_torn_commit_recovers_no_partial_transaction(){
        let temp=Temp::new();let path=temp.path();let wal=journal_path(&path);
        let seq;let bytes;
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            db.execute("INSERT INTO s VALUES (1,10)").unwrap();
            seq=db.meta.sequence;bytes=db.bytes;
            db.execute("BEGIN").unwrap();
            db.execute("INSERT INTO s VALUES (2,20)").unwrap();
            db.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN NOT MATCHED THEN INSERT").unwrap();
            db.execute("COMMIT").unwrap();
            assert!(db.bytes>bytes+FRAME_OVERHEAD);
            OpenOptions::new().write(true).open(&wal).unwrap().set_len(db.bytes-1).unwrap();
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.meta.sequence,seq);assert_eq!(db.bytes,bytes);assert_eq!(count(&mut db),0);
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM s").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1)]]);
    }
    #[test]
    fn standalone_derived_merge_uses_physical_recovery(){
        let temp=Temp::new();let path=temp.path();
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            db.execute("INSERT INTO s VALUES (1,10),(2,20)").unwrap();
            db.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN NOT MATCHED THEN INSERT").unwrap();
            db.execute("DELETE FROM s").unwrap();
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT * FROM t ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(20)]]);
    }
    #[test]
    fn merge_base_table_replays_atomic_legacy_transaction(){
        let temp=Temp::new();let path=temp.path();
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
            db.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            db.execute("INSERT INTO t VALUES (1,10),(3,30)").unwrap();
            db.execute("INSERT INTO s VALUES (1,11),(2,22)").unwrap();
            db.execute("BEGIN").unwrap();
            db.execute("MERGE INTO t USING s ON t.id=s.id WHEN MATCHED THEN UPDATE WHEN NOT MATCHED THEN INSERT WHEN NOT MATCHED BY SOURCE THEN DELETE").unwrap();
            db.execute("COMMIT").unwrap();
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT * FROM t ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(11)],vec![Value::Integer(2),Value::Integer(22)]]);
    }
    #[test]
    fn typed_upsert_recovers_decimal_and_dictionary_results(){
        let temp=Temp::new();let path=temp.path();
        let expected;
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,d DECIMAL(22,4),s VARCHAR)").unwrap();
            db.execute("INSERT INTO t VALUES (1,123456789012345.1250,'a')").unwrap();
            db.execute("CREATE TABLE source(id BIGINT,d DECIMAL(22,4),s VARCHAR)").unwrap();
            db.execute("INSERT INTO source VALUES (1,0.1250,'b')").unwrap();
            db.execute("INSERT INTO t SELECT * FROM source ON CONFLICT(id) DO UPDATE SET d=d+EXCLUDED.d,s=s||EXCLUDED.s").unwrap();
            expected=db.execute("SELECT * FROM t").unwrap();
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.execute("SELECT * FROM t").unwrap(),expected);
        db.checkpoint().unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.execute("SELECT * FROM t").unwrap(),expected);
    }
    #[test]
    fn expression_conflict_targets_survive_materialized_insert_replay(){
        let temp=Temp::new();let path=temp.path();
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(a BIGINT,b BIGINT,v BIGINT)").unwrap();
            db.execute("CREATE UNIQUE INDEX ix ON t ((a+b))").unwrap();
            db.execute("INSERT INTO t VALUES (1,2,0)").unwrap();
            db.execute("CREATE TABLE source(a BIGINT,b BIGINT,v BIGINT)").unwrap();
            db.execute("INSERT INTO source VALUES (2,1,42)").unwrap();
            db.execute("INSERT INTO t SELECT * FROM source ON CONFLICT ((a+b)) DO UPDATE SET v=v+EXCLUDED.v WHERE EXCLUDED.v>t.v").unwrap();
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a,b,v FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2),Value::Integer(42)]]);
    }
    #[test]
    fn physical_composite_index_survives_checkpoint_wal_and_compaction(){
        let temp=Temp::new();let path=temp.path();
        {
            let db=super::super::MvccDatabase::open(&path,Limits::default()).unwrap();
            let mut c=db.connect();
            c.execute("CREATE TABLE t(a BIGINT,b BIGINT)").unwrap();
            c.execute("CREATE INDEX ix ON t(a,b)").unwrap();
            c.execute("INSERT INTO t VALUES (1,8),(2,9)").unwrap();
            c.execute("INSERT INTO t VALUES (1,9),(2,8)").unwrap();
            db.checkpoint().unwrap();
        }
        assert_eq!(&fs::read(&path).unwrap()[..8],b"RDUCK033");
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            let keys=db.db.catalog["t"].table.cached_index_keys();
            assert!(keys.contains(&vec![0,1]));assert!(keys.contains(&vec![0]));
            let ResultSet::Rows{rows,..}=db.execute("SELECT b FROM t WHERE a=1 AND b>=9").unwrap()else{panic!("rows");};
            assert_eq!(rows,vec![vec![Value::Integer(9)]]);
        }
        {
            let db=super::super::MvccDatabase::open(&path,Limits::default()).unwrap();
            let mut c=db.connect();
            c.execute("INSERT INTO t VALUES (1,10)").unwrap();
        }
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            let ResultSet::Rows{rows,..}=db.execute("SELECT b FROM t WHERE a=1 AND b>=9 ORDER BY b").unwrap()else{panic!("rows");};
            assert_eq!(rows,vec![vec![Value::Integer(9)],vec![Value::Integer(10)]]);
            db.compact().unwrap();
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.db.catalog["t"].table.cached_index_keys().contains(&vec![0,1]));
        let ResultSet::Rows{rows,..}=db.execute("SELECT b FROM t WHERE a=1 AND b>=9 ORDER BY b").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(9)],vec![Value::Integer(10)]]);
    }
    #[test]
    fn mvcc_checkpoint_fallback_is_atomic_and_advances_sequence(){
        let temp=Temp::new();let path=temp.path();let wal=journal_path(&path);
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(x BIGINT)").unwrap();
            let mut candidate=super::super::mvcc::snapshot(&db.db).unwrap();
            candidate.execute("INSERT INTO t VALUES (7)").unwrap();
            db.mvcc_publish_limited(candidate,&BTreeSet::from(["t".to_owned()]),8).unwrap();
            assert_eq!(db.meta.sequence,2);
            assert_eq!(fs::metadata(&wal).unwrap().len(),HEADER);
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),1);assert_eq!(db.meta.sequence,2);
    }
    #[test]
    fn mvcc_unpublished_checkpoint_fence_recovers_as_no_op(){
        let temp=Temp::new();let path=temp.path();
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(x BIGINT)").unwrap();
            db.append(MVCC_FENCE).unwrap();
            // The process stops before the candidate manifest is published.
        }
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),0);assert_eq!(db.meta.sequence,2);
        db.execute("INSERT INTO t VALUES (9)").unwrap();assert_eq!(db.meta.sequence,3);
    }
    #[test]
    fn mvcc_physical_wal_recovery_and_legacy_coexistence(){
        let temp=Temp::new();let path=temp.path();let wal=journal_path(&path);
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, s VARCHAR)").unwrap();
            db.execute("INSERT INTO t VALUES (1,'old')").unwrap();
        }
        let before=fs::read(&path).unwrap();
        {
            let db=super::super::MvccDatabase::open(&path,Limits::default()).unwrap();
            let mut a=db.connect();let mut b=db.connect();
            a.begin().unwrap();b.begin().unwrap();
            a.execute("UPDATE t SET s='new' WHERE id=1").unwrap();
            b.execute("INSERT INTO t VALUES (2,'second')").unwrap();
            a.commit().unwrap();b.commit().unwrap();
            assert_eq!(fs::read(&path).unwrap(),before);
            let bytes=fs::read(&wal).unwrap();
            assert!(bytes.windows(mvcc_wal::MAGIC.len()).any(|w|w==mvcc_wal::MAGIC));
        }
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            let ResultSet::Rows{rows,..}=db.execute("SELECT id,s FROM t ORDER BY id").unwrap()else{panic!("rows")};
            assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("new".into())],
                                 vec![Value::Integer(2),Value::Text("second".into())]]);
            db.execute("INSERT INTO t VALUES (3,'legacy')").unwrap();
            db.checkpoint().unwrap();
        }
        assert_eq!(fs::metadata(&wal).unwrap().len(),HEADER);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),3);
    }
    #[test]
    fn mvcc_truncated_physical_commit_is_not_partially_replayed(){
        let temp=Temp::new();let path=temp.path();let wal=journal_path(&path);
        let committed_len;
        {
            let db=super::super::MvccDatabase::open(&path,Limits::default()).unwrap();
            let mut c=db.connect();
            c.execute("CREATE TABLE t(x BIGINT)").unwrap();
            committed_len=fs::metadata(&wal).unwrap().len();
            c.begin().unwrap();
            c.execute("INSERT INTO t VALUES (1),(2)").unwrap();
            c.execute("CREATE TABLE u(x BIGINT)").unwrap();
            c.commit().unwrap();
        }
        let len=fs::metadata(&wal).unwrap().len();assert!(len>committed_len+8);
        OpenOptions::new().write(true).open(&wal).unwrap().set_len(len-3).unwrap();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),0);
        assert!(db.execute("SELECT x FROM u").is_err());
        assert_eq!(fs::metadata(&wal).unwrap().len(),committed_len);
    }
    #[test]
    fn mvcc_checkpoint_skips_already_incorporated_physical_records(){
        let temp=Temp::new();let path=temp.path();let wal=journal_path(&path);
        let old;
        {
            let db=super::super::MvccDatabase::open(&path,Limits::default()).unwrap();
            let mut c=db.connect();c.execute("CREATE TABLE t(x BIGINT)").unwrap();
            c.execute("INSERT INTO t VALUES (1)").unwrap();
            old=fs::read(&wal).unwrap();db.checkpoint().unwrap();
        }
        fs::write(&wal,old).unwrap();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),1);
    }
    #[test]
    fn named_types_survive_wal_checkpoint_and_compaction(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("CREATE TYPE mood AS ENUM('z','a')").unwrap();
        db.execute("CREATE TABLE t(id BIGINT,m mood)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'a')").unwrap();
        db.execute("COMMIT").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE copied AS SELECT CAST('z' AS mood) AS m FROM t").unwrap();
        db.checkpoint().unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE another(m mood)").unwrap();
        db.compact().unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(m AS VARCHAR) FROM copied").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Text("z".into())]]);
        assert!(db.execute("DROP TYPE mood").is_err());
        for table in ["t","copied","another"]{db.execute(&format!("DROP TABLE {table}")).unwrap();}
        db.execute("DROP TYPE mood").unwrap();
        db.checkpoint().unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("CREATE TABLE t(m mood)").is_err());
    }
    #[test]
    fn named_type_standalone_snapshot(){
        let temp=Temp::new();let path=temp.path();
        let mut db=Database::default();
        db.execute("CREATE TYPE mood AS ENUM('z','a')").unwrap();
        db.checkpoint(&path).unwrap();
        drop(db);
        let mut db=Database::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t(m mood)").unwrap();
        db.execute("INSERT INTO t VALUES ('a')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(m AS VARCHAR) FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Text("a".into())]]);
    }
    #[test]
    fn conditional_ddl_recovery_and_noop_journal(){
        let temp=Temp::new();let path=temp.path();let wal=journal_path(&path);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1)").unwrap();
        let before=fs::metadata(&wal).unwrap().len();
        db.execute("CREATE TABLE IF NOT EXISTS t (other VARCHAR)").unwrap();
        db.execute("DROP TABLE IF EXISTS missing").unwrap();
        assert_eq!(fs::metadata(&wal).unwrap().len(),before);
        db.execute("CREATE TABLE IF NOT EXISTS copied AS SELECT x FROM t").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("DROP TABLE IF EXISTS t").unwrap();
        db.execute("ROLLBACK").unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS gone (x BIGINT)").unwrap();
        db.execute("DROP TABLE IF EXISTS gone").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        for table in ["t","copied"]{
            let ResultSet::Rows{rows,..}=db.execute(&format!("SELECT x FROM {table}")).unwrap()else{panic!("rows")};
            assert_eq!(rows,vec![vec![Value::Integer(1)]]);
        }
        assert!(db.execute("SELECT x FROM gone").is_err());
    }
    #[test]
    fn keys_survive_recovery_checkpoint_and_compaction(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, name VARCHAR UNIQUE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'x'),(2,NULL),(3,NULL)").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("INSERT INTO t VALUES (4,'x')").is_err());
        assert!(db.execute("UPDATE t SET id=1 WHERE id=2").is_err());
        db.execute("INSERT INTO t VALUES (4,'y')").unwrap();
        db.checkpoint().unwrap();db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("INSERT INTO t VALUES (4,'z')").is_err());
        assert!(db.execute("INSERT INTO t VALUES (5,'y')").is_err());
        assert_eq!(count(&mut db),4);
    }
    #[test]
    fn cte_sources_lower_to_durable_values_without_leaking_relations(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE source (id BIGINT, s VARCHAR)").unwrap();
        db.execute("INSERT INTO source VALUES (1,'a'),(2,'b')").unwrap();
        db.checkpoint().unwrap();
        db.execute("CREATE TABLE t AS WITH q AS (SELECT * FROM source WHERE id=1) SELECT * FROM q").unwrap();
        db.execute("INSERT INTO t WITH q AS (SELECT * FROM source WHERE id=2) SELECT * FROM q").unwrap();
        assert!(db.execute("SELECT * FROM q").is_err());
        db.execute("BEGIN").unwrap();
        db.execute("INSERT INTO t WITH q AS (SELECT * FROM source) SELECT * FROM q").unwrap();
        db.execute("ROLLBACK").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,s FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("a".into())],
            vec![Value::Integer(2),Value::Text("b".into())]]);
        assert!(db.execute("SELECT * FROM q").is_err());
        db.checkpoint().unwrap();db.compact().unwrap();
    }
    #[test]
    fn decimal_catalog_parameters_and_materialized_replay(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE src (k BIGINT, a DECIMAL(12,2), b DECIMAL(38,6) DEFAULT 1.125000)").unwrap();
        db.execute("INSERT INTO src(k,a) VALUES (1,12.345),(2,-9.995)").unwrap();
        db.checkpoint().unwrap();
        db.execute("CREATE TABLE dest AS SELECT * FROM src").unwrap();
        db.execute("INSERT INTO dest SELECT * FROM src WHERE k=1").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        use crate::numeric::{Decimal,DecimalType};
        let narrow=DecimalType::new(12,2).unwrap();
        let wide=DecimalType::new(38,6).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a,b FROM dest ORDER BY k").unwrap()else{panic!("expected rows")};
        let row=|a:&str|vec![Value::Decimal(Decimal::parse_exact(narrow,a).unwrap()),
            Value::Decimal(Decimal::parse_exact(wide,"1.125000").unwrap())];
        assert_eq!(rows,vec![row("12.35"),row("12.35"),row("-10.00")]);
        db.checkpoint().unwrap();db.compact().unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a,b FROM dest ORDER BY k").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![row("12.35"),row("12.35"),row("-10.00")]);
    }
    #[test]
    fn interval_catalog_and_recovery(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t(v INTERVAL DEFAULT '1 month -2 days 3 microseconds')").unwrap();
        db.execute("INSERT INTO t VALUES (DEFAULT),(NULL)").unwrap();
        db.checkpoint().unwrap();
        db.execute("CREATE TABLE out AS SELECT v FROM t").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT v FROM out ORDER BY v").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Interval(crate::temporal::Interval{months:1,days:-2,micros:3})],vec![Value::Null]]);
    }
    #[test]
    fn time_timestamp_checkpoint_and_wal_roundtrip(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t(a TIME,b TIMESTAMP)").unwrap();
        db.execute("INSERT INTO t VALUES ('00:00:00','1969-12-31 23:59:59.999999')").unwrap();
        db.checkpoint().unwrap();
        db.execute("CREATE TABLE out AS SELECT a,b FROM t").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a,b FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Time(0),Value::Timestamp(-1)]]);
    }
    #[test]
    fn date_catalog_and_wal_roundtrip(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t(d DATE DEFAULT '1970-01-01')").unwrap();
        db.execute("INSERT INTO t VALUES ('2000-02-29'),(NULL)").unwrap();
        db.execute("CREATE TABLE out AS SELECT d FROM t").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.column_types("out"),Some(&[crate::types::LogicalType::Date][..]));
        let ResultSet::Rows{rows,..}=db.execute("SELECT d FROM out ORDER BY d").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Date(11016)],vec![Value::Null]]);
    }
    #[test]
    fn floating_catalog_values_and_materialized_wal_roundtrip(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE src (f FLOAT,d DOUBLE)").unwrap();
        db.execute("INSERT INTO src VALUES (0.1,1e-300),(1.5,'NaN'),(NULL,'-inf')").unwrap();
        db.checkpoint().unwrap();
        db.execute("CREATE TABLE t AS SELECT * FROM src").unwrap();
        db.execute("INSERT INTO t SELECT * FROM src WHERE f=1.5").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT f,d FROM t ORDER BY d").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Null,Value::float(f64::NEG_INFINITY)],
            vec![Value::float(f64::from(0.1f32)),Value::float(1e-300)],
            vec![Value::float(1.5),Value::float(f64::NAN)],vec![Value::float(1.5),Value::float(f64::NAN)]]);
        db.checkpoint().unwrap();db.compact().unwrap();
    }
    #[test]
    fn returning_replay_ignores_client_result_budget(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,s VARCHAR)").unwrap();
        db.execute("CREATE TABLE source (id BIGINT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO source VALUES (1,'a'),(2,'b')").unwrap();
        db.checkpoint().unwrap();
        let ResultSet::Rows{rows,..}=db.execute("INSERT INTO t SELECT * FROM source ORDER BY id RETURNING id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)],vec![Value::Integer(2)]]);
        db.execute("UPDATE t SET s='changed' RETURNING id").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("DELETE FROM t RETURNING *").unwrap();
        db.execute("ROLLBACK").unwrap();
        drop(db);
        let mut limits=Limits::default();limits.max_result_rows=1;
        let mut db=DurableDatabase::open(&path,limits).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM t WHERE s='changed'").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(2)]]);
        let ResultSet::Rows{rows,..}=db.execute("INSERT INTO t SELECT * FROM source WHERE id=9 RETURNING id").unwrap()else{panic!("expected rows")};
        assert!(rows.is_empty());
        assert!(db.execute("DELETE FROM t RETURNING id").is_err());
        assert_eq!(count(&mut db),2);
    }
    #[test]
    fn upsert_select_replays_against_persistent_blocks(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'old'),(2,'keep')").unwrap();
        db.execute("CREATE TABLE source AS SELECT * FROM t LIMIT 0").unwrap();
        db.execute("INSERT INTO source VALUES (1,'changed'),(3,'new')").unwrap();
        db.checkpoint().unwrap();
        db.execute("INSERT INTO t SELECT * FROM source ORDER BY id ON CONFLICT(id) DO UPDATE SET s='O''Brien'").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("INSERT OR REPLACE INTO t VALUES (1,'rolled')").unwrap();
        db.execute("ROLLBACK").unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,s FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("O'Brien".into())],
            vec![Value::Integer(2),Value::Text("keep".into())],vec![Value::Integer(3),Value::Text("new".into())]]);
        db.checkpoint().unwrap();db.compact().unwrap();
    }
    #[test]
    fn conflict_ignore_materialized_select_replays_and_rolls_back(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, n BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,7)").unwrap();
        db.execute("CREATE TABLE s AS SELECT * FROM t").unwrap();
        db.execute("INSERT INTO s VALUES (2,8)").unwrap();
        db.checkpoint().unwrap();
        db.execute("INSERT INTO t SELECT * FROM s ORDER BY id ON CONFLICT DO NOTHING").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("INSERT OR IGNORE INTO t VALUES (1,9),(3,9)").unwrap();
        db.execute("ROLLBACK").unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),2);
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,n FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(7)],vec![Value::Integer(2),Value::Integer(8)]]);
    }
    #[test]
    fn foreign_keys_survive_replay_checkpoint_compaction(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE p (id BIGINT PRIMARY KEY)").unwrap();
        db.execute("CREATE TABLE t (id BIGINT REFERENCES p(id))").unwrap();
        db.execute("INSERT INTO p VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(NULL)").unwrap();
        assert!(db.execute("DELETE FROM p WHERE id=1").is_err());
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("INSERT INTO t VALUES (3)").is_err());
        db.checkpoint().unwrap();db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("UPDATE p SET id=3 WHERE id=1").is_err());
        db.execute("INSERT INTO t VALUES (2)").unwrap();
        assert_eq!(count(&mut db),3);
    }
    #[test]
    fn check_constraints_survive_wal_checkpoint_compaction(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT CHECK (x >= 0), s VARCHAR CHECK (s <> 'O''Brien'))").unwrap();
        db.execute("INSERT INTO t VALUES (1,'first'),(NULL,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (-1,'bad')").is_err());
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("UPDATE t SET s='O''Brien' WHERE x=1").is_err());
        db.checkpoint().unwrap();db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("INSERT INTO t VALUES (-1,NULL)").is_err());
        assert!(db.execute("INSERT INTO t VALUES (1,'O''Brien')").is_err());
        db.execute("INSERT INTO t VALUES (2,'safe')").unwrap();
        assert_eq!(count(&mut db),3);
    }
    #[test]
    fn not_null_survives_replay_checkpoint_and_compaction(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT, y HUGEINT DEFAULT 9)").unwrap();
        db.execute("INSERT INTO t (x) VALUES (1),(2)").unwrap();
        db.checkpoint().unwrap();
        db.execute("ALTER TABLE t ALTER x SET NOT NULL").unwrap();
        db.execute("ALTER TABLE t ALTER y SET NOT NULL").unwrap();
        assert!(db.execute("UPDATE t SET y=NULL").is_err());
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("INSERT INTO t (x) VALUES (NULL)").is_err());
        db.checkpoint().unwrap();db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("INSERT INTO t VALUES (3,NULL)").is_err());
        db.execute("INSERT INTO t (x) VALUES (3)").unwrap();
        assert_eq!(count(&mut db),3);
        db.execute("ALTER TABLE t ALTER x DROP NOT NULL").unwrap();
        db.execute("ALTER TABLE t ALTER y DROP NOT NULL").unwrap();
        db.execute("INSERT INTO t VALUES (NULL,NULL)").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),4);
    }
    #[test]
    fn column_defaults_survive_wal_checkpoint_compaction_and_reopen(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1)").unwrap();
        db.checkpoint().unwrap();
        db.execute("ALTER TABLE t ADD name VARCHAR DEFAULT 'first'").unwrap();
        db.execute("ALTER TABLE t ADD wide HUGEINT DEFAULT 170141183460469231731687303715884105727").unwrap();
        db.execute("ALTER TABLE t ALTER name SET DEFAULT 'later'").unwrap();
        db.execute("INSERT INTO t (id) VALUES (2)").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.checkpoint().unwrap();
        db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("INSERT INTO t (id,name) VALUES (3,NULL)").unwrap();
        db.execute("INSERT INTO t (id) VALUES (4)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,wide FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        let w=Value::Integer(i128::MAX);
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("first".into()),w.clone()],
            vec![Value::Integer(2),Value::Text("later".into()),w.clone()],
            vec![Value::Integer(3),Value::Null,w.clone()],
            vec![Value::Integer(4),Value::Text("later".into()),w]]);
    }
    #[test]
    fn alter_type_replays_checked_coordinate_transport(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x UBIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (18446744073709551615),(NULL)").unwrap();
        db.checkpoint().unwrap();
        assert!(db.execute("ALTER TABLE t ALTER x TYPE BIGINT").is_err());
        db.execute("ALTER TABLE t ALTER x TYPE UHUGEINT").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ALTER x TYPE VARCHAR").unwrap();
        db.execute("ROLLBACK").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.column_types("t"),Some([super::super::LogicalType::UHugeInt].as_slice()));
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t ORDER BY x").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Unsigned(u64::MAX as u128)],vec![Value::Null]]);
    }
    #[test]
    fn alter_table_replays_disk_schema_and_preserves_rename_pages(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (id BIGINT, name VARCHAR, wide HUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'first',10),(2,NULL,20)").unwrap();
        db.checkpoint().unwrap();
        let pages=db.db.catalog["t"].table.disk_count();
        assert!(pages>0);
        db.execute("ALTER TABLE t RENAME COLUMN name TO label").unwrap();
        db.execute("ALTER TABLE t RENAME TO renamed").unwrap();
        assert_eq!(db.db.catalog["renamed"].table.disk_count(),pages);
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE renamed ADD COLUMN extra UHUGEINT").unwrap();
        db.execute("ALTER TABLE renamed DROP COLUMN wide").unwrap();
        db.execute("COMMIT").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE renamed DROP COLUMN label").unwrap();
        db.execute("ROLLBACK").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.column_types("t").is_none());
        assert_eq!(db.column_types("renamed"),Some([super::super::LogicalType::BigInt,super::super::LogicalType::Varchar,super::super::LogicalType::UHugeInt].as_slice()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,label,extra FROM renamed ORDER BY id").unwrap()else{panic!("expected rows")};
        let expected=vec![vec![Value::Integer(1),Value::Text("first".into()),Value::Null],
            vec![Value::Integer(2),Value::Null,Value::Null]];
        assert_eq!(rows,expected);
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,label,extra FROM renamed ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,expected);
    }
    #[test]
    fn independent_schemas_survive_wal_checkpoint_compaction_and_empty_registry(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE SCHEMA s").unwrap();
        db.execute("CREATE SCHEMA empty").unwrap();
        db.execute("CREATE TABLE s.t(id BIGINT)").unwrap();
        db.execute("INSERT INTO s.t VALUES(5)").unwrap();
        db.execute("CREATE TABLE s.copy AS SELECT id FROM s.t").unwrap();
        db.execute("INSERT INTO s.copy SELECT id FROM s.t").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("TABLE s.copy").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(5)];2]);
        db.checkpoint().unwrap();db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("CREATE SCHEMA empty").is_err());
        db.execute("DROP SCHEMA s CASCADE").unwrap();
        db.execute("DROP SCHEMA empty").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE SCHEMA empty").unwrap();
        assert!(db.execute("TABLE s.copy").is_err());
    }
    #[test]
    fn default_schema_mutations_replay_without_changing_catalog_identity(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE main.src(id BIGINT)").unwrap();
        db.execute("INSERT INTO main.src VALUES (3)").unwrap();
        db.checkpoint().unwrap();
        db.execute("CREATE TABLE main.dst AS SELECT * FROM src").unwrap();
        db.execute("INSERT INTO main.dst SELECT id FROM src").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("UPDATE main.dst SET id=9 WHERE id=3").unwrap();
        db.execute("ROLLBACK").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM dst").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(3)];2]);
        db.execute("DROP TABLE main.dst").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.execute("SELECT id FROM dst").is_err());
    }
    #[test]
    fn journal_replays_keyword_and_dotted_identifiers_without_reinterpreting_them(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute(r#"CREATE TABLE ".derived" ("foreign" BIGINT, "a.b" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO ".derived" VALUES (3,7)"#).unwrap();
        db.checkpoint().unwrap();
        db.execute(r#"CREATE TABLE "recurring.q" AS SELECT * FROM ".derived""#).unwrap();
        db.execute(r#"INSERT INTO "recurring.q" ("foreign","a.b") SELECT "foreign","a.b" FROM ".derived""#).unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT "foreign","a.b" FROM "recurring.q""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(7)];2]);
        db.checkpoint().unwrap();
    }
    #[test]
    fn quoted_catalog_names_survive_materialized_wal_and_checkpoint(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute(r#"CREATE TABLE "source table" ("a""b" BIGINT, "größe" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO "source table" VALUES (1,2)"#).unwrap();
        db.checkpoint().unwrap();
        db.execute(r#"CREATE TABLE "copy; table" AS SELECT "a""b","größe" FROM "source table""#).unwrap();
        db.execute(r#"INSERT INTO "copy; table" ("a""b","größe") SELECT "a""b","größe" FROM "source table""#).unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let sql=r#"SELECT "a""b","größe" FROM "copy; table""#;
        let expected=vec![vec![Value::Integer(1),Value::Integer(2)];2];
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        assert_eq!(rows,expected);
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        assert_eq!(rows,expected);
    }
    #[test]
    fn ctas_journal_replays_schema_and_values_atomically(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE s (id BIGINT,name VARCHAR)").unwrap();
        db.execute("INSERT INTO s VALUES (1,'O''Brien'),(2,NULL)").unwrap();
        db.checkpoint().unwrap();
        db.execute("CREATE TABLE t AS SELECT * FROM s").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("CREATE TABLE empty AS SELECT * FROM s LIMIT 0").unwrap();
        db.execute("COMMIT").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("CREATE TABLE gone AS SELECT * FROM s").unwrap();
        db.execute("ROLLBACK").unwrap();
        drop(db);
        let bytes=fs::read(journal_path(&path)).unwrap();
        assert!(!bytes.windows(b"SELECT".len()).any(|w|w==b"SELECT"));
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),2);
        assert!(db.column_types("gone").is_none());
        assert_eq!(db.column_types("empty"),db.column_types("s"));
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("O'Brien".into())],vec![Value::Integer(2),Value::Null]]);
    }
    #[test]
    fn query_insert_recovery_records_values_not_select(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (id BIGINT,name VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'O''Brien')").unwrap();
        db.checkpoint().unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("INSERT INTO t BY NAME SELECT name,id FROM t LIMIT 1").unwrap();
        db.execute("COMMIT").unwrap();
        let bytes=fs::read(journal_path(&path)).unwrap();
        assert!(!bytes.windows(b"SELECT".len()).any(|w|w==b"SELECT"));
        assert!(bytes.windows(b"O''Brien".len()).any(|w|w==b"O''Brien"));
        db.execute("BEGIN").unwrap();
        db.execute("INSERT INTO t SELECT id,name FROM t").unwrap();
        db.execute("ROLLBACK").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),2);
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("O'Brien".into())];2]);
    }
    #[test]
    fn named_insert_replays_and_rolls_back_without_storage_changes(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (id BIGINT,name VARCHAR,wide HUGEINT)").unwrap();
        db.execute("INSERT INTO t (name,id) VALUES ('first',1)").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("INSERT INTO t (id,wide) VALUES (2,DEFAULT)").unwrap();
        db.execute("COMMIT").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("INSERT INTO t (id) VALUES (3)").unwrap();
        db.execute("ROLLBACK").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),2);
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,wide FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![
            vec![Value::Integer(1),Value::Text("first".into()),Value::Null],
            vec![Value::Integer(2),Value::Null,Value::Null],
        ]);
    }
    #[test]
    fn replay_and_checkpoint_watermark() {
        let temp=Temp::new();let path=temp.path();let wal=journal_path(&path);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(NULL),(3)").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),3);
        let old=fs::read(&wal).unwrap();
        db.checkpoint().unwrap();drop(db);
        assert_eq!(fs::metadata(&wal).unwrap().len(),HEADER);
        // Model interruption after snapshot publication but before WAL rotation.
        fs::write(&wal,old).unwrap();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),3);
        db.execute("INSERT INTO t VALUES (4)").unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),4);
    }
    #[test]
    fn disk_base_and_resident_delta_share_query_path() {
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(2),(NULL)").unwrap();
        db.checkpoint().unwrap();
        assert_eq!(db.db.catalog["t"].table.blocks.len(),0);
        assert_eq!(db.db.catalog["t"].table.block_count(),1);
        db.execute("INSERT INTO t VALUES (4),(5)").unwrap();
        assert_eq!(count(&mut db),5);
        match db.execute("SELECT SUM(x) FROM t WHERE x > 1").unwrap() {
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(11)]]),
            _=>panic!("expected rows"),
        }
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),5);
        assert_eq!(db.db.catalog["t"].table.blocks.len(),0);
    }
    #[test]
    fn incremental_checkpoint_preserves_existing_pages() {
        let temp=Temp::new();let path=temp.path();
        let mut pages=path.as_os_str().to_os_string();pages.push(".pages");
        let pages=PathBuf::from(pages);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(2)").unwrap();
        db.checkpoint().unwrap();
        let prefix=fs::read(&pages).unwrap();
        db.checkpoint().unwrap();
        assert_eq!(fs::read(&pages).unwrap(),prefix);
        db.execute("INSERT INTO t VALUES (3),(4)").unwrap();
        db.checkpoint().unwrap();
        let extended=fs::read(&pages).unwrap();
        assert!(extended.len()>prefix.len() && extended.starts_with(&prefix));
        drop(db);
        // Model an append interrupted before manifest publication.
        OpenOptions::new().append(true).open(&pages).unwrap().write_all(&[1,2,3]).unwrap();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),4);
        db.checkpoint().unwrap();
        assert_eq!(fs::read(&pages).unwrap(),extended);
    }
    #[test]
    fn missing_companions_do_not_replace_existing_manifest() {
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.checkpoint().unwrap();drop(db);
        let before=fs::read(&path).unwrap();
        let mut pages=path.as_os_str().to_os_string();pages.push(".pages");
        fs::remove_file(PathBuf::from(pages)).unwrap();
        fs::remove_file(journal_path(&path)).unwrap();
        assert!(DurableDatabase::open(&path,Limits::default()).is_err());
        assert_eq!(fs::read(&path).unwrap(),before);
    }
    #[test]
    fn compaction_reclaims_dropped_pages_and_preserves_wal_recovery() {
        let temp=Temp::new();let path=temp.path();
        let mut pages=path.as_os_str().to_os_string();pages.push(".pages");
        let pages=PathBuf::from(pages);
        let mut alt=path.as_os_str().to_os_string();alt.push(".pages.alt");
        let alt=PathBuf::from(alt);
        let wal=journal_path(&path);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(NULL),(3)").unwrap();
        db.execute("CREATE TABLE obsolete (x BIGINT)").unwrap();
        db.execute("INSERT INTO obsolete VALUES (9),(10),(11)").unwrap();
        db.checkpoint().unwrap();
        let before=fs::metadata(&pages).unwrap().len();
        db.execute("DROP TABLE obsolete").unwrap();
        let old_log=fs::read(&wal).unwrap();
        db.compact().unwrap();
        assert!(!pages.exists());
        assert!(fs::metadata(&alt).unwrap().len()<before);
        assert_eq!(count(&mut db),3);
        drop(db);
        // Model interruption between manifest publication and rotation.
        fs::write(&wal,old_log).unwrap();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),3);
        assert!(db.execute("SELECT COUNT(*) FROM obsolete").is_err());
        db.execute("INSERT INTO t VALUES (4)").unwrap();
        db.checkpoint().unwrap();
        assert_eq!(count(&mut db),4);
        db.compact().unwrap();
        assert!(pages.exists() && !alt.exists());
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),4);
    }
    #[test]
    fn masked_mutations_replay_and_reuse_untouched_pages() {
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT, y BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,10),(NULL,20),(3,30)").unwrap();
        db.execute("INSERT INTO t VALUES (9,90)").unwrap();
        db.checkpoint().unwrap();
        assert!(matches!(db.execute("UPDATE t SET y = 7 WHERE x < 3").unwrap(),ResultSet::Affected(1)));
        assert!(matches!(db.execute("DELETE FROM t WHERE x > 2 AND x < 8").unwrap(),ResultSet::Affected(1)));
        assert!(matches!(db.execute("UPDATE t SET y = 90 WHERE x = 9").unwrap(),ResultSet::Affected(1)));
        assert_eq!(db.db.catalog["t"].table.disk_count(),1);
        assert!(db.execute("UPDATE t SET y = 1, y = 2").is_err());
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),3);
        match db.execute("SELECT SUM(y) FROM t").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(117)]]),
            _=>panic!("expected rows"),
        }
        match db.execute("SELECT COUNT(*) FROM t WHERE x IS NULL").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(1)]]),
            _=>panic!("expected rows"),
        }
        db.checkpoint().unwrap();db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),3);
        assert!(matches!(db.execute("DELETE FROM t").unwrap(),ResultSet::Affected(3)));
        assert_eq!(count(&mut db),0);
    }
    #[test]
    fn transactions_are_atomic_and_recoverable() {
        let temp=Temp::new();let path=temp.path();let wal=journal_path(&path);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(NULL)").unwrap();
        db.checkpoint().unwrap();
        let initial=fs::metadata(&wal).unwrap().len();
        db.execute("BEGIN TRANSACTION").unwrap();
        db.execute("DELETE FROM t WHERE x IS NULL").unwrap();
        db.execute("INSERT INTO t VALUES (2),(3)").unwrap();
        assert_eq!(count(&mut db),3);
        assert!(db.checkpoint().is_err() && db.compact().is_err());
        assert!(db.execute("INSERT INTO t VALUES (1,2)").is_err());
        assert_eq!(fs::metadata(&wal).unwrap().len(),initial);
        db.execute("ROLLBACK").unwrap();
        assert_eq!(count(&mut db),2);
        db.execute("BEGIN").unwrap();
        db.execute("UPDATE t SET x = 4 WHERE x = 1").unwrap();
        db.execute("INSERT INTO t VALUES (5)").unwrap();
        db.execute("COMMIT").unwrap();
        let committed=fs::read(&wal).unwrap();
        assert_eq!(db.meta.sequence,3); // two autocommits, one batch
        db.execute("BEGIN").unwrap();
        db.execute("DROP TABLE t").unwrap();
        drop(db); // no COMMIT: discard staged DDL
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),3);
        match db.execute("SELECT SUM(x) FROM t").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(9)]]),
            _=>panic!("expected rows"),
        }
        drop(db);
        // Interrupt the complete batch before its final checksum byte.
        fs::write(&wal,&committed[..committed.len()-1]).unwrap();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),2);
        assert_eq!(fs::metadata(&wal).unwrap().len(),initial);
    }
    #[test]
    fn memory_transaction_rolls_back_catalog() {
        let mut db=Database::default();
        db.execute("BEGIN").unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (9)").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert!(db.execute("SELECT COUNT(*) FROM t").is_err());
        db.execute("START TRANSACTION").unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("COMMIT").unwrap();
        assert!(!db.in_transaction());
        assert!(db.execute("SELECT COUNT(*) FROM t").is_ok());
    }
    #[test]
    fn persistent_index_prunes_disjoint_affine_and_null_predicates() {
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        let values=(0..32).map(|i|format!("({})",2*i)).collect::<Vec<_>>().join(",");
        db.execute(&format!("INSERT INTO t VALUES {values}")).unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let table=&db.db.catalog["t"].table;
        let s=table.disk_blocks().unwrap().summary(0).unwrap();
        assert_eq!(s[0].stride,Some(2));
        for sql in ["SELECT COUNT(*) FROM t WHERE x = 5",
            "SELECT COUNT(*) FROM t WHERE NOT (x >= 0)",
            "SELECT COUNT(*) FROM t WHERE x = NULL OR x IS NULL"] {
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(0)]]),
                _=>panic!("expected rows"),
            }
        }
        assert!(matches!(db.execute("DELETE FROM t WHERE x = 5").unwrap(),ResultSet::Affected(0)));
        assert_eq!(db.db.catalog["t"].table.disk_count(),1);
        assert!(matches!(db.execute("UPDATE t SET x = 9 WHERE x = 4").unwrap(),ResultSet::Affected(1)));
        assert_eq!(count(&mut db),32);
        db.checkpoint().unwrap();db.compact().unwrap();
        assert_eq!(count(&mut db),32);
    }
    #[test]
    fn oriented_synopses_compose_across_columns_after_reopen() {
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT,y BIGINT,z BIGINT)").unwrap();
        let values=(0..32).map(|i|format!("({},{},NULL)",i,31-i)).collect::<Vec<_>>().join(",");
        db.execute(&format!("INSERT INTO t VALUES {values}")).unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        {
            use crate::predicate::{Atom,Compare,FilterProgram,Predicate};
            let disk=db.db.catalog["t"].table.disk_blocks().unwrap();
            let summary=disk.summary(0).unwrap();
            assert_eq!(summary[0].descending,Some(false));
            assert_eq!(summary[1].descending,Some(true));
            let x=Predicate::Atom(Atom::Compare{column:0,op:Compare::Lt,value:Some(8)});
            let y=Predicate::Atom(Atom::Compare{column:1,op:Compare::Lt,value:Some(8)});
            let mut scratch=Vec::new();
            assert!(FilterProgram::compile(3,&x).unwrap().may_match(summary,32,&mut scratch));
            assert!(FilterProgram::compile(3,&y).unwrap().may_match(summary,32,&mut scratch));
            let both=Predicate::And(Box::new(x),Box::new(y));
            assert!(!FilterProgram::compile(3,&both).unwrap().may_match(summary,32,&mut scratch));
        }
        for (sql,expected) in [
            ("SELECT COUNT(*) FROM t WHERE x < 8 AND y < 8",0),
            ("SELECT COUNT(*) FROM t WHERE NOT (x < 16 OR y < 16)",0),
            ("SELECT COUNT(*) FROM t WHERE x < 8 AND y >= 24",8),
            ("SELECT COUNT(*) FROM t WHERE x < 8 AND (y < 8 OR z = 1)",0),
            ("SELECT COUNT(*) FROM t WHERE NOT (x < 8 AND z = 1)",24),
        ] {
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(expected)]]),
                _=>panic!("expected rows"),
            }
        }
        assert!(matches!(db.execute("DELETE FROM t WHERE x < 8 AND y < 8").unwrap(),ResultSet::Affected(0)));
        assert_eq!(db.db.catalog["t"].table.disk_count(),1);
        db.compact().unwrap();
        assert_eq!(count(&mut db),32);
    }
    #[test]
    fn relational_residual_codec_roundtrips_and_mutates(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT,y BIGINT,z BIGINT)").unwrap();
        let values=(0i64..32).map(|i|{
            let x=i*i*i;let y=x+19;format!("({x},{y},{})",x*y)
        }).collect::<Vec<_>>().join(",");
        db.execute(&format!("INSERT INTO t VALUES {values}")).unwrap();
        db.checkpoint().unwrap();drop(db);
        // Initial store: header, row count, one flat column, two
        // descriptors. Prove the write path actually elided payloads.
        let mut pages=path.as_os_str().to_os_string();pages.push(".pages");
        assert!(fs::metadata(PathBuf::from(pages)).unwrap().len()<350);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let expected=(0i64..32).map(|i|{let x=i*i*i;(x*(x+19)) as i128}).sum::<i128>();
        match db.execute("SELECT SUM(z) FROM t").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(expected)]]),
            _=>panic!("expected rows"),
        }
        // SQL columns remain independent logical values. Changing a
        // source does not implicitly modify a previously related target.
        db.execute("UPDATE t SET x = 777 WHERE x = 8").unwrap();
        db.checkpoint().unwrap();db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        match db.execute("SELECT SUM(z) FROM t").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(expected)]]),
            _=>panic!("expected rows"),
        }
    }
    #[test]
    fn offset_residual_executes_without_target_vector(){
        use crate::predicate::Encoding;
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT,y BIGINT)").unwrap();
        let values=(0i64..64).map(|i|{
            if i%7==0{"(NULL,NULL)".to_owned()}else{
                let x=i*i*i;format!("({x},{})",x+19)
            }
        }).collect::<Vec<_>>().join(",");
        db.execute(&format!("INSERT INTO t VALUES {values}")).unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        {
            let block=db.db.catalog["t"].table.block_at(0).unwrap();
            let x=block.column(0).unwrap();let y=block.column(1).unwrap();
            assert_eq!(y.encoding(),Encoding::Offset);
            assert!(y.flat_values().is_none());
            assert_eq!(y.offset_root().unwrap().1,19);
            assert_eq!(x.validity_words(),y.validity_words());
            assert_eq!(x.validity_words().unwrap().as_ptr(),y.validity_words().unwrap().as_ptr());
        }
        let expected=(0i64..64).filter(|i|i%7!=0 && i*i*i+19>1000)
            .map(|i|(i*i*i+19) as i128).sum::<i128>();
        match db.execute("SELECT SUM(y) FROM t WHERE y > 1000").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(expected)]]),
            _=>panic!("expected rows"),
        }
        let n=(0..64).filter(|i|i%7==0).count() as u128;
        match db.execute("SELECT COUNT(*) FROM t WHERE y IS NULL").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(n)]]),
            _=>panic!("expected rows"),
        }
        db.execute("UPDATE t SET x = 777 WHERE x = 8").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        match db.execute("SELECT SUM(y) FROM t WHERE y > 1000").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(expected)]]),
            _=>panic!("expected rows"),
        }
    }
    #[test]
    fn duckdb_order_limit_and_alias_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,30),(NULL,10),(2,20),(3,20),(NULL,40)").unwrap();
        let cases=[
            ("SELECT x FROM t ORDER BY x DESC NULLS FIRST, y ASC LIMIT 3 OFFSET 1",
                vec![vec![Value::Null],vec![Value::Integer(3)],vec![Value::Integer(2)]]),
            ("SELECT x AS k FROM t ORDER BY k LIMIT 2 OFFSET 1",
                vec![vec![Value::Integer(2)],vec![Value::Integer(3)]]),
            ("SELECT y FROM t ORDER BY x DESC NULLS LAST LIMIT 3",
                vec![vec![Value::Integer(20)],vec![Value::Integer(20)],vec![Value::Integer(30)]]),
            ("SELECT y, COUNT(*) AS n FROM t GROUP BY y ORDER BY n DESC, 1 LIMIT 1",
                vec![vec![Value::Integer(20),Value::Count(2)]]),
            ("SELECT y FROM t LIMIT 0",vec![]),
            ("SELECT y FROM t ORDER BY 1 OFFSET 4",vec![vec![Value::Integer(40)]]),
            ("SELECT x,y FROM t ORDER BY ALL NULLS LAST LIMIT 1",
                vec![vec![Value::Integer(1),Value::Integer(30)]]),
        ];
        for (sql,expected) in cases{
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),
                _=>panic!("expected rows"),
            }
        }
        assert!(db.execute("SELECT x FROM t ORDER BY 2").is_err());
        assert!(db.execute("SELECT x FROM t LIMIT -1").is_err());
        assert!(db.execute("SELECT x FROM t ORDER BY unknown").is_err());
    }
    #[test]
    fn bounded_top_k_uses_persisted_synopses(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT,y BIGINT)").unwrap();
        for start in [0i64,1000,2000]{
            let values=(0..32).map(|i|format!("({},{})",start+i,31-i))
                .collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO t VALUES {values}")).unwrap();
        }
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        for (sql,expected) in [
            ("SELECT x FROM t ORDER BY x LIMIT 3 OFFSET 2",vec![2,3,4]),
            ("SELECT x FROM t ORDER BY x DESC LIMIT 3",vec![2031,2030,2029]),
            ("SELECT x FROM t WHERE y > 25 ORDER BY x LIMIT 3",vec![0,1,2]),
            ("SELECT x FROM t ORDER BY y,x LIMIT 3",vec![31,1031,2031]),
        ]{
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,expected.into_iter()
                    .map(|x|vec![Value::Integer(x)]).collect::<Vec<_>>(),"{sql}"),
                _=>panic!("expected rows"),
            }
        }
        // Verify the exclusion certificate directly. The second page
        // cannot beat a current ascending threshold of 4.
        let disk=db.db.catalog["t"].table.disk_blocks().unwrap();
        assert!(!super::super::page_can_improve(disk.summary(1).unwrap(),&[0],&[(0,false,false)],&[Value::Integer(4)]));
        assert!(super::super::page_can_improve(disk.summary(0).unwrap(),&[0],&[(0,false,false)],&[Value::Integer(4)]));
    }
    #[test]
    fn sql_scalar_projection_and_streaming_aggregates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,10),(2,10),(3,20),(NULL,20)").unwrap();
        let cases=[
            ("SELECT x+2*3 AS a, (x+2)*3 AS b FROM t WHERE x IS NOT NULL ORDER BY x",
                vec![vec![Value::Integer(7),Value::Integer(9)],vec![Value::Integer(8),Value::Integer(12)],vec![Value::Integer(9),Value::Integer(15)]]),
            ("SELECT SUM(x*y), COUNT(x+1), MAX(x-1), MIN(x*2) FROM t",
                vec![vec![Value::Integer(90),Value::Count(3),Value::Integer(2),Value::Integer(2)]]),
            ("SELECT y, SUM(x*y) AS total FROM t GROUP BY y ORDER BY y",
                vec![vec![Value::Integer(10),Value::Integer(30)],vec![Value::Integer(20),Value::Integer(60)]]),
            ("SELECT SUM(x*y), COUNT(x+1) FROM t WHERE x > 100",
                vec![vec![Value::Null,Value::Count(0)]]),
            ("SELECT x*-2 AS a FROM t WHERE x IS NOT NULL ORDER BY a LIMIT 2",
                vec![vec![Value::Integer(-6)],vec![Value::Integer(-4)]]),
            ("SELECT -9223372036854775808 AS a FROM t LIMIT 1",
                vec![vec![Value::Integer(i64::MIN as i128)]]),
        ];
        for (sql,expected) in cases{
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),
                _=>panic!("expected rows"),
            }
        }
        assert!(db.execute("SELECT x+9223372036854775807 FROM t").is_err());
        assert!(db.execute("SELECT missing+1 FROM t").is_err());
        db.execute("INSERT INTO t VALUES (9223372036854775807,0)").unwrap();
        assert!(db.execute("SELECT x+1 FROM t WHERE y > 0").is_ok());
    }
    #[test]
    fn typed_domains_casts_and_persistence(){
        use crate::types::LogicalType::*;
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x TINYINT,y UINTEGER,b BOOLEAN)").unwrap();
        db.execute("INSERT INTO t VALUES (127,4294967295,TRUE),(-128,0,FALSE),(NULL,NULL,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (128,1,TRUE)").is_err());
        assert!(db.execute("UPDATE t SET y = -1").is_err());
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.column_types("t"),Some(&[TinyInt,UInteger,Boolean][..]));
        assert!(db.execute("UPDATE t SET x = -129").is_err());
        assert!(db.execute("SELECT x+1 FROM t WHERE b").is_err());
        for (sql,expected) in [
            ("SELECT b FROM t ORDER BY b",vec![vec![Value::Boolean(false)],vec![Value::Boolean(true)],vec![Value::Null]]),
            ("SELECT CAST(x AS BIGINT)+1,TRY_CAST(y AS TINYINT),b FROM t WHERE b",
                vec![vec![Value::Integer(128),Value::Null,Value::Boolean(true)]]),
            ("SELECT COUNT(*),SUM(b),MIN(b),MAX(b) FROM t",
                vec![vec![Value::Count(3),Value::Integer(1),Value::Boolean(false),Value::Boolean(true)]]),
        ]{
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),
                _=>panic!("expected rows"),
            }
        }
        assert!(db.execute("SELECT CAST(y AS TINYINT) FROM t WHERE b").is_err());
        db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.column_types("t"),Some(&[TinyInt,UInteger,Boolean][..]));
        assert!(db.execute("INSERT INTO t VALUES (0,-1,FALSE)").is_err());
    }
    #[test]
    fn boolean_expression_dag_preserves_all_nine_truth_pairs(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (i BIGINT,a BOOLEAN,b BOOLEAN)").unwrap();
        db.execute("INSERT INTO t VALUES (0,FALSE,FALSE),(1,FALSE,TRUE),(2,FALSE,NULL),(3,TRUE,FALSE),(4,TRUE,TRUE),(5,TRUE,NULL),(6,NULL,FALSE),(7,NULL,TRUE),(8,NULL,NULL)").unwrap();
        use Value::{Boolean as B,Null as N};
        match db.execute("SELECT a AND b, a OR b, NOT (a AND b) FROM t ORDER BY i").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![
                vec![B(false),B(false),B(true)],
                vec![B(false),B(true),B(true)],
                vec![B(false),N,B(true)],
                vec![B(false),B(true),B(true)],
                vec![B(true),B(true),B(false)],
                vec![N,B(true),N],
                vec![B(false),N,B(true)],
                vec![N,B(true),N],
                vec![N,N,N],
            ]),
            _=>panic!("expected rows"),
        }
        match db.execute("SELECT SUM(a AND b), COUNT(a OR b), SUM(NOT a AND b) FROM t").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(1),Value::Count(6),Value::Integer(1)]]),
            _=>panic!("expected rows"),
        }
        assert!(db.execute("SELECT a AND i FROM t").is_err());
    }
    #[test]
    fn ubigint_full_domain_and_coordinate_transport(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x UBIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (0),(9223372036854775808),(18446744073709551615),(NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (-1)").is_err());
        assert!(db.execute("INSERT INTO t VALUES (18446744073709551616)").is_err());
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.column_types("t"),Some(&[super::super::LogicalType::UBigInt][..]));
        let m=u64::MAX as i128;let b=1i128<<63;
        for (sql,expected) in [
            ("SELECT x FROM t ORDER BY x DESC LIMIT 2",vec![vec![Value::Integer(m)],vec![Value::Integer(b)]]),
            ("SELECT SUM(x),MIN(x),MAX(x),COUNT(x) FROM t",vec![vec![Value::Integer(m+b),Value::Integer(0),Value::Integer(m),Value::Count(3)]]),
            ("SELECT x+1, TRY_CAST(x AS BIGINT) FROM t WHERE x = 9223372036854775808",
                vec![vec![Value::Integer(b+1),Value::Null]]),
            ("SELECT CAST(18446744073709551615 AS UBIGINT) FROM t LIMIT 1",vec![vec![Value::Integer(m)]]),
            ("SELECT COUNT(*) FROM t WHERE NOT (x > 18446744073709551616)",vec![vec![Value::Count(3)]]),
            ("SELECT SUM(x+1) FROM t WHERE x < 18446744073709551615",vec![vec![Value::Integer(b+2)]]),
        ]{
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),
                _=>panic!("expected rows"),
            }
        }
        assert!(db.execute("SELECT x+1 FROM t WHERE x = 18446744073709551615").is_err());
        db.execute("UPDATE t SET x = 18446744073709551614 WHERE x = 0").unwrap();
        db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        match db.execute("SELECT COUNT(*) FROM t AS a JOIN t AS b ON a.x=b.x").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(3)]]),
            _=>panic!("expected rows"),
        }
        db.execute("CREATE TABLE s (x BIGINT)").unwrap();
        assert!(db.execute("SELECT COUNT(*) FROM t JOIN s ON t.x=s.x").is_err());
    }
    #[test]
    fn native_wide_domains_persist_and_compare_both_coordinates(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (i BIGINT,x HUGEINT,y UHUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,-170141183460469231731687303715884105728,0),(2,-1,18446744073709551615),(3,0,18446744073709551616),(4,170141183460469231731687303715884105727,340282366920938463463374607431768211455),(5,NULL,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (6,170141183460469231731687303715884105728,0)").is_err());
        assert!(db.execute("UPDATE t SET y = -1").is_err());
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.column_types("t"),Some(&[super::super::LogicalType::BigInt,super::super::LogicalType::HugeInt,super::super::LogicalType::UHugeInt][..]));
        for (sql,expected) in [
            ("SELECT x,y FROM t ORDER BY y DESC LIMIT 1",vec![vec![Value::Integer(i128::MAX),Value::Unsigned(u128::MAX)]]),
            ("SELECT i FROM t WHERE y > 18446744073709551615 ORDER BY i",vec![vec![Value::Integer(3)],vec![Value::Integer(4)]]),
            ("SELECT COUNT(*),COUNT(y),MIN(x),MAX(y) FROM t",vec![vec![Value::Count(5),Value::Count(4),Value::Integer(i128::MIN),Value::Unsigned(u128::MAX)]]),
            ("SELECT COUNT(*) FROM t AS a JOIN t AS b ON a.y=b.y",vec![vec![Value::Count(4)]]),
            ("SELECT COUNT(*) FROM t WHERE NOT (y < 0)",vec![vec![Value::Count(4)]]),
            ("SELECT y,COUNT(*) FROM t GROUP BY y ORDER BY y DESC LIMIT 1",vec![vec![Value::Unsigned(u128::MAX),Value::Count(1)]]),
        ]{match db.execute(sql).unwrap(){ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),_=>panic!("expected rows")}}
        db.execute("BEGIN").unwrap();
        db.execute("UPDATE t SET y = 340282366920938463463374607431768211454 WHERE x = -1").unwrap();
        db.execute("DELETE FROM t WHERE x IS NULL").unwrap();
        db.execute("COMMIT").unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),4);
        db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        match db.execute("SELECT y FROM t WHERE x = -1").unwrap(){ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Unsigned(u128::MAX-1)]]),_=>panic!("expected rows")}
    }
    #[test]
    fn text_dictionary_regex_masks_and_recovery(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (i BIGINT,email VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'a@example.de'),(2,'a@example.de'),(3,'bad'),(4,NULL),(5,'O''Brien'),(6,'')").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(db.db.catalog["t"].dictionary.len(),4);
        for (sql,expected) in [
            ("SELECT COUNT(*) FROM t WHERE regexp_matches(email, '@example[.]de$')",2),
            ("SELECT COUNT(*) FROM t WHERE NOT regexp_matches(email, '@')",3),
            ("SELECT COUNT(*) FROM t WHERE regexp_full_match(email, '[a-z]+')",1),
            ("SELECT COUNT(*) FROM t WHERE regexp_matches(email, 'o''brien','i')",1),
            ("SELECT COUNT(*) FROM t WHERE NOT regexp_matches(email, NULL)",0),
            ("SELECT COUNT(*) FROM t WHERE email = ''",1),
            ("SELECT COUNT(*) FROM t AS a JOIN t AS b ON a.email=b.email",7),
        ]{match db.execute(sql).unwrap(){ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(expected)]],"{sql}"),_=>panic!("expected rows")}}
        match db.execute("SELECT regexp_matches(email,'@') AS valid FROM t ORDER BY i").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![
                vec![Value::Boolean(true)],vec![Value::Boolean(true)],vec![Value::Boolean(false)],
                vec![Value::Null],vec![Value::Boolean(false)],vec![Value::Boolean(false)]]),
            _=>panic!("expected rows")
        }
        assert!(db.execute("SELECT COUNT(*) FROM t WHERE regexp_matches(email, '(')").is_err());
        db.execute("BEGIN").unwrap();
        db.execute("UPDATE t SET email = 'new' WHERE regexp_full_match(email,'bad')").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert_eq!(db.db.catalog["t"].dictionary.len(),4);
        db.execute("UPDATE t SET email = 'new' WHERE regexp_full_match(email,'bad')").unwrap();
        drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        match db.execute("SELECT email FROM t WHERE i = 3").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Text(std::sync::Arc::from("new"))]]),
            _=>panic!("expected rows")
        }
    }
    #[test]
    fn regex_transforms_follow_dictionary_ids_and_capture_syntax(){
        use std::sync::Arc;
        fn text(s:&str)->Value{Value::Text(Arc::from(s))}
        fn list(values:&[Option<&str>])->Value{
            Value::TextList(values.iter().map(|s|s.map(Arc::from)).collect::<Vec<Option<Arc<str>>>>().into())
        }
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (i BIGINT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'abc-123-456'),(2,'abc-123-456'),(3,'none'),(4,NULL)").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        for (sql,expected) in [
            (r"SELECT regexp_extract(s,'([a-z]+)-([0-9]+)',2) FROM t ORDER BY i",
                vec![text("123"),text("123"),text(""),Value::Null]),
            (r"SELECT regexp_replace(s,'([0-9]+)','[\1]') FROM t ORDER BY i",
                vec![text("abc-[123]-456"),text("abc-[123]-456"),text("none"),Value::Null]),
            (r"SELECT regexp_replace(s,'[0-9]+','$x','g') FROM t ORDER BY i",
                vec![text("abc-$x-$x"),text("abc-$x-$x"),text("none"),Value::Null]),
            (r"SELECT regexp_extract_all(s,'([0-9]+)',1) FROM t ORDER BY i",
                vec![list(&[Some("123"),Some("456")]),list(&[Some("123"),Some("456")]),list(&[]),Value::Null]),
            (r"SELECT regexp_split_to_array(s,'-') FROM t ORDER BY i",
                vec![list(&[Some("abc"),Some("123"),Some("456")]),list(&[Some("abc"),Some("123"),Some("456")]),list(&[Some("none")]),Value::Null]),
            (r"SELECT regexp_replace(s,'-',NULL) FROM t ORDER BY i",
                vec![Value::Null;4]),
        ]{
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,expected.into_iter().map(|v|vec![v]).collect::<Vec<_>>(),"{sql}"),
                _=>panic!("expected rows"),
            }
        }
        assert!(db.execute(r"SELECT regexp_replace(s,'x','\9') FROM t").is_err());
        assert!(db.execute("SELECT regexp_split_to_array(s,'') FROM t").is_err());
        assert!(db.execute("SELECT regexp_extract(s,'(','i') FROM t").is_err());
        // Identical transforms share the same per-ID result allocation.
        match db.execute("SELECT regexp_extract(s,'[a-z]+'),regexp_extract(s,'[a-z]+') FROM t LIMIT 2").unwrap(){
            ResultSet::Rows{rows,..}=>{
                let (Value::Text(a),Value::Text(b),Value::Text(c))=(&rows[0][0],&rows[0][1],&rows[1][0])else{panic!("expected text");};
                assert!(Arc::ptr_eq(a,b)&&Arc::ptr_eq(a,c));
            }
            _=>panic!("expected rows"),
        }
    }
    #[test]
    fn native_patterns_preserve_null_escape_and_unicode(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (i BIGINT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'abc'),(2,'AbC'),(3,'a%c'),(4,'a_c'),(5,'aéc'),(6,NULL),(7,''),(8,'zzz'),(9,'abc'),(10,'a\nc')").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        for (sql,expected) in [
            ("SELECT COUNT(*) FROM t WHERE s LIKE 'abc'",2),
            ("SELECT COUNT(*) FROM t WHERE s LIKE 'a%'",6),
            ("SELECT COUNT(*) FROM t WHERE s LIKE '%c'",6),
            ("SELECT COUNT(*) FROM t WHERE s LIKE '%b%'",3),
            ("SELECT COUNT(*) FROM t WHERE s LIKE 'a_c'",6),
            ("SELECT COUNT(*) FROM t WHERE s ILIKE 'abc'",3),
            ("SELECT COUNT(*) FROM t WHERE s LIKE 'a$%c' ESCAPE '$'",1),
            ("SELECT COUNT(*) FROM t WHERE s LIKE 'a$_c' ESCAPE '$'",1),
            ("SELECT COUNT(*) FROM t WHERE s NOT LIKE 'a%'",3),
            ("SELECT COUNT(*) FROM t WHERE s LIKE '%'",9),
            ("SELECT COUNT(*) FROM t WHERE s LIKE ''",1),
            ("SELECT COUNT(*) FROM t WHERE s NOT LIKE NULL",0),
            ("SELECT COUNT(*) FROM t WHERE s NOT LIKE 'a%' ESCAPE NULL",0),
            ("SELECT COUNT(*) FROM t WHERE s SIMILAR TO 'a(b|é)c'",3),
            ("SELECT COUNT(*) FROM t WHERE s NOT SIMILAR TO 'a(b|é)c'",6),
            ("SELECT COUNT(*) FROM t WHERE starts_with(s,'a') AND ends_with(s,'c')",6),
            ("SELECT COUNT(*) FROM t WHERE contains(s,'%')",1),
        ]{
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(expected)]],"{sql}"),
                _=>panic!("expected rows"),
            }
        }
        match db.execute("SELECT s LIKE 'a%',s NOT LIKE 'a%',contains(s,'a') FROM t WHERE i = 6").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Null;3]]),
            _=>panic!("expected rows"),
        }
        assert!(db.execute("SELECT COUNT(*) FROM t WHERE s LIKE 'a$' ESCAPE '$'").is_err());
        assert!(db.execute("SELECT COUNT(*) FROM t WHERE s LIKE 'a%' ESCAPE 'xx'").is_err());
        db.execute("UPDATE t SET s = 'changed' WHERE s LIKE 'a$%c' ESCAPE '$'").unwrap();
        db.execute("DELETE FROM t WHERE s SIMILAR TO 'z+'").unwrap();
        db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        match db.execute("SELECT COUNT(*) FROM t WHERE starts_with(s,'chang')").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(1)]]),
            _=>panic!("expected rows"),
        }
    }
    #[test]
    fn cross_table_dictionary_joins_preserve_local_filters_and_multiplicity(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE a (s VARCHAR,t VARCHAR,n BIGINT)").unwrap();
        db.execute("CREATE TABLE b (s VARCHAR,n BIGINT)").unwrap();
        db.execute("CREATE TABLE c (s VARCHAR)").unwrap();
        db.execute("INSERT INTO a VALUES ('red','blue',1),('blue','blue',2),('red','red',1),(NULL,'red',1),('only-a','red',1)").unwrap();
        db.execute("INSERT INTO b VALUES ('blue',2),('green',1),('red',1),('red',1),(NULL,1)").unwrap();
        db.execute("INSERT INTO c VALUES ('only-c'),('red'),('red')").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        for (sql,expected) in [
            ("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s",5),
            ("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s WHERE a.s='red'",4),
            ("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s WHERE b.s='blue'",1),
            ("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s WHERE a.s LIKE 'r%'",4),
            ("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s WHERE b.s IS NULL",0),
            ("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s AND a.n=b.n",5),
            ("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s AND a.t=b.s",3),
            ("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s JOIN c ON b.s=c.s",8),
            ("SELECT COUNT(*) FROM a AS x JOIN a AS y ON x.s=y.s JOIN b ON y.s=b.s",9),
            ("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s WHERE a.s='only-a'",0),
        ]{
            match db.execute(sql).unwrap(){
                ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(expected)]],"{sql}"),
                _=>panic!("expected rows"),
            }
        }
        db.execute("CREATE TABLE disjoint (s VARCHAR)").unwrap();
        db.execute("INSERT INTO disjoint VALUES ('not-in-a')").unwrap();
        match db.execute("SELECT COUNT(*) FROM a JOIN disjoint ON a.s=disjoint.s").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(0)]]),
            _=>panic!("expected rows"),
        }
        db.execute("INSERT INTO b VALUES ('only-a',1)").unwrap();
        db.compact().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        match db.execute("SELECT COUNT(*) FROM a JOIN b ON a.s=b.s").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(6)]]),
            _=>panic!("expected rows"),
        }
    }
    #[test]
    fn projected_join_uses_native_payloads_and_cross_dictionary_keys(){
        use std::sync::Arc;
        fn text(s:&str)->Value{Value::Text(Arc::from(s))}
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE a (k VARCHAR,n BIGINT,v HUGEINT)").unwrap();
        db.execute("CREATE TABLE b (k VARCHAR,n BIGINT,b BOOLEAN)").unwrap();
        db.execute("INSERT INTO a VALUES ('red',1,170141183460469231731687303715884105727),('blue',2,-1),('red',1,NULL),(NULL,1,7)").unwrap();
        db.execute("INSERT INTO b VALUES ('blue',2,FALSE),('red',1,TRUE),('red',1,NULL),('red',2,TRUE),(NULL,1,TRUE)").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        let cases=[
            ("SELECT a.k AS name,b.b,a.v FROM a JOIN b ON a.k=b.k AND a.n=b.n WHERE a.k LIKE 'r%' ORDER BY a.v DESC,b.b DESC",
                vec![vec![text("red"),Value::Boolean(true),Value::Integer(i128::MAX)],vec![text("red"),Value::Null,Value::Integer(i128::MAX)],
                     vec![text("red"),Value::Boolean(true),Value::Null],vec![text("red"),Value::Null,Value::Null]]),
            ("SELECT b.k,a.v FROM a JOIN b ON b.k=a.k AND b.n=a.n ORDER BY a.n DESC LIMIT 1",
                vec![vec![text("blue"),Value::Integer(-1)]]),
            ("SELECT a.k,b.k FROM a JOIN b ON a.k=b.k WHERE b.n=2 ORDER BY a.k LIMIT 1",
                vec![vec![text("blue"),text("blue")]]),
            ("SELECT a.n,a.n AS again FROM a JOIN b ON a.k=b.k ORDER BY a.n LIMIT 1",
                vec![vec![Value::Integer(1),Value::Integer(1)]]),
        ];
        for (sql,expected) in cases{
            match db.execute(sql).unwrap(){ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),_=>panic!("expected rows")}
        }
        match db.execute("SELECT * FROM a JOIN b ON a.k=b.k AND a.n=b.n LIMIT 1 OFFSET 1").unwrap(){
            ResultSet::Rows{columns,rows}=>{
                assert_eq!(columns,vec!["k","n","v","k","n","b"]);assert_eq!(rows.len(),1);
                assert_eq!(rows[0].len(),6);
            }
            _=>panic!("expected rows"),
        }
        match db.execute("SELECT a.k FROM a JOIN b ON a.k=b.k LIMIT 0").unwrap(){
            ResultSet::Rows{rows,..}=>assert!(rows.is_empty()),_=>panic!("expected rows"),
        }
        match db.execute("SELECT COUNT(*) FROM a JOIN b ON a.k=b.k AND a.n=b.n").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(5)]]),_=>panic!("expected rows"),
        }
        assert!(db.execute("SELECT a.k FROM a JOIN b ON a.k=b.k AND a.n=a.n").is_err());
    }
    #[test]
    fn outer_and_existence_joins_preserve_bags_and_null_extension(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (k VARCHAR,n BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k VARCHAR,m BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('red',1),('red',2),('only-a',3),(NULL,4)").unwrap();
        db.execute("INSERT INTO b VALUES ('only-b',10),('red',11),('red',12),(NULL,13)").unwrap();
        for (sql,expected) in [
            ("SELECT COUNT(*) FROM a LEFT JOIN b ON a.k=b.k",6),
            ("SELECT COUNT(*) FROM a RIGHT OUTER JOIN b ON a.k=b.k",6),
            ("SELECT COUNT(*) FROM a FULL OUTER JOIN b ON a.k=b.k",8),
            ("SELECT COUNT(*) FROM a SEMI JOIN b ON a.k=b.k",2),
            ("SELECT COUNT(*) FROM a ANTI JOIN b ON a.k=b.k",2),
            ("SELECT COUNT(*) FROM a LEFT JOIN b ON a.k=b.k WHERE b.k IS NULL",2),
            ("SELECT COUNT(*) FROM a RIGHT JOIN b ON a.k=b.k WHERE a.k IS NULL",2),
            ("SELECT COUNT(*) FROM a FULL JOIN b ON a.k=b.k WHERE a.k IS NULL AND b.k IS NULL",2),
            ("SELECT COUNT(*) FROM a LEFT JOIN b ON a.k=b.k WHERE b.m=11",2),
            ("SELECT COUNT(*) FROM a LEFT JOIN b ON a.k=b.k WHERE b.m IS NULL",2),
        ]{match db.execute(sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(expected)]],"{sql}"),
            _=>panic!("expected rows"),
        }}
        let i=Value::Integer;let z=Value::Null;
        for (sql,expected) in [
            ("SELECT a.n,b.m FROM a FULL JOIN b ON a.k=b.k ORDER BY a.n,b.m",
                vec![vec![i(1),i(11)],vec![i(1),i(12)],vec![i(2),i(11)],vec![i(2),i(12)],vec![i(3),z.clone()],vec![i(4),z.clone()],vec![z.clone(),i(10)],vec![z.clone(),i(13)]]),
            ("SELECT a.n,b.m FROM a RIGHT JOIN b ON a.k=b.k ORDER BY b.m,a.n LIMIT 2",
                vec![vec![z.clone(),i(10)],vec![i(1),i(11)]]),
            ("SELECT n FROM a ANTI JOIN b ON a.k=b.k ORDER BY n",vec![vec![i(3)],vec![i(4)]]),
            ("SELECT n FROM a SEMI JOIN b ON a.k=b.k WHERE k='red' ORDER BY n",vec![vec![i(1)],vec![i(2)]]),
        ]{match db.execute(sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),_=>panic!("expected rows")
        }}
        match db.execute("SELECT * FROM a SEMI JOIN b ON a.k=b.k LIMIT 1").unwrap(){
            ResultSet::Rows{columns,rows}=>{assert_eq!(columns,vec!["k","n"]);assert_eq!(rows.len(),1);}
            _=>panic!("expected rows"),
        }
        assert!(db.execute("SELECT b.m FROM a ANTI JOIN b ON a.k=b.k").is_err());
        assert!(db.execute("SELECT n FROM a SEMI JOIN b ON a.k=b.k WHERE b.m=11").is_err());
        db.execute("CREATE TABLE empty (k VARCHAR)").unwrap();
        match db.execute("SELECT COUNT(*) FROM empty FULL JOIN b ON empty.k=b.k").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(4)]]),_=>panic!("expected rows"),
        }
    }
    #[test]
    fn factorized_aggregate_joins_do_not_expand_duplicate_pairs(){
        let temp=Temp::new();let path=temp.path();
        let mut db=DurableDatabase::open(&path,Limits{max_factor_rows:16,..Limits::default()}).unwrap();
        db.execute("CREATE TABLE a (k VARCHAR,g BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k VARCHAR,h BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('red',1,10),('red',1,NULL),('red',2,20),('only-a',3,5),(NULL,4,7)").unwrap();
        db.execute("INSERT INTO b VALUES ('only-b',9,100),('red',8,2),('red',8,3),('red',9,NULL),(NULL,7,9)").unwrap();
        db.checkpoint().unwrap();drop(db);
        let mut db=DurableDatabase::open(&path,Limits{max_factor_rows:16,..Limits::default()}).unwrap();
        let i=Value::Integer;let c=Value::Count;let n=Value::Null;
        for (sql,expected) in [
            ("SELECT COUNT(*),COUNT(a.x),SUM(a.x),SUM(b.y),MIN(a.x),MAX(b.y) FROM a JOIN b ON a.k=b.k",
                vec![vec![c(9),c(6),i(90),i(15),i(10),i(3)]]),
            ("SELECT a.g,b.h,COUNT(*),SUM(a.x),SUM(b.y) FROM a JOIN b ON a.k=b.k GROUP BY a.g,b.h ORDER BY a.g,b.h",
                vec![vec![i(1),i(8),c(4),i(20),i(10)],vec![i(1),i(9),c(2),i(10),n.clone()],
                     vec![i(2),i(8),c(2),i(40),i(5)],vec![i(2),i(9),c(1),i(20),n.clone()]]),
            ("SELECT COUNT(*),COUNT(b.y),SUM(a.x),SUM(b.y) FROM a FULL JOIN b ON a.k=b.k",
                vec![vec![c(13),c(8),i(102),i(124)]]),
            ("SELECT COUNT(*),SUM(a.x) FROM a LEFT JOIN b ON a.k=b.k WHERE b.y IS NULL",
                vec![vec![c(5),i(42)]]),
            ("SELECT COUNT(*),SUM(a.x) FROM a LEFT JOIN b ON a.k=b.k WHERE b.y=100",
                vec![vec![c(0),n.clone()]]),
            ("SELECT COUNT(*),SUM(b.y) FROM a RIGHT JOIN b ON a.k=b.k WHERE a.x IS NULL",
                vec![vec![c(5),i(114)]]),
            ("SELECT COUNT(*),SUM(a.x) FROM a SEMI JOIN b ON a.k=b.k",vec![vec![c(3),i(30)]]),
            ("SELECT COUNT(*),SUM(a.x) FROM a ANTI JOIN b ON a.k=b.k",vec![vec![c(2),i(12)]]),
            ("SELECT a.g,COUNT(*) FROM a JOIN b ON a.k=b.k WHERE b.y=100 GROUP BY a.g",vec![]),
        ]{match db.execute(sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),_=>panic!("expected rows"),
        }}
        // 10,000 logical pairs exceed the factor budget of 16. The
        // observed state space is one profile on each input.
        db.execute("CREATE TABLE x (k BIGINT,v BIGINT)").unwrap();
        db.execute("CREATE TABLE y (k BIGINT,v BIGINT)").unwrap();
        let values=(0..100).map(|_|"(1,2)").collect::<Vec<_>>().join(",");
        db.execute(&format!("INSERT INTO x VALUES {values}")).unwrap();
        db.execute(&format!("INSERT INTO y VALUES {values}")).unwrap();
        match db.execute("SELECT COUNT(*),SUM(x.v),SUM(y.v) FROM x JOIN y ON x.k=y.k").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![c(10000),i(20000),i(20000)]]),
            _=>panic!("expected rows"),
        }
    }
    #[test]
    fn factorized_profiles_reuse_native_aggregates_for_varying_measures(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (k BIGINT,g BIGINT,x BIGINT,u UBIGINT,b BOOLEAN,s VARCHAR,w HUGEINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,7,10,0,TRUE,'z',-1),(1,7,20,9223372036854775808,FALSE,'a',170141183460469231731687303715884105727),(1,7,30,18446744073709551615,NULL,NULL,NULL),(1,7,40,NULL,TRUE,'c',0)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(1),(1)").unwrap();
        let i=Value::Integer;let c=Value::Count;
        let u=u64::MAX as i128;let h=1i128<<63;
        for (sql,expected) in [
            ("SELECT a.g,COUNT(*),COUNT(a.u),SUM(a.x),MIN(a.x),MAX(a.x),SUM(a.u),MIN(a.u),MAX(a.u),SUM(a.b),MIN(a.b),MAX(a.b),MIN(a.s),MAX(a.w),COUNT(a.w) FROM a JOIN b ON a.k=b.k GROUP BY a.g",
                vec![i(7),c(12),c(9),i(300),i(10),i(40),i(3*(h+u)),i(0),i(u),i(6),Value::Boolean(false),Value::Boolean(true),Value::Text(std::sync::Arc::from("a")),i(i128::MAX),c(9)]),
            ("SELECT COUNT(*),SUM(a.x),MIN(a.x),MAX(a.x),SUM(a.u),COUNT(a.u),MIN(a.s) FROM a JOIN b ON a.k=b.k WHERE a.x>=20 AND a.x<=30",
                vec![c(6),i(150),i(20),i(30),i(3*(h+u)),c(6),Value::Text(std::sync::Arc::from("a"))]),
            ("SELECT COUNT(*),SUM(a.u),COUNT(a.u),MIN(a.u),MAX(a.u) FROM a JOIN b ON a.k=b.k WHERE a.x=40",
                vec![c(3),Value::Null,c(0),Value::Null,Value::Null]),
        ]{match db.execute(sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![expected],"{sql}"),
            _=>panic!("expected rows"),
        }}
    }
    #[test]
    fn factorized_cross_arithmetic_preserves_nulls_signs_and_scalar_overflow(){
        let mut db=Database::new(Limits{max_factor_rows:8,..Limits::default()});
        db.execute("CREATE TABLE a (k BIGINT,g BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,7,-2),(1,7,3),(1,7,NULL),(2,8,10),(NULL,9,99)").unwrap();
        db.execute("INSERT INTO b VALUES (1,-4),(1,5),(1,NULL),(3,7),(NULL,9)").unwrap();
        let i=Value::Integer;let c=Value::Count;let n=Value::Null;
        for (sql,expected) in [
            ("SELECT COUNT(*),COUNT(a.x*b.y),SUM(a.x*b.y),MIN(a.x*b.y),MAX(a.x*b.y),SUM(a.x+b.y),SUM(b.y-a.x),MIN(b.y-a.x),MAX(b.y-a.x),SUM(a.x) FROM a JOIN b ON a.k=b.k",
                vec![vec![c(9),c(4),i(1),i(-12),i(15),i(4),i(0),i(-7),i(7),i(3)]]),
            ("SELECT a.g,COUNT(a.x*b.y),SUM(a.x*b.y) FROM a LEFT JOIN b ON a.k=b.k GROUP BY a.g ORDER BY a.g",
                vec![vec![i(7),c(4),i(1)],vec![i(8),c(0),n.clone()],vec![i(9),c(0),n.clone()]]),
            ("SELECT COUNT(a.x*b.y),SUM(a.x*b.y),MIN(a.x*b.y) FROM a FULL JOIN b ON a.k=b.k WHERE b.y IS NULL",
                vec![vec![c(0),n.clone(),n.clone()]]),
            ("SELECT SUM(a.x*b.y) FROM a JOIN b ON a.k=b.k WHERE a.x=999",
                vec![vec![n.clone()]]),
        ]{match db.execute(sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),_=>panic!("expected rows"),
        }}
        db.execute("CREATE TABLE p (k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE q (k BIGINT,y BIGINT)").unwrap();
        let values=(0..100).map(|_|"(1,2)").collect::<Vec<_>>().join(",");
        db.execute(&format!("INSERT INTO p VALUES {values}")).unwrap();
        db.execute(&format!("INSERT INTO q VALUES {values}")).unwrap();
        match db.execute("SELECT COUNT(p.x*q.y),SUM(p.x*q.y) FROM p JOIN q ON p.k=q.k").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![c(10000),i(40000)]]),_=>panic!("expected rows"),
        }
        db.execute("INSERT INTO p VALUES (2,9223372036854775807)").unwrap();
        db.execute("INSERT INTO q VALUES (2,2),(2,-2)").unwrap();
        // The overflowing pairwise products cancel algebraically, but
        // SQL scalar arithmetic must still reject them.
        assert!(db.execute("SELECT SUM(p.x*q.y) FROM p JOIN q ON p.k=q.k").is_err());
        assert!(db.execute("SELECT COUNT(p.x*q.y) FROM p JOIN q ON p.k=q.k").is_err());
        assert!(db.execute("SELECT SUM(p.x+q.y) FROM p JOIN q ON p.k=q.k").is_err());
        db.execute("CREATE TABLE small_a (k BIGINT,x TINYINT)").unwrap();
        db.execute("CREATE TABLE small_b (k BIGINT,y TINYINT)").unwrap();
        db.execute("INSERT INTO small_a VALUES (1,100)").unwrap();
        db.execute("INSERT INTO small_b VALUES (1,2)").unwrap();
        assert!(db.execute("SELECT SUM(small_a.x*small_b.y) FROM small_a JOIN small_b ON small_a.k=small_b.k").is_err());
        assert!(db.execute("SELECT SUM(a.x*a.x) FROM a JOIN b ON a.k=b.k").is_err());
    }
    #[test]
    fn symbolic_join_moments_preserve_local_correlations_and_joint_null_masks(){
        let mut db=Database::new(Limits{max_factor_rows:8,..Limits::default()});
        db.execute("CREATE TABLE a (k BIGINT,x BIGINT,z BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT,y BIGINT,w BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,2,3),(1,4,5),(1,100,NULL),(1,NULL,6),(2,9,10)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7,11),(1,13,17),(1,NULL,19),(1,23,NULL),(3,4,5)").unwrap();
        let i=Value::Integer;let c=Value::Count;let n=Value::Null;
        for (sql,expected) in [
            ("SELECT COUNT(*),COUNT(a.x*b.y+a.z*b.w),SUM(a.x*b.y+a.z*b.w),SUM((a.x*b.y)*(a.z*b.w)),SUM((a.x*b.y)*(a.x*b.y)),SUM((a.x+1)*b.y),SUM((a.x*b.y-a.x*b.y)+(a.z*b.w-a.z*b.w)) FROM a JOIN b ON a.k=b.k",
                vec![vec![c(16),c(4),i(344),i(7748),i(7484940),i(4687),i(0)]]),
            ("SELECT a.k,COUNT(a.x*b.y+a.z*b.w),SUM(a.x*b.y+a.z*b.w) FROM a LEFT JOIN b ON a.k=b.k GROUP BY a.k ORDER BY a.k",
                vec![vec![i(1),c(4),i(344)],vec![i(2),c(0),n.clone()]]),
            ("SELECT SUM(a.x*b.y+a.z*b.w) FROM a JOIN b ON a.k=b.k WHERE a.x=100",
                vec![vec![n.clone()]]),
        ]{match db.execute(sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,expected,"{sql}"),_=>panic!("expected rows"),
        }}
        db.execute("CREATE TABLE p (k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE q (k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO p VALUES (1,9223372036854775807)").unwrap();
        db.execute("INSERT INTO q VALUES (1,2)").unwrap();
        // Algebraic cancellation cannot hide an overflowing child.
        assert!(db.execute("SELECT SUM((p.x*q.y)-(p.x*q.y)) FROM p JOIN q ON p.k=q.k").is_err());
        assert!(db.execute("SELECT COUNT((p.x*q.y)-(p.x*q.y)) FROM p JOIN q ON p.k=q.k").is_err());
    }
    #[test]
    fn separated_join_dag_keeps_local_polynomials_and_high_degree_products(){
        let mut db=Database::new(Limits{max_factor_rows:8,..Limits::default()});
        db.execute("CREATE TABLE a (k BIGINT,x BIGINT,z BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT,y BIGINT,w BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,1),(1,2,1),(1,1,NULL),(2,1,1)").unwrap();
        db.execute("INSERT INTO b VALUES (1,1,0),(1,1,1),(1,1,NULL)").unwrap();
        // Two local degree-8 expressions, combined degree 16.
        let a="((a.x+a.z)*(a.x+a.z))";
        let a=format!("({a}*{a})");let a=format!("({a}*{a})");
        let b="((b.y+b.w)*(b.y+b.w))";
        let b=format!("({b}*{b})");let b=format!("({b}*{b})");
        let sql=format!("SELECT SUM({a}*{b}),COUNT({a}*{b}) FROM a JOIN b ON a.k=b.k");
        match db.execute(&sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(6817*257),Value::Count(4)]]),
            _=>panic!("expected rows"),
        }
        // A shared opposite factor permits a local, nonexpanded sum.
        match db.execute("SELECT SUM(a.x*b.y+a.z*b.y) FROM a JOIN b ON a.k=b.k").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(15)]]),
            _=>panic!("expected rows"),
        }
        // A mixed product of sums can use structural contraction.
        match db.execute("SELECT SUM((a.x+b.y)*(a.z+b.w)) FROM a JOIN b ON a.k=b.k").unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(15)]]),
            _=>panic!("expected rows"),
        }
        // Shared factors cannot erase an original overflowing child.
        db.execute("INSERT INTO a VALUES (3,9223372036854775807,0)").unwrap();
        db.execute("INSERT INTO b VALUES (3,2,0)").unwrap();
        assert!(db.execute("SELECT SUM(a.x*b.y-a.x*b.y) FROM a JOIN b ON a.k=b.k").is_err());
    }
    #[test]
    fn recursive_mixed_join_products_exceed_polynomial_degree_cap(){
        let mut db=Database::new(Limits{max_factor_rows:8,..Limits::default()});
        db.execute("CREATE TABLE a (k BIGINT,x BIGINT,z BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT,y BIGINT,w BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,2,3),(1,-1,4),(1,2,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,1,2),(1,2,-1),(1,NULL,3)").unwrap();
        let mut x="a.x".to_owned();
        for _ in 0..4{x=format!("({x}*{x})");}
        let term=format!("({x}*b.y-a.z*b.w)");
        let sql=format!("SELECT SUM({term}*{term}),COUNT({term}*{term}) FROM a JOIN b ON a.k=b.k");
        let expected:i128=[(2i128,3i128),(-1,4)].iter().flat_map(|&(x,z)|
            [(1i128,2i128),(2,-1)].into_iter().map(move |(y,w)|{
                let v=x.pow(16)*y-z*w;v*v
            })).sum();
        match db.execute(&sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(expected),Value::Count(4)]]),
            _=>panic!("expected rows"),
        }
    }
    #[test]
    fn adaptive_integer_rank_join_retains_joint_validity(){
        let mut db=Database::new(Limits{max_factor_rows:8,..Limits::default()});
        db.execute("CREATE TABLE a (k BIGINT,x BIGINT,z BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT,y BIGINT,w BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,2),(1,3,4),(1,9,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,5,6),(1,7,8),(1,NULL,10)").unwrap();
        let e="(a.x*b.y+a.z*b.w)+(a.x+a.z)*(b.y+b.w)";
        let zero="(a.x*b.y+a.z*b.y)-(a.x+a.z)*b.y";
        let sql=format!("SELECT SUM({e}),COUNT({e}),SUM({zero}),COUNT({zero}) FROM a JOIN b ON a.k=b.k");
        match db.execute(&sql).unwrap(){
            // zero references no b.w: three right rows, but only two y values.
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Integer(392),Value::Count(4),Value::Integer(0),Value::Count(4)]]),
            _=>panic!("expected rows"),
        }
        db.execute("INSERT INTO a VALUES (2,9223372036854775807,0)").unwrap();
        db.execute("INSERT INTO b VALUES (2,2,0)").unwrap();
        assert!(db.execute("SELECT SUM((a.x*b.y+a.z*b.y)-(a.x+a.z)*b.y) FROM a JOIN b ON a.k=b.k").is_err());
    }
    #[test]
    fn incomplete_tail_and_failed_statement() {
        let temp=Temp::new();let path=temp.path();let wal=journal_path(&path);
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        let before=fs::metadata(&wal).unwrap().len();
        assert!(db.execute("INSERT INTO t VALUES (1,2)").is_err());
        assert_eq!(fs::metadata(&wal).unwrap().len(),before);
        drop(db);
        OpenOptions::new().append(true).open(&wal).unwrap().write_all(&[1,2,3]).unwrap();
        let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db),0);
        assert_eq!(fs::metadata(&wal).unwrap().len(),before);
    }
}

#[cfg(all(test,unix))]
mod native_binary_recovery_tests{
    use super::*;
    #[test]
    fn raw_binary_snapshot_checkpoint_and_wal(){
        let path=std::env::temp_dir().join(format!("rustedduck-binary-{}-{}.db",std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(b BLOB)").unwrap();
            db.execute(r"INSERT INTO t VALUES ('abcdefghijklmnop\x00'),('abcdefghijklmnop\xFF'),(''),(NULL)").unwrap();
            db.checkpoint().unwrap();
            db.execute("CREATE TABLE out AS SELECT b FROM t").unwrap();
        }
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            let ResultSet::Rows{rows,..}=db.execute("SELECT b FROM out ORDER BY b").unwrap()else{panic!("rows")};
            let mut a=b"abcdefghijklmnop".to_vec();a.push(0);
            let mut b=b"abcdefghijklmnop".to_vec();b.push(255);
            assert_eq!(rows,vec![vec![super::super::Value::Blob(Vec::<u8>::new().into())],vec![super::super::Value::Blob(a.into())],vec![super::super::Value::Blob(b.into())],vec![super::super::Value::Null]]);
            db.compact().unwrap();
        }
        let _=std::fs::remove_file(&path);
        for suffix in [".wal",".pages",".pages.alt",".lock"]{let _=std::fs::remove_file(format!("{}{suffix}",path.display()));}
    }
}

#[cfg(all(test,unix))]
mod list_recovery_tests{
    use super::*;
    #[test]
    fn list_wal_and_checkpoint(){
        let path=std::env::temp_dir().join(format!("rustedduck-list-{}-{}.db",std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(l BIGINT[])").unwrap();
            db.execute("INSERT INTO t VALUES ([1,NULL]),([]),(NULL)").unwrap();
            db.checkpoint().unwrap();
            db.execute("CREATE TABLE out AS SELECT l FROM t").unwrap();
        }
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            let ResultSet::Rows{rows,..}=db.execute("SELECT l FROM out ORDER BY l NULLS LAST").unwrap()else{panic!("rows")};
            assert_eq!(rows,vec![vec![super::super::Value::BigIntList(Vec::<Option<i64>>::new().into())],vec![super::super::Value::BigIntList(vec![Some(1),None].into())],vec![super::super::Value::Null]]);
        }
        let _=std::fs::remove_file(&path);
        for suffix in [".wal",".pages",".pages.alt",".lock"]{let _=std::fs::remove_file(format!("{}{suffix}",path.display()));}
    }
}

#[cfg(all(test,unix))]
mod fixed_array_recovery_tests{
    use super::*;
    #[test]
    fn dimension_persists_through_checkpoint_and_ctas(){
        let path=std::env::temp_dir().join(format!("rustedduck-array-{}-{}.db",std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            db.execute("CREATE TABLE t(a BIGINT[2])").unwrap();
            db.execute("INSERT INTO t VALUES ([1,NULL]),(NULL)").unwrap();
            db.checkpoint().unwrap();
            db.execute("CREATE TABLE out AS SELECT a FROM t").unwrap();
        }
        {
            let mut db=DurableDatabase::open(&path,Limits::default()).unwrap();
            assert_eq!(db.column_types("out"),Some(&[crate::types::LogicalType::BigIntArray(2)][..]));
            assert!(db.execute("INSERT INTO out VALUES ([1])").is_err());
            db.compact().unwrap();
        }
        let _=std::fs::remove_file(&path);
        for suffix in [".wal",".pages",".pages.alt",".lock"]{let _=std::fs::remove_file(format!("{}{suffix}",path.display()));}
    }
}


#[cfg(all(test,feature="arrow",unix))]
mod arrow_durable_tests{
    use super::*;
    use arrow_array::{Int64Array,RecordBatch,RecordBatchIterator};
    use arrow_schema::{DataType,Field,Schema};
    use std::sync::Arc;
    use crate::database::arrow::ImportMode;
    #[test]
    fn arrow_import_recovers_through_physical_wal(){
        let root=std::env::temp_dir().join(format!("rd-arrow-wal-{}-{}",std::process::id(),super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("test.rdb");
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,false)]));
        let batch=RecordBatch::try_new(schema.clone(),vec![Arc::new(Int64Array::from(vec![7,9]))]).unwrap();
        {
            let mut db=DurableDatabase::open(&path,super::super::Limits::default()).unwrap();
            db.import_arrow("main","t",RecordBatchIterator::new(vec![Ok(batch)],schema),ImportMode::Create).unwrap();
        }
        let mut db=DurableDatabase::open(&path,super::super::Limits::default()).unwrap();
        assert_eq!(db.query_arrow("SELECT x FROM t ORDER BY x").unwrap().num_rows(),2);
        db.checkpoint().unwrap();drop(db);std::fs::remove_dir_all(root).unwrap();
    }
}
