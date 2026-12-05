//! SQL MVCC with snapshot-local catalogs and stable process-local row
//! identities. The native column executor owns values, constraints, and
//! copy-on-write blocks. A commit merges only the transaction's writes;
//! row deltas never re-evaluate their original predicates on newer data.
use super::{cache_limit,error,Database,DatabaseError,DurableDatabase,Entry,Limits,RandomState,ResultSet};
use crate::sql::{self,Statement,ConflictAction,Condition,Input,InsertCell,ReturnItem};
use std::collections::{BTreeMap,BTreeSet};
use std::path::Path;
use std::sync::{Arc,Condvar,Mutex,MutexGuard,atomic::{AtomicU64,AtomicUsize,Ordering}};
pub(super) mod row_merge;
mod catalog;
mod result_budget;

pub(super) fn copy_entry(e:&Entry)->Result<Entry,DatabaseError>{
    Ok(Entry{names:e.names.clone(),types:e.types.clone(),rows:e.rows,
        dictionary:e.dictionary.clone(),defaults:e.defaults.clone(),not_null:e.not_null.clone(),
        checks:e.checks.clone(),keys:e.keys.clone(),foreign:e.foreign.clone(),
        table:e.table.query_view(cache_limit())?})
}
pub(super) fn snapshot(db:&Database)->Result<Database,DatabaseError>{
    let mut catalog=BTreeMap::new();
    for (name,e) in &db.catalog{catalog.insert(name.clone(),copy_entry(e)?);}
    Ok(Database{catalog,type_aliases:db.type_aliases.clone(),schemas:db.schemas.clone(),limits:db.limits,
        transaction:None,random_state:RandomState::default(),main_scope_active:false})
}

// A stable identity is independent of page/column layout and of SQL
// keys (including NULLs and duplicate rows). PENDING is private to the
// candidate and must never enter a published generation.
const PENDING:u64=u64::MAX;
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
struct RowStamp{id:u64,version:u64}
type RowIndex=Arc<Vec<RowStamp>>;
type Indices=BTreeMap<String,RowIndex>;
fn allocate(ids:&AtomicU64,n:usize,version:u64)->Result<Vec<RowStamp>,DatabaseError>{
    let count=u64::try_from(n).map_err(|_|error("SQL row identity overflow"))?;
    let first=ids.fetch_update(Ordering::Relaxed,Ordering::Relaxed,|x|x.checked_add(count))
        .map_err(|_|error("SQL row identity overflow"))?;
    Ok((first..first+count).map(|id|RowStamp{id,version}).collect())
}
fn fresh_indices(db:&Database,ids:&AtomicU64,version:u64)->Result<Indices,DatabaseError>{
    db.catalog.iter().map(|(name,e)|Ok((name.clone(),Arc::new(allocate(ids,e.rows,version)?)))).collect()
}
fn verify_indices(db:&Database,indices:&Indices)->Result<(),DatabaseError>{
    if db.catalog.len()!=indices.len()||db.catalog.iter().any(|(name,e)|
        indices.get(name).map_or(true,|rows|rows.len()!=e.rows)){
        return Err(error("SQL row identity/catalog mismatch"));
    }
    Ok(())
}
fn finish_index(rows:&mut RowIndex,revision:u64){
    if rows.iter().any(|r|r.version==PENDING){
        for row in Arc::make_mut(rows){if row.version==PENDING{row.version=revision;}}
    }
}
fn apply_trace(rows:&mut RowIndex,trace:super::mutation::MutationTrace)
    ->Result<Vec<u64>,DatabaseError>{
    let mut touched=BTreeSet::new();
    let mut ids=Vec::with_capacity(trace.selected.len());
    for pos in trace.selected{
        let row=rows.get(pos).ok_or_else(||error("invalid SQL row selection"))?;
        if !touched.insert(pos){return Err(error("duplicate SQL row selection"));}
        ids.push(row.id);
    }
    let mut next=Vec::with_capacity(trace.order.len());
    for pos in trace.order{
        let mut row=*rows.get(pos).ok_or_else(||error("invalid SQL row permutation"))?;
        if touched.contains(&pos){row.version=PENDING;}
        next.push(row);
    }
    *rows=Arc::new(next);
    Ok(ids)
}

enum Backend{Memory(Database),Durable(DurableDatabase)}
impl Backend{
    fn committed(&self)->Result<&Database,DatabaseError>{
        match self{Self::Memory(db)=>Ok(db),Self::Durable(db)=>db.mvcc_committed()}
    }
    fn publish(&mut self,db:Database,names:&BTreeSet<String>)->Result<(),DatabaseError>{
        match self{Self::Memory(current)=>{*current=db;Ok(())},
            Self::Durable(current)=>current.mvcc_publish(db,names)}
    }
}
struct State{
    backend:Backend,revision:u64,type_revision:u64,
    tables:BTreeMap<String,u64>,schemas:BTreeMap<String,u64>,indices:Indices,
}

/// Clone this handle to share one coordinator. A persistent path must
/// have exactly one owning handle (the existing DurableDatabase contract).
/// Each connect() creates a separate transaction and SQL random state.
#[derive(Clone)]
pub struct MvccDatabase{
    state:Arc<Mutex<State>>,ids:Arc<AtomicU64>,leases:Arc<AtomicUsize>,
    next_tx:Arc<AtomicU64>,reservations:Arc<Mutex<BTreeMap<u64,WriteReservation>>>,
    checkpoint_waiters:Arc<AtomicUsize>,snapshot_changed:Arc<Condvar>,
    foreign_scalars:Arc<crate::bindings::foreign_scalar::ScalarRegistry>,
}
// Row ownership is independent of the physical block permutation.
// Appenders reserve the table against DDL, not existing rows.
#[derive(Default)]
struct WriteReservation{
    base:u64,
    tables:BTreeSet<String>,schemas:BTreeSet<String>,
    rows:BTreeMap<String,BTreeSet<u64>>,type_ddl:bool,
}
impl WriteReservation{
    fn from_transaction(tx:&Transaction)->Self{
        Self{
            base:tx.base,
            tables:tx.schema_writes.iter().chain(tx.writes.keys()).cloned().collect(),
            schemas:tx.schema_writes.clone(),
            rows:tx.writes.iter().filter_map(|(name,change)|{
                let ids=change.touched.difference(&change.created).copied().collect::<BTreeSet<_>>();
                (!ids.is_empty()).then(||(name.clone(),ids))
            }).collect(),
            type_ddl:tx.type_ddl,
        }
    }
    fn empty(&self)->bool{!self.type_ddl&&self.tables.is_empty()}
    fn check(&self,other:&Self)->Result<(),DatabaseError>{
        if self.empty()||other.empty(){return Ok(());}
        if self.type_ddl||other.type_ddl{
            return Err(error("transaction conflict: concurrent type catalog write"));
        }
        if let Some(name)=self.schemas.intersection(&other.tables).next()
            .or_else(||other.schemas.intersection(&self.tables).next()){
            return Err(error(format!("transaction conflict: concurrent schema write to {name}")));
        }
        for (name,ids) in &self.rows{
            if other.rows.get(name).is_some_and(|r|!ids.is_disjoint(r)){
                return Err(error(format!("transaction conflict: row in {name} is already being modified")));
            }
        }
        Ok(())
    }
}
struct SnapshotLease{
    count:Arc<AtomicUsize>,id:u64,registry:Arc<Mutex<BTreeMap<u64,WriteReservation>>>,
    changed:Arc<Condvar>,
}
impl Drop for SnapshotLease{
    fn drop(&mut self){
        // Publication takes coordinator then registry; drop takes
        // only the registry. Never invert that lock order.
        let mut registry=self.registry.lock().unwrap_or_else(|e|e.into_inner());
        registry.remove(&self.id);
        self.count.fetch_sub(1,Ordering::AcqRel);
        self.changed.notify_all();
    }
}
// The registry mutex protects the admission gate and notification
// predicate. Keep it closed until every waiting checkpoint finishes,
// even on an I/O failure. No coordinator lock is taken in Drop.
struct CheckpointGate{
    waiters:Arc<AtomicUsize>,registry:Arc<Mutex<BTreeMap<u64,WriteReservation>>>,
    changed:Arc<Condvar>,
}
impl Drop for CheckpointGate{
    fn drop(&mut self){
        let _registry=self.registry.lock().unwrap_or_else(|e|e.into_inner());
        self.waiters.fetch_sub(1,Ordering::AcqRel);
        self.changed.notify_all();
    }
}
impl MvccDatabase{
    pub fn new(limits:Limits)->Self{
        Self::from_backend(Backend::Memory(Database::new(limits))).expect("empty in-memory database")
    }
    pub fn open(path:impl AsRef<Path>,limits:Limits)->Result<Self,DatabaseError>{
        Self::from_backend(Backend::Durable(DurableDatabase::open(path,limits)?))
    }
    fn from_backend(backend:Backend)->Result<Self,DatabaseError>{
        let ids=Arc::new(AtomicU64::new(1));
        let indices=fresh_indices(backend.committed()?,&ids,0)?;
        Ok(Self{ids,leases:Arc::new(AtomicUsize::new(0)),
            foreign_scalars:Arc::new(crate::bindings::foreign_scalar::ScalarRegistry::default()),
            next_tx:Arc::new(AtomicU64::new(1)),reservations:Arc::new(Mutex::new(BTreeMap::new())),
            checkpoint_waiters:Arc::new(AtomicUsize::new(0)),snapshot_changed:Arc::new(Condvar::new()),
            state:Arc::new(Mutex::new(State{backend,revision:0,type_revision:0,
                tables:BTreeMap::new(),schemas:BTreeMap::new(),indices}))})
    }
    fn lock(&self)->Result<MutexGuard<'_,State>,DatabaseError>{
        self.state.lock().map_err(|_|error("SQL MVCC coordinator poisoned"))
    }
    pub fn connect(&self)->SqlConnection{
        SqlConnection{client_context_id:NEXT_CLIENT_CONTEXT_ID.fetch_add(1,Ordering::Relaxed),shared:self.clone(),active:None,random:RandomState::default(),
            #[cfg(feature="arrow")] registered_arrow:BTreeMap::new()}
    }
    /// Process-local committed generation; not a persistent WAL sequence.
    pub fn revision(&self)->Result<u64,DatabaseError>{
        let state=self.lock()?;state.backend.committed()?;Ok(state.revision)
    }
    /// Number of pinned transaction snapshots, including failed
    /// transactions that still require rollback.
    pub fn active_snapshots(&self)->usize{self.leases.load(Ordering::Acquire)}
    pub fn checkpoint(&self)->Result<(),DatabaseError>{
        let mut state=self.lock()?;
        match &mut state.backend{Backend::Memory(_)=>Err(error("no database file configured")),
            Backend::Durable(db)=>db.checkpoint()}
    }
    // SQL CHECKPOINT is stricter than the embedding checkpoint API.
    // FORCE closes snapshot admission and waits without holding the
    // coordinator, so running transactions can commit or roll back.
    fn sql_checkpoint(&self,force:bool)->Result<(),DatabaseError>{
        if !force{
            let mut state=self.lock()?;
            if self.active_snapshots()!=0||self.checkpoint_waiters.load(Ordering::Acquire)!=0{
                return Err(error("CHECKPOINT requires no running transactions; use FORCE CHECKPOINT"));
            }
            return Self::checkpoint_idle(&mut state);
        }
        let registry=self.reservations.lock().map_err(|_|error("SQL MVCC write registry poisoned"))?;
        self.checkpoint_waiters.fetch_update(Ordering::AcqRel,Ordering::Acquire,|n|n.checked_add(1))
            .map_err(|_|error("SQL checkpoint waiter overflow"))?;
        let _gate=CheckpointGate{waiters:self.checkpoint_waiters.clone(),registry:self.reservations.clone(),
            changed:self.snapshot_changed.clone()};
        let registry=self.snapshot_changed.wait_while(registry,|r|!r.is_empty())
            .map_err(|_|error("SQL MVCC write registry poisoned"))?;
        drop(registry);
        let mut state=self.lock()?;
        Self::checkpoint_idle(&mut state)
    }
    fn checkpoint_idle(state:&mut State)->Result<(),DatabaseError>{
        match &mut state.backend{
            Backend::Memory(_)=>{},
            Backend::Durable(db)=>db.checkpoint()?,
        }
        // In-memory mutations already discard deleted row payloads.
        // Old conflict tombstones are unnecessary without snapshots.
        state.tables.clear();state.schemas.clear();
        Ok(())
    }
    /// Publish a fresh page inode and unlink the retired store.
    /// Existing snapshots own file handles and keep that inode alive.
    /// Checkpoint reuse checks inode identity, not only alternating slots.
    pub fn compact(&self)->Result<(),DatabaseError>{
        let mut state=self.lock()?;
        match &mut state.backend{Backend::Memory(_)=>Err(error("no database file configured")),
            Backend::Durable(db)=>db.compact()}
    }
    /// Durable WAL watermark, including commits published by checkpoint
    /// fences. It survives restart; the in-memory MVCC revision does not.
    pub fn durable_sequence(&self)->Result<Option<u64>,DatabaseError>{
        let state=self.lock()?;
        match &state.backend{Backend::Memory(_)=>Ok(None),
            Backend::Durable(db)=>db.mvcc_sequence().map(Some)}
    }
    // Only revisions strictly newer than the oldest live snapshot can
    // cause a conflict. In particular, dropped-table tombstones must
    // survive while any snapshot predates the DROP, including readers
    // that may become writers. No unbounded historical name registry.
    fn reclaim(state:&mut State,registry:&BTreeMap<u64,WriteReservation>){
        let horizon=registry.values().map(|r|r.base).min().unwrap_or(state.revision);
        state.tables.retain(|_,rev|*rev>horizon);
        state.schemas.retain(|_,rev|*rev>horizon);
    }
    /// Reclaim obsolete conflict history, without changing any pinned
    /// SQL snapshot or touching persistent pages.
    pub fn reclaim_history(&self)->Result<usize,DatabaseError>{
        let mut state=self.lock()?;
        state.backend.committed()?;
        let registry=self.reservations.lock().map_err(|_|error("SQL MVCC write registry poisoned"))?;
        let before=state.tables.len()+state.schemas.len();
        Self::reclaim(&mut state,&registry);
        Ok(before-state.tables.len()-state.schemas.len())
    }
    fn start(&self,random:RandomState)->Result<Transaction,DatabaseError>{
        let id=self.next_tx.fetch_update(Ordering::Relaxed,Ordering::Relaxed,|n|n.checked_add(1))
            .map_err(|_|error("SQL transaction identity overflow"))?;
        let (base,mut view,indices,lease)=loop{
            let mut state=self.lock()?;
            let mut registry=self.reservations.lock().map_err(|_|error("SQL MVCC write registry poisoned"))?;
            if self.checkpoint_waiters.load(Ordering::Acquire)!=0{
                // Waiting with the coordinator held would deadlock an
                // already running transaction that must publish first.
                drop(state);
                drop(self.snapshot_changed.wait_while(registry,|_|self.checkpoint_waiters.load(Ordering::Acquire)!=0)
                    .map_err(|_|error("SQL MVCC write registry poisoned"))?);
                continue;
            }
            let view=snapshot(state.backend.committed()?)?;
            Self::reclaim(&mut state,&registry);
            self.leases.fetch_update(Ordering::AcqRel,Ordering::Acquire,|n|n.checked_add(1))
                .map_err(|_|error("SQL snapshot count overflow"))?;
            registry.insert(id,WriteReservation{base:state.revision,..WriteReservation::default()});
            break (state.revision,view,state.indices.clone(),SnapshotLease{
                count:self.leases.clone(),id,registry:self.reservations.clone(),changed:self.snapshot_changed.clone(),
            });
        };
        view.random_state=random;
        // The entire view is already private and rollback discards it.
        // Avoid cloning the complete catalog a second time just to pin
        // CURRENT_TIMESTAMP. Transaction control never reaches this view.
        let timestamp=super::wall_clock_micros().map_err(DatabaseError::Sql)?;
        view.transaction=Some((BTreeMap::new(),BTreeMap::new(),timestamp,BTreeSet::new()));
        Ok(Transaction{base,view,indices,ids:self.ids.clone(),writes:BTreeMap::new(),
            schema_writes:BTreeSet::new(),type_ddl:false,failed:false,_lease:lease})
    }
    // Validate the completed private statement before exposing its
    // result (including RETURNING). No SQL is replayed to reserve rows.
    // Publication retains all existing final constraint checks.
    fn reserve(&self,tx:&Transaction)->Result<(),DatabaseError>{
        let next=WriteReservation::from_transaction(tx);
        if next.empty(){return Ok(());}
        let state=self.lock()?;
        state.backend.committed()?;
        if state.type_revision>tx.base||(tx.type_ddl&&state.revision!=tx.base){
            return Err(error("transaction conflict: type catalog changed"));
        }
        for name in &next.schemas{
            if state.tables.get(name).copied().unwrap_or(0)>tx.base{
                return Err(error(format!("transaction conflict: catalog table {name} changed")));
            }
        }
        for name in tx.writes.keys(){
            if state.schemas.get(name).copied().unwrap_or(0)>tx.base{
                return Err(error(format!("transaction conflict: table {name} schema changed")));
            }
            if state.tables.get(name).copied().unwrap_or(0)<=tx.base{continue;}
            if let Some(wanted)=next.rows.get(name){
                let current=state.indices.get(name).ok_or_else(||error("missing committed row index"))?;
                let mut found=0usize;
                for row in current.iter().filter(|r|wanted.contains(&r.id)){
                    if row.version>tx.base{
                        return Err(error(format!("transaction conflict: row in {name} changed")));
                    }
                    found+=1;
                }
                if found!=wanted.len(){
                    return Err(error(format!("transaction conflict: row in {name} deleted or replaced")));
                }
            }
        }
        let mut registry=self.reservations.lock().map_err(|_|error("SQL MVCC write registry poisoned"))?;
        for (&owner,other) in registry.iter(){
            if owner!=tx._lease.id{next.check(other)?;}
        }
        registry.insert(tx._lease.id,next);
        Ok(())
    }
    fn publish(&self,tx:&mut Transaction)->Result<(),DatabaseError>{
        let mut state=self.lock()?;
        state.backend.committed()?;
        if !tx.type_ddl&&tx.schema_writes.is_empty()&&tx.writes.is_empty(){return Ok(());}
        if state.type_revision>tx.base || (tx.type_ddl&&state.revision!=tx.base){
            return Err(error("transaction conflict: type catalog changed"));
        }
        for name in &tx.schema_writes{
            if state.tables.get(name).copied().unwrap_or(0)>tx.base{
                return Err(error(format!("transaction conflict: catalog table {name} changed")));
            }
        }
        for name in tx.writes.keys(){
            if state.schemas.get(name).copied().unwrap_or(0)>tx.base{
                return Err(error(format!("transaction conflict: table {name} schema changed")));
            }
        }
        let next=state.revision.checked_add(1).filter(|n|*n!=PENDING)
            .ok_or_else(||error("SQL MVCC revision overflow"))?;
        let (candidate,indices)=if tx.type_ddl{
            let db=snapshot(&tx.view)?;
            let indices=fresh_indices(&db,&self.ids,next)?;
            (db,indices)
        }else{
            let mut merged=snapshot(state.backend.committed()?)?;
            let mut indices=state.indices.clone();
            for name in &tx.schema_writes{
                if let Some(local)=tx.view.catalog.get(name){
                    merged.catalog.insert(name.clone(),copy_entry(local)?);
                    indices.insert(name.clone(),Arc::new(allocate(&self.ids,local.rows,next)?));
                }else{merged.catalog.remove(name);indices.remove(name);}
            }
            if merged.catalog.len()>merged.limits.max_tables{return Err(error("catalog limit"));}
            for (name,change) in &tx.writes{
                let local=tx.view.catalog.get(name).ok_or_else(||error("missing transaction table"))?;
                let local_rows=tx.indices.get(name).ok_or_else(||error("missing transaction row index"))?;
                let changed=state.tables.get(name).copied().unwrap_or(0)>tx.base;
                let (entry,mut rows)=if changed{
                    let current=merged.catalog.get(name).ok_or_else(||error("missing committed table"))?;
                    let current_rows=indices.get(name).ok_or_else(||error("missing committed row index"))?;
                    row_merge::merge(name,current,current_rows,local,local_rows,change,tx.base,next,merged.limits.max_table_rows)?
                }else{(copy_entry(local)?,local_rows.clone())};
                finish_index(&mut rows,next);
                merged.catalog.insert(name.clone(),entry);indices.insert(name.clone(),rows);
            }
            // Combined constraints are checked after all staged tables
            // have been merged, before any generation becomes visible.
            super::foreign::validate_catalog(&merged.catalog)?;
            (merged,indices)
        };
        verify_indices(&candidate,&indices)?;
        for entry in candidate.catalog.values(){super::validate_deferred_keys(entry)?;}
        super::foreign::validate_catalog(&candidate.catalog)?;
        // Durable data and its manifest must be published before the
        // new in-process generation/row identities become observable.
        let names=if tx.type_ddl{
            state.backend.committed()?.catalog.keys().chain(candidate.catalog.keys()).cloned().collect()
        }else{tx.schema_writes.iter().chain(tx.writes.keys()).cloned().collect()};
        state.backend.publish(candidate,&names)?;
        if tx.type_ddl{state.type_revision=next;state.tables.clear();state.schemas.clear();}
        else{
            for name in &tx.schema_writes{
                state.schemas.insert(name.clone(),next);state.tables.insert(name.clone(),next);
            }
            for name in tx.writes.keys(){state.tables.insert(name.clone(),next);}
        }
        state.indices=indices;state.revision=next;
        // Failure to obtain a poisoned maintenance registry must not
        // turn an already durable commit into a reported failure.
        if let Ok(registry)=self.reservations.lock(){Self::reclaim(&mut state,&registry);}
        Ok(())
    }
}
impl Default for MvccDatabase{fn default()->Self{Self::new(Limits::default())}}

#[derive(Default)]
struct Changes{touched:BTreeSet<u64>,created:BTreeSet<u64>}
struct Transaction{
    base:u64,view:Database,indices:Indices,ids:Arc<AtomicU64>,
    writes:BTreeMap<String,Changes>,schema_writes:BTreeSet<String>,type_ddl:bool,
    failed:bool,_lease:SnapshotLease,
}
impl Transaction{
    #[cfg(feature="arrow")]
    fn import_arrow<R:super::arrow::RecordBatchReader>(&mut self,schema:&str,table:&str,reader:R,mode:super::arrow::ImportMode)->Result<usize,DatabaseError>{
        let key=sql::object_key(&schema.to_ascii_lowercase(),&table.to_ascii_lowercase());
        let before=self.view.catalog.get(&key).map_or(0,|e|e.rows);
        let count=self.view.import_arrow(schema,table,reader,mode)?;
        if mode==super::arrow::ImportMode::Create{
            self.mark_schema(key);
        }else if count!=0&&!self.schema_dirty(&key){
            let after=self.view.catalog.get(&key).ok_or_else(||error("missing Arrow import table"))?.rows;
            if after.checked_sub(before)!=Some(count){return Err(error("Arrow append row count mismatch"));}
            let index=self.indices.get_mut(&key).ok_or_else(||error("missing Arrow import row index"))?;
            if index.len()!=before{return Err(error("Arrow import row identity mismatch"));}
            let ids=allocate(&self.ids,count,PENDING)?;
            Arc::make_mut(index).extend_from_slice(&ids);
            self.writes.entry(key).or_default().created.extend(ids.into_iter().map(|r|r.id));
        }
        Ok(count)
    }
    fn schema_dirty(&self,name:&str)->bool{self.type_ddl||self.schema_writes.contains(name)}
    fn mark_schema(&mut self,name:String){
        self.writes.remove(&name);self.indices.remove(&name);self.schema_writes.insert(name);
    }
    fn track_rows(&mut self,name:String,assignments:Option<Vec<(String,Option<Input>)>>,
        condition:Option<Condition>,returning:Option<Vec<ReturnItem>>)->Result<ResultSet,DatabaseError>{
        if self.schema_dirty(&name){
            let stmt=match assignments{Some(a)=>Statement::Update(name,a,condition),
                None=>Statement::Delete(name,condition)};
            return self.view.execute_with_returning(stmt,returning);
        }
        let (result,trace)=self.view.mutate_tracked(&name,assignments,condition.as_ref(),returning,None)?;
        super::foreign::validate_catalog(&self.view.catalog)?;
        let index=self.indices.get_mut(&name).ok_or_else(||error("missing transaction row index"))?;
        let ids=apply_trace(index,trace)?;
        if self.view.catalog.get(&name).map_or(true,|e|e.rows!=index.len()){
            return Err(error("transaction row index mismatch"));
        }
        if !ids.is_empty(){self.writes.entry(name).or_default().touched.extend(ids);}
        Ok(result)
    }
    fn track_insert(&mut self,name:String,columns:Option<Vec<String>>,rows:Vec<Vec<InsertCell>>,
        action:ConflictAction,returning:Option<Vec<ReturnItem>>)->Result<ResultSet,DatabaseError>{
        let updating=action.updates();
        let stmt=Statement::Insert(name.clone(),columns,rows,action);
        if self.schema_dirty(&name){return self.view.execute_with_returning(stmt,returning);}
        let before=self.view.catalog.get(&name).ok_or_else(||error("unknown table"))?.rows;
        let mut trace=super::mutation::MutationTrace::default();
        let result=if updating{
            // The native upsert resolver records the exact preexisting
            // rows and post-statement physical permutation.
            let result=self.view.execute_statement_inner_traced(stmt,returning,Some(&mut trace))?;
            super::foreign::validate_catalog(&self.view.catalog)?;
            result
        }else{self.view.execute_with_returning(stmt,returning)?};
        let after=self.view.catalog.get(&name).ok_or_else(||error("missing inserted table"))?.rows;
        let n=after.checked_sub(before).ok_or_else(||error("insert row count decreased"))?;
        let index=self.indices.get_mut(&name).ok_or_else(||error("missing transaction row index"))?;
        if index.len()!=before{return Err(error("insert row index mismatch"));}
        let touched=if updating{apply_trace(index,trace)?}else{Vec::new()};
        if index.len()!=before{return Err(error("upsert row permutation mismatch"));}
        if n!=0||!touched.is_empty(){
            let ids=allocate(&self.ids,n,PENDING)?;
            Arc::make_mut(index).extend_from_slice(&ids);
            let change=self.writes.entry(name).or_default();
            change.touched.extend(touched);
            change.created.extend(ids.into_iter().map(|row|row.id));
        }
        Ok(result)
    }
    fn track_merge(&mut self,name:String,spec:sql::MergeSpec,returning:Option<Vec<ReturnItem>>,
        source:Option<Entry>)->Result<ResultSet,DatabaseError>{
        let before=self.view.catalog.get(&name).ok_or_else(||error("unknown MERGE target"))?.rows;
        let (result,trace,inserted)=if let Some(source)=source{
            self.view.execute_merge_materialized(name.clone(),spec,source,returning)?
        }else{self.view.execute_merge(name.clone(),spec,returning)?};
        if self.schema_dirty(&name){return Ok(result);}
        let index=self.indices.get_mut(&name).ok_or_else(||error("missing MERGE row index"))?;
        if index.len()!=before{return Err(error("MERGE row index mismatch"));}
        let touched=apply_trace(index,trace)?;
        let ids=allocate(&self.ids,inserted,PENDING)?;
        Arc::make_mut(index).extend_from_slice(&ids);
        if self.view.catalog.get(&name).map_or(true,|entry|entry.rows!=index.len()){
            return Err(error("MERGE output row index mismatch"));
        }
        if !touched.is_empty()||inserted!=0{
            let change=self.writes.entry(name).or_default();
            change.touched.extend(touched);change.created.extend(ids.into_iter().map(|row|row.id));
        }
        Ok(result)
    }
    // The opt-in typed consumer uses the same scoped binder as CTAS
    // and Arrow. Do not execute a second SELECT to infer its schema.
    fn apply_result(&mut self,stmt:Statement,text:&str,typed:bool)
        ->Result<(Vec<super::LogicalType>,ResultSet),DatabaseError>{
        self.apply_result_with_source(stmt,text,typed,None)
    }
    fn apply_result_with_source(&mut self,stmt:Statement,text:&str,typed:bool,source:Option<Entry>)
        ->Result<(Vec<super::LogicalType>,ResultSet),DatabaseError>{
        if !typed{return self.apply_with_source(stmt,text,source).map(|result|(Vec::new(),result));}
        let stmt=match stmt{
            Statement::Select(source)=>return self.view.select_typed(source).and_then(|(types,result)|{
                Self::validate_result_types(&types,&result)?;
                Ok((types,result))
            }),
            other=>other,
        };
        // RETURNING exposes the mutation's existing projection.
        // Resolve its declared domains before modifying any rows.
        let mut types=Vec::new();
        if let Statement::Returning(inner,items)=&stmt{
            let table=match inner.as_ref(){
                Statement::Insert(name,..)|Statement::InsertSelect(name,..)|
                Statement::Update(name,..)|Statement::Delete(name,..)|Statement::Merge(name,..)=>name,
                _=>return Err(error("unsupported typed RETURNING target")),
            };
            let entry=self.view.catalog.get(table).ok_or_else(||error("unknown RETURNING table"))?;
            let merge=match inner.as_ref(){Statement::Merge(_,spec)=>Some(spec),_=>None};
            for item in items{
                match item{
                    ReturnItem::Star=>types.extend(entry.types.iter().copied()),
                    ReturnItem::Column(name,_)=>{
                        if merge.is_some()&&name.qualifier.is_none()&&name.column=="merge_action"{
                            types.push(super::LogicalType::Varchar);continue;
                        }
                        if name.qualifier.as_deref().is_some_and(|q|q!=sql::object_leaf(table)&&
                            !merge.is_some_and(|spec|q==spec.target_alias)){
                            return Err(error("unknown RETURNING qualifier"));
                        }
                        let i=entry.names.iter().position(|n|n==&name.column)
                            .ok_or_else(||error("unknown RETURNING column"))?;
                        types.push(entry.types[i]);
                    }
                }
                if types.len()>256{return Err(error("RETURNING field limit"));}
            }
        }
        let result=self.apply_with_source(stmt,text,source)?;
        Self::validate_result_types(&types,&result)?;
        Ok((types,result))
    }
    fn validate_result_types(types:&[super::LogicalType],result:&ResultSet)->Result<(),DatabaseError>{
        match result{
            ResultSet::Rows{columns,rows} if columns.len()==types.len()&&
                rows.iter().all(|r|r.len()==types.len())=>Ok(()),
            ResultSet::Affected(_) if types.is_empty()=>Ok(()),
            _=>Err(error("native result metadata width mismatch")),
        }
    }
    fn apply(&mut self,stmt:Statement,text:&str)->Result<ResultSet,DatabaseError>{
        self.apply_with_source(stmt,text,None)
    }
    fn apply_with_source(&mut self,stmt:Statement,_text:&str,source:Option<Entry>)->Result<ResultSet,DatabaseError>{
        let Some(stmt)=self.view.resolve_conditional_ddl(stmt)? else{return Ok(ResultSet::Affected(0));};
        let (stmt,returning)=match stmt{
            Statement::Returning(inner,items)=>(*inner,Some(items)),other=>(other,None),
        };
        // Query-derived inputs and conflict arbitration are performed
        // exactly once against the transaction's private snapshot.
        let stmt=match stmt{
            Statement::InsertSelect(name,columns,by_name,source,action)=>
                self.view.prepare_insert_select(name,columns,by_name,source,action)?,
            other=>other,
        };
        match stmt{
            Statement::Update(name,assignments,condition)=>self.track_rows(name,Some(assignments),condition,returning),
            Statement::Delete(name,condition)=>self.track_rows(name,None,condition,returning),
            Statement::Insert(name,columns,rows,action)=>self.track_insert(name,columns,rows,action,returning),
            Statement::Merge(name,spec)=>self.track_merge(name,spec,returning,source),
            other=>{
                // Table DDL participates in the same versioned catalog.
                // Type aliases have global dependency scope and retain a
                // conservative exclusive type-catalog barrier.
                let mut names=Vec::new();
                let global=match &other{
                    Statement::Select(_)=>false,
                    Statement::Create(name,..)|Statement::CreateAs(name,..)|Statement::Drop(name)=>{
                        names.push(name.clone());false
                    }
                    Statement::CreateIndex(_,table,..)=>{names.push(table.clone());false}
                    Statement::DropIndex(index)=>{
                        if let Some(table)=self.view.index_owner(index){names.push(table.to_owned());}
                        false
                    }
                    Statement::Alter(name,action)=>{
                        names.push(name.clone());
                        if let sql::AlterAction::RenameTable(to)=action{names.push(to.clone());}
                        false
                    }
                    _=>true,
                };
                let result=self.view.execute_with_returning(other,returning)?;
                if global{self.type_ddl=true;}
                for name in names{self.mark_schema(name);}
                Ok(result)
            }
        }
    }
}

/// One session with explicit or automatic transactions. On statement
/// failure an explicit transaction is aborted until ROLLBACK (DuckDB 2.0
/// behavior). Dropping a connection discards its uncommitted snapshot.
static NEXT_CLIENT_CONTEXT_ID:AtomicU64=AtomicU64::new(1);
pub struct SqlConnection{
    client_context_id:u64,shared:MvccDatabase,active:Option<Transaction>,random:RandomState,
    #[cfg(feature="arrow")]
    registered_arrow:BTreeMap<String,RegisteredArrow>,
}
// A deferred source is one-shot. A successful first read publishes only
// to this connection's registration cache; a failed read is sticky until
// unregister, so a partially consumed stream is never silently replayed.
#[cfg(feature="arrow")]
enum RegisteredArrow{
    Ready(Entry),
    Source{source:Arc<dyn super::arrow::ArrowScanSource>,schema:arrow_schema::SchemaRef,cache:Option<Entry>},
    Deferred(Box<dyn super::arrow::RecordBatchReader+Send>,arrow_schema::SchemaRef),
    Failed(String),
}
#[cfg(feature="arrow")]
struct DeferredReader(Box<dyn super::arrow::RecordBatchReader+Send>);
#[cfg(feature="arrow")]
impl Iterator for DeferredReader{
    type Item=Result<super::arrow::RecordBatch,arrow_schema::ArrowError>;
    fn next(&mut self)->Option<Self::Item>{self.0.next()}
}
#[cfg(feature="arrow")]
impl super::arrow::RecordBatchReader for DeferredReader{
    fn schema(&self)->arrow_schema::SchemaRef{self.0.schema()}
}
#[cfg(feature="arrow")]
impl RegisteredArrow{
    fn entry(&mut self,name:&str,limits:Limits)->Result<&Entry,DatabaseError>{
        if matches!(self,Self::Deferred(..)){
            let Self::Deferred(reader,schema)=std::mem::replace(self,Self::Failed("Arrow source interrupted".into())) else{unreachable!()};
            if reader.schema().as_ref()!=schema.as_ref(){
                *self=Self::Failed("Arrow source schema changed before first read".into());
                return Err(error("Arrow source schema changed before first read"));
            }
            let mut local=Database::new(limits);
            let result=local.import_arrow("main",name,DeferredReader(reader),super::arrow::ImportMode::Create)
                .and_then(|_|local.catalog.remove(name).ok_or_else(||error("missing Arrow registration")));
            match result{
                Ok(entry)=>*self=Self::Ready(entry),
                Err(e)=>{*self=Self::Failed(format!("{e:?}"));return Err(e);}
            }
        }
        match self{
            Self::Ready(entry)=>Ok(entry),
            Self::Source{source,schema,cache}=>{
                if cache.is_none(){
                    if source.schema().as_ref()!=schema.as_ref(){return Err(error("Arrow source schema changed"));}
                    let reader=source.scan(&super::arrow::scan::all_columns(schema.as_ref())).map_err(|e|error(e.to_string()))?;
                    if reader.schema().as_ref()!=schema.as_ref(){return Err(error("Arrow source schema mismatch"));}
                    let mut local=Database::new(limits);
                    local.import_arrow("main",name,DeferredReader(reader),super::arrow::ImportMode::Create)?;
                    *cache=Some(local.catalog.remove(name).ok_or_else(||error("missing Arrow source table"))?);
                }
                Ok(cache.as_ref().expect("materialized source"))
            }
            Self::Failed(message)=>Err(error(format!("deferred Arrow registration failed: {message}"))),
            Self::Deferred(..)=>unreachable!(),
        }
    }
}
#[cfg(feature="arrow")]
fn needed_registered(view:&Database,registered:&BTreeMap<String,RegisteredArrow>,source:&sql::Select)->BTreeSet<String>{
    // Qualified main names are collected by the parser, including nested
    // queries. If recursive dependency inspection is inconclusive, admit
    // conservatively rather than incorrectly hiding a source.
    registered.keys().filter(|name|{
        source.main_tables.contains(name)||
        super::cte::references(view,source,name,0).map_or(true,|n|n!=0)||
        super::cte::references(view,source,&sql::main_relation_name(name),0).map_or(true,|n|n!=0)
    }).cloned().collect()
}
// Expose only selected connection-owned relations while binding the read.
// They never enter MVCC indices or the WAL.
#[cfg(feature="arrow")]
fn with_registered_arrow<T>(view:&mut Database,registered:&mut BTreeMap<String,RegisteredArrow>,needed:&BTreeSet<String>,
    run:impl FnOnce(&mut Database)->Result<T,DatabaseError>)->Result<T,DatabaseError>{
    let mut entries=Vec::with_capacity(needed.len());
    for name in needed{
        if view.catalog.contains_key(name){return Err(error(format!("registered Arrow name conflicts with catalog: {name}")));}
    }
    for name in needed{
        let entry=registered.get_mut(name).ok_or_else(||error("missing registered Arrow source"))?.entry(name,view.limits)?;
        entries.push((name.clone(),copy_entry(entry)?));
    }
    for (name,entry) in entries{view.catalog.insert(name,entry);}
    let result=run(view);
    for name in needed{view.catalog.remove(name);}
    result
}
#[cfg(feature="arrow")]
fn try_arrow_scan(view:&Database,registered:&BTreeMap<String,RegisteredArrow>,select:&sql::Select,explicit:bool)
    ->Result<Option<super::arrow::ArrowSqlScan>,DatabaseError>{
    if !explicit&&!super::arrow::scan::auto_scan(select){return Ok(None);}
    let Some(name)=super::arrow::scan::relation_name(select)else{return Ok(None);};
    let Some(RegisteredArrow::Source{source,schema,..})=registered.get(name)else{return Ok(None);};
    if view.catalog.contains_key(name){return Err(error(format!("registered Arrow name conflicts with catalog: {name}")));}
    super::arrow::ArrowSqlScan::open(source.as_ref(),schema.clone(),name,select,view.limits)
}
#[cfg(feature="arrow")]
fn query_registered_arrow(view:&mut Database,registered:&mut BTreeMap<String,RegisteredArrow>,query:&str)
    ->Result<super::arrow::RecordBatch,DatabaseError>{
    let stmt=sql::parse_with_types(query,&view.type_aliases).map_err(DatabaseError::Sql)?;
    let Statement::Select(source)=stmt else{return Err(error("Arrow query requires SELECT"));};
    let (types,result)=if let Some(scan)=try_arrow_scan(view,registered,&source,false)?{
        scan.collect_sql()?
    }else{
        let needed=needed_registered(view,registered,&source);
        with_registered_arrow(view,registered,&needed,|view|view.select_typed(source))?
    };
    super::arrow::result_to_arrow(&types,&result,0)
}
#[cfg(feature="arrow")]
fn table_registered_arrow(view:&mut Database,registered:&mut BTreeMap<String,RegisteredArrow>,schema:&str,table:&str)
    ->Result<super::arrow::OwnedArrowTableReader,DatabaseError>{
    let name=table.to_ascii_lowercase();
    let mut needed=BTreeSet::new();
    if schema.eq_ignore_ascii_case("main")&&registered.contains_key(&name){needed.insert(name);}
    with_registered_arrow(view,registered,&needed,|view|view.owned_arrow_table(schema,table))
}
// Registered entries are visible only while evaluating read sources.
// Resolve and materialize the source first, remove the overlay, then
// execute ordinary tracked SQL mutations on the persistent catalog.
#[cfg(feature="arrow")]
fn apply_with_registered(tx:&mut Transaction,registered:&mut BTreeMap<String,RegisteredArrow>,stmt:Statement,text:&str,typed:bool)
    ->Result<(Vec<super::LogicalType>,ResultSet),DatabaseError>{
    if registered.is_empty(){return tx.apply_result(stmt,text,typed);}
    let Some(stmt)=tx.view.resolve_conditional_ddl(stmt)? else{return Ok((Vec::new(),ResultSet::Affected(0)));};
    let (stmt,returning)=match stmt{
        Statement::Returning(inner,items)=>(*inner,Some(items)),
        other=>(other,None),
    };
    let target=match &stmt{
        Statement::Create(name,..)|Statement::CreateAs(name,..)|Statement::Drop(name)|
        Statement::Insert(name,..)|Statement::InsertSelect(name,..)|Statement::Update(name,..)|
        Statement::Delete(name,..)|Statement::Alter(name,..)|Statement::Merge(name,..)=>Some(name),
        Statement::CreateIndex(_,name,..)=>Some(name),
        _=>None,
    };
    if target.is_some_and(|name|registered.contains_key(name))||
        matches!(&stmt,Statement::Alter(_,sql::AlterAction::RenameTable(name)) if registered.contains_key(name)){
        return Err(error("registered Arrow relations are read-only"));
    }
    let stmt=match stmt{
        Statement::Select(source)=>{
            if let Some(scan)=try_arrow_scan(&tx.view,registered,&source,false)?{
                let (types,result)=scan.collect_sql()?;
                return Ok((if typed{types}else{Vec::new()},result));
            }
            let needed=needed_registered(&tx.view,registered,&source);
            return with_registered_arrow(&mut tx.view,registered,&needed,|view|{
                if typed{view.select_typed(source)}else{view.execute_statement(Statement::Select(source)).map(|r|(Vec::new(),r))}
            });
        }
        Statement::InsertSelect(name,columns,by_name,source,action)=>{
            // Resolve the target against the real catalog, not the overlay.
            if !tx.view.catalog.contains_key(&name){return Err(error("unknown table"));}
            let needed=needed_registered(&tx.view,registered,&source);
            with_registered_arrow(&mut tx.view,registered,&needed,|view|view.prepare_insert_select(name,columns,by_name,source,action))?
        }
        Statement::Merge(name,mut spec)=>{
            if !tx.view.catalog.contains_key(&name){return Err(error("unknown MERGE target"));}
            let source=std::mem::replace(&mut spec.source,sql::MergeSource::Table(String::new()));
            let needed=match &source{
                sql::MergeSource::Table(table)=>{
                    let mut needed=BTreeSet::new();
                    if registered.contains_key(table){needed.insert(table.clone());}
                    needed
                }
                sql::MergeSource::Query(query)=>{
                    let Statement::Select(select)=sql::parse_with_types(query,&tx.view.type_aliases)
                        .map_err(DatabaseError::Sql)? else{return Err(error("MERGE source requires a query"));};
                    needed_registered(&tx.view,registered,&select)
                }
            };
            let source=with_registered_arrow(&mut tx.view,registered,&needed,
                |view|super::merge::select_source(view,source))?;
            let stmt=Statement::Merge(name,spec);
            let stmt=if let Some(items)=returning{Statement::Returning(Box::new(stmt),items)}else{stmt};
            return tx.apply_result_with_source(stmt,text,typed,Some(source));
        }
        Statement::CreateAs(name,source)=>{
            let needed=needed_registered(&tx.view,registered,&source);
            let (create,insert)=with_registered_arrow(&mut tx.view,registered,&needed,|view|view.prepare_ctas(name.clone(),source))?;
            let result=tx.view.install_ctas(create,insert)?;
            tx.mark_schema(name);
            return Ok((Vec::new(),result));
        }
        other=>other,
    };
    let stmt=if let Some(items)=returning{Statement::Returning(Box::new(stmt),items)}else{stmt};
    tx.apply_result(stmt,text,typed)
}
impl SqlConnection{
    /// Materialized session-local registration; not published or persisted.
    /// The reader is consumed once and all rows validated before installation.
    /// Registrations are independent of BEGIN/COMMIT/ROLLBACK.
    #[cfg(feature="arrow")]
    pub fn register_arrow<R:super::arrow::RecordBatchReader>(&mut self,name:&str,reader:R)->Result<usize,DatabaseError>{
        let name=name.to_ascii_lowercase();
        if !sql::catalog_identifier(&name){return Err(error("invalid Arrow registration name"));}
        if self.registered_arrow.contains_key(&name){return Err(error("Arrow registration already exists"));}
        if self.registered_arrow.len()>=256{return Err(error("Arrow registration limit"));}
        let limits=if let Some(tx)=self.active.as_ref(){
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            if tx.view.catalog.contains_key(&name){return Err(error("Arrow registration conflicts with catalog"));}
            tx.view.limits
        }else{
            let tx=self.shared.start(self.random.clone())?;
            if tx.view.catalog.contains_key(&name){return Err(error("Arrow registration conflicts with catalog"));}
            tx.view.limits
        };
        let mut local=Database::new(limits);
        let count=local.import_arrow("main",&name,reader,super::arrow::ImportMode::Create)?;
        let entry=local.catalog.remove(&name).ok_or_else(||error("missing Arrow registration"))?;
        self.registered_arrow.insert(name,RegisteredArrow::Ready(entry));
        Ok(count)
    }
    /// Register a schema immediately but consume the owned CPU Arrow
    /// stream only on the first SQL read of this name. Successful reads
    /// are cached as immutable native blocks for repeatable session use.
    /// No row count is known until materialization. The producer must
    /// be Send and must not re-enter this connection from its callbacks.
    #[cfg(feature="arrow")]
    pub fn register_arrow_lazy<R:super::arrow::RecordBatchReader+Send+'static>(&mut self,name:&str,reader:R)->Result<(),DatabaseError>{
        let name=name.to_ascii_lowercase();
        if !sql::catalog_identifier(&name){return Err(error("invalid Arrow registration name"));}
        if self.registered_arrow.contains_key(&name){return Err(error("Arrow registration already exists"));}
        if self.registered_arrow.len()>=256{return Err(error("Arrow registration limit"));}
        if let Some(tx)=self.active.as_ref(){
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            if tx.view.catalog.contains_key(&name){return Err(error("Arrow registration conflicts with catalog"));}
        }else{
            let tx=self.shared.start(self.random.clone())?;
            if tx.view.catalog.contains_key(&name){return Err(error("Arrow registration conflicts with catalog"));}
        }
        let schema=reader.schema();
        super::arrow::registration_schema(schema.as_ref())?;
        self.registered_arrow.insert(name,RegisteredArrow::Deferred(Box::new(reader),schema));
        Ok(())
    }
    /// Register a repeatable, stable Arrow provider with projection and
    /// conservative predicate pushdown. Complex SQL uses a full native
    /// snapshot; eligible single-relation SELECTs stream source blocks.
    #[cfg(feature="arrow")]
    pub fn register_arrow_source(&mut self,name:&str,source:Arc<dyn super::arrow::ArrowScanSource>)->Result<(),DatabaseError>{
        let name=name.to_ascii_lowercase();
        if !sql::catalog_identifier(&name){return Err(error("invalid Arrow registration name"));}
        if self.registered_arrow.contains_key(&name){return Err(error("Arrow registration already exists"));}
        if self.registered_arrow.len()>=256{return Err(error("Arrow registration limit"));}
        if let Some(tx)=self.active.as_ref(){
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            if tx.view.catalog.contains_key(&name){return Err(error("Arrow registration conflicts with catalog"));}
        }else{
            let tx=self.shared.start(self.random.clone())?;
            if tx.view.catalog.contains_key(&name){return Err(error("Arrow registration conflicts with catalog"));}
        }
        let schema=source.schema();
        super::arrow::registration_schema(schema.as_ref())?;
        self.registered_arrow.insert(name,RegisteredArrow::Source{source,schema,cache:None});
        Ok(())
    }
    /// Return an independent bounded-memory SQL scan. No result rows
    /// are buffered on the connection. The scan owns its provider reader;
    /// later iteration failures are reported by the reader, not the
    /// originating transaction. Stable provider relations, registered native
    /// snapshots and ordinary stored tables are supported.
    #[cfg(feature="arrow")]
    pub fn query_arrow_stream(&mut self,query:&str)->Result<super::arrow::ArrowSqlScan,DatabaseError>{
        self.query_arrow_stream_parsed(|aliases|sql::parse_with_types(query,aliases))
    }
    /// Stream a bound SELECT without text substitution. Parameter binding
    /// uses the active transaction's named-type and catalog snapshot.
    #[cfg(feature="arrow")]
    pub fn query_prepared_arrow_stream(&mut self,template:&sql::PreparedSql,values:&[sql::ParameterValue])->Result<super::arrow::ArrowSqlScan,DatabaseError>{
        self.query_arrow_stream_parsed(|aliases|template.parse(values,aliases))
    }
    #[cfg(feature="arrow")]
    fn query_arrow_stream_parsed(&mut self,parse:impl FnOnce(&BTreeMap<String,super::LogicalType>)->Result<Statement,String>)->Result<super::arrow::ArrowSqlScan,DatabaseError>{
        fn open(view:&Database,registered:&mut BTreeMap<String,RegisteredArrow>,stmt:Statement)->Result<super::arrow::ArrowSqlScan,DatabaseError>{
            let Statement::Select(source)=stmt else{return Err(error("Arrow stream requires SELECT"));};
            open_select(view,registered,source,0)
        }
        fn open_select(view:&Database,registered:&mut BTreeMap<String,RegisteredArrow>,mut source:sql::Select,depth:usize)->Result<super::arrow::ArrowSqlScan,DatabaseError>{
            use super::arrow::{ArrowScanSource,ArrowSqlScan,scan::NativeScanSource};
            if depth>64{return Err(error("Arrow compound query nesting limit"));}
            if !source.set_ops.is_empty(){
                if !source.ctes.is_empty(){return Err(error("streaming set CTE scope is not supported"));}
                if super::arrow::scan::set_node_count(&source)>64{return Err(error("Arrow streamed set branch limit"));}
                if super::set_ops::has_named(&source)&&!super::arrow::scan::named_projection_valid(&source){
                    return Err(error("UNION BY NAME expressions require AS aliases"));
                }
                let tail=source.clone();
                let ops=std::mem::take(&mut source.set_ops);
                source.order.clear();source.limit=None;source.offset=0;
                let mut scan=open_select(view,registered,source,depth+1)?;
                for (op,rhs) in ops{
                    let right=open_select(view,registered,rhs,depth+1)?;
                    scan=ArrowSqlScan::combine(scan,right,op,view.limits)?;
                }
                return scan.compound_tail(&tail);
            }
            if super::arrow::scan::scalar_unit(&source){return ArrowSqlScan::scalar(view,source);}
            fn entry(view:&Database,registered:&mut BTreeMap<String,RegisteredArrow>,name:&str)->Result<Entry,DatabaseError>{
                if let Some(reg)=registered.get_mut(name){
                    if view.catalog.contains_key(name){return Err(error(format!("registered Arrow name conflicts with catalog: {name}")));}
                    copy_entry(reg.entry(name,view.limits)?)
                }else{copy_entry(view.catalog.get(name).ok_or_else(||error("unknown Arrow JOIN table"))?)}
            }
            fn provider(view:&Database,registered:&mut BTreeMap<String,RegisteredArrow>,name:&str)->Result<Arc<dyn ArrowScanSource>,DatabaseError>{
                if let Some(RegisteredArrow::Source{source,schema,..})=registered.get(name){
                    if view.catalog.contains_key(name){return Err(error(format!("registered Arrow name conflicts with catalog: {name}")));}
                    if source.schema().as_ref()!=schema.as_ref(){return Err(error("Arrow JOIN source schema changed"));}
                    return Ok(source.clone());
                }
                Ok(Arc::new(NativeScanSource::new(&entry(view,registered,name)?)?))
            }
            if super::arrow::scan::join_chain::candidate(&source){
                let sources=source.relations.iter().map(|r|provider(view,registered,sql::base_relation_name(&r.table)))
                    .collect::<Result<Vec<_>,_>>()?;
                if let Some(scan)=super::arrow::scan::join_chain::open(sources,&source,view.limits)?{return Ok(scan);}
            }
            // Prefer a two-input external path for complex ON shapes
            // not admitted by the old native build/probe adapter, or
            // when either source is too large to retain as a build.
            if super::arrow::scan::partition_join_candidate(&source){
                let threshold=view.limits.max_factor_rows.min(65_536).max(1);
                let spill=super::arrow::scan::join_sources(&source).is_none()||
                    source.relations.iter().any(|r|{
                        let name=sql::base_relation_name(&r.table);
                        match registered.get(name){
                            Some(RegisteredArrow::Source{..})=>true,
                            Some(RegisteredArrow::Ready(e))=>e.rows>threshold,
                            _=>view.catalog.get(name).is_some_and(|e|e.rows>threshold),
                        }
                    });
                if spill{
                    let left=provider(view,registered,sql::base_relation_name(&source.relations[0].table))?;
                    let right=provider(view,registered,sql::base_relation_name(&source.relations[1].table))?;
                    if let Some(scan)=ArrowSqlScan::open_partition_join(left.as_ref(),right.as_ref(),&source,view.limits)?{return Ok(scan);}
                }
            }
            if let Some((probe,build))=super::arrow::scan::join_sources(&source){
                let build=build.into_iter().map(|name|entry(view,registered,name)).collect::<Result<Vec<_>,_>>()?;
                if let Some(RegisteredArrow::Source{source:provider,schema,..})=registered.get(probe){
                    if view.catalog.contains_key(probe){return Err(error(format!("registered Arrow name conflicts with catalog: {probe}")));}
                    if provider.schema().as_ref()!=schema.as_ref(){return Err(error("Arrow JOIN source schema changed"));}
                    return ArrowSqlScan::open_join(provider.as_ref(),build,&source,view.limits);
                }
                let probe=entry(view,registered,probe)?;
                let provider=NativeScanSource::new(&probe)?;
                return ArrowSqlScan::open_join(&provider,build,&source,view.limits);
            }
            if let Some(scan)=try_arrow_scan(view,registered,&source,true)?{return Ok(scan);}
            let unsupported=||error("query requires general materialized SQL execution");
            let name=super::arrow::scan::relation_name(&source).ok_or_else(unsupported)?;
            // Never reopen a repeatable external provider through a
            // materialized fallback when its SQL shape is unsupported.
            let entry=if let Some(reg)=registered.get_mut(name){
                if view.catalog.contains_key(name){return Err(error(format!("registered Arrow name conflicts with catalog: {name}")));}
                if matches!(reg,RegisteredArrow::Source{..}){return Err(unsupported());}
                reg.entry(name,view.limits)?
            }else{
                view.catalog.get(name).ok_or_else(||error("unknown Arrow scan table"))?
            };
            let native=NativeScanSource::new(entry)?;
            ArrowSqlScan::open(&native,native.schema(),name,&source,view.limits)?.ok_or_else(unsupported)
        }
        if let Some(tx)=self.active.as_mut(){
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            let result=parse(&tx.view.type_aliases).map_err(DatabaseError::Sql).and_then(|stmt|open(&tx.view,&mut self.registered_arrow,stmt));
            if result.is_err(){tx.failed=true;}
            result
        }else{
            let tx=self.shared.start(self.random.clone())?;
            let stmt=parse(&tx.view.type_aliases).map_err(DatabaseError::Sql)?;
            open(&tx.view,&mut self.registered_arrow,stmt)
        }
    }
    #[cfg(feature="arrow")]
    pub fn unregister_arrow(&mut self,name:&str)->Result<(),DatabaseError>{
        self.registered_arrow.remove(&name.to_ascii_lowercase()).map(|_|())
            .ok_or_else(||error("unknown Arrow registration"))
    }
    #[cfg(feature="arrow")]
    pub fn query_arrow(&mut self,query:&str)->Result<super::arrow::RecordBatch,DatabaseError>{
        if let Some(tx)=self.active.as_mut(){
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            let result=query_registered_arrow(&mut tx.view,&mut self.registered_arrow,query);
            if result.is_err(){tx.failed=true;}
            result
        }else{
            let mut tx=self.shared.start(self.random.clone())?;
            query_registered_arrow(&mut tx.view,&mut self.registered_arrow,query)
        }
    }
    #[cfg(feature="arrow")]
    pub fn arrow_table(&mut self,schema:&str,table:&str)->Result<super::arrow::OwnedArrowTableReader,DatabaseError>{
        if let Some(tx)=self.active.as_mut(){
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            let result=table_registered_arrow(&mut tx.view,&mut self.registered_arrow,schema,table);
            if result.is_err(){tx.failed=true;}
            result
        }else{
            let mut tx=self.shared.start(self.random.clone())?;
            table_registered_arrow(&mut tx.view,&mut self.registered_arrow,schema,table)
        }
    }
    #[cfg(feature="arrow")]
    pub fn import_arrow<R:super::arrow::RecordBatchReader>(&mut self,schema:&str,table:&str,reader:R,mode:super::arrow::ImportMode)->Result<usize,DatabaseError>{
        if schema.eq_ignore_ascii_case("main")&&self.registered_arrow.contains_key(&table.to_ascii_lowercase()){
            if let Some(tx)=self.active.as_mut(){tx.failed=true;}
            return Err(error("registered Arrow relations are read-only"));
        }
        if let Some(tx)=self.active.as_mut(){
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            let result=tx.import_arrow(schema,table,reader,mode).and_then(|n|{self.shared.reserve(tx)?;Ok(n)});
            if result.is_err(){tx.failed=true;}
            result
        }else{
            let mut tx=self.shared.start(self.random.clone())?;
            let n=tx.import_arrow(schema,table,reader,mode)?;
            self.shared.reserve(&tx)?;self.shared.publish(&mut tx)?;Ok(n)
        }
    }
    /// Inspect the current transaction's catalog, or the committed catalog.
    pub fn catalog_objects(&self)->Result<Vec<(String,String,String)>,DatabaseError>{
        fn collect(db:&Database)->Vec<(String,String,String)>{
            let mut rows=Vec::new();
            for key in db.catalog.keys(){
                if let Some((schema,name))=sql::object_parts(key){
                    rows.push((schema.into(),name.into(),"table".into()));
                }
            }
            for key in db.index_names(){
                if let Some((schema,name))=sql::object_parts(&key){
                    rows.push((schema.into(),name.into(),"index".into()));
                }
            }
            rows
        }
        let mut rows=if let Some(tx)=&self.active{
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            collect(&tx.view)
        }else{
            let state=self.shared.lock()?;
            collect(state.backend.committed()?)
        };
        #[cfg(feature="arrow")]
        for name in self.registered_arrow.keys(){
            if let Some((schema,name))=sql::object_parts(name){
                rows.push((schema.into(),name.into(),"table".into()));
            }
        }
        rows.sort();rows.dedup();Ok(rows)
    }
    /// Stream a logical native SQL export from one coherent snapshot.
    /// No LIMIT or result-row cap is applied to stored rows.
    /// Named types are expanded structurally, as in the catalog.
    pub fn export_sql(&self, include_data:bool, matches:impl Fn(&str)->bool,
        mut emit:impl FnMut(&str)->Result<(),DatabaseError>)->Result<(),DatabaseError>{
        fn qualified(key:&str)->Result<String,DatabaseError>{
            let (schema,name)=sql::object_parts(key).ok_or_else(||error("invalid catalog object name"))?;
            Ok(format!("{}.{}",sql::delimited_identifier(schema),sql::delimited_identifier(name)))
        }
        fn type_sql(t:super::LogicalType)->Result<String,DatabaseError>{
            use super::LogicalType as T;
            Ok(match t{
                T::HugeInt=>"HUGEINT".into(),T::UHugeInt=>"UHUGEINT".into(),
                T::Date=>"DATE".into(),T::Time=>"TIME".into(),T::Timestamp=>"TIMESTAMP".into(),
                T::TimestampS=>"TIMESTAMP_S".into(),T::TimestampMs=>"TIMESTAMP_MS".into(),
                T::TimestampNs=>"TIMESTAMP_NS".into(),T::TimestampTz=>"TIMESTAMPTZ".into(),
                T::TimeTz=>"TIMETZ".into(),T::Interval=>"INTERVAL".into(),T::Uuid=>"UUID".into(),
                T::BitString=>"BITSTRING".into(),
                _=>crate::nested::catalog_sql_type(t).map_err(|e|error(format!("cannot export SQL type: {e:?}")))?,
            })
        }
        fn literal(v:super::Value)->Result<String,DatabaseError>{
            match super::insert_input_from_value(v)?{
                InsertCell::Value(None)=>Ok("NULL".into()),
                InsertCell::Value(Some(Input::Number(n)))=>Ok(n.to_string()),
                InsertCell::Value(Some(Input::Real(s)))=>Ok(s),
                InsertCell::Value(Some(Input::Structured(p)))=>Ok(p.sql_literal()),
                InsertCell::Value(Some(Input::Text(s)))=>Ok(format!("'{}'",s.replace('\'',"''"))),
                InsertCell::Default=>Err(error("unexpected default marker in SQL export")),
            }
        }
        fn names<'a>(values:impl Iterator<Item=&'a String>)->String{
            values.map(|n|sql::delimited_identifier(n)).collect::<Vec<_>>().join(", ")
        }
        fn run(db:&Database,include_data:bool,matches:&impl Fn(&str)->bool,
            emit:&mut impl FnMut(&str)->Result<(),DatabaseError>)->Result<(),DatabaseError>{
            let mut selected=BTreeSet::new();
            for key in db.catalog.keys(){
                let Some((schema,name))=sql::object_parts(key)else{continue;};
                let display=if schema=="main"{name.to_owned()}else{format!("{schema}.{name}")};
                if matches(&display){selected.insert(key.clone());}
            }
            // Parent-first order for both DDL and data. A dependency cycle
            // cannot be faithfully recreated by this exporter.
            let mut pending=selected.clone();
            let mut order=Vec::new();
            while !pending.is_empty(){
                let ready=pending.iter().find(|key|db.catalog[*key].foreign.iter()
                    .all(|fk|&fk.parent==*key||!pending.contains(&fk.parent))).cloned();
                let key=ready.ok_or_else(||error("cyclic foreign keys cannot be exported"))?;
                pending.remove(&key);order.push(key);
            }
            let mut ddl=Vec::new();let mut indexes=Vec::new();
            for schema in db.schema_names().filter(|s|*s!="main"){
                ddl.push(format!("CREATE SCHEMA IF NOT EXISTS {};",sql::delimited_identifier(schema)));
            }
            for (key,t) in &db.type_aliases{
                ddl.push(format!("CREATE TYPE {} AS {};",qualified(key)?,type_sql(*t)?));
            }
            for key in &order{
                let e=&db.catalog[key];
                let defaults=crate::predicate::PredicateBlock::new(1,e.defaults.iter().map(|&v|vec![v]).collect(),cache_limit())
                    .map_err(|err|error(format!("invalid export default: {err:?}")))?;
                let mut lane=0;let mut columns=Vec::new();
                for (i,&ty) in e.types.iter().enumerate(){
                    let mut column=format!("{} {}",sql::delimited_identifier(&e.names[i]),type_sql(ty)?);
                    let value=super::wide_select::read_value_at(&defaults,ty,&e.dictionary,lane,0);
                    if value!=super::Value::Null{column.push_str(&format!(" DEFAULT {}",literal(value)?));}
                    if e.not_null[i]{column.push_str(" NOT NULL");}
                    columns.push(column);lane+=if ty.is_wide(){2}else{1};
                }
                for k in &e.keys{
                    let terms=match &k.expressions{
                        Some(v)=>{
                            // Expression descriptors use canonical cN dependency slots,
                            // not the table's SQL column names. Decode whole tokens
                            // (c1 must never match c10) and quote the real identifiers.
                            let mut terms=Vec::with_capacity(v.len());
                            for source in v{
                                let separator=|ch:char|!ch.is_ascii_alphanumeric()&&ch!='_';
                                let mut expression=String::new();
                                for part in source.split_inclusive(separator){
                                    let token=part.trim_end_matches(separator);
                                    if let Some(slot)=token.strip_prefix('c').filter(|s|!s.is_empty()&&s.bytes().all(|b|b.is_ascii_digit())){
                                        let column=slot.parse::<usize>().ok().and_then(|i|k.columns.get(i))
                                            .and_then(|&i|e.names.get(i))
                                            .ok_or_else(||error("invalid stored index dependency in SQL export"))?;
                                        expression.push_str(&sql::delimited_identifier(column));
                                    }else{expression.push_str(token);}
                                    expression.push_str(&part[token.len()..]);
                                }
                                terms.push(expression);
                            }
                            terms.join(", ")
                        },
                        None=>names(k.columns.iter().map(|&i|&e.names[i])),
                    };
                    if let Some(name)=&k.index_name{
                        let (schema,_)=sql::object_parts(key).ok_or_else(||error("invalid index owner"))?;
                        let idx=qualified(&sql::object_key(schema,name))?;
                        indexes.push(format!("CREATE {}INDEX {idx} ON {} ({terms});",
                            if k.unique{"UNIQUE "}else{""},qualified(key)?));
                    }else{
                        columns.push(format!("{} ({terms}){}",if k.primary{"PRIMARY KEY"}else{"UNIQUE"},
                            if k.deferred{" DEFERRED"}else{""}));
                    }
                }
                for check in &e.checks{columns.push(format!("CHECK ({check})"));}
                for fk in &e.foreign{
                    columns.push(format!("FOREIGN KEY ({}) REFERENCES {} ({})",
                        names(fk.columns.iter()),qualified(&fk.parent)?,names(fk.referenced.iter())));
                }
                ddl.push(format!("CREATE TABLE {} ({});",qualified(key)?,columns.join(", ")));
            }
            for statement in &ddl{emit(statement)?;}
            if include_data{
                for key in &order{
                    let e=&db.catalog[key];let name=qualified(key)?;
                    // Keep self-referential row order independent of physical
                    // layout by rejecting unsupported self-referential dumps.
                    if e.foreign.iter().any(|fk|&fk.parent==key)&&e.rows!=0{
                        return Err(error("self-referential table data export requires dependency ordering"));
                    }
                    for block_id in 0..e.table.block_count(){
                        let block=e.table.block_at(block_id)?;
                        for row in 0..block.row_count(){
                            let mut values=Vec::with_capacity(e.types.len());let mut lane=0;
                            for &ty in &e.types{
                                values.push(literal(super::wide_select::read_value_at(&block,ty,&e.dictionary,lane,row))?);
                                lane+=if ty.is_wide(){2}else{1};
                            }
                            emit(&format!("INSERT INTO {name} VALUES ({});",values.join(", ")))?;
                        }
                    }
                }
            }
            for statement in &indexes{emit(statement)?;}
            Ok(())
        }
        if let Some(tx)=&self.active{
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            run(&tx.view,include_data,&matches,&mut emit)
        }else{
            let state=self.shared.lock()?;
            let view=snapshot(state.backend.committed()?)?;
            drop(state);
            run(&view,include_data,&matches,&mut emit)
        }
    }

    /// Metadata-only parameter inference in the connection's current
    /// catalog snapshot, never by executing a speculative query.
    pub(crate) fn infer_prepared_parameters(&self,template:&sql::PreparedSql)
        ->Result<Vec<Option<super::LogicalType>>,DatabaseError>{
        // Parser name lookup and signature inspection share an immutable
        // registration snapshot; neither invokes a foreign callback.
        let _scope=self.shared.foreign_scalars.enter(self.client_context_id).map_err(DatabaseError::Sql)?;
        fn infer(db:&Database,template:&sql::PreparedSql)->Vec<Option<super::LogicalType>>{
            template.infer_parameter_types(&db.type_aliases,|name|{
                db.catalog.get(name).map(|e|e.names.iter().cloned().zip(e.types.iter().copied()).collect())
            })
        }
        if let Some(tx)=&self.active{
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            return Ok(infer(&tx.view,template));
        }
        let state=self.shared.lock()?;
        Ok(infer(state.backend.committed()?,template))
    }

    /// Snapshot-only table description for native foreign interfaces.
    /// The stored default coordinate is returned as presence, not a
    /// fabricated SQL expression. Explicit DEFAULT NULL and absence are
    /// currently indistinguishable in the catalog.
    pub(crate) fn native_table_description(&self,schema:&str,table:&str)
        ->Result<Vec<(String,super::LogicalType,bool)>,DatabaseError>{
        fn collect(db:&Database,key:&str)->Result<Vec<(String,super::LogicalType,bool)>,DatabaseError>{
            let e=db.catalog.get(key).ok_or_else(||error("unknown table"))?;
            let mut lane=0usize;let mut result=Vec::with_capacity(e.names.len());
            for (name,&ty) in e.names.iter().zip(&e.types){
                let has=e.defaults.get(lane).is_some_and(Option::is_some);
                result.push((name.clone(),ty,has));
                lane+=if ty.is_wide(){2}else{1};
            }
            Ok(result)
        }
        let key=sql::object_key(schema,table);
        if let Some(tx)=&self.active{
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            collect(&tx.view,&key)
        }else{
            let state=self.shared.lock()?;
            collect(state.backend.committed()?,&key)
        }
    }

    pub(crate) fn client_context_id(&self)->u64{self.client_context_id}
    /// Admit a C logical type alias through exactly the same durable
    /// catalog and transaction checks as CREATE TYPE.
    pub(crate) fn register_native_type_alias(&mut self,name:&str,ty:super::LogicalType)->Result<(),DatabaseError>{
        if !sql::catalog_identifier(name){return Err(error("invalid type alias"));}
        self.execute_parsed("",false,|_|Ok(Statement::CreateType(name.to_owned(),ty)))?;
        Ok(())
    }
    pub(crate) fn register_foreign_cast(&self,spec:crate::bindings::foreign_scalar::CastSpec)->Result<(),DatabaseError>{
        if self.active.is_some(){return Err(error("foreign cast registration requires autocommit"));}
        self.shared.foreign_scalars.register_cast(spec).map_err(DatabaseError::Sql)
    }
    pub(crate) fn register_foreign_scalars(&self,specs:Vec<crate::bindings::foreign_scalar::ScalarSpec>)->Result<(),DatabaseError>{
        if self.active.is_some(){return Err(error("foreign scalar registration requires autocommit"));}
        self.shared.foreign_scalars.register(specs).map_err(DatabaseError::Sql)
    }
    pub fn catalog_schemas(&self)->Result<Vec<String>,DatabaseError>{
        if let Some(tx)=&self.active{
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            return Ok(tx.view.schema_names().map(str::to_owned).collect());
        }
        let state=self.shared.lock()?;
        Ok(state.backend.committed()?.schema_names().map(str::to_owned).collect())
    }

    pub fn in_transaction(&self)->bool{self.active.is_some()}
    pub fn is_aborted(&self)->bool{self.active.as_ref().is_some_and(|tx|tx.failed)}
    pub fn begin(&mut self)->Result<(),DatabaseError>{
        if self.active.is_some(){return Err(error("transaction already active"));}
        self.active=Some(self.shared.start(self.random.clone())?);Ok(())
    }
    pub fn rollback(&mut self)->Result<(),DatabaseError>{
        self.active.take().ok_or_else(||error("no active transaction"))?;Ok(())
    }
    pub fn commit(&mut self)->Result<(),DatabaseError>{
        let tx=self.active.as_mut().ok_or_else(||error("no active transaction"))?;
        if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
        match self.shared.publish(tx){
            Ok(())=>{self.active=None;Ok(())},
            Err(e)=>{tx.failed=true;Err(e)},
        }
    }
    /// Execute a SQL 2.0 batch in order and return its last result.
    /// Each statement autocommits unless BEGIN opened a transaction.
    /// Stop at the first error; previously committed statements stay.
    pub fn execute(&mut self,text:&str)->Result<ResultSet,DatabaseError>{
        let mut last=ResultSet::Affected(0);
        self.execute_batch(text,|result|last=result)?;
        Ok(last)
    }
    /// Stream every statement result to the caller without retaining
    /// an unbounded collection of materialized results across a batch.
    pub fn execute_batch(&mut self,text:&str,mut emit:impl FnMut(ResultSet))->Result<usize,DatabaseError>{
        self.execute_batch_mode(text,false,|_,result|emit(result))
    }
    /// Return the final batch result and its bound logical domains.
    /// No row sampling; metadata for empty results is retained.
    pub fn execute_typed(&mut self,text:&str)->Result<(Vec<super::LogicalType>,ResultSet),DatabaseError>{
        let mut last=(Vec::new(),ResultSet::Affected(0));
        self.execute_batch_mode(text,true,|types,result|last=(types,result))?;
        Ok(last)
    }
    fn execute_batch_mode(&mut self,text:&str,typed:bool,mut emit:impl FnMut(Vec<super::LogicalType>,ResultSet))
        ->Result<usize,DatabaseError>{
        let mut batch=sql::SqlBatch::new(text);
        let mut executed=0usize;
        loop{
            let statement=match batch.next(){
                Ok(Some(s))=>s,
                Ok(None)=>return Ok(executed),
                Err(e)=>{
                    if let Some(tx)=self.active.as_mut(){tx.failed=true;}
                    return Err(DatabaseError::Sql(e));
                }
            };
            let (types,result)=self.execute_one(statement,typed)?;
            executed=executed.checked_add(1).ok_or_else(||error("SQL batch statement count overflow"))?;
            emit(types,result);
        }
    }
    fn execute_one(&mut self,text:&str,typed:bool)->Result<(Vec<super::LogicalType>,ResultSet),DatabaseError>{
        let checkpoint=match sql::checkpoint_command(text){
            Ok(command)=>command,
            Err(e)=>{
                if let Some(tx)=self.active.as_mut(){tx.failed=true;}
                return Err(DatabaseError::Sql(e));
            }
        };
        if let Some(force)=checkpoint{
            // A connection must never wait for its own transaction.
            if let Some(tx)=self.active.as_mut(){
                tx.failed=true;
                return Err(error("CHECKPOINT is not allowed inside an active transaction"));
            }
            self.shared.sql_checkpoint(force)?;
            return Ok((Vec::new(),ResultSet::Affected(0)));
        }
        self.execute_parsed(text,typed,|aliases|sql::parse_with_types(text,aliases))
    }
    /// Typed bulk admission for foreign appender interfaces. Each call is
    /// one ordinary INSERT statement in the current MVCC transaction.
    /// None selects DEFAULT, Some(Value::Null) selects explicit SQL NULL.
    /// The caller's column/type snapshot is revalidated before mutation.
    pub(crate) fn append_native_rows(&mut self,schema:&str,table:&str,
        columns:&[(String,super::LogicalType)],rows:&[Vec<Option<super::Value>>])
        ->Result<usize,DatabaseError>{
        if rows.len()>4096||columns.is_empty()||columns.len()>256||
            (schema!="main"&&!sql::schema_name_valid(schema))||!sql::catalog_identifier(table)||
            columns.iter().any(|(n,_)|!sql::catalog_identifier(n))||
            rows.iter().any(|row|row.len()!=columns.len()){
            return Err(error("invalid native appender batch"));
        }
        let name=sql::object_key(schema,table);
        // Bind current catalog once, under the same snapshot used for the
        // actual write. A prior ALTER cannot silently redirect positional data.
        let validate_schema=|db:&Database|->Result<(),DatabaseError>{
            let entry=db.catalog.get(&name).ok_or_else(||error("unknown appender target"))?;
            let mut seen=BTreeSet::new();
            for (column,expected) in columns{
                let i=entry.names.iter().position(|n|n==column).ok_or_else(||error("appender column disappeared"))?;
                if entry.types[i]!=*expected||!seen.insert(i){return Err(error("appender target schema changed"));}
            }
            Ok(())
        };
        let build=||->Result<Statement,DatabaseError>{
            let mut cells=Vec::with_capacity(rows.len());
            for row in rows{
                let mut out=Vec::with_capacity(row.len());
                for value in row{
                    let cell=match value{
                        None=>InsertCell::Default,
                        Some(super::Value::Nested(schema,bytes))=>{
                            let schema=crate::nested::NestedType::decode_schema(schema)
                                .map_err(|e|error(format!("appender nested schema: {e:?}")))?;
                            let v=schema.decode_value(bytes).map_err(|e|error(format!("appender nested value: {e:?}")))?;
                            let parameter=sql::StructuredParameter::new(&schema,&v).map_err(error)?;
                            InsertCell::Value(Some(Input::Structured(parameter)))
                        }
                        Some(v)=>super::insert_input_from_value(v.clone())?,
                    };
                    out.push(cell);
                }
                cells.push(out);
            }
            Ok(Statement::Insert(name.clone(),Some(columns.iter().map(|(n,_)|n.clone()).collect()),cells,ConflictAction::Error))
        };
        if rows.is_empty(){return Ok(0);}
        // Mirror execute_parsed_checked's write path, validating the table
        // descriptor before constructing the INSERT in the selected view.
        let result=if let Some(tx)=self.active.as_mut(){
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            let result:Result<_,DatabaseError>=(||{
                validate_schema(&tx.view)?;
                let result=tx.apply_result(build()?,"",false)?;
                self.shared.reserve(tx)?;
                Ok(result)
            })();
            if result.is_err(){tx.failed=true;}
            result?
        }else{
            let mut tx=self.shared.start(self.random.clone())?;
            validate_schema(&tx.view)?;
            let result=tx.apply_result(build()?,"",false)?;
            self.shared.reserve(&tx)?;
            self.shared.publish(&mut tx)?;
            result
        };
        match result.1{ResultSet::Affected(n)=>Ok(n),_=>Err(error("native appender returned a result set"))}
    }
    /// Rebind against the active snapshot, without interpolating SQL.
    pub fn execute_prepared(&mut self,statement:&sql::PreparedSql,values:&[sql::ParameterValue])->Result<ResultSet,DatabaseError>{
        self.execute_parsed("",false,|aliases|statement.parse(values,aliases)).map(|(_,result)|result)
    }
    /// Execute a non-RETURNING mutation. Check the bound AST before
    /// any SQL write, in the same snapshot used for actual execution.
    /// Used by clients that cannot accept result sets in parameter arrays.
    pub fn execute_prepared_affected(&mut self,statement:&sql::PreparedSql,values:&[sql::ParameterValue])->Result<usize,DatabaseError>{
        let (_,result)=self.execute_parsed("",false,|aliases|{
            let stmt=statement.parse(values,aliases)?;
            if !matches!(&stmt,Statement::Insert(..)|Statement::InsertSelect(..)|Statement::Update(..)|Statement::Delete(..)){
                return Err("parameter arrays require INSERT, UPDATE or DELETE without RETURNING".into());
            }
            Ok(stmt)
        })?;
        match result{ResultSet::Affected(n)=>Ok(n),_=>Err(error("mutation unexpectedly returned rows"))}
    }
    pub fn execute_prepared_typed(&mut self,statement:&sql::PreparedSql,values:&[sql::ParameterValue])
        ->Result<(Vec<super::LogicalType>,ResultSet),DatabaseError>{
        self.execute_parsed("",true,|aliases|statement.parse(values,aliases))
    }
    /// One prepared execution with a retained-result budget. Validation
    /// occurs after evaluation but before reservation/publication.
    /// A failed RETURNING budget check cannot commit its mutation.
    pub fn execute_prepared_bounded(&mut self,statement:&sql::PreparedSql,values:&[sql::ParameterValue],budget:usize)
        ->Result<(Vec<super::LogicalType>,ResultSet,usize),DatabaseError>{
        let charge=std::cell::Cell::new(0);
        let (types,result)=self.execute_parsed_checked("",true,|aliases|statement.parse(values,aliases),|result|{
            charge.set(result_budget::charge(&result.0,&result.1,budget)?);Ok(())
        })?;
        Ok((types,result,charge.get()))
    }
    fn execute_parsed(&mut self,text:&str,typed:bool,parse:impl Fn(&BTreeMap<String,super::LogicalType>)->Result<Statement,String>)
        ->Result<(Vec<super::LogicalType>,ResultSet),DatabaseError>{
        self.execute_parsed_checked(text,typed,parse,|_|Ok(()))
    }
    fn execute_parsed_checked(&mut self,text:&str,typed:bool,
        parse:impl Fn(&BTreeMap<String,super::LogicalType>)->Result<Statement,String>,
        validate:impl Fn(&(Vec<super::LogicalType>,ResultSet))->Result<(),DatabaseError>)
        ->Result<(Vec<super::LogicalType>,ResultSet),DatabaseError>{
        let scope=self.shared.foreign_scalars.enter(self.client_context_id).map_err(DatabaseError::Sql)?;
        let parse=|aliases:&BTreeMap<String,super::LogicalType>|->Result<Statement,String>{
            let statement=parse(aliases)?;
            if !matches!(&statement,Statement::Select(_)){
                if scope.used(){return Err("foreign scalar calls are restricted to SELECT".into());}
                scope.disable();
            }
            Ok(statement)
        };
        if self.active.is_some(){
            let parsed={
                let tx=self.active.as_ref().expect("active");
                parse(&tx.view.type_aliases).map_err(DatabaseError::Sql)
            };
            let stmt=match parsed{Ok(s)=>s,Err(e)=>{
                self.active.as_mut().expect("active").failed=true;return Err(e);
            }};
            match stmt{
                Statement::Rollback=>{self.rollback()?;Ok((Vec::new(),ResultSet::Affected(0)))},
                Statement::Commit=>{self.commit()?;Ok((Vec::new(),ResultSet::Affected(0)))},
                other=>{
                    let tx=self.active.as_mut().expect("active");
                    if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
                    let result=if matches!(&other,Statement::Begin){
                        Err(error("transaction already active"))
                    }else{
                        let write=!matches!(&other,Statement::Select(_));
                        #[cfg(feature="arrow")]
                        let applied=apply_with_registered(tx,&mut self.registered_arrow,other,text,typed);
                        #[cfg(not(feature="arrow"))]
                        let applied=tx.apply_result(other,text,typed);
                        applied.and_then(|result|{
                            validate(&result)?;
                            if write{self.shared.reserve(tx)?;}
                            Ok(result)
                        })
                    };
                    if result.is_err(){tx.failed=true;}
                    result
                }
            }
        }else{
            let mut tx=self.shared.start(self.random.clone())?;
            let stmt=parse(&tx.view.type_aliases).map_err(DatabaseError::Sql)?;
            match stmt{
                Statement::Begin=>{self.active=Some(tx);Ok((Vec::new(),ResultSet::Affected(0)))},
                Statement::Commit|Statement::Rollback=>Err(error("no active transaction")),
                other=>{
                    let write=!matches!(&other,Statement::Select(_));
                    #[cfg(feature="arrow")]
                    let result=apply_with_registered(&mut tx,&mut self.registered_arrow,other,text,typed)?;
                    #[cfg(not(feature="arrow"))]
                    let result=tx.apply_result(other,text,typed)?;
                    validate(&result)?;
                    if write{self.shared.reserve(&tx)?;}
                    self.shared.publish(&mut tx)?;Ok(result)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::database::Value;
    fn rows(c:&mut SqlConnection,q:&str)->Vec<Vec<Value>>{
        match c.execute(q).unwrap(){ResultSet::Rows{rows,..}=>rows,_=>panic!("expected rows")}
    }
    fn count(c:&mut SqlConnection,t:&str)->u128{
        match &rows(c,&format!("SELECT COUNT(*) FROM {t}"))[0][0]{Value::Count(n)=>*n,_=>panic!("expected count")}
    }
    #[test]
    fn repeatable_read_and_read_own_writes(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (x BIGINT)").unwrap();
        a.execute("BEGIN").unwrap();b.execute("INSERT INTO t VALUES (1)").unwrap();
        assert_eq!(count(&mut a,"t"),0);
        a.execute("INSERT INTO t VALUES (2)").unwrap();
        assert_eq!(count(&mut a,"t"),1);assert_eq!(count(&mut b,"t"),1);
        a.execute("COMMIT").unwrap();assert_eq!(count(&mut b,"t"),2);
    }
    #[test]
    fn conflicting_writes_abort_without_lost_update(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (x BIGINT)").unwrap();a.execute("INSERT INTO t VALUES (1)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("UPDATE t SET x=2").unwrap();
        assert!(b.execute("UPDATE t SET x=3").is_err());assert!(b.is_aborted());
        a.commit().unwrap();assert!(b.commit().is_err());
        assert!(b.execute("SELECT x FROM t").is_err());b.rollback().unwrap();
        assert_eq!(rows(&mut b,"SELECT x FROM t"),vec![vec![Value::Integer(2)]]);
    }
    #[test]
    fn independent_tables_merge(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (x BIGINT)").unwrap();a.execute("CREATE TABLE u (x BIGINT)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("INSERT INTO t VALUES (1)").unwrap();b.execute("INSERT INTO u VALUES (2)").unwrap();
        a.commit().unwrap();b.commit().unwrap();
        assert_eq!(count(&mut a,"t"),1);assert_eq!(count(&mut a,"u"),1);
    }
    #[test]
    fn concurrent_literal_appends_and_unique_collision(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (x BIGINT PRIMARY KEY)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("INSERT INTO t VALUES (1)").unwrap();b.execute("INSERT INTO t VALUES (2)").unwrap();
        a.commit().unwrap();b.commit().unwrap();assert_eq!(count(&mut a,"t"),2);
        a.begin().unwrap();b.begin().unwrap();
        a.execute("INSERT INTO t VALUES (3)").unwrap();b.execute("INSERT INTO t VALUES (3)").unwrap();
        a.commit().unwrap();assert!(b.commit().is_err());b.rollback().unwrap();
        assert_eq!(count(&mut a,"t"),3);
    }
    #[test]
    fn ddl_rollback_and_failed_statement(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.begin().unwrap();a.execute("CREATE TABLE t (x BIGINT)").unwrap();
        assert!(b.execute("SELECT x FROM t").is_err());a.rollback().unwrap();
        assert!(a.execute("SELECT x FROM t").is_err());
        a.execute("CREATE TABLE t (x BIGINT)").unwrap();a.begin().unwrap();
        a.execute("INSERT INTO t VALUES (1)").unwrap();
        assert!(a.execute("INSERT INTO missing VALUES (2)").is_err());
        assert!(a.commit().is_err());a.rollback().unwrap();assert_eq!(count(&mut b,"t"),0);
    }
    #[test]
    fn schema_conflict_and_read_only_snapshot(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (x BIGINT)").unwrap();
        a.begin().unwrap();b.execute("ALTER TABLE t ADD COLUMN y BIGINT").unwrap();
        assert_eq!(count(&mut a,"t"),0);a.commit().unwrap();
        a.begin().unwrap();a.execute("INSERT INTO t VALUES (1,2)").unwrap();
        assert!(b.execute("ALTER TABLE t ADD COLUMN z BIGINT").is_err());
        a.commit().unwrap();assert_eq!(count(&mut b,"t"),1);
        a.begin().unwrap();b.execute("ALTER TABLE t ADD COLUMN z BIGINT").unwrap();
        assert!(a.execute("INSERT INTO t VALUES (3,4)").is_err());
        assert!(a.is_aborted());a.rollback().unwrap();
    }
    #[test]
    fn foreign_key_race_is_rejected(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE p (id BIGINT PRIMARY KEY)").unwrap();
        a.execute("CREATE TABLE c (id BIGINT REFERENCES p(id))").unwrap();
        a.execute("INSERT INTO p VALUES (1)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("DELETE FROM p WHERE id=1").unwrap();b.execute("INSERT INTO c VALUES (1)").unwrap();
        a.commit().unwrap();assert!(b.commit().is_err());b.rollback().unwrap();
        assert_eq!(count(&mut a,"c"),0);
    }
    #[test]
    fn independent_threads(){
        let db=MvccDatabase::default();let mut setup=db.connect();
        setup.execute("CREATE TABLE t (x BIGINT)").unwrap();
        let barrier=Arc::new(std::sync::Barrier::new(2));
        let handles=(1..=2).map(|n|{
            let shared=db.clone();let barrier=barrier.clone();
            std::thread::spawn(move||{
                let mut c=shared.connect();c.begin().unwrap();
                c.execute(&format!("INSERT INTO t VALUES ({n})")).unwrap();
                barrier.wait();c.commit().unwrap();
            })
        }).collect::<Vec<_>>();
        for handle in handles{handle.join().unwrap();}
        assert_eq!(count(&mut setup,"t"),2);
    }
    #[cfg(unix)]
    #[test]
    fn durable_commit_reopen_and_rollback(){
        let root=std::env::temp_dir().join(format!("rd-sql-mvcc-{}-{}",std::process::id(),
            super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("test.rdb");
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();
            let mut a=db.connect();let mut b=db.connect();
            a.execute("CREATE TABLE t (x BIGINT)").unwrap();
            a.begin().unwrap();b.begin().unwrap();
            a.execute("INSERT INTO t VALUES (1)").unwrap();b.execute("INSERT INTO t VALUES (2)").unwrap();
            a.commit().unwrap();assert_eq!(count(&mut b,"t"),1);b.commit().unwrap();
            a.begin().unwrap();a.execute("DELETE FROM t").unwrap();
        }
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();
            assert_eq!(count(&mut db.connect(),"t"),2);
        }
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn disjoint_rows_without_primary_key_and_no_phantom_mutation(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (x BIGINT, y BIGINT)").unwrap();
        a.execute("INSERT INTO t VALUES (1,0),(2,0),(2,0)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("UPDATE t SET y=1 WHERE x=1").unwrap();
        b.execute("UPDATE t SET y=2 WHERE x=2").unwrap();
        a.commit().unwrap();b.commit().unwrap();
        assert_eq!(rows(&mut a,"SELECT x,y FROM t ORDER BY x,y"),
            vec![vec![Value::Integer(1),Value::Integer(1)],
                 vec![Value::Integer(2),Value::Integer(2)],
                 vec![Value::Integer(2),Value::Integer(2)]]);
        a.begin().unwrap();a.execute("UPDATE t SET y=9").unwrap();
        b.execute("INSERT INTO t VALUES (3,0)").unwrap();a.commit().unwrap();
        assert_eq!(rows(&mut b,"SELECT y FROM t WHERE x=3"),vec![vec![Value::Integer(0)]]);
    }
    #[test]
    fn delete_identity_and_same_transaction_append_update(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (x BIGINT)").unwrap();
        a.execute("INSERT INTO t VALUES (1),(2)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("DELETE FROM t WHERE x=1").unwrap();
        b.execute("UPDATE t SET x=3 WHERE x=2").unwrap();
        b.execute("INSERT INTO t VALUES (4)").unwrap();
        b.execute("UPDATE t SET x=5 WHERE x=4").unwrap();
        a.commit().unwrap();b.commit().unwrap();
        assert_eq!(rows(&mut b,"SELECT x FROM t ORDER BY x"),
            vec![vec![Value::Integer(3)],vec![Value::Integer(5)]]);
        a.begin().unwrap();b.begin().unwrap();
        a.execute("DELETE FROM t WHERE x=3").unwrap();
        assert!(b.execute("UPDATE t SET x=7 WHERE x=3").is_err());
        a.commit().unwrap();assert!(b.commit().is_err());b.rollback().unwrap();
    }
    #[test]
    fn materialized_insert_select_is_not_replayed_as_query(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (x BIGINT)").unwrap();
        a.execute("CREATE TABLE s (x BIGINT)").unwrap();
        a.execute("INSERT INTO s VALUES (1)").unwrap();
        a.begin().unwrap();
        a.execute("INSERT INTO t SELECT x FROM s").unwrap();
        b.execute("INSERT INTO t VALUES (2)").unwrap();
        b.execute("UPDATE s SET x=9").unwrap();
        a.commit().unwrap();
        assert_eq!(rows(&mut b,"SELECT x FROM t ORDER BY x"),
            vec![vec![Value::Integer(1)],vec![Value::Integer(2)]]);
    }
    #[cfg(unix)]
    #[test]
    fn row_identity_survives_disk_page_reordering(){
        let root=std::env::temp_dir().join(format!("rd-sql-mvcc-reorder-{}-{}",std::process::id(),
            super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("test.rdb");
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();
            let mut a=db.connect();let mut b=db.connect();
            a.execute("CREATE TABLE t (x BIGINT, y BIGINT)").unwrap();
            a.execute("INSERT INTO t VALUES (1,0)").unwrap();
            a.execute("INSERT INTO t VALUES (2,0)").unwrap();
            db.checkpoint().unwrap();
            a.begin().unwrap();b.begin().unwrap();
            a.execute("UPDATE t SET y=10 WHERE x=1").unwrap();
            b.execute("UPDATE t SET y=20 WHERE x=2").unwrap();
            a.commit().unwrap();b.commit().unwrap();
            assert_eq!(rows(&mut a,"SELECT x,y FROM t ORDER BY x"),
                vec![vec![Value::Integer(1),Value::Integer(10)],
                     vec![Value::Integer(2),Value::Integer(20)]]);
        }
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();
            assert_eq!(rows(&mut db.connect(),"SELECT x,y FROM t ORDER BY x"),
                vec![vec![Value::Integer(1),Value::Integer(10)],
                     vec![Value::Integer(2),Value::Integer(20)]]);
        }
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn disjoint_upserts_and_dictionary_translation(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, s VARCHAR)").unwrap();
        a.execute("INSERT INTO t VALUES (1,'old'),(2,'old')").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("INSERT INTO t VALUES (1,'alpha') ON CONFLICT (id) DO UPDATE SET s=EXCLUDED.s").unwrap();
        b.execute("INSERT INTO t VALUES (2,'beta'),(3,'gamma') ON CONFLICT (id) DO UPDATE SET s=EXCLUDED.s").unwrap();
        a.commit().unwrap();b.commit().unwrap();
        assert_eq!(rows(&mut a,"SELECT id,s FROM t ORDER BY id"),
            vec![vec![Value::Integer(1),Value::Text(Arc::from("alpha"))],
                 vec![Value::Integer(2),Value::Text(Arc::from("beta"))],
                 vec![Value::Integer(3),Value::Text(Arc::from("gamma"))]]);
        a.begin().unwrap();b.begin().unwrap();
        a.execute("INSERT INTO t VALUES (1,'x') ON CONFLICT (id) DO UPDATE SET s=EXCLUDED.s").unwrap();
        assert!(b.execute("UPDATE t SET s='y' WHERE id=1").is_err());
        a.commit().unwrap();assert!(b.commit().is_err());b.rollback().unwrap();
    }
    #[test]
    fn ignored_rows_are_not_reinserted_and_insert_then_delete_is_private(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (id BIGINT PRIMARY KEY)").unwrap();
        a.execute("INSERT INTO t VALUES (1)").unwrap();
        a.begin().unwrap();a.execute("INSERT INTO t VALUES (1),(2) ON CONFLICT DO NOTHING").unwrap();
        a.execute("INSERT INTO t VALUES (3)").unwrap();a.execute("DELETE FROM t WHERE id=3").unwrap();
        b.execute("DELETE FROM t WHERE id=1").unwrap();
        a.commit().unwrap();
        assert_eq!(rows(&mut b,"SELECT id FROM t ORDER BY id"),vec![vec![Value::Integer(2)]]);
    }

    #[test]
    fn disjoint_catalog_changes_merge_and_same_name_conflicts(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t (x BIGINT)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("CREATE TABLE u (x BIGINT)").unwrap();
        a.execute("INSERT INTO u VALUES (2)").unwrap();
        b.execute("INSERT INTO t VALUES (1)").unwrap();
        b.commit().unwrap();a.commit().unwrap();
        assert_eq!(count(&mut a,"t"),1);assert_eq!(count(&mut a,"u"),1);
        a.begin().unwrap();b.begin().unwrap();
        a.execute("CREATE TABLE v (x BIGINT)").unwrap();
        assert!(b.execute("CREATE TABLE v (x BIGINT)").is_err());
        a.commit().unwrap();assert!(b.commit().is_err());b.rollback().unwrap();
    }
    #[cfg(unix)]
    #[test]
    fn pinned_reader_checkpoint_and_compaction(){
        let root=std::env::temp_dir().join(format!("rd-mvcc-pinned-{}-{}",std::process::id(),
            super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("test.rdb");
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();
            let mut a=db.connect();let mut b=db.connect();
            a.execute("CREATE TABLE t (x BIGINT)").unwrap();
            a.execute("INSERT INTO t VALUES (1)").unwrap();
            db.checkpoint().unwrap();
            a.begin().unwrap();b.execute("DELETE FROM t").unwrap();
            assert_eq!(db.active_snapshots(),1);
            db.checkpoint().unwrap();db.compact().unwrap();db.compact().unwrap();
            assert_eq!(count(&mut a,"t"),1);drop(a);
            assert_eq!(db.active_snapshots(),0);db.compact().unwrap();
            assert_eq!(count(&mut b,"t"),0);
        }
        let db=MvccDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db.connect(),"t"),0);drop(db);
        std::fs::remove_dir_all(root).unwrap();
    }
}


#[cfg(test)]
mod statement_conflict_tests{
    use super::*;
    use crate::database::Value;

    fn setup()->MvccDatabase{
        let db=MvccDatabase::default();
        let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,0),(2,0)").unwrap();
        db
    }
    fn value(c:&mut SqlConnection,id:u64)->Value{
        let ResultSet::Rows{rows,..}=c.execute(&format!("SELECT v FROM t WHERE id={id}")).unwrap()else{panic!("rows")};
        rows[0][0].clone()
    }
    #[test]
    fn conflicting_returning_never_exposes_uncommitted_result(){
        let db=setup();let mut a=db.connect();let mut b=db.connect();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("UPDATE t SET v=10 WHERE id=1 RETURNING v").unwrap();
        assert!(b.execute("DELETE FROM t WHERE id=1 RETURNING id").is_err());
        assert!(b.is_aborted());assert!(b.commit().is_err());
        assert_eq!(value(&mut db.connect(),1),Value::Integer(0));
        a.commit().unwrap();b.execute("ABORT").unwrap();
        assert_eq!(value(&mut b,1),Value::Integer(10));
    }
    #[test]
    fn stale_snapshot_conflicts_at_statement_but_disjoint_write_succeeds(){
        let db=setup();let mut a=db.connect();let mut b=db.connect();
        a.begin().unwrap();
        b.execute("UPDATE t SET v=3 WHERE id=1").unwrap();
        a.execute("UPDATE t SET v=4 WHERE id=2").unwrap();
        a.commit().unwrap();
        assert_eq!(value(&mut b,2),Value::Integer(4));
        a.begin().unwrap();b.execute("DELETE FROM t WHERE id=1").unwrap();
        assert!(a.execute("UPDATE t SET v=7 WHERE id=1").is_err());
        assert!(a.is_aborted());a.rollback().unwrap();
    }
    #[test]
    fn rollback_and_connection_drop_release_write_ownership(){
        let db=setup();let mut a=db.connect();let mut b=db.connect();
        a.begin().unwrap();a.execute("UPDATE t SET v=1 WHERE id=1").unwrap();
        a.rollback().unwrap();
        b.begin().unwrap();b.execute("UPDATE t SET v=2 WHERE id=1").unwrap();
        drop(b);
        assert_eq!(db.active_snapshots(),0);
        a.execute("UPDATE t SET v=3 WHERE id=1").unwrap();
        assert_eq!(value(&mut a,1),Value::Integer(3));
        assert!(db.reservations.lock().unwrap().is_empty());
    }
    #[test]
    fn type_catalog_reservation_blocks_writes_but_not_readers(){
        let db=setup();let mut a=db.connect();let mut b=db.connect();
        a.begin().unwrap();a.execute("CREATE TYPE custom_id AS BIGINT").unwrap();
        assert_eq!(value(&mut b,1),Value::Integer(0));
        assert!(b.execute("INSERT INTO t VALUES (3,0)").is_err());
        a.rollback().unwrap();
        b.execute("INSERT INTO t VALUES (3,0)").unwrap();
        assert_eq!(value(&mut b,3),Value::Integer(0));
    }
    #[test]
    fn competing_same_row_writers_only_one_statement_succeeds(){
        let db=setup();
        let start=Arc::new(std::sync::Barrier::new(2));
        let done=Arc::new(std::sync::Barrier::new(2));
        let handles=(1..=2).map(|v|{
            let db=db.clone();let start=start.clone();let done=done.clone();
            std::thread::spawn(move||{
                let mut c=db.connect();c.begin().unwrap();start.wait();
                let ok=c.execute(&format!("UPDATE t SET v={v} WHERE id=1")).is_ok();
                done.wait();
                if ok{c.commit().unwrap();}else{c.rollback().unwrap();}
                ok
            })
        }).collect::<Vec<_>>();
        assert_eq!(handles.into_iter().map(|h|h.join().unwrap()).filter(|v|*v).count(),1);
        assert_eq!(db.active_snapshots(),0);
        assert!(db.reservations.lock().unwrap().is_empty());
    }

    #[test]
    fn old_reader_pins_catalog_tombstone_until_release(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(x BIGINT)").unwrap();
        a.begin().unwrap();b.execute("DROP TABLE t").unwrap();
        b.execute("CREATE TABLE t(x BIGINT)").unwrap();
        db.reclaim_history().unwrap();
        let ResultSet::Rows{rows,..}=a.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(0)]]);
        assert!(a.execute("INSERT INTO t VALUES (1)").is_err());
        a.rollback().unwrap();
        db.reclaim_history().unwrap();
        let state=db.lock().unwrap();
        assert!(state.tables.is_empty());assert!(state.schemas.is_empty());
    }
    #[test]
    fn repeated_drop_create_does_not_accumulate_catalog_history(){
        let db=MvccDatabase::default();let mut c=db.connect();
        for n in 0..32{
            c.execute(&format!("CREATE TABLE t{n}(x BIGINT)")).unwrap();
            c.execute(&format!("DROP TABLE t{n}")).unwrap();
        }
        assert_eq!(db.active_snapshots(),0);
        db.reclaim_history().unwrap();
        let state=db.lock().unwrap();
        assert!(state.tables.is_empty());assert!(state.schemas.is_empty());
    }

    #[cfg(unix)]
    #[test]
    fn old_writer_survives_two_page_slot_rotations_and_reopen(){
        let root=std::env::temp_dir().join(format!("rd-mvcc-inode-{}-{}",std::process::id(),
            super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("test.rdb");
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();
            let mut a=db.connect();let mut b=db.connect();
            a.execute("CREATE TABLE t(x BIGINT)").unwrap();
            a.execute("CREATE TABLE u(x BIGINT)").unwrap();
            a.execute("INSERT INTO t VALUES (11),(22)").unwrap();
            a.execute("INSERT INTO u VALUES (99)").unwrap();
            db.checkpoint().unwrap();
            a.begin().unwrap();
            b.execute("UPDATE u SET x=100").unwrap();
            db.compact().unwrap();db.compact().unwrap();
            a.execute("INSERT INTO t VALUES (33)").unwrap();
            a.commit().unwrap();db.checkpoint().unwrap();
            assert_eq!(db.durable_sequence().unwrap(),Some(6));
        }
        let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
        let ResultSet::Rows{rows,..}=c.execute("SELECT x FROM t ORDER BY x").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(11)],vec![Value::Integer(22)],vec![Value::Integer(33)]]);
        let ResultSet::Rows{rows,..}=c.execute("SELECT x FROM u").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(100)]]);
        assert_eq!(db.durable_sequence().unwrap(),Some(6));
        drop(c);drop(db);std::fs::remove_dir_all(root).unwrap();
    }
}


#[cfg(test)]
mod sql_transaction_control_tests{
    use super::*;
    use crate::database::Value;

    fn count(c:&mut SqlConnection,table:&str)->u128{
        let ResultSet::Rows{rows,..}=c.execute(&format!("SELECT COUNT(*) FROM {table}")).unwrap()else{panic!("rows");};
        match &rows[0][0]{Value::Count(n)=>*n,_=>panic!("count")}
    }
    #[test]
    fn sql_batch_autocommits_prefix_and_stops_at_first_error(){
        let db=MvccDatabase::default();let mut c=db.connect();
        let mut results=Vec::new();
        assert!(c.execute_batch("CREATE TABLE t(s VARCHAR); INSERT INTO t VALUES ('a;''b'); /* ; */ INSERT INTO missing VALUES (2); INSERT INTO t VALUES ('unreachable')",|r|results.push(r)).is_err());
        assert_eq!(results.len(),2);
        assert_eq!(count(&mut c,"t"),1);
        let ResultSet::Rows{rows,..}=c.execute("INSERT INTO t VALUES ('x'); SELECT s FROM t ORDER BY s; -- trailing ;").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text(Arc::from("a;'b"))],vec![Value::Text(Arc::from("x"))]]);
    }
    #[test]
    fn explicit_batch_atomicity_and_late_lexical_error(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(x BIGINT);").unwrap();
        assert!(a.execute("BEGIN; INSERT INTO t VALUES (1); INSERT INTO t VALUES ('unterminated").is_err());
        assert!(a.is_aborted());assert_eq!(count(&mut b,"t"),0);
        a.execute("ROLLBACK; BEGIN; INSERT INTO t VALUES (2); INSERT INTO t VALUES (3); COMMIT;").unwrap();
        assert_eq!(count(&mut b,"t"),2);
        assert!(a.execute("INSERT INTO t VALUES (4); /* unclosed").is_err());
        assert_eq!(count(&mut b,"t"),3);
    }
    #[test]
    fn checkpoint_rejects_live_transactions_and_self_wait(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.begin().unwrap();
        assert!(b.execute("CHECKPOINT").is_err());
        assert!(a.execute("FORCE CHECKPOINT").is_err());assert!(a.is_aborted());
        a.rollback().unwrap();
        b.execute("CHECKPOINT; FORCE CHECKPOINT;").unwrap();
        assert_eq!(db.active_snapshots(),0);
    }
    #[test]
    fn force_checkpoint_blocks_admission_and_allows_existing_commit(){
        use std::sync::mpsc;
        use std::time::{Duration,Instant};
        let db=MvccDatabase::default();let mut a=db.connect();
        a.execute("CREATE TABLE t(x BIGINT); BEGIN; INSERT INTO t VALUES (1)").unwrap();
        let shared=db.clone();let (done_tx,done_rx)=mpsc::channel();
        let force=std::thread::spawn(move||{
            let result=shared.connect().execute("FORCE CHECKPOINT");
            done_tx.send(result.is_ok()).unwrap();
        });
        let until=Instant::now()+Duration::from_secs(5);
        while db.checkpoint_waiters.load(Ordering::Acquire)==0{
            assert!(Instant::now()<until,"checkpoint failed to close admission");
            std::thread::yield_now();
        }
        let shared=db.clone();let (read_tx,read_rx)=mpsc::channel();
        let reader=std::thread::spawn(move||{
            let mut c=shared.connect();read_tx.send(count(&mut c,"t")).unwrap();
        });
        assert!(done_rx.try_recv().is_err());assert!(read_rx.try_recv().is_err());
        a.commit().unwrap();
        assert!(done_rx.recv_timeout(Duration::from_secs(5)).unwrap());
        assert_eq!(read_rx.recv_timeout(Duration::from_secs(5)).unwrap(),1);
        force.join().unwrap();reader.join().unwrap();
        assert_eq!(db.checkpoint_waiters.load(Ordering::Acquire),0);
        assert_eq!(db.active_snapshots(),0);
    }
    #[cfg(unix)]
    #[test]
    fn sql_checkpoint_rotates_durable_wal_after_batch(){
        let root=std::env::temp_dir().join(format!("rd-mvcc-sql-checkpoint-{}-{}",std::process::id(),
            super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("test.rdb");
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            c.execute("CREATE TABLE t(x BIGINT); BEGIN; INSERT INTO t VALUES (1),(2); COMMIT; CHECKPOINT").unwrap();
            assert_eq!(count(&mut c,"t"),2);
            let mut wal=path.as_os_str().to_os_string();wal.push(".wal");
            assert_eq!(std::fs::metadata(std::path::PathBuf::from(wal)).unwrap().len(),40);
        }
        let db=MvccDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db.connect(),"t"),2);
        drop(db);std::fs::remove_dir_all(root).unwrap();
    }
}

#[cfg(test)]
mod deferred_key_tests{
    use super::*;
    use crate::database::Value;
    fn data(c:&mut SqlConnection,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=c.execute(q).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn deferred_primary_key_allows_transient_duplicate_and_repair(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(id BIGINT PRIMARY KEY DEFERRED, v BIGINT)").unwrap();
        a.execute("INSERT INTO t VALUES (1,10),(2,20)").unwrap();
        a.begin().unwrap();a.execute("UPDATE t SET id=2 WHERE v=10").unwrap();
        assert_eq!(data(&mut a,"SELECT id FROM t ORDER BY v"),vec![vec![Value::Integer(2)];2]);
        assert_eq!(data(&mut b,"SELECT id FROM t ORDER BY v"),vec![vec![Value::Integer(1)],vec![Value::Integer(2)]]);
        a.execute("UPDATE t SET id=1 WHERE v=20").unwrap();a.commit().unwrap();
        assert_eq!(data(&mut b,"SELECT id FROM t ORDER BY v"),vec![vec![Value::Integer(2)],vec![Value::Integer(1)]]);
    }
    #[test]
    fn deferred_constraint_rejects_bad_commit_and_autocommit(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(id BIGINT, UNIQUE(id) DEFERRED)").unwrap();
        a.execute("INSERT INTO t VALUES (1)").unwrap();
        a.begin().unwrap();a.execute("INSERT INTO t VALUES (1)").unwrap();
        assert!(a.commit().is_err());a.rollback().unwrap();
        assert!(a.execute("INSERT INTO t VALUES (1)").is_err());
        assert_eq!(data(&mut b,"SELECT id FROM t"),vec![vec![Value::Integer(1)]]);
    }
    #[test]
    fn concurrent_deferred_key_collision_is_rejected_at_commit(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(id BIGINT UNIQUE DEFERRED)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("INSERT INTO t VALUES (1)").unwrap();b.execute("INSERT INTO t VALUES (1)").unwrap();
        a.commit().unwrap();assert!(b.commit().is_err());b.rollback().unwrap();
        assert_eq!(data(&mut a,"SELECT id FROM t"),vec![vec![Value::Integer(1)]]);
    }
    #[test]
    fn immediate_keys_and_not_null_remain_immediate(){
        let db=MvccDatabase::default();let mut a=db.connect();
        a.execute("CREATE TABLE t(id BIGINT PRIMARY KEY DEFERRED, u BIGINT UNIQUE)").unwrap();
        a.execute("INSERT INTO t VALUES (1,1)").unwrap();
        a.begin().unwrap();assert!(a.execute("INSERT INTO t VALUES (2,1)").is_err());a.rollback().unwrap();
        a.begin().unwrap();assert!(a.execute("INSERT INTO t VALUES (NULL,2)").is_err());a.rollback().unwrap();
    }
    #[test]
    fn deferred_keys_cannot_arbitrate_conflicts_or_foreign_keys(){
        let db=MvccDatabase::default();let mut a=db.connect();
        a.execute("CREATE TABLE p(id BIGINT PRIMARY KEY DEFERRED, u BIGINT UNIQUE)").unwrap();
        assert!(a.execute("CREATE TABLE c(id BIGINT REFERENCES p(id))").is_err());
        assert!(a.execute("INSERT INTO p VALUES (1,1) ON CONFLICT(id) DO NOTHING").is_err());
        a.execute("INSERT INTO p VALUES (1,1)").unwrap();
        a.execute("INSERT INTO p VALUES (2,1) ON CONFLICT(u) DO NOTHING").unwrap();
        assert_eq!(data(&mut a,"SELECT id FROM p"),vec![vec![Value::Integer(1)]]);
    }
    #[cfg(unix)]
    #[test]
    fn deferred_metadata_survives_wal_checkpoint_compaction(){
        let root=std::env::temp_dir().join(format!("rd-deferred-{}-{}",std::process::id(),super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("db");
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY DEFERRED,v BIGINT)").unwrap();
            c.execute("INSERT INTO t VALUES (1,10),(2,20)").unwrap();
            c.begin().unwrap();c.execute("UPDATE t SET id=2 WHERE v=10").unwrap();
            c.execute("UPDATE t SET id=1 WHERE v=20").unwrap();c.commit().unwrap();
        }
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            c.begin().unwrap();c.execute("INSERT INTO t VALUES (2,30)").unwrap();c.rollback().unwrap();
            db.checkpoint().unwrap();db.compact().unwrap();
        }
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            c.begin().unwrap();c.execute("INSERT INTO t VALUES (2,30)").unwrap();
            assert!(c.commit().is_err());c.rollback().unwrap();
        }
        std::fs::remove_dir_all(root).unwrap();
    }
}

#[cfg(test)]
mod transactional_index_tests{
    use super::*;
    #[test]
    fn index_ddl_is_snapshot_local_and_rollback_safe(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(x BIGINT)").unwrap();
        a.begin().unwrap();a.execute("CREATE UNIQUE INDEX ux ON t(x)").unwrap();
        assert!(a.active.as_ref().unwrap().view.index_exists("ux"));
        b.begin().unwrap();assert!(!b.active.as_ref().unwrap().view.index_exists("ux"));b.rollback().unwrap();
        a.rollback().unwrap();a.execute("CREATE INDEX ux ON t(x)").unwrap();
        a.execute("INSERT INTO t VALUES (1),(1)").unwrap();
        a.begin().unwrap();a.execute("DROP INDEX ux").unwrap();a.rollback().unwrap();
        assert!(a.execute("CREATE INDEX ux ON t(x)").is_err());
        a.execute("DROP INDEX IF EXISTS ux").unwrap();
        assert!(a.execute("CREATE UNIQUE INDEX ux ON t(x)").is_err());
    }
    #[test]
    fn unique_index_guards_commit_and_drop_releases_constraint(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(x BIGINT)").unwrap();
        a.execute("CREATE UNIQUE INDEX ux ON t(x)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("INSERT INTO t VALUES (1)").unwrap();b.execute("INSERT INTO t VALUES (1)").unwrap();
        a.commit().unwrap();assert!(b.commit().is_err());b.rollback().unwrap();
        a.execute("DROP INDEX ux").unwrap();a.execute("INSERT INTO t VALUES (1)").unwrap();
    }
    #[test]
    fn independent_table_index_name_collision_rejected(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(x BIGINT)").unwrap();a.execute("CREATE TABLE u(x BIGINT)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("CREATE INDEX ix ON t(x)").unwrap();b.execute("CREATE INDEX ix ON u(x)").unwrap();
        a.commit().unwrap();assert!(b.commit().is_err());b.rollback().unwrap();
        a.execute("DROP TABLE t").unwrap();a.execute("CREATE INDEX ix ON u(x)").unwrap();
    }
    #[cfg(unix)]
    #[test]
    fn scoped_index_survives_physical_wal_checkpoint_and_compaction(){
        let root=std::env::temp_dir().join(format!("rd-index-{}-{}",std::process::id(),super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("db");
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            c.execute("CREATE SCHEMA s; CREATE TABLE s.t(x BIGINT); CREATE UNIQUE INDEX ix ON s.t(x)").unwrap();
            c.execute("INSERT INTO s.t VALUES (1)").unwrap();
        }
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            assert!(c.execute("INSERT INTO s.t VALUES (1)").is_err());
            c.execute("CREATE INDEX IF NOT EXISTS ix ON s.t(x)").unwrap();
            db.checkpoint().unwrap();db.compact().unwrap();
        }
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            c.execute("DROP INDEX s.ix").unwrap();c.execute("INSERT INTO s.t VALUES (1)").unwrap();
            c.execute("DROP SCHEMA s CASCADE").unwrap();
        }
        let db=MvccDatabase::open(&path,Limits::default()).unwrap();
        assert!(db.connect().execute("CREATE TABLE s.t(x BIGINT)").is_err());
        drop(db);std::fs::remove_dir_all(root).unwrap();
    }
}


#[cfg(all(test,feature="arrow"))]
mod arrow_mvcc_tests{
    use super::*;
    use arrow_array::{Int64Array,RecordBatch,RecordBatchIterator,RecordBatchReader};
    use arrow_schema::{DataType,Field,Schema};
    use crate::database::{arrow::ImportMode,Value};
    fn batch(v:i64)->RecordBatch{
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,true)]));
        RecordBatch::try_new(schema,vec![Arc::new(Int64Array::from(vec![v]))]).unwrap()
    }
    fn reader(v:i64)->impl RecordBatchReader{
        let b=batch(v);let schema=b.schema();RecordBatchIterator::new(vec![Ok(b)],schema)
    }
    #[test]
    fn arrow_merge_materializes_only_referenced_source_and_tracks_target(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        let calls=Arc::new(AtomicUsize::new(0));let unused=Arc::new(AtomicUsize::new(0));
        let counted=|n:i64,calls:Arc<AtomicUsize>|{
            let batch=batch(n);let schema=batch.schema();
            RecordBatchIterator::new(std::iter::once_with(move||{
                calls.fetch_add(1,Ordering::SeqCst);Ok(batch)
            }),schema)
        };
        a.register_arrow_lazy("input",counted(7,calls.clone())).unwrap();
        a.register_arrow_lazy("unused",counted(11,unused.clone())).unwrap();
        a.execute("CREATE TABLE t(x BIGINT PRIMARY KEY,v BIGINT DEFAULT 0)").unwrap();
        a.begin().unwrap();
        let result=a.execute("MERGE INTO t USING input ON t.x=input.x WHEN NOT MATCHED THEN INSERT BY NAME RETURNING merge_action,x").unwrap();
        let ResultSet::Rows{rows,..}=result else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("INSERT".into()),Value::Integer(7)]]);
        assert_eq!(b.query_arrow("SELECT x FROM t").unwrap().num_rows(),0);
        a.rollback().unwrap();
        assert_eq!(calls.load(Ordering::SeqCst),1);
        a.execute("MERGE INTO t USING (SELECT x FROM main.input) s ON t.x=s.x WHEN NOT MATCHED THEN INSERT BY NAME").unwrap();
        a.execute("MERGE INTO t USING input ON t.x=input.x WHEN MATCHED THEN UPDATE SET v=t.v+1").unwrap();
        assert_eq!(calls.load(Ordering::SeqCst),1);assert_eq!(unused.load(Ordering::SeqCst),0);
        let ResultSet::Rows{rows,..}=b.execute("SELECT x,v FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(7),Value::Integer(1)]]);
        assert!(b.execute("SELECT x FROM input").is_err());
        assert!(a.execute("MERGE INTO input USING t ON input.x=t.x WHEN MATCHED THEN DELETE").is_err());
        a.unregister_arrow("unused").unwrap();assert_eq!(unused.load(Ordering::SeqCst),0);
    }
    #[test]
    fn lazy_arrow_only_consumes_referenced_sources_and_reuses_snapshot(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        let calls=Arc::new(AtomicUsize::new(0));
        let unused=Arc::new(AtomicUsize::new(0));
        let counted=|n:i64,calls:Arc<AtomicUsize>|{
            let batch=batch(n);let schema=batch.schema();
            let iter=std::iter::once_with(move||{calls.fetch_add(1,Ordering::SeqCst);Ok(batch)});
            RecordBatchIterator::new(iter,schema)
        };
        a.register_arrow_lazy("input",counted(7,calls.clone())).unwrap();
        a.register_arrow_lazy("unused",counted(11,unused.clone())).unwrap();
        a.execute("CREATE TABLE t(x BIGINT)").unwrap();
        a.execute("SELECT x FROM t").unwrap();
        assert_eq!(calls.load(Ordering::SeqCst),0);
        assert!(b.execute("SELECT x FROM input").is_err());
        assert_eq!(a.query_arrow("SELECT x FROM main.input").unwrap().num_rows(),1);
        assert_eq!(calls.load(Ordering::SeqCst),1);
        a.execute("INSERT INTO t SELECT x FROM input").unwrap();
        a.execute("CREATE TABLE copy AS SELECT x FROM input").unwrap();
        assert_eq!(calls.load(Ordering::SeqCst),1);
        assert_eq!(unused.load(Ordering::SeqCst),0);
        assert_eq!(b.query_arrow("SELECT x FROM copy").unwrap().num_rows(),1);
        a.unregister_arrow("unused").unwrap();
        assert_eq!(unused.load(Ordering::SeqCst),0);
    }
    #[test]
    fn lazy_arrow_failure_is_sticky_and_never_partially_published(){
        let db=MvccDatabase::default();let mut a=db.connect();
        let b=batch(7);let schema=b.schema();
        let reader=RecordBatchIterator::new(vec![Ok(b),Err(arrow_schema::ArrowError::InvalidArgumentError("late failure".into()))],schema);
        a.register_arrow_lazy("input",reader).unwrap();
        a.begin().unwrap();
        assert!(a.execute("SELECT x FROM input").is_err());
        a.rollback().unwrap();
        assert!(a.execute("SELECT x FROM input").is_err());
        assert!(a.execute("SELECT 1").is_ok());
        a.unregister_arrow("input").unwrap();
        a.register_arrow("input",reader_for_test(9)).unwrap();
        assert_eq!(a.query_arrow("SELECT x FROM input").unwrap().num_rows(),1);
    }
    fn reader_for_test(v:i64)->impl RecordBatchReader{reader(v)}
    #[test]
    fn native_arrow_stream_keeps_snapshot_and_supports_qualified_sources(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE SCHEMA analytics; CREATE TABLE analytics.t(x BIGINT, unused VARCHAR); INSERT INTO analytics.t VALUES (1,'a'),(2,'b'),(3,'c')").unwrap();
        let mut reader=a.query_arrow_stream("SELECT x FROM analytics.t WHERE x>=2 LIMIT 2").unwrap();
        b.execute("UPDATE analytics.t SET x=100 WHERE x=2").unwrap();
        drop(a);drop(b);drop(db);
        let batch=reader.next().unwrap().unwrap();
        let x=batch.column(0).as_any().downcast_ref::<Int64Array>().unwrap();
        assert_eq!(x.values().as_ref(),&[2,3]);assert!(reader.next().is_none());
    }
    #[test]
    fn prepared_arrow_stream_binds_on_snapshot_and_rejects_mutations(){
        let db=MvccDatabase::default();let mut a=db.connect();
        a.execute("CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (1),(2),(3)").unwrap();
        let p=sql::PreparedSql::new("SELECT x FROM t WHERE x >= $min LIMIT 2").unwrap();
        let batches=a.query_prepared_arrow_stream(&p,&[sql::ParameterValue::Signed(2)]).unwrap().collect::<Result<Vec<_>,_>>().unwrap();
        assert_eq!(batches[0].column(0).as_any().downcast_ref::<Int64Array>().unwrap().values().as_ref(),&[2,3]);
        assert!(a.query_prepared_arrow_stream(&p,&[]).is_err());
        let p=sql::PreparedSql::new("DELETE FROM t WHERE x=?").unwrap();
        assert!(a.query_prepared_arrow_stream(&p,&[sql::ParameterValue::Signed(1)]).is_err());
        assert_eq!(a.query_arrow("SELECT x FROM t").unwrap().num_rows(),3);
    }
    #[test]
    fn native_registered_arrow_stream_is_independent_of_unregistration(){
        let db=MvccDatabase::default();let mut a=db.connect();
        a.register_arrow("input",reader(7)).unwrap();
        let mut stream=a.query_arrow_stream("SELECT x FROM input").unwrap();
        a.unregister_arrow("input").unwrap();
        let out=stream.next().unwrap().unwrap();
        assert_eq!(out.column(0).as_any().downcast_ref::<Int64Array>().unwrap().value(0),7);
        assert!(stream.next().is_none());
    }
    #[test]
    fn arrow_registration_is_session_local_read_only_and_survives_rollback(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        assert_eq!(a.register_arrow("input",reader(7)).unwrap(),1);
        assert!(b.execute("SELECT x FROM input").is_err());
        assert_eq!(a.query_arrow("SELECT x FROM input").unwrap().num_rows(),1);
        let ResultSet::Rows{rows,..}=a.execute("SELECT x FROM input").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(7)]]);
        assert!(a.execute("INSERT INTO input VALUES (8)").is_err());
        a.begin().unwrap();
        assert_eq!(a.query_arrow("SELECT x FROM input").unwrap().num_rows(),1);
        a.rollback().unwrap();
        assert_eq!(a.arrow_table("main","input").unwrap().count(),1);
        a.unregister_arrow("input").unwrap();
        assert!(a.execute("SELECT x FROM input").is_err());
    }
    #[test]
    fn arrow_registered_sources_feed_ctas_and_insert_select_without_publication(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.register_arrow("input",reader(7)).unwrap();
        a.execute("CREATE TABLE t AS SELECT x FROM input").unwrap();
        a.begin().unwrap();
        a.execute("INSERT INTO t SELECT x FROM input").unwrap();
        a.rollback().unwrap();
        a.execute("INSERT INTO t SELECT x FROM input").unwrap();
        assert_eq!(b.query_arrow("SELECT x FROM t").unwrap().num_rows(),2);
        assert!(b.execute("SELECT x FROM input").is_err());
        assert!(a.execute("DROP TABLE input").is_err());
        assert!(a.execute("CREATE TABLE input(x BIGINT)").is_err());
        assert_eq!(a.query_arrow("SELECT x FROM input").unwrap().num_rows(),1);
    }
    #[cfg(target_endian="little")]
    #[test]
    fn concurrent_mixed_arrow_appends_preserve_buffers_and_remap_text(){
        use arrow_array::StringArray;
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(x BIGINT PRIMARY KEY, label VARCHAR)").unwrap();
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,true),Field::new("label",DataType::Utf8,true)]));
        let input=|keys:Vec<i64>,labels:Vec<&str>|{
            let col=Int64Array::from(keys);let ptr=col.values().as_ptr();
            let batch=RecordBatch::try_new(schema.clone(),vec![Arc::new(col),Arc::new(StringArray::from(labels))]).unwrap();
            (RecordBatchIterator::new(vec![Ok(batch)],schema.clone()),ptr)
        };
        a.begin().unwrap();b.begin().unwrap();
        let (ar,ap)=input(vec![1,3],vec!["a","b"]);
        let (br,bp)=input(vec![2,4],vec!["c","d"]);
        a.import_arrow("main","t",ar,ImportMode::Append).unwrap();
        b.import_arrow("main","t",br,ImportMode::Append).unwrap();
        a.commit().unwrap();b.commit().unwrap();
        let batches=a.arrow_table("main","t").unwrap().collect::<Result<Vec<_>,_>>().unwrap();
        assert_eq!(batches.len(),2);
        for (batch,ptr,expected) in [(&batches[0],ap,["a","b"]),(&batches[1],bp,["c","d"])]{
            let x=batch.column(0).as_any().downcast_ref::<Int64Array>().unwrap();
            let y=batch.column(1).as_any().downcast_ref::<StringArray>().unwrap();
            assert_eq!(x.values().as_ptr(),ptr);
            assert_eq!([y.value(0),y.value(1)],expected);
        }
    }
    #[test]
    fn arrow_import_respects_snapshot_and_concurrent_appends(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.import_arrow("main","t",reader(1),ImportMode::Create).unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.import_arrow("main","t",reader(2),ImportMode::Append).unwrap();
        b.import_arrow("main","t",reader(3),ImportMode::Append).unwrap();
        a.commit().unwrap();b.commit().unwrap();
        let ResultSet::Rows{rows,..}=a.execute("SELECT x FROM t ORDER BY x").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1)],vec![Value::Integer(2)],vec![Value::Integer(3)]]);
        let old=a.arrow_table("main","t").unwrap();
        b.execute("INSERT INTO t VALUES (4)").unwrap();
        assert_eq!(old.map(|r|r.unwrap().num_rows()).sum::<usize>(),3);
        a.begin().unwrap();a.import_arrow("main","t",reader(5),ImportMode::Append).unwrap();a.rollback().unwrap();
        assert_eq!(a.query_arrow("SELECT x FROM t").unwrap().num_rows(),4);
    }
}

#[cfg(test)]
mod expression_index_tests{
    use super::*;
    use crate::database::Value;
    #[test]
    fn expression_uniqueness_uses_values_not_dependency_tuples(){
        let db=MvccDatabase::default();let mut a=db.connect();
        a.execute("CREATE TABLE t(a BIGINT,b BIGINT)").unwrap();
        a.execute("INSERT INTO t VALUES (1,2),(2,2)").unwrap();
        a.execute("CREATE UNIQUE INDEX ix ON t USING ART ((a+b))").unwrap();
        assert!(a.execute("INSERT INTO t VALUES (0,3)").is_err());
        assert!(a.execute("UPDATE t SET b=1 WHERE a=2").is_err());
        a.execute("INSERT INTO t VALUES (NULL,2),(NULL,2)").unwrap();
        a.execute("DROP INDEX ix").unwrap();a.execute("INSERT INTO t VALUES (0,3)").unwrap();
    }
    #[test]
    fn expression_index_create_validation_and_atomic_rollback(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(a BIGINT,b BIGINT)").unwrap();
        a.execute("INSERT INTO t VALUES (1,2),(2,1)").unwrap();
        assert!(a.execute("CREATE UNIQUE INDEX ix ON t ((a+b))").is_err());
        a.begin().unwrap();a.execute("CREATE INDEX ix ON t ((a+b))").unwrap();
        assert!(a.execute("INSERT INTO t VALUES (9223372036854775807,1)").is_err());
        a.rollback().unwrap();
        b.execute("INSERT INTO t VALUES (9223372036854775807,1)").unwrap();
        assert!(b.execute("CREATE INDEX ix ON t ((a+b))").is_err());
        assert!(b.execute("CREATE INDEX ix ON t (random())").is_err());
    }
    #[test]
    fn concurrent_expression_key_collision_is_rejected(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(a BIGINT,b BIGINT)").unwrap();
        a.execute("CREATE UNIQUE INDEX ix ON t ((a+b))").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("INSERT INTO t VALUES (1,2)").unwrap();b.execute("INSERT INTO t VALUES (2,1)").unwrap();
        a.commit().unwrap();assert!(b.commit().is_err());b.rollback().unwrap();
        let ResultSet::Rows{rows,..}=b.execute("SELECT a,b FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)]]);
    }
    #[test]
    fn expression_dependencies_survive_rename_and_unrelated_column_drop(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(x BIGINT,a BIGINT,b BIGINT)").unwrap();
        c.execute("CREATE UNIQUE INDEX ix ON t ((a+b),a)").unwrap();
        c.execute("INSERT INTO t VALUES (9,1,2)").unwrap();
        c.execute("ALTER TABLE t RENAME COLUMN a TO aa").unwrap();
        c.execute("ALTER TABLE t DROP COLUMN x").unwrap();
        assert!(c.execute("INSERT INTO t VALUES (1,2)").is_err());
        c.execute("INSERT INTO t VALUES (2,1)").unwrap();
        assert!(c.execute("ALTER TABLE t DROP COLUMN b").is_err());
    }
    #[cfg(unix)]
    #[test]
    fn expression_index_survives_wal_checkpoint_and_compaction(){
        let root=std::env::temp_dir().join(format!("rd-expr-index-{}-{}",std::process::id(),super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("db");
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            c.execute("CREATE TABLE t(a BIGINT,b BIGINT)").unwrap();
            c.execute("CREATE UNIQUE INDEX ix ON t ((a+b))").unwrap();
            c.execute("INSERT INTO t VALUES (1,2)").unwrap();
        }
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            assert!(c.execute("INSERT INTO t VALUES (2,1)").is_err());
            db.checkpoint().unwrap();db.compact().unwrap();
        }
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            assert!(c.execute("INSERT INTO t VALUES (2,1)").is_err());
            c.execute("DROP INDEX ix").unwrap();c.execute("INSERT INTO t VALUES (2,1)").unwrap();
        }
        std::fs::remove_dir_all(root).unwrap();
    }
}

#[cfg(test)]
mod expression_upsert_tests{
    use super::*;
    use crate::database::Value;
    fn rows(c:&mut SqlConnection,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=c.execute(q).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn expression_arbiter_updates_original_row_and_returns_final_values(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(a BIGINT,b BIGINT,v BIGINT)").unwrap();
        c.execute("CREATE UNIQUE INDEX ix ON t ((a+b))").unwrap();
        c.execute("INSERT INTO t VALUES (1,2,10)").unwrap();
        assert_eq!(rows(&mut c,"INSERT INTO t VALUES (2,1,20) ON CONFLICT ((a+b)) DO UPDATE SET v=EXCLUDED.v RETURNING *"),
            vec![vec![Value::Integer(1),Value::Integer(2),Value::Integer(20)]]);
        assert!(c.execute("INSERT INTO t VALUES (2,1,99) ON CONFLICT(a,b) DO NOTHING").is_err());
        assert_eq!(c.execute("INSERT INTO t VALUES (3,0,50),(4,0,60),(0,4,70) ON CONFLICT DO NOTHING").unwrap(),ResultSet::Affected(1));
        assert_eq!(rows(&mut c,"SELECT v FROM t ORDER BY v"),vec![vec![Value::Integer(20)],vec![Value::Integer(60)]]);
    }
    #[test]
    fn ignore_arbitrates_mixed_unique_keys_without_false_dependency_conflicts(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,a BIGINT,b BIGINT)").unwrap();
        c.execute("CREATE UNIQUE INDEX ix ON t ((a+b))").unwrap();
        c.execute("INSERT INTO t VALUES (1,1,2)").unwrap();
        assert_eq!(c.execute("INSERT INTO t VALUES (1,4,5),(2,2,1),(3,4,5),(4,NULL,5),(5,NULL,5) ON CONFLICT DO NOTHING").unwrap(),ResultSet::Affected(3));
        assert_eq!(rows(&mut c,"SELECT id FROM t ORDER BY id"),vec![vec![Value::Integer(1)],vec![Value::Integer(3)],vec![Value::Integer(4)],vec![Value::Integer(5)]]);
    }
    #[test]
    fn concurrent_expression_upserts_cannot_overwrite_committed_updates(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(a BIGINT,b BIGINT,v BIGINT)").unwrap();
        a.execute("CREATE UNIQUE INDEX ix ON t ((a+b))").unwrap();
        a.execute("INSERT INTO t VALUES (1,2,0)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("INSERT INTO t VALUES (2,1,10) ON CONFLICT DO UPDATE SET v=EXCLUDED.v").unwrap();
        let other=b.execute("INSERT INTO t VALUES (0,3,20) ON CONFLICT DO UPDATE SET v=EXCLUDED.v");
        a.commit().unwrap();
        if other.is_ok(){assert!(b.commit().is_err());}
        b.rollback().unwrap();
        assert_eq!(rows(&mut b,"SELECT v FROM t"),vec![vec![Value::Integer(10)]]);
    }
}

#[cfg(test)]
mod upsert_assignment_tests{
    use super::*;
    use crate::database::Value;
    fn rows(c:&mut SqlConnection,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=c.execute(q).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn arithmetic_upsert_reads_old_and_excluded_values_simultaneously(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,a BIGINT,b BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,10,20)").unwrap();
        assert_eq!(rows(&mut c,"INSERT INTO t VALUES (1,2,3) ON CONFLICT(id) DO UPDATE SET a=t.a+EXCLUDED.a,b=a+EXCLUDED.b RETURNING a,b"),
            vec![vec![Value::Integer(12),Value::Integer(13)]]);
        c.execute("INSERT INTO t VALUES (1,0,0) ON CONFLICT DO UPDATE SET a=b,b=a").unwrap();
        assert_eq!(rows(&mut c,"SELECT a,b FROM t"),vec![vec![Value::Integer(13),Value::Integer(12)]]);
    }
    #[test]
    fn expression_overflow_cannot_partially_publish_multirow_upsert(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,10),(2,9223372036854775807)").unwrap();
        assert!(c.execute("INSERT INTO t VALUES (1,2),(2,1),(3,4) ON CONFLICT(id) DO UPDATE SET v=v+EXCLUDED.v").is_err());
        assert_eq!(rows(&mut c,"SELECT id,v FROM t ORDER BY id"),vec![vec![Value::Integer(1),Value::Integer(10)],
            vec![Value::Integer(2),Value::Integer(i64::MAX as i128)]]);
    }
    #[test]
    fn upsert_assignments_preserve_nulls_and_typed_old_columns(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v INTEGER,s VARCHAR,old VARCHAR)").unwrap();
        c.execute("INSERT INTO t VALUES (1,5,'old','previous')").unwrap();
        c.execute("INSERT INTO t VALUES (1,NULL,'new',NULL) ON CONFLICT DO UPDATE SET v=v+EXCLUDED.v,old=s,s=EXCLUDED.s").unwrap();
        assert_eq!(rows(&mut c,"SELECT v,s,old FROM t"),vec![vec![Value::Null,Value::Text("new".into()),Value::Text("old".into())]]);
    }
}

#[cfg(test)]
mod conditional_upsert_tests{
    use super::*;
    use crate::database::Value;
    #[test]
    fn conditional_update_uses_original_rows_and_sql_unknown(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v BIGINT,stamp BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,10,5),(2,20,5),(3,30,5)").unwrap();
        let ResultSet::Rows{rows,..}=c.execute("INSERT INTO t VALUES (1,99,4),(2,88,NULL),(3,77,6),(4,40,1) ON CONFLICT(id) DO UPDATE SET v=EXCLUDED.v,stamp=EXCLUDED.stamp WHERE EXCLUDED.stamp>t.stamp RETURNING id,v").unwrap()else{panic!("rows");};
        let mut rows=rows;rows.sort_by_key(|r|if let Value::Integer(n)=r[0]{n}else{0});
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(77)],vec![Value::Integer(4),Value::Integer(40)]]);
        let ResultSet::Rows{rows,..}=c.execute("SELECT id,v FROM t ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(20)],vec![Value::Integer(3),Value::Integer(77)],vec![Value::Integer(4),Value::Integer(40)]]);
    }
    #[test]
    fn false_guard_does_not_evaluate_overflowing_assignment_or_touch_row(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v BIGINT)").unwrap();
        a.execute("INSERT INTO t VALUES (1,9223372036854775807)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        assert_eq!(a.execute("INSERT INTO t VALUES (1,1) ON CONFLICT DO UPDATE SET v=v+EXCLUDED.v WHERE FALSE").unwrap(),ResultSet::Affected(0));
        b.execute("UPDATE t SET v=42 WHERE id=1").unwrap();
        b.commit().unwrap();a.commit().unwrap();
        let ResultSet::Rows{rows,..}=a.execute("SELECT v FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(42)]]);
    }
    #[test]
    fn conditional_text_updates_use_shared_dictionary_coordinates(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,s VARCHAR)").unwrap();
        c.execute("INSERT INTO t VALUES (1,'z')").unwrap();
        assert_eq!(c.execute("INSERT INTO t VALUES (1,'a') ON CONFLICT DO UPDATE SET s=EXCLUDED.s WHERE excluded.s>t.s").unwrap(),ResultSet::Affected(0));
        assert_eq!(c.execute("INSERT INTO t VALUES (1,'zz') ON CONFLICT DO UPDATE SET s=EXCLUDED.s WHERE excluded.s>t.s").unwrap(),ResultSet::Affected(1));
    }
}

#[cfg(test)]
mod typed_upsert_tests{
    use super::*;
    use crate::database::Value;
    fn rows(c:&mut SqlConnection,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=c.execute(q).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn decimal_float_and_wide_assignments_match_native_select(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,d DECIMAL(22,4),f DOUBLE,h HUGEINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,123456789012345.1250,1.5,18446744073709551616)").unwrap();
        let expected=rows(&mut c,"SELECT CAST(d+CAST(0.1250 AS DECIMAL(22,4)) AS DECIMAL(22,4)),f+CAST(2.5 AS DOUBLE),h+CAST(1 AS HUGEINT) FROM t");
        assert_eq!(rows(&mut c,"INSERT INTO t VALUES (1,0.1250,2.5,1) ON CONFLICT DO UPDATE SET d=d+EXCLUDED.d,f=f+EXCLUDED.f,h=h+EXCLUDED.h RETURNING d,f,h"),expected);
    }
    #[test]
    fn temporal_and_text_upsert_guard_and_assignment(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,d DATE,s VARCHAR)").unwrap();
        c.execute("INSERT INTO t VALUES (1,'2026-01-01','old')").unwrap();
        assert_eq!(c.execute("INSERT INTO t VALUES (1,'2025-12-31','stale') ON CONFLICT DO UPDATE SET d=EXCLUDED.d,s=EXCLUDED.s WHERE excluded.d>t.d").unwrap(),ResultSet::Affected(0));
        c.execute("INSERT INTO t VALUES (1,'2026-01-02','new') ON CONFLICT DO UPDATE SET d=EXCLUDED.d+1,s=s||EXCLUDED.s WHERE excluded.d>t.d").unwrap();
        assert_eq!(rows(&mut c,"SELECT CAST(d AS VARCHAR),s FROM t"),vec![vec![Value::Text("2026-01-03".into()),Value::Text("oldnew".into())]]);
    }
    #[test]
    fn decimal_overflow_and_failed_cast_leave_all_rows_unchanged(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,d DECIMAL(5,2),s VARCHAR)").unwrap();
        c.execute("INSERT INTO t VALUES (1,10.00,'old'),(2,999.99,'old')").unwrap();
        let before=rows(&mut c,"SELECT * FROM t ORDER BY id");
        assert!(c.execute("INSERT INTO t VALUES (1,1.00,'new'),(2,0.01,'new'),(3,1.00,'new') ON CONFLICT DO UPDATE SET d=d+EXCLUDED.d,s=s||EXCLUDED.s").is_err());
        assert_eq!(rows(&mut c,"SELECT * FROM t ORDER BY id"),before);
        assert!(c.execute("INSERT INTO t VALUES (1,1.00,'bad') ON CONFLICT DO UPDATE SET d=CAST(EXCLUDED.s AS DECIMAL(5,2))").is_err());
        assert_eq!(rows(&mut c,"SELECT * FROM t ORDER BY id"),before);
    }
    #[test]
    fn conditional_and_cross_domain_excluded_assignments(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,a INTEGER,b BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,1,2)").unwrap();
        c.execute("INSERT INTO t VALUES (1,3,7) ON CONFLICT DO UPDATE SET a=EXCLUDED.b,b=CASE WHEN EXCLUDED.a>0 THEN b+EXCLUDED.b ELSE b END").unwrap();
        assert_eq!(rows(&mut c,"SELECT a,b FROM t"),vec![vec![Value::Integer(7),Value::Integer(9)]]);
        assert!(c.execute("INSERT INTO t VALUES (1,1,1) ON CONFLICT DO UPDATE SET b=random()").is_err());
    }
}

#[cfg(test)]
mod merge_sql_tests{
    use super::*;
    use crate::database::Value;
    fn rows(c:&mut SqlConnection,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=c.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn merge_updates_inserts_deletes_without_unique_constraint(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
        c.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,10),(2,20),(3,30)").unwrap();
        c.execute("INSERT INTO s VALUES (1,7),(2,-1),(4,40)").unwrap();
        let r=rows(&mut c,"MERGE INTO t AS dst USING s AS src ON dst.id=src.id WHEN MATCHED AND src.v<0 THEN DELETE WHEN MATCHED THEN UPDATE SET v=dst.v+src.v WHEN NOT MATCHED THEN INSERT (id,v) VALUES (src.id,src.v) WHEN NOT MATCHED BY SOURCE THEN DELETE RETURNING merge_action,id,v");
        assert_eq!(r,vec![vec![Value::Text("UPDATE".into()),Value::Integer(1),Value::Integer(17)],
            vec![Value::Text("DELETE".into()),Value::Integer(2),Value::Integer(20)],
            vec![Value::Text("DELETE".into()),Value::Integer(3),Value::Integer(30)],
            vec![Value::Text("INSERT".into()),Value::Integer(4),Value::Integer(40)]]);
        assert_eq!(rows(&mut c,"SELECT * FROM t ORDER BY id"),vec![vec![Value::Integer(1),Value::Integer(17)],vec![Value::Integer(4),Value::Integer(40)]]);
    }
    #[test]
    fn merge_derived_source_and_using_keys(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,10)").unwrap();
        c.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
        c.execute("INSERT INTO s VALUES (1,11),(2,22)").unwrap();
        c.execute("MERGE INTO t USING (SELECT id,v FROM s) AS q USING(id) WHEN MATCHED THEN UPDATE WHEN NOT MATCHED THEN INSERT BY NAME").unwrap();
        assert_eq!(rows(&mut c,"SELECT * FROM t ORDER BY id"),vec![vec![Value::Integer(1),Value::Integer(11)],vec![Value::Integer(2),Value::Integer(22)]]);
    }
    #[test]
    fn merge_rejects_multiple_modifying_matches_and_constraint_failure_atomically(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v BIGINT CHECK(v>=0))").unwrap();
        c.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,10)").unwrap();
        c.execute("INSERT INTO s VALUES (1,11),(1,12),(2,20)").unwrap();
        assert!(c.execute("MERGE INTO t USING s ON t.id=s.id WHEN MATCHED THEN UPDATE SET v=s.v WHEN NOT MATCHED THEN INSERT").is_err());
        assert_eq!(rows(&mut c,"SELECT * FROM t"),vec![vec![Value::Integer(1),Value::Integer(10)]]);
        c.execute("DELETE FROM s").unwrap();c.execute("INSERT INTO s VALUES (1,11),(2,-1)").unwrap();
        assert!(c.execute("MERGE INTO t USING s ON t.id=s.id WHEN MATCHED THEN UPDATE WHEN NOT MATCHED THEN INSERT").is_err());
        assert_eq!(rows(&mut c,"SELECT * FROM t"),vec![vec![Value::Integer(1),Value::Integer(10)]]);
    }
    #[test]
    fn merge_null_matches_and_by_source_are_distinct(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
        c.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (NULL,10),(1,20)").unwrap();
        c.execute("INSERT INTO s VALUES (NULL,30),(1,40)").unwrap();
        c.execute("MERGE INTO t USING s USING(id) WHEN MATCHED THEN UPDATE WHEN NOT MATCHED THEN INSERT WHEN NOT MATCHED BY SOURCE THEN DELETE").unwrap();
        assert_eq!(rows(&mut c,"SELECT v FROM t ORDER BY v"),vec![vec![Value::Integer(30)],vec![Value::Integer(40)]]);
    }
    #[test]
    fn merge_mvcc_preserves_disjoint_changes_and_rollback(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v BIGINT)").unwrap();
        a.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
        a.execute("INSERT INTO t VALUES (1,10),(2,20),(3,30)").unwrap();
        a.execute("INSERT INTO s VALUES (1,11),(4,44)").unwrap();
        a.begin().unwrap();b.begin().unwrap();
        a.execute("MERGE INTO t USING s ON t.id=s.id WHEN MATCHED THEN UPDATE WHEN NOT MATCHED THEN INSERT").unwrap();
        b.execute("UPDATE t SET v=99 WHERE id=2").unwrap();b.commit().unwrap();a.commit().unwrap();
        assert_eq!(rows(&mut a,"SELECT v FROM t ORDER BY id"),vec![vec![Value::Integer(11)],vec![Value::Integer(99)],vec![Value::Integer(30)],vec![Value::Integer(44)]]);
        a.begin().unwrap();a.execute("MERGE INTO t USING s ON t.id=s.id WHEN NOT MATCHED BY SOURCE THEN DELETE").unwrap();a.rollback().unwrap();
        assert_eq!(rows(&mut b,"SELECT v FROM t ORDER BY id").len(),4);
    }
    #[cfg(unix)]
    #[test]
    fn merge_derived_source_physical_wal_recovery(){
        let root=std::env::temp_dir().join(format!("rd-merge-{}-{}",std::process::id(),super::super::wall_clock_micros().unwrap()));
        std::fs::create_dir(&root).unwrap();let path=root.join("db");
        {
            let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
            c.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,v BIGINT)").unwrap();
            c.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
            c.execute("INSERT INTO t VALUES (1,10),(3,30)").unwrap();
            c.execute("INSERT INTO s VALUES (1,11),(2,22)").unwrap();db.checkpoint().unwrap();
            c.execute("MERGE INTO t USING (SELECT id,v FROM s) q ON t.id=q.id WHEN MATCHED THEN UPDATE WHEN NOT MATCHED THEN INSERT WHEN NOT MATCHED BY SOURCE THEN DELETE").unwrap();
        }
        let db=MvccDatabase::open(&path,Limits::default()).unwrap();let mut c=db.connect();
        assert_eq!(rows(&mut c,"SELECT * FROM t ORDER BY id"),vec![vec![Value::Integer(1),Value::Integer(11)],vec![Value::Integer(2),Value::Integer(22)]]);
        db.compact().unwrap();drop(c);drop(db);std::fs::remove_dir_all(root).unwrap();
    }
}

#[cfg(test)]
mod expression_index_sql_export_tests{
    use super::*;
    #[test]
    fn expression_index_export_rebinds_quoted_columns_and_restores_uniqueness(){
        let db=MvccDatabase::default();let mut source=db.connect();
        source.execute(r#"CREATE TABLE t("a b" BIGINT,c0 BIGINT)"#).unwrap();
        source.execute(r#"CREATE UNIQUE INDEX ix ON t (("a b"+c0))"#).unwrap();
        source.execute("INSERT INTO t VALUES (1,2)").unwrap();
        let mut statements=Vec::new();
        source.export_sql(true,|_|true,|sql|{statements.push(sql.to_owned());Ok(())}).unwrap();
        assert!(statements.iter().any(|s|s.contains(r#"("a b" + "c0")"#)&&s.starts_with("CREATE UNIQUE INDEX")));
        let restored=MvccDatabase::default();let mut target=restored.connect();
        for statement in statements{target.execute(&statement).unwrap();}
        assert!(target.execute("INSERT INTO t VALUES (2,1)").is_err());
        target.execute("INSERT INTO t VALUES (2,2)").unwrap();
    }
}
