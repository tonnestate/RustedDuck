//! SQL MVCC with snapshot-local catalogs and stable process-local row
//! identities. The native column executor owns values, constraints, and
//! copy-on-write blocks. A commit merges only the transaction's writes;
//! row deltas never re-evaluate their original predicates on newer data.
use super::{cache_limit,error,Database,DatabaseError,DurableDatabase,Entry,Limits,RandomState,ResultSet};
use crate::sql::{self,Statement,ConflictAction,Condition,Input,InsertCell,ReturnItem};
use std::collections::{BTreeMap,BTreeSet};
use std::path::Path;
use std::sync::{Arc,Mutex,MutexGuard,atomic::{AtomicU64,AtomicUsize,Ordering}};
mod row_merge;

fn copy_entry(e:&Entry)->Result<Entry,DatabaseError>{
    Ok(Entry{names:e.names.clone(),types:e.types.clone(),rows:e.rows,
        dictionary:e.dictionary.clone(),defaults:e.defaults.clone(),not_null:e.not_null.clone(),
        checks:e.checks.clone(),keys:e.keys.clone(),foreign:e.foreign.clone(),
        table:e.table.query_view(cache_limit())?})
}
fn snapshot(db:&Database)->Result<Database,DatabaseError>{
    let mut catalog=BTreeMap::new();
    for (name,e) in &db.catalog{catalog.insert(name.clone(),copy_entry(e)?);}
    Ok(Database{catalog,type_aliases:db.type_aliases.clone(),limits:db.limits,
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
    fn publish(&mut self,db:Database)->Result<(),DatabaseError>{
        match self{Self::Memory(current)=>{*current=db;Ok(())},
            Self::Durable(current)=>current.mvcc_publish(db)}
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
pub struct MvccDatabase{state:Arc<Mutex<State>>,ids:Arc<AtomicU64>,leases:Arc<AtomicUsize>}
struct SnapshotLease(Arc<AtomicUsize>);
impl Drop for SnapshotLease{
    fn drop(&mut self){self.0.fetch_sub(1,Ordering::AcqRel);}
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
            state:Arc::new(Mutex::new(State{backend,revision:0,type_revision:0,
                tables:BTreeMap::new(),schemas:BTreeMap::new(),indices}))})
    }
    fn lock(&self)->Result<MutexGuard<'_,State>,DatabaseError>{
        self.state.lock().map_err(|_|error("SQL MVCC coordinator poisoned"))
    }
    pub fn connect(&self)->SqlConnection{
        SqlConnection{shared:self.clone(),active:None,random:RandomState::default()}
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
    /// Reclaim obsolete pages only when no snapshot can reference them.
    pub fn compact(&self)->Result<(),DatabaseError>{
        let mut state=self.lock()?;
        if self.active_snapshots()!=0{return Err(error("compaction requires no active SQL snapshots"));}
        match &mut state.backend{Backend::Memory(_)=>Err(error("no database file configured")),
            Backend::Durable(db)=>db.compact()}
    }
    fn start(&self,random:RandomState)->Result<Transaction,DatabaseError>{
        let (base,mut view,indices,lease)={
            let state=self.lock()?;
            let view=snapshot(state.backend.committed()?)?;
            self.leases.fetch_update(Ordering::AcqRel,Ordering::Acquire,|n|n.checked_add(1))
                .map_err(|_|error("SQL snapshot count overflow"))?;
            (state.revision,view,state.indices.clone(),SnapshotLease(self.leases.clone()))
        };
        view.random_state=random;
        view.begin()?;
        Ok(Transaction{base,view,indices,ids:self.ids.clone(),writes:BTreeMap::new(),
            schema_writes:BTreeSet::new(),type_ddl:false,failed:false,_lease:lease})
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
        // Durable data and its manifest must be published before the
        // new in-process generation/row identities become observable.
        state.backend.publish(candidate)?;
        if tx.type_ddl{state.type_revision=next;state.tables.clear();state.schemas.clear();}
        else{
            for name in &tx.schema_writes{
                state.schemas.insert(name.clone(),next);state.tables.insert(name.clone(),next);
            }
            for name in tx.writes.keys(){state.tables.insert(name.clone(),next);}
        }
        state.indices=indices;state.revision=next;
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
    fn apply(&mut self,stmt:Statement,_text:&str)->Result<ResultSet,DatabaseError>{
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
pub struct SqlConnection{shared:MvccDatabase,active:Option<Transaction>,random:RandomState}
impl SqlConnection{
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
    pub fn execute(&mut self,text:&str)->Result<ResultSet,DatabaseError>{
        if self.active.is_some(){
            let parsed={
                let tx=self.active.as_ref().expect("active");
                sql::parse_with_types(text,&tx.view.type_aliases).map_err(DatabaseError::Sql)
            };
            let stmt=match parsed{Ok(s)=>s,Err(e)=>{
                self.active.as_mut().expect("active").failed=true;return Err(e);
            }};
            match stmt{
                Statement::Rollback=>{self.rollback()?;Ok(ResultSet::Affected(0))},
                Statement::Commit=>{self.commit()?;Ok(ResultSet::Affected(0))},
                other=>{
                    let tx=self.active.as_mut().expect("active");
                    if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
                    let result=if matches!(&other,Statement::Begin){
                        Err(error("transaction already active"))
                    }else{tx.apply(other,text)};
                    if result.is_err(){tx.failed=true;}
                    result
                }
            }
        }else{
            let mut tx=self.shared.start(self.random.clone())?;
            let stmt=sql::parse_with_types(text,&tx.view.type_aliases).map_err(DatabaseError::Sql)?;
            match stmt{
                Statement::Begin=>{self.active=Some(tx);Ok(ResultSet::Affected(0))},
                Statement::Commit|Statement::Rollback=>Err(error("no active transaction")),
                other=>{let result=tx.apply(other,text)?;self.shared.publish(&mut tx)?;Ok(result)}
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
        a.execute("UPDATE t SET x=2").unwrap();b.execute("UPDATE t SET x=3").unwrap();
        a.commit().unwrap();assert!(b.commit().is_err());assert!(b.is_aborted());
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
        b.execute("ALTER TABLE t ADD COLUMN z BIGINT").unwrap();
        assert!(a.commit().is_err());a.rollback().unwrap();assert_eq!(count(&mut b,"t"),0);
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
        b.execute("UPDATE t SET x=7 WHERE x=3").unwrap();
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
        b.execute("UPDATE t SET s='y' WHERE id=1").unwrap();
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
        a.execute("CREATE TABLE v (x BIGINT)").unwrap();b.execute("CREATE TABLE v (x BIGINT)").unwrap();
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
            a.begin().unwrap();b.execute("DELETE FROM t").unwrap();
            assert_eq!(db.active_snapshots(),1);
            db.checkpoint().unwrap();assert!(db.compact().is_err());
            assert_eq!(count(&mut a,"t"),1);drop(a);
            assert_eq!(db.active_snapshots(),0);db.compact().unwrap();
            assert_eq!(count(&mut b,"t"),0);
        }
        let db=MvccDatabase::open(&path,Limits::default()).unwrap();
        assert_eq!(count(&mut db.connect(),"t"),0);drop(db);
        std::fs::remove_dir_all(root).unwrap();
    }
}
