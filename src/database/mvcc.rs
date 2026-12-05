//! Shared SQL snapshot isolation. Connections own private catalog views;
//! only snapshot acquisition and commit publication take the coordinator lock.
//! DML uses table-version conflict detection with a safe literal-append rebase.
//! Schema changes are conservatively exclusive. The native SQL evaluator,
//! constraints and durable page format remain the sole execution/storage path.
use super::{cache_limit,error,Database,DatabaseError,DurableDatabase,Entry,Limits,RandomState,ResultSet};
use crate::sql::{self,Statement,ConflictAction};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc,Mutex,MutexGuard};

fn snapshot(db:&Database)->Result<Database,DatabaseError>{
    let mut catalog=BTreeMap::new();
    for (name,e) in &db.catalog{
        catalog.insert(name.clone(),Entry{
            names:e.names.clone(),types:e.types.clone(),rows:e.rows,
            dictionary:e.dictionary.clone(),defaults:e.defaults.clone(),
            not_null:e.not_null.clone(),checks:e.checks.clone(),keys:e.keys.clone(),
            foreign:e.foreign.clone(),table:e.table.query_view(cache_limit())?,
        });
    }
    Ok(Database{catalog,type_aliases:db.type_aliases.clone(),limits:db.limits,
        transaction:None,random_state:RandomState::default()})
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
    backend:Backend,
    revision:u64,
    schema_revision:u64,
    tables:BTreeMap<String,u64>,
}

/// Clone the database handle to share one coordinator. Open a persistent
/// path only once, just as required by DurableDatabase's exclusive-owner
/// contract. Each connect() creates an independent SQL session.
#[derive(Clone)]
pub struct MvccDatabase{state:Arc<Mutex<State>>}
impl MvccDatabase{
    pub fn new(limits:Limits)->Self{Self::from_backend(Backend::Memory(Database::new(limits)))}
    pub fn open(path:impl AsRef<Path>,limits:Limits)->Result<Self,DatabaseError>{
        Ok(Self::from_backend(Backend::Durable(DurableDatabase::open(path,limits)?)))
    }
    fn from_backend(backend:Backend)->Self{
        Self{state:Arc::new(Mutex::new(State{backend,revision:0,schema_revision:0,tables:BTreeMap::new()}))}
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
    fn start(&self,random:RandomState)->Result<Transaction,DatabaseError>{
        let (base,mut view)={
            let state=self.lock()?;
            (state.revision,snapshot(state.backend.committed()?)?)
        };
        view.random_state=random;
        view.begin()?;
        Ok(Transaction{base,view,writes:BTreeMap::new(),append_log:Vec::new(),ddl:false,failed:false})
    }
    fn publish(&self,tx:&mut Transaction)->Result<(),DatabaseError>{
        let mut state=self.lock()?;
        state.backend.committed()?;
        if !tx.ddl&&tx.writes.is_empty(){return Ok(());}
        if state.schema_revision>tx.base || (tx.ddl&&state.revision!=tx.base){
            return Err(error("transaction conflict: catalog changed"));
        }
        let next=state.revision.checked_add(1).ok_or_else(||error("SQL MVCC revision overflow"))?;
        let candidate=if tx.ddl{snapshot(&tx.view)?}else{
            // A transaction replaces only the tables it wrote. Read-only
            // tables must never overwrite a newer committed version.
            let mut merged=snapshot(state.backend.committed()?)?;
            let mut rebase=std::collections::BTreeSet::new();
            for (name,kind) in &tx.writes{
                let changed=state.tables.get(name).copied().unwrap_or(0)>tx.base;
                if changed{
                    if *kind!=WriteKind::Append{
                        return Err(error(format!("transaction conflict: table {name} changed")));
                    }
                    rebase.insert(name.clone());
                }else{
                    // Clone the exact transaction result including dictionary
                    // codes and immutable blocks; never rerun a query.
                    let e=tx.view.catalog.get(name).ok_or_else(||error("missing transaction table"))?;
                    merged.catalog.insert(name.clone(),Entry{
                        names:e.names.clone(),types:e.types.clone(),rows:e.rows,
                        dictionary:e.dictionary.clone(),defaults:e.defaults.clone(),
                        not_null:e.not_null.clone(),checks:e.checks.clone(),keys:e.keys.clone(),
                        foreign:e.foreign.clone(),table:e.table.query_view(cache_limit())?,
                    });
                }
            }
            // Only literal INSERT with ConflictAction::Error is replayable:
            // no query, upsert, volatile expression or RETURNING is repeated.
            // Apply in original order; native constraints reject collisions.
            for (name,text) in &tx.append_log{
                if rebase.contains(name){merged.execute(text)?;}
            }
            // Concurrent writes to distinct tables can still invalidate a
            // foreign key. Check the combined catalog before publication.
            super::foreign::validate_catalog(&merged.catalog)?;
            merged
        };
        // Durable publication completes before any new snapshot is admitted.
        // On an uncertain storage failure the backend is poisoned.
        state.backend.publish(candidate)?;
        if tx.ddl{state.schema_revision=next;state.tables.clear();}
        else{for name in tx.writes.keys(){state.tables.insert(name.clone(),next);}}
        state.revision=next;
        Ok(())
    }
}
impl Default for MvccDatabase{fn default()->Self{Self::new(Limits::default())}}

#[derive(Clone,Copy,PartialEq,Eq)]
enum WriteKind{Append,Replace}
enum Effect{Read,Ddl,Write(String,WriteKind)}
fn effect(stmt:&Statement)->Effect{
    match stmt{
        Statement::Select(_)=>Effect::Read,
        Statement::Insert(name,_,_,ConflictAction::Error)=>Effect::Write(name.clone(),WriteKind::Append),
        Statement::Insert(name,..)|Statement::InsertSelect(name,..)|
        Statement::Update(name,..)|Statement::Delete(name,..)=>Effect::Write(name.clone(),WriteKind::Replace),
        Statement::Returning(inner,_)=>match effect(inner){
            Effect::Write(name,_)=>Effect::Write(name,WriteKind::Replace),other=>other,
        },
        Statement::ConditionalDdl(inner)=>effect(inner),
        _=>Effect::Ddl,
    }
}
struct Transaction{
    base:u64,view:Database,writes:BTreeMap<String,WriteKind>,
    append_log:Vec<(String,String)>,ddl:bool,failed:bool,
}
impl Transaction{
    fn apply(&mut self,stmt:Statement,text:&str)->Result<ResultSet,DatabaseError>{
        let Some(stmt)=self.view.resolve_conditional_ddl(stmt)? else{return Ok(ResultSet::Affected(0));};
        let change=effect(&stmt);
        let result=self.view.execute_statement(stmt)?;
        match change{
            Effect::Read=>{},
            Effect::Ddl=>self.ddl=true,
            Effect::Write(name,kind)=>{
                if kind==WriteKind::Append{self.append_log.push((name.clone(),text.to_owned()));}
                self.writes.entry(name).and_modify(|old|{
                    if kind==WriteKind::Replace{*old=kind;}
                }).or_insert(kind);
            }
        }
        Ok(result)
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
        b.execute("CREATE TABLE u (x BIGINT)").unwrap();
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
}
