//! Node-API adapter. All SQL execution is owned by the native Rust engine.
//! No JS SQL parser, embedded DuckDB runtime, or separate storage layer.
use napi::{Env,JsObject,Result,Task,Error,Status};
use napi::bindgen_prelude::{AsyncTask,BigInt,Buffer};
use rd::database::arrow::{self,ArrowSqlScan,IpcScanSource,RecordBatch,RecordBatchReader};
use arrow_array::RecordBatchIterator;
use napi_derive::napi;
use rd::database::{DatabaseError,Limits,MvccDatabase,ParameterValue,PreparedSql,ResultSet,SqlConnection};
use rd::types::LogicalType;
use std::sync::{Arc,Mutex,atomic::{AtomicBool,Ordering}};

mod value;
pub use value::Parameter;
type Typed=(Vec<LogicalType>,ResultSet);

fn invalid(message:impl Into<String>)->Error{Error::new(Status::InvalidArg,message.into())}
fn fail(message:impl Into<String>)->Error{Error::new(Status::GenericFailure,message.into())}
fn engine(e:DatabaseError)->Error{fail(format!("{e:?}"))}
fn poisoned()->Error{fail("RustedDuck session lock poisoned")}

struct Session{connection:Mutex<Option<SqlConnection>>,busy:AtomicBool}
type Shared=Arc<Session>;
impl Session{
    fn new(connection:SqlConnection)->Shared{
        Arc::new(Self{connection:Mutex::new(Some(connection)),busy:AtomicBool::new(false)})
    }
    fn acquire(self:&Arc<Self>)->Result<Permit>{
        self.busy.compare_exchange(false,true,Ordering::AcqRel,Ordering::Acquire)
            .map_err(|_|fail("connection is busy; await the previous operation"))?;
        Ok(Permit(self.clone()))
    }
}
struct Permit(Shared);
impl Drop for Permit{
    fn drop(&mut self){self.0.busy.store(false,Ordering::Release);}
}

// Opening a persistent database may perform recovery. Do not block
// the Node event loop on native disk I/O.
#[napi]
pub struct Database{inner:Mutex<Option<MvccDatabase>>}
#[napi]
impl Database{
    #[napi]
    pub fn connect(&self)->Result<Connection>{
        let guard=self.inner.lock().map_err(|_|poisoned())?;
        let db=guard.as_ref().ok_or_else(||fail("database is closed"))?;
        Ok(Connection{shared:Session::new(db.connect())})
    }
    #[napi]
    pub fn close(&self)->Result<()>{
        self.inner.lock().map_err(|_|poisoned())?.take();Ok(())
    }
}
pub struct OpenTask{path:String}
impl Task for OpenTask{
    type Output=MvccDatabase;
    type JsValue=Database;
    fn compute(&mut self)->Result<Self::Output>{
        if self.path.is_empty()||self.path==":memory:"{Ok(MvccDatabase::default())}
        else{
            if self.path.contains('\0'){return Err(invalid("path contains NUL"));}
            MvccDatabase::open(&self.path,Limits::default()).map_err(engine)
        }
    }
    fn resolve(&mut self,_env:Env,db:Self::Output)->Result<Self::JsValue>{
        Ok(Database{inner:Mutex::new(Some(db))})
    }
}
#[napi]
pub fn open_database(path:Option<String>)->AsyncTask<OpenTask>{
    AsyncTask::new(OpenTask{path:path.unwrap_or_else(||":memory:".into())})
}

enum Request{Direct(String),Prepared(PreparedSql,Vec<ParameterValue>)}
fn request(sql:String,parameters:Option<Vec<Parameter>>)->Result<Request>{
    if sql.len()>16*1024*1024{return Err(invalid("SQL byte limit"));}
    match parameters{
        None=>Ok(Request::Direct(sql)),
        Some(values)=>{
            let template=PreparedSql::new(&sql).map_err(invalid)?;
            let values=value::bind_parameters(&template,values)?;
            Ok(Request::Prepared(template,values))
        }
    }
}
fn run(c:&mut SqlConnection,req:Request)->Result<Typed>{
    match req{
        Request::Direct(sql)=>c.execute_typed(&sql),
        Request::Prepared(template,values)=>c.execute_prepared_typed(&template,&values),
    }.map_err(engine)
}

#[napi]
pub struct Connection{shared:Shared}
#[napi]
impl Connection{
    #[napi]
    pub fn execute(&self,sql:String,parameters:Option<Vec<Parameter>>)->Result<AsyncTask<QueryTask>>{
        let req=request(sql,parameters)?;
        QueryTask::schedule(&self.shared,req)
    }
    #[napi]
    pub fn prepare(&self,sql:String)->Result<PreparedStatement>{
        let _permit=self.shared.acquire()?;
        let guard=self.shared.connection.lock().map_err(|_|poisoned())?;
        if guard.is_none(){return Err(fail("connection is closed"));}
        let template=PreparedSql::new(&sql).map_err(invalid)?;
        Ok(PreparedStatement{shared:self.shared.clone(),template:Some(template)})
    }
    #[napi]
    pub fn begin(&self)->Result<AsyncTask<ControlTask>>{ControlTask::schedule(&self.shared,Control::Begin)}
    #[napi]
    pub fn commit(&self)->Result<AsyncTask<ControlTask>>{ControlTask::schedule(&self.shared,Control::Commit)}
    #[napi]
    pub fn rollback(&self)->Result<AsyncTask<ControlTask>>{ControlTask::schedule(&self.shared,Control::Rollback)}
    #[napi]
    pub fn close(&self)->Result<AsyncTask<ControlTask>>{ControlTask::schedule(&self.shared,Control::Close)}
    #[napi]
    pub fn register_arrow_ipc(&self,name:String,bytes:Buffer)->Result<AsyncTask<ArrowRegistrationTask>>{
        if bytes.len()>256*1024*1024{return Err(invalid("Arrow IPC byte limit"));}
        let permit=self.shared.acquire()?;
        Ok(AsyncTask::new(ArrowRegistrationTask{permit:Some(permit),name,bytes:Some(bytes.to_vec())}))
    }
    #[napi]
    pub fn unregister_arrow(&self,name:String)->Result<AsyncTask<ArrowRegistrationTask>>{
        let permit=self.shared.acquire()?;
        Ok(AsyncTask::new(ArrowRegistrationTask{permit:Some(permit),name,bytes:None}))
    }
    #[napi]
    pub fn query_arrow_stream(&self,sql:String,parameters:Option<Vec<Parameter>>)->Result<AsyncTask<ArrowOpenTask>>{
        ArrowOpenTask::schedule(&self.shared,request(sql,parameters)?)
    }
    #[napi]
    pub fn transaction_state(&self)->Result<String>{
        let _permit=self.shared.acquire()?;
        let guard=self.shared.connection.lock().map_err(|_|poisoned())?;
        let c=guard.as_ref().ok_or_else(||fail("connection is closed"))?;
        Ok(if c.is_aborted(){"aborted"}else if c.in_transaction(){"active"}else{"idle"}.into())
    }
}

#[napi]
pub struct PreparedStatement{shared:Shared,template:Option<PreparedSql>}
#[napi]
impl PreparedStatement{
    #[napi(getter)]
    pub fn parameter_count(&self)->Result<u32>{
        Ok(self.template.as_ref().ok_or_else(||fail("statement is closed"))?.parameter_count() as u32)
    }
    #[napi]
    pub fn parameter_names(&self)->Result<Vec<String>>{
        let p=self.template.as_ref().ok_or_else(||fail("statement is closed"))?;
        Ok((0..p.parameter_count()).map(|i|p.parameter_name(i).expect("bound parameter slot").to_owned()).collect())
    }
    #[napi]
    pub fn execute(&self,parameters:Vec<Parameter>)->Result<AsyncTask<QueryTask>>{
        let p=self.template.as_ref().ok_or_else(||fail("statement is closed"))?;
        let values=value::bind_parameters(p,parameters)?;
        QueryTask::schedule(&self.shared,Request::Prepared(p.clone(),values))
    }
    #[napi]
    pub fn query_arrow_stream(&self,parameters:Vec<Parameter>)->Result<AsyncTask<ArrowOpenTask>>{
        let p=self.template.as_ref().ok_or_else(||fail("statement is closed"))?;
        let values=value::bind_parameters(p,parameters)?;
        ArrowOpenTask::schedule(&self.shared,Request::Prepared(p.clone(),values))
    }
    #[napi]
    pub fn close(&mut self){self.template.take();}
}

pub struct QueryTask{permit:Option<Permit>,request:Option<Request>}
impl QueryTask{
    fn schedule(session:&Shared,request:Request)->Result<AsyncTask<Self>>{
        let permit=session.acquire()?;
        Ok(AsyncTask::new(Self{permit:Some(permit),request:Some(request)}))
    }
}
impl Task for QueryTask{
    type Output=Typed;
    type JsValue=QueryResult;
    fn compute(&mut self)->Result<Self::Output>{
        let permit=self.permit.take().ok_or_else(||fail("query already executed"))?;
        let request=self.request.take().ok_or_else(||fail("query already executed"))?;
        // Permit and lock drop on all exit paths, including SQL errors.
        let mut guard=permit.0.connection.lock().map_err(|_|poisoned())?;
        let c=guard.as_mut().ok_or_else(||fail("connection is closed"))?;
        run(c,request)
    }
    fn resolve(&mut self,_env:Env,output:Self::Output)->Result<Self::JsValue>{
        Ok(QueryResult{result:Some(output),position:0})
    }
}

#[derive(Clone,Copy)]
enum Control{Begin,Commit,Rollback,Close}
pub struct ControlTask{permit:Option<Permit>,control:Control}
impl ControlTask{
    fn schedule(session:&Shared,control:Control)->Result<AsyncTask<Self>>{
        let permit=session.acquire()?;
        Ok(AsyncTask::new(Self{permit:Some(permit),control}))
    }
}
impl Task for ControlTask{
    type Output=bool;
    type JsValue=bool;
    fn compute(&mut self)->Result<bool>{
        let permit=self.permit.take().ok_or_else(||fail("operation already executed"))?;
        let mut guard=permit.0.connection.lock().map_err(|_|poisoned())?;
        if matches!(self.control,Control::Close){guard.take();return Ok(true);}
        let c=guard.as_mut().ok_or_else(||fail("connection is closed"))?;
        match self.control{
            Control::Begin=>c.begin(),
            Control::Commit=>c.commit(),
            Control::Rollback=>c.rollback(),
            Control::Close=>unreachable!(),
        }.map_err(engine)?;
        Ok(true)
    }
    fn resolve(&mut self,_env:Env,output:bool)->Result<bool>{Ok(output)}
}

// IPC avoids holding JavaScript-owned buffers or callbacks inside the
// native session. Each emitted Buffer is a standalone standard IPC stream.
struct BoundedIpc(Vec<u8>);
impl std::io::Write for BoundedIpc{
    fn write(&mut self,bytes:&[u8])->std::io::Result<usize>{
        if self.0.len().saturating_add(bytes.len())>256*1024*1024{
            return Err(std::io::Error::other("Arrow IPC output byte limit"));
        }
        self.0.extend_from_slice(bytes);Ok(bytes.len())
    }
    fn flush(&mut self)->std::io::Result<()>{Ok(())}
}
fn ipc<R:RecordBatchReader>(reader:R)->Result<Vec<u8>>{
    let mut out=BoundedIpc(Vec::new());
    arrow::write_arrow_stream(&mut out,reader).map_err(|e|fail(e.to_string()))?;
    Ok(out.0)
}
pub struct ArrowRegistrationTask{permit:Option<Permit>,name:String,bytes:Option<Vec<u8>>}
impl Task for ArrowRegistrationTask{
    type Output=bool;
    type JsValue=bool;
    fn compute(&mut self)->Result<bool>{
        let permit=self.permit.take().ok_or_else(||fail("operation already executed"))?;
        let source=self.bytes.take().map(IpcScanSource::try_new).transpose().map_err(|e|fail(e.to_string()))?;
        let mut guard=permit.0.connection.lock().map_err(|_|poisoned())?;
        let c=guard.as_mut().ok_or_else(||fail("connection is closed"))?;
        if let Some(source)=source{c.register_arrow_source(&self.name,Arc::new(source))}
        else{c.unregister_arrow(&self.name)}.map_err(engine)?;
        Ok(true)
    }
    fn resolve(&mut self,_env:Env,output:bool)->Result<bool>{Ok(output)}
}
pub struct ArrowOpenTask{permit:Option<Permit>,request:Option<Request>}
impl ArrowOpenTask{
    fn schedule(session:&Shared,request:Request)->Result<AsyncTask<Self>>{
        Ok(AsyncTask::new(Self{permit:Some(session.acquire()?),request:Some(request)}))
    }
}
impl Task for ArrowOpenTask{
    type Output=(ArrowSqlScan,Vec<u8>);
    type JsValue=ArrowStreamResult;
    fn compute(&mut self)->Result<Self::Output>{
        let permit=self.permit.take().ok_or_else(||fail("operation already executed"))?;
        let mut guard=permit.0.connection.lock().map_err(|_|poisoned())?;
        let c=guard.as_mut().ok_or_else(||fail("connection is closed"))?;
        let request=self.request.take().ok_or_else(||fail("operation already executed"))?;
        let reader=match request{
            Request::Direct(sql)=>c.query_arrow_stream(&sql),
            Request::Prepared(template,values)=>c.query_prepared_arrow_stream(&template,&values),
        }.map_err(engine)?;
        let schema=ipc(RecordBatchIterator::new(Vec::<std::result::Result<RecordBatch,_>>::new(),reader.schema()))?;
        Ok((reader,schema))
    }
    fn resolve(&mut self,_env:Env,(reader,schema):Self::Output)->Result<Self::JsValue>{
        Ok(ArrowStreamResult{state:Arc::new(ArrowStreamState{reader:Mutex::new(Some(reader)),busy:AtomicBool::new(false)}),schema})
    }
}
struct ArrowStreamState{reader:Mutex<Option<ArrowSqlScan>>,busy:AtomicBool}
struct ArrowPermit(Arc<ArrowStreamState>);
impl Drop for ArrowPermit{fn drop(&mut self){self.0.busy.store(false,Ordering::Release);}}
impl ArrowStreamState{
    fn acquire(self:&Arc<Self>)->Result<ArrowPermit>{
        self.busy.compare_exchange(false,true,Ordering::AcqRel,Ordering::Acquire).map_err(|_|fail("Arrow stream busy"))?;
        Ok(ArrowPermit(self.clone()))
    }
}
#[napi]
pub struct ArrowStreamResult{state:Arc<ArrowStreamState>,schema:Vec<u8>}
#[napi]
impl ArrowStreamResult{
    #[napi]
    pub fn schema_ipc(&self)->Buffer{self.schema.clone().into()}
    #[napi]
    pub fn fetch_next_ipc(&self)->Result<AsyncTask<ArrowNextTask>>{
        Ok(AsyncTask::new(ArrowNextTask{permit:Some(self.state.acquire()?)}))
    }
    #[napi]
    pub fn close(&self)->Result<()>{
        let _permit=self.state.acquire()?;
        self.state.reader.lock().map_err(|_|poisoned())?.take();
        Ok(())
    }
}
pub struct ArrowNextTask{permit:Option<ArrowPermit>}
impl Task for ArrowNextTask{
    type Output=Option<Vec<u8>>;
    type JsValue=Option<Buffer>;
    fn compute(&mut self)->Result<Self::Output>{
        let permit=self.permit.take().ok_or_else(||fail("operation already executed"))?;
        let mut reader=permit.0.reader.lock().map_err(|_|poisoned())?;
        let Some(stream)=reader.as_mut()else{return Ok(None);};
        let batch=match stream.next(){
            Some(Ok(batch))=>batch,
            Some(Err(e))=>{reader.take();return Err(fail(e.to_string()));}
            None=>{reader.take();return Ok(None);}
        };
        let schema=batch.schema();
        match ipc(RecordBatchIterator::new(vec![Ok(batch)],schema)){
            Ok(bytes)=>Ok(Some(bytes)),Err(e)=>{reader.take();Err(e)}
        }
    }
    fn resolve(&mut self,_env:Env,output:Self::Output)->Result<Self::JsValue>{Ok(output.map(Into::into))}
}

#[napi(object)]
pub struct ColumnInfo{
    pub name:String,pub logical_type:String,pub precision:Option<u32>,pub scale:Option<u32>,
}
#[napi]
pub struct QueryResult{result:Option<Typed>,position:usize}
#[napi]
impl QueryResult{
    #[napi(getter)]
    pub fn kind(&self)->Result<String>{
        let (_,r)=self.result.as_ref().ok_or_else(||fail("result is closed"))?;
        Ok(if matches!(r,ResultSet::Rows{..}){"rows"}else{"affected"}.into())
    }
    #[napi(getter)]
    pub fn row_count(&self)->Result<BigInt>{
        let (_,r)=self.result.as_ref().ok_or_else(||fail("result is closed"))?;
        let n=match r{ResultSet::Rows{rows,..}=>rows.len(),ResultSet::Affected(_)=>0};
        Ok(value::unsigned(n as u128))
    }
    #[napi(getter)]
    pub fn affected_rows(&self)->Result<BigInt>{
        let (_,r)=self.result.as_ref().ok_or_else(||fail("result is closed"))?;
        let n=match r{ResultSet::Affected(n)=>*n,ResultSet::Rows{..}=>0};
        Ok(value::unsigned(n as u128))
    }
    #[napi]
    pub fn columns(&self)->Result<Vec<ColumnInfo>>{
        let (types,r)=self.result.as_ref().ok_or_else(||fail("result is closed"))?;
        let ResultSet::Rows{columns,..}=r else{return Ok(Vec::new());};
        Ok(columns.iter().zip(types).map(|(name,ty)|{
            let (precision,scale)=if let LogicalType::Decimal(d)=ty{
                (Some(d.width() as u32),Some(d.scale() as u32))
            }else{(None,None)};
            ColumnInfo{name:name.clone(),logical_type:value::type_name(*ty),precision,scale}
        }).collect())
    }
    /// Return positional rows, preserving duplicate column headings.
    /// The underlying native result is materialized; this only bounds
    /// conversion into JavaScript values, not the SQL executor's memory.
    #[napi]
    pub fn fetch_many(&mut self,env:Env,count:Option<u32>)->Result<JsObject>{
        let (_,r)=self.result.as_ref().ok_or_else(||fail("result is closed"))?;
        let ResultSet::Rows{rows,..}=r else{return Err(invalid("result has no rows"));};
        let count=count.unwrap_or(1024);
        if count>4096{return Err(invalid("fetchMany limit is 4096 rows"));}
        let end=self.position.saturating_add(count as usize).min(rows.len());
        let mut out=env.create_array_with_length(end-self.position)?;
        for (i,row) in rows[self.position..end].iter().enumerate(){
            let mut cells=env.create_array_with_length(row.len())?;
            for (j,cell) in row.iter().enumerate(){
                cells.set_element(j as u32,value::to_js(&env,cell)?)?;
            }
            out.set_element(i as u32,cells)?;
        }
        // Conversion failure does not consume any rows.
        self.position=end;Ok(out)
    }
    /// Absolute zero-based cell as a rebindable structured packet.
    #[napi]
    pub fn structured_cell(&self,row:u32,column:u32)->Result<Buffer>{
        let (types,r)=self.result.as_ref().ok_or_else(||fail("result is closed"))?;
        let ResultSet::Rows{rows,..}=r else{return Err(invalid("result has no rows"));};
        let ty=types.get(column as usize).copied().ok_or_else(||invalid("column index out of range"))?;
        let v=rows.get(row as usize).and_then(|r|r.get(column as usize)).ok_or_else(||invalid("cell index out of range"))?;
        let p=rd::database::StructuredParameter::from_value(ty,v).map_err(invalid)?;
        Ok(p.packet().to_vec().into())
    }
    #[napi]
    pub fn fetch_arrow_ipc(&mut self,count:Option<u32>)->Result<Buffer>{
        let (types,r)=self.result.as_ref().ok_or_else(||fail("result is closed"))?;
        let ResultSet::Rows{columns,rows}=r else{return Err(invalid("result has no rows"));};
        let count=count.unwrap_or(4096);
        if count>4096{return Err(invalid("Arrow fetch limit is 4096 rows"));}
        let end=self.position.saturating_add(count as usize).min(rows.len());
        let subset=ResultSet::Rows{columns:columns.clone(),rows:rows[self.position..end].to_vec()};
        let batch=arrow::result_to_arrow(types,&subset,0).map_err(engine)?;
        let schema=batch.schema();
        let bytes=ipc(RecordBatchIterator::new(vec![Ok(batch)],schema))?;
        self.position=end;Ok(bytes.into())
    }
    #[napi(getter)]
    pub fn remaining(&self)->Result<BigInt>{
        let (_,r)=self.result.as_ref().ok_or_else(||fail("result is closed"))?;
        let n=match r{ResultSet::Rows{rows,..}=>rows.len().saturating_sub(self.position),_=>0};
        Ok(value::unsigned(n as u128))
    }
    #[napi]
    pub fn close(&mut self){self.result.take();self.position=0;}
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn prepared_arrow_worker_owns_snapshot_and_ipc_chunks(){
        let db=MvccDatabase::default();let session=Session::new(db.connect());
        {
            let mut guard=session.connection.lock().unwrap();
            guard.as_mut().unwrap().execute("CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (1),(2),(3)").unwrap();
        }
        let template=PreparedSql::new("SELECT x FROM t WHERE x>=?").unwrap();
        let mut task=ArrowOpenTask{permit:Some(session.acquire().unwrap()),request:Some(Request::Prepared(template,vec![ParameterValue::Signed(2)]))};
        let (reader,schema)=task.compute().unwrap();
        assert!(!schema.is_empty());
        session.connection.lock().unwrap().take();drop(session);drop(db);
        let state=Arc::new(ArrowStreamState{reader:Mutex::new(Some(reader)),busy:AtomicBool::new(false)});
        let mut next=ArrowNextTask{permit:Some(state.acquire().unwrap())};
        let bytes=next.compute().unwrap().unwrap();
        let source=IpcScanSource::try_new(bytes).unwrap();
        use rd::database::arrow::{ArrowScanSource,ArrowScanRequest};
        let batches=source.scan(&ArrowScanRequest{projection:vec![0],predicate:None}).unwrap().collect::<std::result::Result<Vec<_>,_>>().unwrap();
        assert_eq!(batches[0].column(0).as_any().downcast_ref::<arrow_array::Int64Array>().unwrap().values().as_ref(),&[2,3]);
        let mut next=ArrowNextTask{permit:Some(state.acquire().unwrap())};
        assert!(next.compute().unwrap().is_none());
    }
    #[test]
    fn one_in_flight_per_connection(){
        let db=MvccDatabase::default();let session=Session::new(db.connect());
        let permit=session.acquire().unwrap();
        assert!(session.acquire().is_err());
        drop(permit);assert!(session.acquire().is_ok());
    }
    #[test]
    fn native_query_and_prepared_share_snapshot(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        run(&mut a,Request::Direct("CREATE TABLE t(x BIGINT)".into())).unwrap();
        a.begin().unwrap();
        let p=PreparedSql::new("INSERT INTO t VALUES (?)").unwrap();
        run(&mut a,Request::Prepared(p,vec![ParameterValue::Signed(7)])).unwrap();
        let (_,r)=run(&mut b,Request::Direct("SELECT COUNT(*) FROM t".into())).unwrap();
        assert!(matches!(r,ResultSet::Rows{rows,..} if rows==vec![vec![rd::database::Value::Count(0)]]));
        a.commit().unwrap();
        let (types,r)=run(&mut b,Request::Direct("SELECT x FROM t".into())).unwrap();
        assert_eq!(types,vec![LogicalType::BigInt]);
        assert!(matches!(r,ResultSet::Rows{rows,..} if rows==vec![vec![rd::database::Value::Integer(7)]]));
    }
}
