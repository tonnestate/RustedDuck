//! Native CPython adapter; all SQL, storage and MVCC run in RustedDuck.
use pyo3::prelude::*;
use pyo3::exceptions::PyException;
use pyo3::types::{PyAny,PyBytes,PyCapsule,PyDict,PyModule,PyTuple};
use rd::database::arrow::{self,ffi,RecordBatch,RecordBatchReader};
use arrow_array::RecordBatchIterator;
use rd::database::{DatabaseError as EngineError,Limits,MvccDatabase,ParameterValue,PreparedSql,ResultSet,SqlConnection};
use rd::types::LogicalType;
use std::sync::{Arc,Mutex};

mod value;
pyo3::create_exception!(rustedduck, Warning, PyException);
pyo3::create_exception!(rustedduck, Error, PyException);
pyo3::create_exception!(rustedduck, InterfaceError, Error);
pyo3::create_exception!(rustedduck, DatabaseError, Error);
pyo3::create_exception!(rustedduck, DataError, DatabaseError);
pyo3::create_exception!(rustedduck, OperationalError, DatabaseError);
pyo3::create_exception!(rustedduck, IntegrityError, DatabaseError);
pyo3::create_exception!(rustedduck, InternalError, DatabaseError);
pyo3::create_exception!(rustedduck, ProgrammingError, DatabaseError);
pyo3::create_exception!(rustedduck, NotSupportedError, DatabaseError);

fn engine_error(e:EngineError)->PyErr{
    match e{
        EngineError::Io(e)=>OperationalError::new_err(e.to_string()),
        other=>DatabaseError::new_err(format!("{other:?}")),
    }
}
fn closed()->PyErr{InterfaceError::new_err("connection is closed")}
fn poisoned()->PyErr{InternalError::new_err("connection lock poisoned")}
type Shared=Arc<Mutex<Option<SqlConnection>>>;
type Typed=(Vec<LogicalType>,ResultSet);

fn with_connection<T:Send>(py:Python<'_>,shared:Shared,
    f:impl FnOnce(&mut SqlConnection)->PyResult<T>+Send)->PyResult<T>{
    // Release the interpreter before acquiring the session mutex.
    // FORCE CHECKPOINT may wait for a different Python connection.
    py.detach(move||{
        let mut guard=shared.lock().map_err(|_|poisoned())?;
        f(guard.as_mut().ok_or_else(closed)?)
    })
}
fn open_database(py:Python<'_>,path:String)->PyResult<MvccDatabase>{
    py.detach(move||if path==":memory:"||path.is_empty(){Ok(MvccDatabase::default())}
        else{MvccDatabase::open(path,Limits::default()).map_err(engine_error)})
}
fn bind_parameters(template:&PreparedSql,parameters:&Bound<'_,PyAny>)->PyResult<Vec<ParameterValue>>{
    let mut admitted=0usize;
    let mut read=|v:&Bound<'_,PyAny>|->PyResult<ParameterValue>{
        let p=value::parameter(v)?;
        admitted=admitted.checked_add(p.admission_bytes()).ok_or_else(||DataError::new_err("parameter byte budget overflow"))?;
        if admitted>1_048_576{return Err(DataError::new_err("parameter byte budget"));}
        Ok(p)
    };
    if let Ok(dict)=parameters.cast::<PyDict>(){
        if dict.len()!=template.parameter_count(){return Err(ProgrammingError::new_err("wrong parameter count"));}
        let mut out=Vec::with_capacity(dict.len());
        for i in 0..template.parameter_count(){
            let name=template.parameter_name(i).ok_or_else(||InternalError::new_err("missing parameter name"))?;
            let v=dict.get_item(name)?.ok_or_else(||ProgrammingError::new_err(format!("missing parameter {name}")))?;
            out.push(read(&v)?);
        }
        Ok(out)
    }else{
        if parameters.is_instance_of::<pyo3::types::PyString>()||
            parameters.is_instance_of::<pyo3::types::PyBytes>(){
            return Err(ProgrammingError::new_err("parameters must be a sequence or mapping"));
        }
        let mut out=Vec::new();
        for v in parameters.try_iter()?{
            if out.len()==template.parameter_count(){return Err(ProgrammingError::new_err("too many parameters"));}
            out.push(read(&v?)?);
        }
        if out.len()!=template.parameter_count(){return Err(ProgrammingError::new_err("wrong parameter count"));}
        Ok(out)
    }
}
// Consume a standard CPU Arrow C Stream capsule while attached to the
// interpreter, before locking the connection. Producers may invoke Python
// callbacks, so the stream must not run under the session mutex.
fn arrow_input(data:&Bound<'_,PyAny>)->PyResult<impl RecordBatchReader+Send>{
    let cap=data.call_method0("__arrow_c_stream__")?;
    let cap=cap.cast::<PyCapsule>()?;
    let ptr=cap.pointer_checked(Some(c"arrow_array_stream"))?.cast::<ffi::FFI_ArrowArrayStream>();
    // SAFETY: the capsule protocol guarantees a live aligned C Stream;
    // from_raw consumes the descriptor and marks the original released.
    if unsafe{ptr.as_ref().release.is_none()}{return Err(DataError::new_err("Arrow stream already consumed"));}
    let stream=unsafe{ffi::FFI_ArrowArrayStream::from_raw(ptr.as_ptr())};
    let reader=ffi::import_stream(stream).map_err(|e|DataError::new_err(e.to_string()))?;
    let schema=reader.schema();
    let mut batches=Vec::new();let mut bytes=0usize;let mut rows=0usize;
    for batch in reader{
        let batch=batch.map_err(|e|DataError::new_err(e.to_string()))?;
        bytes=bytes.saturating_add(batch.get_array_memory_size());
        rows=rows.saturating_add(batch.num_rows());
        if bytes>256*1024*1024||rows>1_000_000||batches.len()>=65_536{
            return Err(DataError::new_err("Python Arrow registration resource limit"));
        }
        batches.push(Ok(batch));
    }
    Ok(RecordBatchIterator::new(batches,schema))
}
fn python_arrow_reader<'py>(py:Python<'py>,batch:RecordBatch,rows_per_batch:usize)->PyResult<Bound<'py,PyAny>>{
    if rows_per_batch==0{return Err(ProgrammingError::new_err("rows_per_batch must be positive"));}
    let schema=batch.schema();
    let chunks=(0..batch.num_rows()).step_by(rows_per_batch)
        .map(|i|Ok(batch.slice(i,rows_per_batch.min(batch.num_rows()-i))))
        .collect::<Vec<_>>();
    python_stream_reader(py,RecordBatchIterator::new(chunks,schema))
}
fn python_stream_reader<'py,R:RecordBatchReader+Send+'static>(py:Python<'py>,reader:R)->PyResult<Bound<'py,PyAny>>{
    let stream=ffi::export_stream(reader);
    let capsule=PyCapsule::new(py,stream,Some(std::ffi::CString::new("arrow_array_stream").expect("static capsule name")))?;
    let pa=PyModule::import(py,"pyarrow")?;
    pa.getattr("RecordBatchReader")?.call_method1("_import_from_c_capsule",(capsule,))
}
enum Request{Direct(String),Prepared(PreparedSql,Vec<ParameterValue>)}
fn request(sql:&str,parameters:Option<&Bound<'_,PyAny>>)->PyResult<Request>{
    match parameters{
        None=>Ok(Request::Direct(sql.to_owned())),
        Some(v)=>{
            let p=PreparedSql::new(sql).map_err(ProgrammingError::new_err)?;
            let values=bind_parameters(&p,v)?;
            Ok(Request::Prepared(p,values))
        }
    }
}
fn run(c:&mut SqlConnection,request:Request)->PyResult<Typed>{
    match request{
        Request::Direct(sql)=>c.execute_typed(&sql),
        Request::Prepared(p,v)=>c.execute_prepared_typed(&p,&v),
    }.map_err(engine_error)
}

#[pyclass(module="rustedduck",name="Database")]
struct Database{inner:Mutex<Option<MvccDatabase>>}
#[pymethods]
impl Database{
    #[new]
    #[pyo3(signature=(path=":memory:".to_owned()))]
    fn new(py:Python<'_>,path:String)->PyResult<Self>{
        Ok(Self{inner:Mutex::new(Some(open_database(py,path)?))})
    }
    fn connect(&self)->PyResult<Connection>{
        let guard=self.inner.lock().map_err(|_|poisoned())?;
        let db=guard.as_ref().ok_or_else(||InterfaceError::new_err("database is closed"))?;
        Ok(Connection::from_native(db.connect()))
    }
    fn close(&self)->PyResult<()>{
        self.inner.lock().map_err(|_|poisoned())?.take();Ok(())
    }
}

#[pyclass(module="rustedduck",name="Connection")]
struct Connection{shared:Shared}
impl Connection{
    fn from_native(connection:SqlConnection)->Self{
        Self{shared:Arc::new(Mutex::new(Some(connection)))}
    }
}
#[pymethods]
impl Connection{
    fn cursor(&self,py:Python<'_>)->PyResult<Cursor>{
        with_connection(py,self.shared.clone(),|_|Ok(()))?;
        Ok(Cursor::new(self.shared.clone()))
    }
    #[pyo3(signature=(sql, parameters=None))]
    fn execute(&self,py:Python<'_>,sql:&str,parameters:Option<&Bound<'_,PyAny>>)->PyResult<Cursor>{
        let req=request(sql,parameters)?;
        let result=with_connection(py,self.shared.clone(),move|c|run(c,req))?;
        let mut cursor=Cursor::new(self.shared.clone());cursor.set_result(result);Ok(cursor)
    }
    fn register<'py>(slf:PyRef<'py,Self>,py:Python<'py>,view_name:String,python_object:&Bound<'py,PyAny>)->PyResult<PyRef<'py,Self>>{
        let reader=arrow_input(python_object)?;
        with_connection(py,slf.shared.clone(),move|c|c.register_arrow(&view_name,reader).map(|_|()).map_err(engine_error))?;
        Ok(slf)
    }
    /// Register immutable Arrow IPC bytes for repeatable projected scans.
    /// No Python producer or foreign allocator is retained by the engine.
    fn register_arrow_ipc<'py>(slf:PyRef<'py,Self>,py:Python<'py>,view_name:String,data:&Bound<'py,PyBytes>)->PyResult<PyRef<'py,Self>>{
        let bytes=data.as_bytes();
        if bytes.len()>256*1024*1024{return Err(DataError::new_err("Arrow IPC byte limit"));}
        let bytes=bytes.to_vec();
        with_connection(py,slf.shared.clone(),move|c|{
            let source=arrow::IpcScanSource::try_new(bytes).map_err(|e|DataError::new_err(e.to_string()))?;
            c.register_arrow_source(&view_name,Arc::new(source)).map_err(engine_error)
        })?;
        Ok(slf)
    }
    /// Return a genuinely streamed PyArrow reader for supported SELECTs.
    /// Subsequent iteration owns an independent Rust reader and does not
    /// execute callbacks under the Python connection's mutex.
    #[pyo3(signature=(sql,parameters=None))]
    fn query_arrow_stream(&self,py:Python<'_>,sql:&str,parameters:Option<&Bound<'_,PyAny>>)->PyResult<Py<PyAny>>{
        let req=request(sql,parameters)?;
        let reader=with_connection(py,self.shared.clone(),move|c|match req{
            Request::Direct(sql)=>c.query_arrow_stream(&sql).map_err(engine_error),
            Request::Prepared(template,values)=>c.query_prepared_arrow_stream(&template,&values).map_err(engine_error),
        })?;
        Ok(python_stream_reader(py,reader)?.unbind())
    }
    /// Retain the selected MVCC snapshot's immutable table blocks and
    /// export one native block at a time through the Arrow C Stream.
    #[pyo3(signature=(table,schema="main".to_owned()))]
    fn arrow_table(&self,py:Python<'_>,table:String,schema:String)->PyResult<Py<PyAny>>{
        let reader=with_connection(py,self.shared.clone(),move|c|c.arrow_table(&schema,&table).map_err(engine_error))?;
        Ok(python_stream_reader(py,reader)?.unbind())
    }
    fn unregister<'py>(slf:PyRef<'py,Self>,py:Python<'py>,view_name:String)->PyResult<PyRef<'py,Self>>{
        with_connection(py,slf.shared.clone(),move|c|c.unregister_arrow(&view_name).map_err(engine_error))?;
        Ok(slf)
    }
    fn begin(&self,py:Python<'_>)->PyResult<()>{
        with_connection(py,self.shared.clone(),|c|c.begin().map_err(engine_error))
    }
    fn commit(&self,py:Python<'_>)->PyResult<()>{
        with_connection(py,self.shared.clone(),|c|if c.in_transaction(){c.commit().map_err(engine_error)}else{Ok(())})
    }
    fn rollback(&self,py:Python<'_>)->PyResult<()>{
        with_connection(py,self.shared.clone(),|c|if c.in_transaction(){c.rollback().map_err(engine_error)}else{Ok(())})
    }
    #[getter]
    fn in_transaction(&self,py:Python<'_>)->PyResult<bool>{
        with_connection(py,self.shared.clone(),|c|Ok(c.in_transaction()))
    }
    #[getter]
    fn aborted(&self,py:Python<'_>)->PyResult<bool>{
        with_connection(py,self.shared.clone(),|c|Ok(c.is_aborted()))
    }
    fn close(&self,py:Python<'_>)->PyResult<()>{
        let shared=self.shared.clone();
        py.detach(move||{shared.lock().map_err(|_|poisoned())?.take();Ok(())})
    }
    fn __enter__(slf:PyRef<'_,Self>)->PyRef<'_,Self>{slf}
    fn __exit__(&self,py:Python<'_>,exc_type:&Bound<'_,PyAny>,_exc:&Bound<'_,PyAny>,_trace:&Bound<'_,PyAny>)->PyResult<bool>{
        if exc_type.is_none(){self.commit(py)?;}else{self.rollback(py)?;}
        Ok(false)
    }
}

#[pyclass(module="rustedduck",name="Cursor")]
struct Cursor{
    shared:Shared,closed:bool,result:Option<Typed>,position:usize,
    arraysize:usize,affected_override:Option<usize>,
}
impl Cursor{
    fn new(shared:Shared)->Self{
        Self{shared,closed:false,result:None,position:0,arraysize:1,affected_override:None}
    }
    fn check(&self,py:Python<'_>)->PyResult<()>{
        if self.closed{return Err(InterfaceError::new_err("cursor is closed"));}
        with_connection(py,self.shared.clone(),|_|Ok(()))
    }
    fn reset(&mut self){self.result=None;self.position=0;self.affected_override=None;}
    fn set_result(&mut self,result:Typed){self.reset();self.result=Some(result);}
    fn take_rows(&mut self,py:Python<'_>,count:usize)->PyResult<Vec<Py<PyTuple>>>{
        self.check(py)?;
        let Some((_,ResultSet::Rows{rows,..}))=&self.result else{
            return Err(ProgrammingError::new_err("no row result available"));
        };
        let end=self.position.saturating_add(count).min(rows.len());
        let mut out=Vec::with_capacity(end-self.position);
        for row in &rows[self.position..end]{
            let cells=row.iter().map(|v|value::python_value(py,v)).collect::<PyResult<Vec<_>>>()?;
            out.push(PyTuple::new(py,cells)?.unbind());
        }
        // Conversion failure must not silently skip an unread row.
        self.position=end;Ok(out)
    }
}
#[pymethods]
impl Cursor{
    #[pyo3(signature=(sql, parameters=None))]
    fn execute<'py>(mut slf:PyRefMut<'py,Self>,py:Python<'py>,sql:&str,
        parameters:Option<&Bound<'py,PyAny>>)->PyResult<PyRefMut<'py,Self>>{
        slf.check(py)?;slf.reset();
        let req=request(sql,parameters)?;
        let result=with_connection(py,slf.shared.clone(),move|c|run(c,req))?;
        slf.set_result(result);Ok(slf)
    }
    fn executemany<'py>(mut slf:PyRefMut<'py,Self>,py:Python<'py>,sql:&str,
        parameters:&Bound<'py,PyAny>)->PyResult<PyRefMut<'py,Self>>{
        slf.check(py)?;slf.reset();
        let template=PreparedSql::new(sql).map_err(ProgrammingError::new_err)?;
        let mut affected=0usize;let mut all_affected=true;
        for v in parameters.try_iter()?{
            let values=bind_parameters(&template,&v?)?;
            let p=template.clone();
            let result=with_connection(py,slf.shared.clone(),move|c|run(c,Request::Prepared(p,values)))?;
            match &result.1{
                ResultSet::Affected(n)=>affected=affected.checked_add(*n).ok_or_else(||DataError::new_err("affected row count overflow"))?,
                ResultSet::Rows{..}=>all_affected=false,
            }
            slf.set_result(result);
        }
        if all_affected{
            if slf.result.is_none(){slf.set_result((Vec::new(),ResultSet::Affected(0)));}
            slf.affected_override=Some(affected);
        }
        Ok(slf)
    }
    fn fetchone(&mut self,py:Python<'_>)->PyResult<Option<Py<PyTuple>>>{
        Ok(self.take_rows(py,1)?.pop())
    }
    #[pyo3(signature=(size=None))]
    fn fetchmany(&mut self,py:Python<'_>,size:Option<usize>)->PyResult<Vec<Py<PyTuple>>>{
        self.take_rows(py,size.unwrap_or(self.arraysize))
    }
    fn fetchall(&mut self,py:Python<'_>)->PyResult<Vec<Py<PyTuple>>>{self.take_rows(py,usize::MAX)}
    /// Absolute zero-based cell, independent of fetch position.
    fn structured_cell(&self,py:Python<'_>,row:usize,column:usize)->PyResult<Py<value::Structured>>{
        self.check(py)?;
        let Some((types,ResultSet::Rows{rows,..}))=&self.result else{return Err(ProgrammingError::new_err("no row result available"));};
        let ty=types.get(column).copied().ok_or_else(||DataError::new_err("column index out of range"))?;
        let v=rows.get(row).and_then(|r|r.get(column)).ok_or_else(||DataError::new_err("cell index out of range"))?;
        let p=rd::database::StructuredParameter::from_value(ty,v).map_err(DataError::new_err)?;
        Py::new(py,value::Structured::from_native(p))
    }
    #[pyo3(signature=(rows_per_batch=1_000_000))]
    fn fetch_record_batch(&mut self,py:Python<'_>,rows_per_batch:usize)->PyResult<Py<PyAny>>{
        self.check(py)?;
        let Some((types,result@ResultSet::Rows{rows,..}))=&self.result else{return Err(ProgrammingError::new_err("no row result available"));};
        let batch=arrow::result_to_arrow(types,result,self.position).map_err(engine_error)?;
        let reader=python_arrow_reader(py,batch,rows_per_batch)?;
        self.position=rows.len();
        Ok(reader.unbind())
    }
    #[pyo3(signature=(rows_per_batch=1_000_000))]
    fn arrow(&mut self,py:Python<'_>,rows_per_batch:usize)->PyResult<Py<PyAny>>{
        self.fetch_record_batch(py,rows_per_batch)
    }
    #[pyo3(signature=(rows_per_batch=1_000_000))]
    fn fetch_arrow_table(&mut self,py:Python<'_>,rows_per_batch:usize)->PyResult<Py<PyAny>>{
        self.check(py)?;
        let Some((types,result@ResultSet::Rows{rows,..}))=&self.result else{return Err(ProgrammingError::new_err("no row result available"));};
        let batch=arrow::result_to_arrow(types,result,self.position).map_err(engine_error)?;
        let table=python_arrow_reader(py,batch,rows_per_batch)?.call_method0("read_all")?;
        self.position=rows.len();
        Ok(table.unbind())
    }
    fn __iter__(slf:PyRef<'_,Self>)->PyRef<'_,Self>{slf}
    fn __next__(&mut self,py:Python<'_>)->PyResult<Option<Py<PyTuple>>>{self.fetchone(py)}
    #[getter]
    fn rowcount(&self)->i128{
        if let Some(n)=self.affected_override{return n as i128;}
        match &self.result{Some((_,ResultSet::Affected(n)))=>*n as i128,_=>-1}
    }
    #[getter]
    fn description(&self,py:Python<'_>)->PyResult<Option<Vec<Py<PyTuple>>>>{
        let Some((types,ResultSet::Rows{columns,..}))=&self.result else{return Ok(None);};
        use pyo3::IntoPyObjectExt;
        columns.iter().zip(types).map(|(name,ty)|{
            let (precision,scale)=if let LogicalType::Decimal(d)=ty{(Some(d.width()),Some(d.scale()))}else{(None,None)};
            let fields=[
                name.as_str().into_py_any(py)?,value::type_name(*ty).into_py_any(py)?,
                py.None(),py.None(),precision.into_py_any(py)?,scale.into_py_any(py)?,py.None(),
            ];
            Ok(PyTuple::new(py,fields)?.unbind())
        }).collect::<PyResult<Vec<_>>>().map(Some)
    }
    #[getter]
    fn arraysize(&self)->usize{self.arraysize}
    #[setter]
    fn set_arraysize(&mut self,n:usize){self.arraysize=n;}
    fn close(&mut self){self.reset();self.closed=true;}
    fn setinputsizes(&self,_sizes:&Bound<'_,PyAny>){}
    #[pyo3(signature=(_size,_column=None))]
    fn setoutputsize(&self,_size:usize,_column:Option<usize>){}
}

#[cfg(test)]
mod arrow_tests{
    use super::*;
    #[test]
    #[ignore="requires an installed compatible PyArrow runtime"]
    fn owned_table_reader_preserves_snapshot_after_write_and_close(){
        Python::attach(|py|{
            let c=Py::new(py,connect(py,":memory:".into()).unwrap()).unwrap();
            let c=c.bind(py);
            c.call_method1("execute",("CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (1),(2)",)).unwrap();
            let reader=c.call_method1("arrow_table",("t",)).unwrap();
            c.call_method1("execute",("UPDATE t SET x=9",)).unwrap();
            c.call_method0("close").unwrap();
            let table=reader.call_method0("read_all").unwrap();
            let values=table.call_method1("column",(0,)).unwrap().call_method0("to_pylist").unwrap();
            assert_eq!(values.extract::<Vec<i64>>().unwrap(),vec![1,2]);
        });
    }
    #[test]
    #[ignore="requires an installed compatible PyArrow runtime"]
    fn ipc_provider_query_stream_owns_reader_after_unregister(){
        Python::attach(|py|{
            let pa=PyModule::import(py,"pyarrow").unwrap();
            let ipc=PyModule::import(py,"pyarrow.ipc").unwrap();
            let data=PyDict::new(py);
            data.set_item("x",vec![Some(1i64),None,Some(3),Some(4)]).unwrap();
            let table=pa.call_method1("table",(data,)).unwrap();
            let sink=pa.getattr("BufferOutputStream").unwrap().call0().unwrap();
            let writer=ipc.call_method1("new_stream",(&sink,table.getattr("schema").unwrap())).unwrap();
            writer.call_method1("write_table",(&table,)).unwrap();
            writer.call_method0("close").unwrap();
            let bytes=sink.call_method0("getvalue").unwrap().call_method0("to_pybytes").unwrap();
            let c=Py::new(py,connect(py,":memory:".into()).unwrap()).unwrap();
            let c=c.bind(py);
            c.call_method1("register_arrow_ipc",("input",bytes)).unwrap();
            let reader=c.call_method1("query_arrow_stream",("SELECT x FROM input WHERE x>1 LIMIT 1",)).unwrap();
            c.call_method1("unregister",("input",)).unwrap();
            c.call_method0("close").unwrap();
            let table=reader.call_method0("read_all").unwrap();
            let values=table.call_method1("column",(0,)).unwrap().call_method0("to_pylist").unwrap();
            assert_eq!(values.extract::<Vec<i64>>().unwrap(),vec![3]);
        });
    }
    #[test]
    #[ignore = "requires installed PyArrow"]
    fn pyarrow_prepared_native_stream_retains_mvcc_snapshot(){
        Python::attach(|py|{
            PyModule::import(py,"pyarrow").unwrap();
            let c=Py::new(py,connect(py,":memory:".into()).unwrap()).unwrap();
            let c=c.bind(py);
            c.call_method1("execute",("CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (1),(2),(3)",)).unwrap();
            let stream=c.call_method1("query_arrow_stream",("SELECT x FROM t WHERE x >= ? LIMIT 2",vec![2])).unwrap();
            c.call_method1("execute",("UPDATE t SET x=100 WHERE x=2",)).unwrap();
            c.call_method0("close").unwrap();
            let table=stream.call_method0("read_all").unwrap();
            let values=table.call_method1("column",(0,)).unwrap().call_method0("to_pylist").unwrap();
            assert_eq!(values.extract::<Vec<i64>>().unwrap(),vec![2,3]);
        });
    }
    #[test]
    #[ignore="requires an installed compatible PyArrow runtime"]
    fn pyarrow_registration_ctas_and_cursor_remaining_rows(){
        Python::attach(|py|{
            let pa=PyModule::import(py,"pyarrow").unwrap();
            let data=PyDict::new(py);
            data.set_item("x",vec![Some(3i64),None,Some(9)]).unwrap();
            let table=pa.call_method1("table",(data,)).unwrap();
            let c=Py::new(py,connect(py,":memory:".into()).unwrap()).unwrap();
            let c=c.bind(py);
            c.call_method1("register",("input",table)).unwrap();
            c.call_method1("execute",("CREATE TABLE t AS SELECT x FROM input",)).unwrap();
            let cursor=c.call_method1("execute",("SELECT x FROM t",)).unwrap();
            cursor.call_method0("fetchone").unwrap();
            let arrow=cursor.call_method1("fetch_arrow_table",(1,)).unwrap();
            assert_eq!(arrow.getattr("num_rows").unwrap().extract::<usize>().unwrap(),2);
            let col=arrow.call_method1("column",(0,)).unwrap().call_method0("to_pylist").unwrap();
            assert_eq!(col.extract::<Vec<Option<i64>>>().unwrap(),vec![None,Some(9)]);
            c.call_method1("unregister",("input",)).unwrap();
            assert!(c.call_method1("execute",("SELECT * FROM input",)).is_err());
        });
    }
}

#[pyfunction]
#[pyo3(signature=(database=":memory:".to_owned()))]
fn connect(py:Python<'_>,database:String)->PyResult<Connection>{
    Ok(Connection::from_native(open_database(py,database)?.connect()))
}
#[pymodule(gil_used = true)]
fn rustedduck(m:&Bound<'_,PyModule>)->PyResult<()>{
    let py=m.py();
    m.add("apilevel","2.0")?;
    // DB-API users should not share a connection or cursor between threads.
    // Native operations on distinct connections can execute concurrently.
    m.add("threadsafety",1)?;
    m.add("paramstyle","qmark")?;
    m.add("__version__",env!("CARGO_PKG_VERSION"))?;
    m.add_class::<Database>()?;m.add_class::<Connection>()?;m.add_class::<Cursor>()?;
    m.add_class::<value::Structured>()?;
    m.add_function(wrap_pyfunction!(connect,m)?)?;
    m.add("Warning",py.get_type::<Warning>())?;
    m.add("Error",py.get_type::<Error>())?;
    m.add("InterfaceError",py.get_type::<InterfaceError>())?;
    m.add("DatabaseError",py.get_type::<DatabaseError>())?;
    m.add("DataError",py.get_type::<DataError>())?;
    m.add("OperationalError",py.get_type::<OperationalError>())?;
    m.add("IntegrityError",py.get_type::<IntegrityError>())?;
    m.add("InternalError",py.get_type::<InternalError>())?;
    m.add("ProgrammingError",py.get_type::<ProgrammingError>())?;
    m.add("NotSupportedError",py.get_type::<NotSupportedError>())?;
    Ok(())
}
