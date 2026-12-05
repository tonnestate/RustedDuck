//! Native CPython adapter; all SQL, storage and MVCC run in RustedDuck.
use pyo3::prelude::*;
use pyo3::exceptions::PyException;
use pyo3::types::{PyAny,PyDict,PyModule,PyTuple};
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
    if let Ok(dict)=parameters.cast::<PyDict>(){
        if dict.len()!=template.parameter_count(){return Err(ProgrammingError::new_err("wrong parameter count"));}
        let mut out=Vec::with_capacity(dict.len());
        for i in 0..template.parameter_count(){
            let name=template.parameter_name(i).ok_or_else(||InternalError::new_err("missing parameter name"))?;
            let v=dict.get_item(name)?.ok_or_else(||ProgrammingError::new_err(format!("missing parameter {name}")))?;
            out.push(value::parameter(&v)?);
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
            out.push(value::parameter(&v?)?);
        }
        if out.len()!=template.parameter_count(){return Err(ProgrammingError::new_err("wrong parameter count"));}
        Ok(out)
    }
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
