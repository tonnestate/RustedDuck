//! Safe bridge from the native SQL binder to trusted foreign scalar callbacks.
//! Catalog ownership is per MVCC database; a statement sees an immutable
//! registration snapshot. Names are interned once under a bounded budget.
use crate::{database::Value,types::LogicalType};
use std::{cell::RefCell,collections::BTreeMap,sync::{Arc,Mutex,OnceLock}};

pub(crate) type ScalarCallback=dyn Fn(&[LogicalType],&[Vec<Value>])->Result<Vec<Value>,String>+Send+Sync;
#[derive(Clone)]
pub(crate) struct ScalarArgument{pub(crate) ty:LogicalType,pub(crate) folded:Option<Result<Value,String>>}
pub(crate) type ScalarPrepare=dyn Fn(u64,&[ScalarArgument])->Result<Arc<ScalarCallback>,String>+Send+Sync;
#[derive(Clone)]
pub(crate) struct ScalarSpec{
    pub(crate) name:String,
    pub(crate) parameters:Vec<LogicalType>,
    pub(crate) varargs:Option<LogicalType>,
    pub(crate) result:LogicalType,
    pub(crate) prepare:Arc<ScalarPrepare>,
}
impl ScalarSpec{
    pub(crate) fn accepts(&self,n:usize)->bool{
        n<=32&&if self.varargs.is_some(){n>=self.parameters.len()}else{n==self.parameters.len()}
    }
    pub(crate) fn parameter(&self,i:usize)->Option<LogicalType>{
        self.parameters.get(i).copied().or(self.varargs)
    }
}
type Overloads=BTreeMap<&'static str,Vec<Arc<ScalarSpec>>>;
#[derive(Default)]
pub(crate) struct ScalarRegistry{functions:Mutex<Overloads>}
static NAMES:OnceLock<Mutex<BTreeMap<String,&'static str>>>=OnceLock::new();
fn intern(name:&str)->Result<&'static str,String>{
    let mut names=NAMES.get_or_init(||Mutex::new(BTreeMap::new())).lock().map_err(|_|"foreign scalar name registry poisoned")?;
    if let Some(&v)=names.get(name){return Ok(v);}
    if names.len()>=1024{return Err("foreign scalar name limit".into());}
    let value:&'static str=Box::leak(name.to_owned().into_boxed_str());
    names.insert(name.into(),value);Ok(value)
}
impl ScalarRegistry{
    pub(crate) fn register(&self,specs:Vec<ScalarSpec>)->Result<(),String>{
        if specs.is_empty()||specs.len()>128{return Err("invalid foreign scalar overload set".into());}
        let mut prepared=Vec::with_capacity(specs.len());
        for spec in specs{
            let name=&spec.name;
            if name.is_empty()||name.len()>128||!name.bytes().enumerate().all(|(i,b)|b==b'_'||b.is_ascii_lowercase()||i>0&&b.is_ascii_digit())
                ||spec.parameters.len()>32||crate::blob::Function::parse(name).is_some()
                ||crate::list::Function::parse(name).is_some()
                ||crate::temporal::CalendarCall::parse(name).is_some()
                ||crate::temporal::Part::named_function(name).is_some()
                ||crate::statistics::Statistic::parse(name).is_some()
                ||matches!(name.as_str(),"count"|"sum"|"min"|"max"|"avg"|"cast"|"try_cast"|"not"|"exists"|"extract"|"position"|"add"|"subtract"|"multiply"|"date_part"|"datepart"|"date_trunc"|"datetrunc"|"date_diff"|"datediff"|"date_sub"|"datesub"|"rd_structured_literal"|"rd_structured_json"){
                return Err("invalid or reserved foreign scalar name/signature".into());
            }
            prepared.push((intern(name)?,Arc::new(spec)));
        }
        let mut guard=self.functions.lock().map_err(|_|"foreign scalar registry poisoned")?;
        let mut next=guard.clone();
        if next.values().map(Vec::len).sum::<usize>()+prepared.len()>1024{return Err("foreign scalar overload limit".into());}
        for (name,spec) in prepared{
            let set=next.entry(name).or_default();
            if set.iter().any(|s|s.parameters==spec.parameters&&s.varargs==spec.varargs){return Err("duplicate foreign scalar signature".into());}
            set.push(spec);
        }
        *guard=next;Ok(())
    }
    pub(crate) fn enter(&self,connection_id:u64)->Result<ScalarScope,String>{
        let snapshot=self.functions.lock().map_err(|_|"foreign scalar registry poisoned")?.clone();
        ACTIVE.with(|s|s.borrow_mut().push(Frame{snapshot,used:false,connection_id}));
        Ok(ScalarScope{_not_send:std::marker::PhantomData})
    }
}
struct Frame{snapshot:Overloads,used:bool,connection_id:u64}
thread_local!{static ACTIVE:RefCell<Vec<Frame>>=const{RefCell::new(Vec::new())};}
pub(crate) struct ScalarScope{_not_send:std::marker::PhantomData<std::rc::Rc<()>>}
impl ScalarScope{
    pub(crate) fn used(&self)->bool{ACTIVE.with(|s|s.borrow().last().is_some_and(|f|f.used))}
    pub(crate) fn disable(&self){ACTIVE.with(|s|{if let Some(f)=s.borrow_mut().last_mut(){f.snapshot.clear();}});}
}
impl Drop for ScalarScope{
    fn drop(&mut self){ACTIVE.with(|s|{s.borrow_mut().pop();});}
}
pub(crate) fn parse_name(name:&str)->Option<&'static str>{
    ACTIVE.with(|s|{
        let mut s=s.borrow_mut();let f=s.last_mut()?;
        let (&name,_)=f.snapshot.get_key_value(name)?;
        f.used=true;Some(name)
    })
}
pub(crate) fn connection_id()->Option<u64>{ACTIVE.with(|s|s.borrow().last().map(|f|f.connection_id))}
pub(crate) fn candidates(name:&str,n:usize)->Vec<Arc<ScalarSpec>>{
    ACTIVE.with(|s|s.borrow().last().and_then(|f|f.snapshot.get(name))
        .map_or_else(Vec::new,|v|v.iter().filter(|f|f.accepts(n)).cloned().collect()))
}
