//! Versioned exact mathematical dependency DAG for natural-weight factors.
//! Stable node IDs belong to one builder/plan family. Operator interning
//! shares identical expressions over identical dependencies, not merely
//! similar values. Updates are atomic; old snapshots remain readable.
//! Native factor API with explicit versioned checkpoints, not SQL views.
mod checkpoint;
mod wal;
pub use wal::{MathematicalWal,WalRecovery};
mod mvcc;
mod objects;
pub(crate) use objects::{try_count_profile_tensor,observation_gram};
pub use objects::{ObjectStorageStats,ObjectGcReport,CheckpointWeightMoments,CheckpointJoinContraction,CheckpointMultiwayContraction,CheckpointTensorContraction,AlgebraicTensor,AlgebraicTensorResult,CheckpointAlgebraicTensorContraction,AlgebraicTensorComposition,TensorObjectStats,TensorDependencyBuilder,TensorDependencyGraph,TensorNodeId,TensorDependencyStats};
pub use mvcc::{MathematicalStore,MathematicalReader,CompactionReport};
pub use objects::tensor_objects::dag::{TensorWal,TensorStore,TensorReader,TensorCompactionReport};
use crate::{Error,Factor,Var};
use std::collections::{BTreeMap,BTreeSet};
use std::sync::Arc;

const MAX_NODES:usize=4096;
const MAX_INPUTS:usize=8;
const MAX_ARITY:usize=32;
const MAX_ROWS:usize=32768;
const MAX_CELLS:usize=2_000_000;
pub type Value=Factor<u128>;

#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
pub struct NodeId(usize);
impl NodeId{pub fn index(self)->usize{self.0}}

#[derive(Clone,Debug,PartialEq,Eq)]
pub enum DependencyError{
    UnknownNode(NodeId),
    NotSource(NodeId),
    DuplicateEdit(NodeId),
    InvalidScope,
    SizeLimit,
    WorkLimit,
    InvalidCheckpoint,
    InvalidWal,
    WalNeedsRecovery,
    InvalidManifest,
    InvalidObject,
    InvalidTensorName,
    TensorAlreadyExists,
    TensorCompressionUnavailable,
    UnknownTensorNode(usize),
    NotTensorSource(usize),
    DuplicateTensorEdit(usize),
    InvalidCompactionThreshold,
    VersionConflict{expected:u64,actual:u64},
    VersionUnavailable(u64),
    Io(std::io::ErrorKind),
    Arithmetic(Error),
}
impl From<Error> for DependencyError{
    fn from(e:Error)->Self{Self::Arithmetic(e)}
}
type Result<T>=std::result::Result<T,DependencyError>;

#[derive(Clone,Debug,PartialEq,Eq,PartialOrd,Ord)]
enum Operator{
    Source,
    Join(NodeId,NodeId),
    Project(NodeId,Vec<Var>),
    Bucket(Vec<NodeId>,Var),
}
impl Operator{
    fn dependencies(&self)->Vec<NodeId>{
        match self{
            Self::Source=>Vec::new(),
            Self::Join(a,b)=>vec![*a,*b],
            Self::Project(a,_)=>vec![*a],
            Self::Bucket(ids,_)=>ids.clone(),
        }
    }
}
#[derive(Clone,Debug)]
struct Plan{
    operators:Vec<Operator>,
    dependents:Vec<Vec<NodeId>>,
}
fn charge(left:&mut usize,n:usize)->Result<()>{
    *left=left.checked_sub(n).ok_or(DependencyError::WorkLimit)?;
    Ok(())
}
fn cells(f:&Value)->Result<usize>{
    if f.scope().len()>MAX_ARITY||f.rows().len()>MAX_ROWS{return Err(DependencyError::SizeLimit);}
    // Charge coordinates, weight words, and scope metadata.
    f.rows().len().checked_mul(f.scope().len()+2).and_then(|n|n.checked_add(f.scope().len()+1))
        .ok_or(DependencyError::SizeLimit)
}
fn get(values:&[Arc<Value>],id:NodeId)->Result<&Value>{
    values.get(id.0).map(Arc::as_ref).ok_or(DependencyError::UnknownNode(id))
}
/// Conservative bound on ordinary join enumeration and intermediary
/// size. The max(1,rows) product also bounds prefixes when a later
/// factor is empty. This is a work proxy, not a latency measurement.
fn product_bound<'a>(factors:impl IntoIterator<Item=&'a Value>)->Result<usize>{
    let mut total=1usize;
    for f in factors{
        total=total.checked_mul(f.rows().len().max(1)).ok_or(DependencyError::WorkLimit)?;
    }
    Ok(total)
}
fn execute(op:&Operator,values:&[Arc<Value>],left:&mut usize)->Result<Value>{
    let out=match op{
        Operator::Source=>return Err(DependencyError::InvalidScope),
        Operator::Project(a,scope)=>{
            let a=get(values,*a)?;
            charge(left,cells(a)?)?;
            a.project(scope)?
        }
        Operator::Join(a,b)=>{
            let a=get(values,*a)?;let b=get(values,*b)?;
            let arity=a.scope().iter().chain(b.scope()).copied().collect::<BTreeSet<_>>().len();
            if arity>MAX_ARITY{return Err(DependencyError::SizeLimit);}
            let upper=product_bound([a,b])?;
            charge(left,upper.checked_mul(arity+3).ok_or(DependencyError::WorkLimit)?)?;
            charge(left,cells(a)?.checked_add(cells(b)?).ok_or(DependencyError::WorkLimit)?)?;
            a.join(b)?
        }
        Operator::Bucket(ids,var)=>{
            let inputs=ids.iter().map(|&id|get(values,id)).collect::<Result<Vec<_>>>()?;
            if inputs.iter().any(|f|f.scope().binary_search(var).is_err()){return Err(DependencyError::InvalidScope);}
            let arity=inputs.iter().flat_map(|f|f.scope().iter().copied()).collect::<BTreeSet<_>>().len();
            if arity>MAX_ARITY{return Err(DependencyError::SizeLimit);}
            let upper=product_bound(inputs.iter().copied())?;
            let estimate=upper.checked_mul(ids.len()+1).and_then(|n|n.checked_mul(arity+3)).ok_or(DependencyError::WorkLimit)?;
            charge(left,estimate)?;
            for f in &inputs{charge(left,cells(f)?)?;}
            // Use existing exact algebraic planner, including binary
            // and multiway certificate/delta caches. A selector may
            // return multiple factors: combine to a single DAG value.
            let parts=crate::planner::execute_bucket(inputs,*var)?;
            crate::evaluate(parts,&[])?
        }
    };
    cells(&out)?;
    Ok(out)
}

#[derive(Debug)]
pub struct DependencyBuilder{
    plan:Plan,
    values:Vec<Arc<Value>>,
    intern:BTreeMap<Operator,NodeId>,
    resident_cells:usize,
    remaining:usize,
}
impl DependencyBuilder{
    pub fn new(max_work:usize)->Self{
        Self{plan:Plan{operators:Vec::new(),dependents:Vec::new()},values:Vec::new(),
            intern:BTreeMap::new(),resident_cells:0,remaining:max_work}
    }
    fn append(&mut self,op:Operator,value:Value,left:usize)->Result<NodeId>{
        if self.values.len()>=MAX_NODES{return Err(DependencyError::SizeLimit);}
        let total=self.resident_cells.checked_add(cells(&value)?).ok_or(DependencyError::SizeLimit)?;
        if total>MAX_CELLS{return Err(DependencyError::SizeLimit);}
        let id=NodeId(self.values.len());
        let deps=op.dependencies().into_iter().collect::<BTreeSet<_>>();
        for dependency in deps{self.plan.dependents[dependency.0].push(id);}
        self.plan.operators.push(op);
        self.plan.dependents.push(Vec::new());
        self.values.push(Arc::new(value));
        self.resident_cells=total;self.remaining=left;
        Ok(id)
    }
    /// Distinct source identities are never interned by content.
    pub fn source(&mut self,value:Value)->Result<NodeId>{
        let mut left=self.remaining;charge(&mut left,cells(&value)?)?;
        self.append(Operator::Source,value,left)
    }
    fn operation(&mut self,op:Operator)->Result<NodeId>{
        if let Some(&id)=self.intern.get(&op){return Ok(id);}
        if self.values.len()>=MAX_NODES{return Err(DependencyError::SizeLimit);}
        for id in op.dependencies(){get(&self.values,id)?;}
        let mut left=self.remaining;
        let value=execute(&op,&self.values,&mut left)?;
        let id=self.append(op.clone(),value,left)?;
        self.intern.insert(op,id);
        Ok(id)
    }
    pub fn join(&mut self,a:NodeId,b:NodeId)->Result<NodeId>{
        let (a,b)=if a<=b{(a,b)}else{(b,a)};
        self.operation(Operator::Join(a,b))
    }
    pub fn project(&mut self,a:NodeId,retained:&[Var])->Result<NodeId>{
        if retained.len()>MAX_ARITY||retained.windows(2).any(|p|p[0]>=p[1]){return Err(DependencyError::InvalidScope);}
        self.operation(Operator::Project(a,retained.to_vec()))
    }
    /// All inputs must contain the eliminated variable. Repeated IDs
    /// retain multiplicity: F*F is not replaced by F.
    pub fn contract(&mut self,inputs:&[NodeId],var:Var)->Result<NodeId>{
        if inputs.is_empty()||inputs.len()>MAX_INPUTS{return Err(DependencyError::SizeLimit);}
        let mut ids=inputs.to_vec();ids.sort_unstable();
        self.operation(Operator::Bucket(ids,var))
    }
    pub fn finish(self)->DependencyGraph{
        DependencyGraph{plan:Arc::new(self.plan),values:self.values,resident_cells:self.resident_cells,version:0}
    }
}
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DependencyUpdateStats{
    pub changed_sources:usize,
    pub recomputed_nodes:usize,
    pub unchanged_results:usize,
    pub changed_results:usize,
    pub shared_values:usize,
    pub work_units:usize,
}
#[derive(Clone,Debug)]
pub struct DependencyGraph{
    plan:Arc<Plan>,
    values:Vec<Arc<Value>>,
    resident_cells:usize,
    version:u64,
}
impl DependencyGraph{
    /// Version is a depth within this lineage, not a globally unique ID.
    pub fn version(&self)->u64{self.version}
    pub fn node_count(&self)->usize{self.values.len()}
    /// Resolve a stored ordinal in this plan family after restoration.
    pub fn node_id(&self,index:usize)->Option<NodeId>{(index<self.node_count()).then_some(NodeId(index))}
    pub fn value(&self,id:NodeId)->Result<&Value>{get(&self.values,id)}
    /// Retain a value across subsequent snapshot updates.
    pub fn shared_value(&self,id:NodeId)->Result<Arc<Value>>{
        self.values.get(id.0).cloned().ok_or(DependencyError::UnknownNode(id))
    }
    pub fn dependencies(&self,id:NodeId)->Result<Vec<NodeId>>{
        self.plan.operators.get(id.0).map(Operator::dependencies).ok_or(DependencyError::UnknownNode(id))
    }
    pub fn dependents(&self,id:NodeId)->Result<&[NodeId]>{
        self.plan.dependents.get(id.0).map(Vec::as_slice).ok_or(DependencyError::UnknownNode(id))
    }
    fn replace(&mut self,id:NodeId,value:Value,left:&mut usize)->Result<bool>{
        let old=get(&self.values,id)?;
        let old_cells=cells(old)?;let new_cells=cells(&value)?;
        charge(left,old_cells.checked_add(new_cells).ok_or(DependencyError::WorkLimit)?)?;
        if old==&value{return Ok(false);}
        let total=self.resident_cells.checked_sub(old_cells).and_then(|n|n.checked_add(new_cells)).ok_or(DependencyError::SizeLimit)?;
        if total>MAX_CELLS{return Err(DependencyError::SizeLimit);}
        self.values[id.0]=Arc::new(value);self.resident_cells=total;
        Ok(true)
    }
    /// Apply a batch of source replacements with identical scopes.
    /// No mutation is published on error, including arithmetic overflow.
    /// IDs are topological: a min-ordered pending set executes a node
    /// once, after all of its changed predecessors. Equal outputs stop
    /// propagation even when their inputs changed.
    pub fn apply(&self,edits:Vec<(NodeId,Value)>,max_work:usize)->Result<(Self,DependencyUpdateStats)>{
        if edits.len()>MAX_NODES{return Err(DependencyError::SizeLimit);}
        let mut seen=BTreeSet::new();
        for (id,value) in &edits{
            match self.plan.operators.get(id.0){
                None=>return Err(DependencyError::UnknownNode(*id)),
                Some(Operator::Source)=>{},
                _=>return Err(DependencyError::NotSource(*id)),
            }
            if !seen.insert(*id){return Err(DependencyError::DuplicateEdit(*id));}
            if self.value(*id)?.scope()!=value.scope(){return Err(DependencyError::InvalidScope);}
            cells(value)?;
        }
        let mut left=max_work;
        // The small value-handle directory is copied. The plan and
        // all unchanged factor payloads remain Arc-shared.
        charge(&mut left,self.values.len())?;
        let mut next=self.clone();
        let mut pending=BTreeSet::<NodeId>::new();
        let mut stats=DependencyUpdateStats{shared_values:self.values.len(),..DependencyUpdateStats::default()};
        for (id,value) in edits{
            if next.replace(id,value,&mut left)?{
                stats.changed_sources+=1;stats.shared_values-=1;
                let deps=next.dependents(id)?;
                charge(&mut left,deps.len())?;pending.extend(deps.iter().copied());
            }
        }
        while let Some(id)=pending.pop_first(){
            charge(&mut left,1)?;
            let value=execute(&next.plan.operators[id.0],&next.values,&mut left)?;
            stats.recomputed_nodes+=1;
            if next.replace(id,value,&mut left)?{
                stats.changed_results+=1;stats.shared_values-=1;
                let deps=next.dependents(id)?;
                charge(&mut left,deps.len())?;pending.extend(deps.iter().copied());
            }else{stats.unchanged_results+=1;}
        }
        if stats.changed_sources!=0{next.version=self.version.checked_add(1).ok_or(DependencyError::SizeLimit)?;}
        stats.work_units=max_work-left;
        Ok((next,stats))
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn f(scope:Vec<Var>,rows:Vec<(Vec<u64>,u128)>)->Value{Factor::new(scope,rows).unwrap()}
    #[test]
    fn local_dag_update_shared_subexpressions_and_equal_output_cutoff(){
        let mut b=DependencyBuilder::new(1_000_000);
        let a=b.source(f(vec![1,2],vec![(vec![0,0],2),(vec![0,1],3)])).unwrap();
        let c=b.source(f(vec![3],vec![(vec![0],7)])).unwrap();
        let d=b.source(f(vec![4],vec![(vec![0],11)])).unwrap();
        let x=b.project(a,&[1]).unwrap();
        let y=b.join(x,c).unwrap();
        assert_eq!(b.join(c,x).unwrap(),y);
        let z=b.join(y,d).unwrap();
        let g=b.finish();
        let (next,s)=g.apply(vec![(a,f(vec![1,2],vec![(vec![0,0],1),(vec![0,1],4)]))],1_000_000).unwrap();
        assert_eq!(s.changed_sources,1);assert_eq!(s.recomputed_nodes,1);
        assert_eq!(s.unchanged_results,1);assert_eq!(s.changed_results,0);
        assert_eq!(s.shared_values,g.node_count()-1);
        assert!(Arc::ptr_eq(&g.shared_value(z).unwrap(),&next.shared_value(z).unwrap()));
        let (grown,s)=next.apply(vec![(a,f(vec![1,2],vec![(vec![0,0],4)]))],1_000_000).unwrap();
        assert_eq!(s.recomputed_nodes,3);assert_eq!(s.changed_results,3);
        assert_eq!(grown.value(z).unwrap().rows().values().next(),Some(&308));
        assert_eq!(g.value(z).unwrap().rows().values().next(),Some(&385));
    }
    #[test]
    fn multiway_batch_and_duplicate_dependencies_preserve_multiplicity(){
        let mut b=DependencyBuilder::new(1_000_000);
        let a=b.source(f(vec![0,1],vec![(vec![0,1],2),(vec![1,1],3)])).unwrap();
        let c=b.source(f(vec![0,2],vec![(vec![0,2],4),(vec![1,2],5)])).unwrap();
        let d=b.source(f(vec![0,3],vec![(vec![0,3],6),(vec![1,3],7)])).unwrap();
        let root=b.contract(&[a,c,d,a],0).unwrap();
        assert_eq!(b.contract(&[a,d,a,c],0).unwrap(),root);
        let g=b.finish();
        let aa=f(vec![0,1],vec![(vec![0,1],3)]);
        let cc=f(vec![0,2],vec![(vec![0,2],8),(vec![1,2],5)]);
        let expected=crate::evaluate(vec![aa.clone(),aa.clone(),cc.clone(),g.value(d).unwrap().clone()],&[0]).unwrap();
        let (next,s)=g.apply(vec![(c,cc),(a,aa)],1_000_000).unwrap();
        assert_eq!(s.recomputed_nodes,1);
        assert_eq!(next.value(root).unwrap(),&expected);
        assert_eq!(g.dependents(a).unwrap(),&[root]);
    }
    #[test]
    fn failed_updates_leave_old_version_intact(){
        let mut b=DependencyBuilder::new(1_000_000);
        let a=b.source(Value::scalar(2)).unwrap();
        let c=b.source(Value::scalar(3)).unwrap();
        let root=b.join(a,c).unwrap();
        let g=b.finish();
        assert!(matches!(g.apply(vec![(a,Value::scalar(u128::MAX))],1_000_000),Err(DependencyError::Arithmetic(Error::Overflow))));
        assert!(matches!(g.apply(vec![(a,Value::scalar(4))],0),Err(DependencyError::WorkLimit)));
        assert!(matches!(g.apply(vec![(root,Value::scalar(4))],1_000_000),Err(DependencyError::NotSource(_))));
        assert!(matches!(g.apply(vec![(a,Value::scalar(4)),(a,Value::scalar(5))],1_000_000),Err(DependencyError::DuplicateEdit(_))));
        assert_eq!(g.version(),0);assert_eq!(g.value(root).unwrap(),&Value::scalar(6));
    }
}
