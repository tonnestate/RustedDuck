//! Versioned exact mathematical dependency DAG for natural-weight factors.
//! Stable node IDs belong to one builder/plan family. Operator interning
//! shares identical expressions over identical dependencies, not merely
//! similar values. Updates are atomic; old snapshots remain readable.
//! Native factor API with explicit versioned checkpoints, not SQL views.
mod checkpoint;
pub use checkpoint::{encode_factor_payload,decode_factor_payload};
mod delta;
pub use delta::DependencyDeltaStats;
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
    DuplicateRowEdit{node:NodeId,coordinate:Vec<crate::Key>},
    RowWeightConflict{node:NodeId,coordinate:Vec<crate::Key>,expected:u128,actual:u128},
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
/// Read-only canonical operator view for portable recipe verification.
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum FactorOperation{
    Source,
    Join(usize,usize),
    Project(usize,Vec<Var>),
    Contract(Vec<usize>,Var),
}
impl Operator{
    fn public(&self)->FactorOperation{
        match self{
            Self::Source=>FactorOperation::Source,
            Self::Join(a,b)=>FactorOperation::Join(a.0,b.0),
            Self::Project(a,scope)=>FactorOperation::Project(a.0,scope.clone()),
            Self::Bucket(ids,var)=>FactorOperation::Contract(ids.iter().map(|id|id.0).collect(),*var),
        }
    }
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
/// Exact compare-and-replace of one natural weight in a source factor.
/// A zero expected/replacement weight denotes absence/removal.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct FactorRowEdit{
    pub source:NodeId,
    pub coordinate:Vec<crate::Key>,
    pub expected:u128,
    pub replacement:u128,
}

#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DependencyUpdateStats{
    pub changed_sources:usize,
    pub recomputed_nodes:usize,
    pub unchanged_results:usize,
    pub changed_results:usize,
    pub shared_values:usize,
    pub work_units:usize,
    pub delta_nodes:usize,
    pub delta:DependencyDeltaStats,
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
    pub fn operation(&self,id:NodeId)->Result<FactorOperation>{
        self.plan.operators.get(id.0).map(Operator::public).ok_or(DependencyError::UnknownNode(id))
    }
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
        self.apply_impl(edits,max_work,true)
    }
    /// Apply a compare-and-replace batch on the immutable baseline.
    /// No source replacements, revisions, or derived results are
    /// published if any coordinate conflicts or arithmetic fails.
    pub fn apply_rows(&self,edits:Vec<FactorRowEdit>,max_work:usize)->Result<(Self,DependencyUpdateStats)>{
        if edits.len()>MAX_ROWS{return Err(DependencyError::SizeLimit);}
        let mut left=max_work;
        let mut grouped=BTreeMap::<NodeId,BTreeMap<Vec<crate::Key>,(u128,u128)>>::new();
        for edit in edits{
            match self.plan.operators.get(edit.source.0){
                None=>return Err(DependencyError::UnknownNode(edit.source)),
                Some(Operator::Source)=>{},
                _=>return Err(DependencyError::NotSource(edit.source)),
            }
            let source=self.value(edit.source)?;
            if edit.coordinate.len()!=source.scope().len(){return Err(DependencyError::InvalidScope);}
            charge(&mut left,edit.coordinate.len()+4)?;
            let actual=source.rows().get(&edit.coordinate).copied().unwrap_or(0);
            let group=grouped.entry(edit.source).or_default();
            if group.contains_key(&edit.coordinate){
                return Err(DependencyError::DuplicateRowEdit{node:edit.source,coordinate:edit.coordinate});
            }
            if actual!=edit.expected{
                return Err(DependencyError::RowWeightConflict{node:edit.source,coordinate:edit.coordinate,
                    expected:edit.expected,actual});
            }
            group.insert(edit.coordinate,(actual,edit.replacement));
        }
        let mut replacements=Vec::new();
        let mut hints=delta::SourceHints::new();
        for (id,group) in grouped{
            if group.values().all(|(a,b)|a==b){continue;}
            let source=self.value(id)?;
            charge(&mut left,cells(source)?)?;
            let mut rows=source.rows().clone();
            // Deletions precede insertions so a size-neutral batch does
            // not fail because of a transient larger support.
            for (key,(a,b)) in &group{
                if a!=b&&*b==0{rows.remove(key);}
            }
            let mut changes=Vec::new();
            for (key,(a,b)) in group{
                if a==b{continue;}
                charge(&mut left,key.len()+4)?;
                if b!=0{
                    if !rows.contains_key(&key)&&rows.len()>=MAX_ROWS{return Err(DependencyError::SizeLimit);}
                    rows.insert(key.clone(),b);
                }
                changes.push((key,a,b));
            }
            hints.insert(id,changes);
            replacements.push((id,Factor{scope:source.scope().to_vec(),rows}));
        }
        let (next,mut stats)=self.apply_with_hints(replacements,left,true,Some(&hints))?;
        stats.work_units=stats.work_units.checked_add(max_work-left).ok_or(DependencyError::WorkLimit)?;
        Ok((next,stats))
    }
    fn apply_impl(&self,edits:Vec<(NodeId,Value)>,max_work:usize,incremental:bool)->Result<(Self,DependencyUpdateStats)>{
        self.apply_with_hints(edits,max_work,incremental,None)
    }
    fn apply_with_hints(&self,edits:Vec<(NodeId,Value)>,max_work:usize,incremental:bool,hints:Option<&delta::SourceHints>)
        ->Result<(Self,DependencyUpdateStats)>{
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
            let op=&next.plan.operators[id.0];
            // Baseline inputs are the original snapshot; every changed
            // predecessor in next has already settled topologically.
            // A declined or overflowing local decomposition falls back
            // to the existing native evaluator. Probe work is charged.
            let delta=if incremental{
                delta::try_update(op,&self.values,&next.values,id,hints,&mut left).ok().flatten()
            }else{None};
            let value=if let Some(delta)=delta{
                stats.delta_nodes+=1;
                stats.delta.accumulate(delta.stats);
                delta.value
            }else{execute(op,&next.values,&mut left)?};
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
    fn exact_keyed_join_delta_matches_full_update_under_smaller_budget(){
        let mut b=DependencyBuilder::new(4_000_000);
        let a=b.source(f(vec![0,1],(0..256).map(|k|(vec![k,k],2)).collect())).unwrap();
        let c=b.source(f(vec![0,2],(0..256).map(|k|(vec![k,k+1000],3)).collect())).unwrap();
        let root=b.join(a,c).unwrap();
        let projected=b.project(root,&[1]).unwrap();
        let graph=b.finish();
        let edits=vec![
            FactorRowEdit{source:a,coordinate:vec![7,7],expected:2,replacement:0},
            FactorRowEdit{source:a,coordinate:vec![7,999],expected:0,replacement:5},
            FactorRowEdit{source:c,coordinate:vec![7,1007],expected:3,replacement:9},
        ];
        let (next,stats)=graph.apply_rows(edits,50_000).unwrap();
        let replacements=vec![(a,next.value(a).unwrap().clone()),(c,next.value(c).unwrap().clone())];
        let (full,reference)=graph.apply_impl(replacements.clone(),4_000_000,false).unwrap();
        assert_eq!(next.value(root).unwrap(),full.value(root).unwrap());
        assert_eq!(next.value(projected).unwrap(),full.value(projected).unwrap());
        assert_eq!(stats.delta.joined_keys,1);
        assert!(stats.delta_nodes>=1);
        assert!(stats.work_units<reference.work_units);
        assert!(matches!(graph.apply_impl(replacements,50_000,false),Err(DependencyError::WorkLimit)));
        assert_eq!(next.value(root).unwrap().rows().get(&vec![7,999,1007]),Some(&45));
        assert_eq!(graph.value(root).unwrap().rows().get(&vec![7,7,1007]),Some(&6));
    }

    #[test]
    fn exact_hyperedge_delta_preserves_repeated_factors_and_equal_output_cutoff(){
        let mut b=DependencyBuilder::new(800_000_000);
        let a=b.source(f(vec![0,1],(0..64).map(|k|(vec![k,k],2)).collect())).unwrap();
        let c=b.source(f(vec![0,2],(0..64).map(|k|(vec![k,k%5],3)).collect())).unwrap();
        let d=b.source(f(vec![0,3],(0..64).map(|k|(vec![k,k%7],5)).collect())).unwrap();
        let root=b.contract(&[a,c,d,a],0).unwrap();
        let out=b.project(root,&[]).unwrap();
        let graph=b.finish();
        let (next,stats)=graph.apply_rows(vec![
            FactorRowEdit{source:a,coordinate:vec![7,7],expected:2,replacement:4},
            FactorRowEdit{source:c,coordinate:vec![7,2],expected:3,replacement:0},
            FactorRowEdit{source:c,coordinate:vec![7,99],expected:0,replacement:3},
            FactorRowEdit{source:d,coordinate:vec![8,1],expected:5,replacement:0},
        ],100_000).unwrap();
        let edits=vec![(a,next.value(a).unwrap().clone()),(c,next.value(c).unwrap().clone()),(d,next.value(d).unwrap().clone())];
        let (full,_)=graph.apply_impl(edits,800_000_000,false).unwrap();
        assert_eq!(next.value(root).unwrap(),full.value(root).unwrap());
        assert_eq!(next.value(out).unwrap(),full.value(out).unwrap());
        assert_eq!(stats.delta.contracted_keys,2);
        assert_eq!(next.value(root).unwrap().rows().get(&vec![7,99,0]),Some(&240));
        assert!(!next.value(root).unwrap().rows().contains_key(&vec![8,3,1]));
    }

    #[test]
    fn natural_delta_subtracts_all_old_contributions_before_adding_new(){
        let mut b=DependencyBuilder::new(5_000_000);
        let a=b.source(f(vec![0,1],(0..128).filter(|k|*k!=1)
            .map(|k|(vec![k,if k<2{0}else{k}],if k==0{u128::MAX}else{1})).collect())).unwrap();
        let c=b.source(f(vec![0,2],(0..128).map(|k|(vec![k,if k<2{0}else{k}],1)).collect())).unwrap();
        let root=b.contract(&[a,c],0).unwrap();
        let sink=b.project(root,&[1,2]).unwrap();
        let graph=b.finish();
        let (next,stats)=graph.apply_rows(vec![
            FactorRowEdit{source:a,coordinate:vec![0,0],expected:u128::MAX,replacement:0},
            FactorRowEdit{source:a,coordinate:vec![1,0],expected:0,replacement:u128::MAX},
        ],50_000).unwrap();
        assert_eq!(stats.delta.contracted_keys,2);
        assert_eq!(stats.recomputed_nodes,1);
        assert_eq!(stats.unchanged_results,1);
        assert!(Arc::ptr_eq(&graph.shared_value(root).unwrap(),&next.shared_value(root).unwrap()));
        assert!(Arc::ptr_eq(&graph.shared_value(sink).unwrap(),&next.shared_value(sink).unwrap()));
        assert_eq!(next.value(root).unwrap().rows().get(&vec![0,0]),Some(&u128::MAX));
    }

    #[test]
    fn sparse_projection_delta_and_row_cas_validation_are_exact(){
        let mut b=DependencyBuilder::new(1_000_000);
        let a=b.source(f(vec![0,1,2,3,4],(0..256).map(|k|(vec![k,1,2,3,4],2)).collect())).unwrap();
        let root=b.project(a,&[1,2,3,4]).unwrap();
        let graph=b.finish();
        let edits=vec![
            FactorRowEdit{source:a,coordinate:vec![3,1,2,3,4],expected:2,replacement:1},
            FactorRowEdit{source:a,coordinate:vec![4,1,2,3,4],expected:2,replacement:3},
        ];
        let (next,stats)=graph.apply_rows(edits.clone(),100_000).unwrap();
        assert_eq!(stats.delta.projected_rows,2);
        assert_eq!(stats.unchanged_results,1);
        assert_eq!(next.value(root).unwrap(),graph.value(root).unwrap());
        assert!(matches!(next.apply_rows(edits.clone(),100_000),Err(DependencyError::RowWeightConflict{..})));
        let duplicate=vec![edits[0].clone(),edits[0].clone()];
        assert!(matches!(graph.apply_rows(duplicate,100_000),Err(DependencyError::DuplicateRowEdit{..})));
        assert!(matches!(graph.apply_rows(vec![FactorRowEdit{source:root,coordinate:vec![1,2,3,4],
            expected:512,replacement:1}],100_000),Err(DependencyError::NotSource(_))));
        let (same,stats)=graph.apply_rows(vec![FactorRowEdit{source:a,coordinate:vec![999,1,2,3,4],
            expected:0,replacement:0}],100_000).unwrap();
        assert_eq!(same.version(),graph.version());assert_eq!(stats.changed_sources,0);
        assert_eq!(graph.value(root).unwrap().rows().values().next(),Some(&512));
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


// Regression sinks on the EXISTING versioned factor DAG. They consume
// natural-weight rows with explicit signed integer coordinate decoding;
// no new SQL storage engine, transaction log or approximate ML runtime.
use crate::tensor::{ExactRegression,ExactIncrementalRegression,ExactModelUpdate};

const MAX_REGRESSION_SINKS:usize=64;

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct RegressionNodeId(usize);
impl RegressionNodeId{pub fn index(self)->usize{self.0}}

#[derive(Clone,Debug,PartialEq,Eq)]
pub enum RegressionDependencyError{
    Graph(DependencyError),
    UnknownModel(RegressionNodeId),
    KernelDeclined,
}
impl From<DependencyError> for RegressionDependencyError{
    fn from(e:DependencyError)->Self{Self::Graph(e)}
}
type RegressionResult<T>=std::result::Result<T,RegressionDependencyError>;

#[derive(Clone,Debug)]
struct RegressionBinding{
    input:NodeId,
    features:Vec<usize>,
    target:usize,
    intercept:bool,
}
impl RegressionBinding{
    fn decode(&self,row:&[u64])->(Vec<i128>,i128){
        let mut x=Vec::with_capacity(self.features.len()+usize::from(self.intercept));
        if self.intercept{x.push(1);}
        for &i in &self.features{x.push(row[i] as i64 as i128);}
        (x,row[self.target] as i64 as i128)
    }
    fn width(&self)->usize{self.features.len()+usize::from(self.intercept)}
    fn rebuild(&self,value:&Value,work:&mut usize)->RegressionResult<ExactIncrementalRegression>{
        let mut stats=ExactRegression::new(self.width()).ok_or(RegressionDependencyError::KernelDeclined)?;
        for (row,&weight) in value.rows(){
            charge(work,self.width()+2)?;
            let weight=u64::try_from(weight).map_err(|_|DependencyError::SizeLimit)?;
            let (x,y)=self.decode(row);
            stats.observe(&x,y,weight,work).ok_or(RegressionDependencyError::KernelDeclined)?;
        }
        ExactIncrementalRegression::from_statistics(stats,work).ok_or(RegressionDependencyError::KernelDeclined)
    }
    // Merge sorted old/new factor rows in linear time. Each emitted
    // negative contribution is backed by the old immutable snapshot;
    // each positive contribution is backed by the new snapshot.
    fn deltas(&self,old:&Value,new:&Value,work:&mut usize)
        ->RegressionResult<Vec<(Vec<i128>,i128,i128)>>{
        if old.scope()!=new.scope(){return Err(DependencyError::InvalidScope.into());}
        let mut a=old.rows().iter().peekable();
        let mut b=new.rows().iter().peekable();
        let mut out=Vec::new();
        loop{
            let (row,prior,next)=match (a.peek(),b.peek()){
                (None,None)=>break,
                (Some((ak,_)),Some((bk,_)))=>{
                    charge(work,old.scope().len()+1)?;
                    match ak.cmp(bk){
                        std::cmp::Ordering::Less=>{
                            let (k,&w)=a.next().expect("peeked row");(k,w,0)
                        },
                        std::cmp::Ordering::Greater=>{
                            let (k,&w)=b.next().expect("peeked row");(k,0,w)
                        },
                        std::cmp::Ordering::Equal=>{
                            let (k,&w)=a.next().expect("peeked row");
                            let (_,&v)=b.next().expect("peeked row");(k,w,v)
                        },
                    }
                },
                (Some(_),None)=>{
                    let (k,&w)=a.next().expect("peeked row");(k,w,0)
                },
                (None,Some(_))=>{
                    let (k,&w)=b.next().expect("peeked row");(k,0,w)
                },
            };
            charge(work,2)?;
            let prior=u64::try_from(prior).map_err(|_|DependencyError::SizeLimit)?;
            let next=u64::try_from(next).map_err(|_|DependencyError::SizeLimit)?;
            if prior==next{continue;}
            charge(work,self.width()+3)?;
            let (x,y)=self.decode(row);
            out.push((x,y,i128::from(next)-i128::from(prior)));
        }
        Ok(out)
    }
}

#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct RegressionPropagationStats{
    pub graph:DependencyUpdateStats,
    pub unchanged_inputs:usize,
    pub unchanged_statistics:usize,
    pub updated_models:usize,
    pub rank_one_models:usize,
    pub batch_models:usize,
    pub rebuilt_models:usize,
    pub observation_deltas:usize,
    pub work_units:usize,
}

/// An immutable factor-DAG snapshot with registered regression sinks.
/// Cloning or updating preserves old model handles. A failed graph or
/// model update publishes neither a new graph nor partial model state.
#[derive(Clone,Debug)]
pub struct RegressionDependencyGraph{
    graph:DependencyGraph,
    bindings:Vec<RegressionBinding>,
    models:Vec<Arc<ExactIncrementalRegression>>,
}
impl RegressionDependencyGraph{
    pub fn new(graph:DependencyGraph)->Self{
        Self{graph,bindings:Vec::new(),models:Vec::new()}
    }
    pub fn graph(&self)->&DependencyGraph{&self.graph}
    pub fn version(&self)->u64{self.graph.version()}
    pub fn model_count(&self)->usize{self.models.len()}
    pub fn shared_model(&self,id:RegressionNodeId)->RegressionResult<Arc<ExactIncrementalRegression>>{
        self.models.get(id.0).cloned().ok_or(RegressionDependencyError::UnknownModel(id))
    }
    pub fn input(&self,id:RegressionNodeId)->RegressionResult<NodeId>{
        self.bindings.get(id.0).map(|v|v.input).ok_or(RegressionDependencyError::UnknownModel(id))
    }
    /// Factor coordinates are interpreted as signed i64 bit patterns.
    /// Require exactly the selected features and target in the input
    /// scope (project first to remove irrelevant dimensions).
    /// Weights must fit u64. Optional intercept is first in model order.
    /// Registration changes the local sink directory, not the DAG version.
    pub fn register(&mut self,input:NodeId,features:&[Var],target:Var,intercept:bool,max_work:usize)
        ->RegressionResult<RegressionNodeId>{
        if self.models.len()>=MAX_REGRESSION_SINKS||features.len()+usize::from(intercept)==0||
            features.len()+usize::from(intercept)>crate::tensor::MAX_DIM{
            return Err(DependencyError::SizeLimit.into());
        }
        let value=self.graph.value(input)?;
        let mut required=features.to_vec();required.push(target);required.sort_unstable();
        if required!=value.scope(){return Err(DependencyError::InvalidScope.into());}
        let positions=features.iter().map(|v|value.scope().binary_search(v)
            .map_err(|_|DependencyError::InvalidScope)).collect::<Result<Vec<_>>>()?;
        let target=value.scope().binary_search(&target).map_err(|_|DependencyError::InvalidScope)?;
        let binding=RegressionBinding{input,features:positions,target,intercept};
        let mut work=max_work;
        let model=binding.rebuild(value,&mut work)?;
        let id=RegressionNodeId(self.models.len());
        self.bindings.push(binding);self.models.push(Arc::new(model));
        Ok(id)
    }
    /// Apply source replacements through the original dependency DAG,
    /// then propagate changed result rows to the existing exact
    /// regression update kernel. Unchanged inputs and statistics share
    /// their prior model payload. A declined incremental calculation
    /// receives a bounded rebuild from the new input snapshot.
    pub fn apply(&self,edits:Vec<(NodeId,Value)>,max_work:usize)
        ->RegressionResult<(Self,RegressionPropagationStats)>{
        let (graph,graph_stats)=self.graph.apply(edits,max_work)?;
        let mut work=max_work.checked_sub(graph_stats.work_units).ok_or(DependencyError::WorkLimit)?;
        charge(&mut work,self.models.len()*2)?;
        let mut models=self.models.clone();
        let mut stats=RegressionPropagationStats{graph:graph_stats,..Default::default()};
        for (i,binding) in self.bindings.iter().enumerate(){
            charge(&mut work,1)?;
            let old=self.graph.shared_value(binding.input)?;
            let new=graph.shared_value(binding.input)?;
            if Arc::ptr_eq(&old,&new){
                stats.unchanged_inputs+=1;continue;
            }
            let deltas=binding.deltas(&old,&new,&mut work)?;
            stats.observation_deltas+=deltas.len();
            charge(&mut work,deltas.len())?;
            let args=deltas.iter().map(|(x,y,w)|(x.as_slice(),*y,*w)).collect::<Vec<_>>();
            // Try the same compressed delta / Woodbury kernel used by
            // standalone models, reserving budget for a full rebuild.
            let mut trial=work/2;let budget=trial;
            let mut model=self.models[i].as_ref().clone();
            let update=model.apply_batch_known(&args,&mut trial);
            work-=budget-trial;
            let mode=if let Some(mode)=update{mode}else{
                model=binding.rebuild(&new,&mut work)?;
                ExactModelUpdate::Rebuilt
            };
            if model.statistics()==self.models[i].statistics(){
                stats.unchanged_statistics+=1;continue;
            }
            match mode{
                ExactModelUpdate::RankOne=>stats.rank_one_models+=1,
                ExactModelUpdate::Batch=>stats.batch_models+=1,
                ExactModelUpdate::Rebuilt=>stats.rebuilt_models+=1,
                ExactModelUpdate::Unchanged=>return Err(RegressionDependencyError::KernelDeclined),
            }
            stats.updated_models+=1;
            models[i]=Arc::new(model);
        }
        stats.work_units=max_work-work;
        Ok((Self{graph,bindings:self.bindings.clone(),models},stats))
    }
}

#[cfg(test)]
mod regression_dependency_tests{
    use super::*;
    fn f(rows:&[(i64,i64,u128)])->Value{
        Factor::new(vec![1,2],rows.iter().map(|&(x,y,w)|(vec![x as u64,y as u64],w))).unwrap()
    }
    #[test]
    fn derived_projection_propagates_only_changed_training_inputs(){
        let mut builder=DependencyBuilder::new(1_000_000);
        let source=builder.source(Factor::new(vec![1,2,3],vec![
            (vec![0,2,1],2),(vec![1,5,1],2)]).unwrap()).unwrap();
        let other=builder.source(f(&[(0,1,1),(1,3,1)])).unwrap();
        let projected=builder.project(source,&[1,2]).unwrap();
        let mut dag=RegressionDependencyGraph::new(builder.finish());
        let a=dag.register(projected,&[1],2,true,1_000_000).unwrap();
        let b=dag.register(other,&[1],2,true,1_000_000).unwrap();
        let previous=dag.shared_model(a).unwrap();
        let other_model=dag.shared_model(b).unwrap();
        let same=Factor::new(vec![1,2,3],vec![(vec![0,2,2],2),(vec![1,5,2],2)]).unwrap();
        let (unchanged,s)=dag.apply(vec![(source,same)],1_000_000).unwrap();
        assert_eq!(s.unchanged_inputs,2);
        assert!(Arc::ptr_eq(&previous,&unchanged.shared_model(a).unwrap()));
        let changed=Factor::new(vec![1,2,3],vec![(vec![0,2,2],2),(vec![1,5,2],2),
            (vec![(-1i64) as u64,(-1i64) as u64,2],1)]).unwrap();
        let (next,s)=unchanged.apply(vec![(source,changed)],1_000_000).unwrap();
        assert_eq!(s.updated_models,1);assert_eq!(s.observation_deltas,1);
        assert_eq!(s.unchanged_inputs,1);
        assert!(Arc::ptr_eq(&other_model,&next.shared_model(b).unwrap()));
        let model=next.shared_model(a).unwrap();
        assert_eq!(model.statistics().total_weight(),5);
        assert_eq!(model.model().unwrap().predict(&[1,4],&mut 1000),Some((14,1)));
        assert_eq!(previous.statistics().total_weight(),4);
        assert_eq!(dag.version(),0);assert_eq!(next.version(),2);
    }
    #[test]
    fn differential_updates_match_fresh_statistics_and_models(){
        let mut builder=DependencyBuilder::new(1_000_000);
        let source=builder.source(f(&[(0,2,1),(1,5,1)])).unwrap();
        let mut dag=RegressionDependencyGraph::new(builder.finish());
        let id=dag.register(source,&[1],2,true,1_000_000).unwrap();
        let mut seed=17u64;
        for _ in 0..32{
            let mut rows=Vec::new();
            for x in -2i64..=2{
                seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                let w=(seed>>32)%4;
                if w>0{rows.push((x,3*x+2+(seed%3) as i64,w as u128));}
            }
            let value=f(&rows);
            let fresh=dag.bindings[id.index()].rebuild(&value,&mut 1_000_000).unwrap();
            let (next,_)=dag.apply(vec![(source,value)],1_000_000).unwrap();
            let actual=next.shared_model(id).unwrap();
            assert_eq!(actual.statistics(),fresh.statistics());
            assert_eq!(actual.model(),fresh.model());
            dag=next;
        }
    }
    #[test]
    fn failed_updates_and_invalid_bindings_preserve_snapshot(){
        let mut builder=DependencyBuilder::new(1_000_000);
        let source=builder.source(f(&[(0,2,1),(1,5,1)])).unwrap();
        let mut dag=RegressionDependencyGraph::new(builder.finish());
        assert!(dag.register(source,&[1,1],2,true,1_000_000).is_err());
        let id=dag.register(source,&[1],2,true,1_000_000).unwrap();
        let old=dag.shared_model(id).unwrap();
        assert!(dag.apply(vec![(source,f(&[(0,2,u128::MAX)]))],1_000_000).is_err());
        assert!(dag.apply(vec![(source,f(&[(0,2,2)]))],0).is_err());
        assert!(Arc::ptr_eq(&old,&dag.shared_model(id).unwrap()));
        assert_eq!(dag.version(),0);
    }
}
