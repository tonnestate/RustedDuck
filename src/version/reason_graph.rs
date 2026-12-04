//! Exact expression DAG evaluation over a single immutable knowledge snapshot.
//! Structural CSE uses exact interned input identities and canonical operand
//! indices, not SHA-256 equality. Only explicitly commutative operations are
//! reordered; checked arithmetic is never reassociated or distributively
//! expanded. All submitted nodes must be reachable from a requested output.

use super::*;
use sha2::{Digest,Sha256};

#[derive(Clone,Copy,Debug,Eq,PartialEq,Ord,PartialOrd)]
pub enum GraphOp {
    Kernel(ReasonOp),
    IntegerAdd,IntegerSubtract,IntegerMultiply,
    BooleanAnd,BooleanOr,BooleanNot,
}
impl GraphOp {
    pub fn name(self)->&'static str {
        match self {
            Self::Kernel(op)=>op.name(),
            Self::IntegerAdd=>"integer_add",Self::IntegerSubtract=>"integer_subtract",
            Self::IntegerMultiply=>"integer_multiply",Self::BooleanAnd=>"boolean_and",
            Self::BooleanOr=>"boolean_or",Self::BooleanNot=>"boolean_not",
        }
    }
    fn arity(self)->usize{
        match self{Self::Kernel(op)=>op.arity(),Self::BooleanNot=>1,_=>2}
    }
    fn commutative(self)->bool{
        match self{
            Self::Kernel(op)=>op.arity()==2,
            Self::IntegerAdd|Self::IntegerMultiply|Self::BooleanAnd|Self::BooleanOr=>true,
            Self::IntegerSubtract|Self::BooleanNot=>false,
        }
    }
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum GraphNode {
    Input(Revision),
    Integer(i128),
    Boolean(bool),
    Apply{operation:GraphOp,operands:Vec<usize>},
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ReasonGraph {
    pub nodes:Vec<GraphNode>,
    pub outputs:Vec<usize>,
}
#[derive(Clone,Copy,Debug)]
pub struct GraphLimits {
    pub max_nodes:usize,
    pub max_outputs:usize,
    /// Sum of unique input, literal and computed payload bytes retained by
    /// the evaluator. Does not include allocator, graph or kernel scratch space.
    pub max_retained_bytes:usize,
    /// Sum of operand bytes of actually executed operations.
    pub max_work_bytes:usize,
    /// Sum of requested output payload lengths, including repeated outputs.
    pub max_result_bytes:usize,
    pub reason:ReasonLimits,
}
impl Default for GraphLimits {
    fn default()->Self{
        Self{max_nodes:4096,max_outputs:256,max_retained_bytes:64*1024*1024,
            max_work_bytes:256*1024*1024,max_result_bytes:16*1024*1024,
            reason:ReasonLimits::default()}
    }
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct GraphStats {
    pub submitted_nodes:usize,
    pub unique_nodes:usize,
    pub reused_nodes:usize,
    pub executed_operations:usize,
    pub retained_bytes:usize,
    pub work_bytes:usize,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct GraphOutput {
    pub node:usize,
    pub expression:VersionDigest,
    pub digest:VersionDigest,
    pub payload:Arc<[u8]>,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct GraphReceipt {
    pub at:CommitId,
    pub outputs:Vec<GraphOutput>,
    pub stats:GraphStats,
}
#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
enum NodeKey {
    Input(ContentId),
    Integer(i128),
    Boolean(bool),
    Apply(GraphOp,Vec<usize>),
}
#[derive(Debug)]
struct Evaluated {
    payload:Arc<[u8]>,
    digest:VersionDigest,
    expression:VersionDigest,
}
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<(),ReasonError>{
    let next=total.checked_add(n).ok_or(ReasonError::Limit(label))?;
    if next>max{return Err(ReasonError::Limit(label));}
    *total=next;Ok(())
}
fn leaf_expression(tag:u8,digest:&VersionDigest)->VersionDigest{
    let mut h=Sha256::new();
    h.update(b"RustedDuck/MVC/graph-leaf/v1\0");h.update([tag]);h.update(digest);
    h.finalize().into()
}
fn apply_expression(op:GraphOp,mut operands:Vec<VersionDigest>)->VersionDigest{
    if op.commutative(){operands.sort_unstable();}
    let mut h=Sha256::new();
    h.update(b"RustedDuck/MVC/graph-apply/v1\0");
    h.update((op.name().len() as u64).to_le_bytes());h.update(op.name().as_bytes());
    h.update([operands.len() as u8]);
    for digest in operands{h.update(digest);}
    h.finalize().into()
}

impl ReasonGraph {
    fn validate(&self,limits:GraphLimits)->Result<(),ReasonError>{
        if self.nodes.len()>limits.max_nodes||self.outputs.len()>limits.max_outputs{
            return Err(ReasonError::Limit("graph nodes or outputs"));
        }
        if self.nodes.is_empty()||self.outputs.is_empty(){return Err(ReasonError::Invalid("empty graph"));}
        for (i,node) in self.nodes.iter().enumerate(){
            if let GraphNode::Apply{operation,operands}=node{
                if operands.len()!=operation.arity(){return Err(ReasonError::Invalid("graph arity"));}
                if operands.iter().any(|&p|p>=i){return Err(ReasonError::Invalid("graph must be topological"));}
            }
        }
        let mut reachable=vec![false;self.nodes.len()];
        let mut stack=self.outputs.clone();
        while let Some(i)=stack.pop(){
            let found=reachable.get_mut(i).ok_or(ReasonError::Invalid("graph output index"))?;
            if *found{continue;}*found=true;
            if let GraphNode::Apply{operands,..}=&self.nodes[i]{stack.extend(operands.iter().copied());}
        }
        if reachable.iter().any(|v|!*v){return Err(ReasonError::Invalid("unreachable graph node"));}
        Ok(())
    }
}
fn integer(bytes:&[u8])->Result<i128,ReasonError>{
    if bytes.len()!=24||&bytes[..8]!=b"RDI12801"{return Err(ReasonError::Invalid("i128 scalar"));}
    Ok(i128::from_le_bytes(bytes[8..].try_into().expect("scalar width")))
}
fn boolean(bytes:&[u8])->Result<bool,ReasonError>{
    match bytes {
        [b'R',b'D',b'B',b'O',b'O',b'L',b'0',b'1',0]=>Ok(false),
        [b'R',b'D',b'B',b'O',b'O',b'L',b'0',b'1',1]=>Ok(true),
        _=>Err(ReasonError::Invalid("boolean scalar")),
    }
}
fn execute(op:GraphOp,inputs:&[&[u8]],limits:ReasonLimits)->Result<ReasonValue,ReasonError>{
    match op{
        GraphOp::Kernel(op)=>reason::calculate(op,inputs,limits),
        GraphOp::IntegerAdd|GraphOp::IntegerSubtract|GraphOp::IntegerMultiply=>{
            let a=integer(inputs[0])?;let b=integer(inputs[1])?;
            let result=match op{
                GraphOp::IntegerAdd=>a.checked_add(b),
                GraphOp::IntegerSubtract=>a.checked_sub(b),
                GraphOp::IntegerMultiply=>a.checked_mul(b),
                _=>unreachable!(),
            }.ok_or(ReasonError::Overflow)?;
            Ok(ReasonValue::Integer(result))
        }
        GraphOp::BooleanAnd|GraphOp::BooleanOr=>{
            let a=boolean(inputs[0])?;let b=boolean(inputs[1])?;
            Ok(ReasonValue::Boolean(if op==GraphOp::BooleanAnd{a&&b}else{a||b}))
        }
        GraphOp::BooleanNot=>Ok(ReasonValue::Boolean(!boolean(inputs[0])?)),
    }
}

impl VersionStore {
    /// Evaluate the graph with exact common-subexpression elimination.
    /// Input freshness is checked for every named revision, including aliases.
    pub fn reason_graph(&self,at:CommitId,graph:&ReasonGraph,limits:GraphLimits)
        ->Result<GraphReceipt,ReasonError>{
        self.reason_graph_impl(at,graph,limits,true)
    }
    /// Independent execution with no common-subexpression reuse. A cold
    /// replay may need a larger explicit resource budget.
    pub fn reason_graph_uncached(&self,at:CommitId,graph:&ReasonGraph,limits:GraphLimits)
        ->Result<GraphReceipt,ReasonError>{
        self.reason_graph_impl(at,graph,limits,false)
    }
    pub fn verify_reason_graph(&self,graph:&ReasonGraph,receipt:&GraphReceipt,limits:GraphLimits)
        ->Result<bool,ReasonError>{
        let replay=self.reason_graph_uncached(receipt.at,graph,limits)?;
        Ok(replay.outputs==receipt.outputs)
    }
    fn reason_graph_impl(&self,at:CommitId,graph:&ReasonGraph,limits:GraphLimits,reuse:bool)
        ->Result<GraphReceipt,ReasonError>{
        graph.validate(limits)?;
        let snapshot=self.get_commit(at)?.snapshot();
        let audit=self.audit_knowledge(at,limits.reason.knowledge)?;
        let mut keys=BTreeMap::<NodeKey,usize>::new();
        let mut aliases=Vec::<usize>::with_capacity(graph.nodes.len());
        let mut values=Vec::<Evaluated>::new();
        let mut stats=GraphStats{submitted_nodes:graph.nodes.len(),..GraphStats::default()};
        let mut input_bytes=0usize;
        let mut input_ids=BTreeSet::<ContentId>::new();
        for node in &graph.nodes{
            let key=match node{
                GraphNode::Input(r)=>{
                    knowledge::check_key(&r.key)?;
                    let state=audit.states.get(&r.key).copied().unwrap_or(ReviewState::Missing);
                    if !matches!(state,ReviewState::Current|ReviewState::Untracked){
                        return Err(ReasonError::ReviewRequired(r.key.clone(),state));
                    }
                    let id=*snapshot.get(&r.key).ok_or_else(||ReasonError::StaleRevision(r.key.clone()))?;
                    if self.content_digest(id)!=Some(r.digest){return Err(ReasonError::StaleRevision(r.key.clone()));}
                    if input_ids.insert(id){
                        charge(&mut input_bytes,self.content[id.0].len(),limits.reason.max_input_bytes,"graph input bytes")?;
                    }
                    NodeKey::Input(id)
                }
                GraphNode::Integer(v)=>NodeKey::Integer(*v),
                GraphNode::Boolean(v)=>NodeKey::Boolean(*v),
                GraphNode::Apply{operation,operands}=>{
                    let mut children:Vec<_>=operands.iter().map(|&i|aliases[i]).collect();
                    if operation.commutative(){children.sort_unstable();}
                    NodeKey::Apply(*operation,children)
                }
            };
            if reuse{
                if let Some(&i)=keys.get(&key){
                    aliases.push(i);stats.reused_nodes+=1;continue;
                }
            }
            let evaluated=match &key{
                NodeKey::Input(id)=>{
                    let payload=Arc::clone(&self.content[id.0]);
                    let digest=self.content_digest(*id).expect("validated content");
                    Evaluated{payload,digest,expression:leaf_expression(0,&digest)}
                }
                NodeKey::Integer(v)=>{
                    let payload:Arc<[u8]>=ReasonValue::Integer(*v).to_payload().into();
                    let digest=Self::payload_digest(payload.as_ref());
                    Evaluated{payload,digest,expression:leaf_expression(1,&digest)}
                }
                NodeKey::Boolean(v)=>{
                    let payload:Arc<[u8]>=ReasonValue::Boolean(*v).to_payload().into();
                    let digest=Self::payload_digest(payload.as_ref());
                    Evaluated{payload,digest,expression:leaf_expression(2,&digest)}
                }
                NodeKey::Apply(op,children)=>{
                    let args:Vec<_>=children.iter().map(|&i|values[i].payload.as_ref()).collect();
                    let mut operation_bytes=0usize;
                    for p in &args{
                        charge(&mut operation_bytes,p.len(),limits.reason.max_input_bytes,"operation input bytes")?;
                    }
                    charge(&mut stats.work_bytes,operation_bytes,limits.max_work_bytes,"graph work bytes")?;
                    let mut local=limits.reason;
                    local.max_output_bytes=local.max_output_bytes.min(
                        limits.max_retained_bytes.saturating_sub(stats.retained_bytes));
                    let value=execute(*op,&args,local)?;
                    let payload:Arc<[u8]>=value.to_payload().into();
                    if payload.len()>local.max_output_bytes{return Err(ReasonError::Limit("graph intermediate bytes"));}
                    let digest=Self::payload_digest(payload.as_ref());
                    let expression=apply_expression(*op,children.iter().map(|&i|values[i].expression).collect());
                    stats.executed_operations+=1;
                    Evaluated{payload,digest,expression}
                }
            };
            charge(&mut stats.retained_bytes,evaluated.payload.len(),limits.max_retained_bytes,"graph retained bytes")?;
            let i=values.len();values.push(evaluated);aliases.push(i);
            if reuse{keys.insert(key,i);}
        }
        stats.unique_nodes=values.len();
        let mut output_bytes=0usize;let mut outputs=Vec::with_capacity(graph.outputs.len());
        for &node in &graph.outputs{
            let value=&values[aliases[node]];
            if value.payload.len()>limits.reason.max_output_bytes{return Err(ReasonError::Limit("graph output bytes"));}
            charge(&mut output_bytes,value.payload.len(),limits.max_result_bytes,"graph result bytes")?;
            outputs.push(GraphOutput{node,expression:value.expression,digest:value.digest,payload:Arc::clone(&value.payload)});
        }
        Ok(GraphReceipt{at,outputs,stats})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn k(name:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,name)}
    fn op(operation:GraphOp,operands:&[usize])->GraphNode{GraphNode::Apply{operation,operands:operands.to_vec()}}
    #[test]
    fn exact_aliases_and_commutative_subexpressions(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![
            Edit::Put(k("x"),encode_i64_vector(&[2,3])),
            Edit::Put(k("alias"),encode_i64_vector(&[2,3])),
            Edit::Put(k("y"),encode_i64_vector(&[5,7]))],"inputs").unwrap();
        let x=s.revision(a,&k("x")).unwrap();let alias=s.revision(a,&k("alias")).unwrap();
        let y=s.revision(a,&k("y")).unwrap();
        let graph=ReasonGraph{nodes:vec![GraphNode::Input(x),GraphNode::Input(alias),GraphNode::Input(y),
            op(GraphOp::Kernel(ReasonOp::Dot),&[0,2]),op(GraphOp::Kernel(ReasonOp::Dot),&[2,1]),
            op(GraphOp::IntegerAdd,&[3,4])],outputs:vec![5,3,4]};
        let l=GraphLimits::default();let r=s.reason_graph(a,&graph,l).unwrap();
        assert_eq!(r.stats.executed_operations,2);assert_eq!(r.stats.reused_nodes,2);
        assert_eq!(integer(&r.outputs[0].payload).unwrap(),62);
        assert_eq!(r.outputs[1].expression,r.outputs[2].expression);
        assert!(s.verify_reason_graph(&graph,&r,l).unwrap());
        let cold=s.reason_graph_uncached(a,&graph,l).unwrap();
        assert_eq!(cold.stats.executed_operations,3);assert!(cold.stats.work_bytes>r.stats.work_bytes);
    }
    #[test]
    fn checked_arithmetic_never_reassociates_or_drops_errors(){
        let s=VersionStore::new();let a=s.genesis();let l=GraphLimits::default();
        let graph=ReasonGraph{nodes:vec![GraphNode::Integer(i128::MAX),GraphNode::Integer(1),
            op(GraphOp::IntegerAdd,&[0,1]),op(GraphOp::IntegerSubtract,&[2,1])],outputs:vec![3]};
        assert!(matches!(s.reason_graph(a,&graph,l),Err(ReasonError::Overflow)));
        let graph=ReasonGraph{nodes:vec![GraphNode::Integer(7),GraphNode::Integer(2),
            op(GraphOp::IntegerSubtract,&[0,1]),op(GraphOp::IntegerSubtract,&[1,0])],outputs:vec![2,3]};
        let r=s.reason_graph(a,&graph,l).unwrap();
        assert_eq!(integer(&r.outputs[0].payload).unwrap(),5);
        assert_eq!(integer(&r.outputs[1].payload).unwrap(),-5);
        assert_ne!(r.outputs[0].expression,r.outputs[1].expression);
    }
    #[test]
    fn graph_shapes_and_resource_limits(){
        let s=VersionStore::new();let a=s.genesis();let l=GraphLimits::default();
        let graph=ReasonGraph{nodes:vec![GraphNode::Boolean(true),op(GraphOp::BooleanNot,&[0])],outputs:vec![1]};
        assert!(!boolean(&s.reason_graph(a,&graph,l).unwrap().outputs[0].payload).unwrap());
        for limits in [GraphLimits{max_nodes:1,..l},GraphLimits{max_outputs:0,..l},
            GraphLimits{max_work_bytes:8,..l},GraphLimits{max_retained_bytes:17,..l},
            GraphLimits{max_result_bytes:8,..l}]{
            assert!(matches!(s.reason_graph(a,&graph,limits),Err(ReasonError::Limit(_))));
        }
        let unused=ReasonGraph{outputs:vec![0],..graph.clone()};
        assert!(s.reason_graph(a,&unused,l).is_err());
        let cycle=ReasonGraph{nodes:vec![op(GraphOp::BooleanNot,&[0])],outputs:vec![0]};
        assert!(s.reason_graph(a,&cycle,l).is_err());
    }
    #[test]
    fn freshness_is_checked_even_for_identical_payload_aliases(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![Edit::Put(k("a"),b"same".to_vec()),
            Edit::Put(k("b"),b"same".to_vec()),Edit::Put(k("e"),b"evidence".to_vec())],"inputs").unwrap();
        let x=s.revision(a,&k("a")).unwrap();let y=s.revision(a,&k("b")).unwrap();
        let graph=ReasonGraph{nodes:vec![GraphNode::Input(x),GraphNode::Input(y),
            op(GraphOp::Kernel(ReasonOp::Equal),&[0,1])],outputs:vec![2]};
        let l=GraphLimits::default();
        assert!(boolean(&s.reason_graph(a,&graph,l).unwrap().outputs[0].payload).unwrap());
        let edit=s.refutation_edit(a,&k("b"),&k("e")).unwrap();
        let b=s.commit("main",a,vec![edit],"refuted").unwrap();
        assert!(matches!(s.reason_graph(b,&graph,l),Err(ReasonError::ReviewRequired(..))));
    }
}
