//! Exact expression DAG evaluation over a single immutable knowledge snapshot.
//! Structural CSE uses exact interned input identities and canonical operand
//! indices, not SHA-256 equality. Only explicitly commutative operations are
//! reordered; checked arithmetic is never reassociated or distributively
//! expanded. All submitted nodes must be reachable from a requested output.

use super::*;
use sha2::{Digest,Sha256};
use super::graph_cache::{GraphCache,GraphCacheKey,Operand};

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
    pub(super) fn commutative(self)->bool{
        match self{
            Self::Kernel(ReasonOp::Dot|ReasonOp::Add|ReasonOp::Equal|ReasonOp::Gf2Intersection|ReasonOp::Gf2SpanEqual)=>true,
            Self::Kernel(ReasonOp::Sum|ReasonOp::Gf2Rank)=>false,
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
    pub cache_hits:usize,
    pub cache_misses:usize,
    /// Operand bytes of operations satisfied by the cross-graph cache.
    pub reused_work_bytes:usize,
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
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct GraphRebinding {
    pub node:usize,
    pub before:Revision,
    pub after:Revision,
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
    pub fn graph_cache_stats(&self)->Option<GraphCacheStats>{
        self.graph_cache.lock().ok().map(|cache|cache.stats())
    }

    /// Clear all graph operation results and set new independent bounds.
    pub fn reset_graph_cache(&mut self,limits:GraphCacheLimits){
        self.graph_cache=std::sync::Mutex::new(GraphCache::new(limits));
    }

    /// Explicitly rebind the same named inputs to their revisions at a
    /// different snapshot. Check every original pin at the source snapshot
    /// first. Freshness of destination inputs is checked during evaluation.
    /// No implicit rebinding is performed by reason_graph or verification.
    pub fn rebind_graph(&self,before:CommitId,after:CommitId,graph:&ReasonGraph,limits:GraphLimits)
        ->Result<(ReasonGraph,Vec<GraphRebinding>),ReasonError>{
        graph.validate(limits)?;
        self.get_commit(before)?;self.get_commit(after)?;
        let mut next=graph.clone();
        let mut changes=Vec::new();
        for (index,node) in next.nodes.iter_mut().enumerate(){
            if let GraphNode::Input(input)=node{
                let original=self.revision(before,&input.key)?;
                if original!=*input{return Err(ReasonError::StaleRevision(input.key.clone()));}
                let updated=self.revision(after,&input.key)?;
                if updated!=*input{
                    changes.push(GraphRebinding{node:index,before:input.clone(),after:updated.clone()});
                    *input=updated;
                }
            }
        }
        Ok((next,changes))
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
        let audit=self.audit_knowledge(at,limits.reason.knowledge)?;
        self.reason_graph_with_states(at,graph,limits,reuse,&audit.states)
    }
    fn check_review_index(&self,at:CommitId,index:&ReviewIndex,limits:KnowledgeLimits)
        ->Result<(),ReasonError>{
        index.check_at(self,at).map_err(|e|match e{
            ImpactError::Version(e)=>ReasonError::Version(e),
            _=>ReasonError::Invalid("review snapshot mismatch"),
        })?;
        let cap=index.limits().knowledge;
        if cap.max_objects>limits.max_objects||cap.max_edges>limits.max_edges||
            cap.max_metadata_bytes>limits.max_metadata_bytes||
            cap.max_hashed_payload_bytes>limits.max_hashed_payload_bytes{
            return Err(ReasonError::Limit("review index admission exceeds graph limits"));
        }
        Ok(())
    }
    /// Indexed reasoning uses a separately admitted, immutable-snapshot
    /// freshness index. Global distinct revision-byte limits remain
    /// enforced by its incremental accounting. Every input pin is checked.
    pub fn reason_graph_indexed(&self,at:CommitId,graph:&ReasonGraph,index:&ReviewIndex,limits:GraphLimits)
        ->Result<GraphReceipt,ReasonError>{
        self.check_review_index(at,index,limits.reason.knowledge)?;
        self.reason_graph_with_states(at,graph,limits,true,index.states())
    }
    fn reason_graph_with_states(&self,at:CommitId,graph:&ReasonGraph,limits:GraphLimits,reuse:bool,
        states:&BTreeMap<ObjectKey,ReviewState>)->Result<GraphReceipt,ReasonError>{
        graph.validate(limits)?;
        let snapshot=self.get_commit(at)?.snapshot();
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
                    let state=states.get(&r.key).copied().unwrap_or(ReviewState::Missing);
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
                    let mut local=limits.reason;
                    local.max_output_bytes=local.max_output_bytes.min(
                        limits.max_retained_bytes.saturating_sub(stats.retained_bytes));
                    let expression=apply_expression(*op,children.iter().map(|&i|values[i].expression).collect());
                    // Key equality includes complete operand bytes, not just
                    // expression or content digests. Provenance is recomputed.
                    let cache_key=if reuse{
                        Some(GraphCacheKey::new(*op,children.iter().map(|&i|
                            Operand::new(values[i].digest,Arc::clone(&values[i].payload))).collect()))
                    }else{None};
                    let mut cached=None;
                    if let Some(key)=&cache_key{
                        if let Ok(mut cache)=self.graph_cache.lock(){
                            cached=cache.get(key,local)?;
                        }
                        if cached.is_none(){stats.cache_misses+=1;}
                    }
                    let (payload,digest)=match cached{
                        Some((payload,digest))=>{
                            stats.cache_hits+=1;
                            stats.reused_work_bytes=stats.reused_work_bytes.checked_add(operation_bytes)
                                .ok_or(ReasonError::Limit("graph reused work bytes"))?;
                            (payload,digest)
                        }
                        None=>{
                            charge(&mut stats.work_bytes,operation_bytes,limits.max_work_bytes,"graph work bytes")?;
                            let value=execute(*op,&args,local)?;
                            let payload:Arc<[u8]>=value.to_payload().into();
                            if payload.len()>local.max_output_bytes{return Err(ReasonError::Limit("graph intermediate bytes"));}
                            let digest=Self::payload_digest(payload.as_ref());
                            stats.executed_operations+=1;
                            if let Some(key)=cache_key{
                                let lanes=match op{
                                    GraphOp::Kernel(op)=>reason::admitted_lanes(*op,&args),
                                    _=>0,
                                };
                                if let Ok(mut cache)=self.graph_cache.lock(){
                                    cache.insert(key,Arc::clone(&payload),digest,lanes);
                                }
                            }
                            (payload,digest)
                        }
                    };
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

const GRAPH_MAGIC:&[u8;8]=b"RDGRAPH1";
pub(super) fn graph_recipe_key(output:&ObjectKey)->ObjectKey{
    ObjectKey::new(ObjectKind::Procedure,format!("mvc:graph:v1:{}",output.name))
}
fn put_recipe(out:&mut Vec<u8>,bytes:&[u8],max:usize)->Result<(),ReasonError>{
    if bytes.len()>max.saturating_sub(out.len()){return Err(ReasonError::Limit("graph recipe bytes"));}
    out.extend_from_slice(bytes);Ok(())
}
fn put_index(out:&mut Vec<u8>,value:usize,max:usize)->Result<(),ReasonError>{
    let value=u32::try_from(value).map_err(|_|ReasonError::Limit("graph recipe index"))?;
    put_recipe(out,&value.to_le_bytes(),max)
}
fn graph_op_tag(op:GraphOp)->u8{
    match op{
        GraphOp::Kernel(op)=>reason::op_tag(op),
        GraphOp::IntegerAdd=>128,GraphOp::IntegerSubtract=>129,GraphOp::IntegerMultiply=>130,
        GraphOp::BooleanAnd=>131,GraphOp::BooleanOr=>132,GraphOp::BooleanNot=>133,
    }
}
fn graph_op_from_tag(tag:u8)->Result<GraphOp,ReasonError>{
    Ok(match tag{
        128=>GraphOp::IntegerAdd,129=>GraphOp::IntegerSubtract,130=>GraphOp::IntegerMultiply,
        131=>GraphOp::BooleanAnd,132=>GraphOp::BooleanOr,133=>GraphOp::BooleanNot,
        tag=>GraphOp::Kernel(reason::op_from_tag(tag)?),
    })
}
impl ReasonGraph{
    /// Exact graph recipe independent of local content IDs. Only one
    /// output is stored as a single derived knowledge object.
    pub(super) fn encode_recipe(&self,limits:GraphLimits)->Result<Vec<u8>,ReasonError>{
        self.validate(limits)?;
        if self.outputs.len()!=1{return Err(ReasonError::Invalid("stored graph requires one output"));}
        let max=limits.reason.max_output_bytes.min(limits.reason.max_input_bytes);
        let mut out=Vec::new();
        put_recipe(&mut out,GRAPH_MAGIC,max)?;
        put_index(&mut out,self.nodes.len(),max)?;
        put_index(&mut out,self.outputs[0],max)?;
        for node in &self.nodes{
            match node{
                GraphNode::Input(r)=>{
                    knowledge::check_key(&r.key)?;
                    put_recipe(&mut out,&[0,reason::key_tag(r.key.kind)],max)?;
                    put_index(&mut out,r.key.name.len(),max)?;
                    put_recipe(&mut out,r.key.name.as_bytes(),max)?;
                    put_recipe(&mut out,&r.digest,max)?;
                }
                GraphNode::Integer(v)=>{
                    put_recipe(&mut out,&[1],max)?;put_recipe(&mut out,&v.to_le_bytes(),max)?;
                }
                GraphNode::Boolean(v)=>put_recipe(&mut out,&[2,u8::from(*v)],max)?,
                GraphNode::Apply{operation,operands}=>{
                    put_recipe(&mut out,&[3,graph_op_tag(*operation)],max)?;
                    for &index in operands{put_index(&mut out,index,max)?;}
                }
            }
        }
        Ok(out)
    }
    pub(super) fn decode_recipe(mut bytes:&[u8],limits:GraphLimits)->Result<Self,ReasonError>{
        if bytes.len()>limits.reason.max_input_bytes{return Err(ReasonError::Limit("graph recipe bytes"));}
        if reason::take(&mut bytes,8)?!=GRAPH_MAGIC{return Err(ReasonError::Invalid("graph recipe format"));}
        fn index(bytes:&mut &[u8])->Result<usize,ReasonError>{
            let v=u32::from_le_bytes(reason::take(bytes,4)?.try_into().expect("index"));
            usize::try_from(v).map_err(|_|ReasonError::Limit("graph recipe index"))
        }
        let count=index(&mut bytes)?;
        if count>limits.max_nodes{return Err(ReasonError::Limit("graph nodes"));}
        let output=index(&mut bytes)?;
        if count==0||count>bytes.len()/2{return Err(ReasonError::Invalid("graph recipe count"));}
        let mut nodes=Vec::with_capacity(count);
        for _ in 0..count{
            let node=match reason::take(&mut bytes,1)?[0]{
                0=>{
                    let kind=reason::key_kind(reason::take(&mut bytes,1)?[0])?;
                    let n=index(&mut bytes)?;
                    if n>64*1024{return Err(ReasonError::Limit("recipe key bytes"));}
                    let name=std::str::from_utf8(reason::take(&mut bytes,n)?)
                        .map_err(|_|ReasonError::Invalid("graph recipe UTF-8"))?;
                    let key=ObjectKey::new(kind,name);knowledge::check_key(&key)?;
                    let digest=reason::take(&mut bytes,32)?.try_into().expect("digest");
                    GraphNode::Input(Revision{key,digest})
                }
                1=>GraphNode::Integer(i128::from_le_bytes(reason::take(&mut bytes,16)?.try_into().expect("integer"))),
                2=>GraphNode::Boolean(match reason::take(&mut bytes,1)?[0]{
                    0=>false,1=>true,_=>return Err(ReasonError::Invalid("graph boolean")),
                }),
                3=>{
                    let operation=graph_op_from_tag(reason::take(&mut bytes,1)?[0])?;
                    let mut operands=Vec::with_capacity(operation.arity());
                    for _ in 0..operation.arity(){operands.push(index(&mut bytes)?);}
                    GraphNode::Apply{operation,operands}
                }
                _=>return Err(ReasonError::Invalid("graph node tag")),
            };
            nodes.push(node);
        }
        if !bytes.is_empty(){return Err(ReasonError::Invalid("trailing graph recipe bytes"));}
        let graph=Self{nodes,outputs:vec![output]};graph.validate(limits)?;Ok(graph)
    }
}

impl VersionStore{
    /// Commit one derived state, the complete graph recipe and the exact
    /// set of input revisions in a single compare-and-set transaction.
    pub fn reason_graph_commit(&mut self,branch:&str,expected:CommitId,graph:&ReasonGraph,
        output:ObjectKey,message:impl Into<String>,limits:GraphLimits)->Result<CommitId,ReasonError>{
        self.check_head(branch,expected)?;
        knowledge::check_key(&output)?;
        if output.kind!=ObjectKind::State{return Err(ReasonError::Invalid("output kind must be state"));}
        let recipe=graph_recipe_key(&output);knowledge::check_key(&recipe)?;
        let audit=self.audit_knowledge(expected,limits.reason.knowledge)?;
        for key in [&output,&recipe]{
            if audit.states.contains_key(key){return Err(ReasonError::OutputExists(key.clone()));}
        }
        let encoded=graph.encode_recipe(limits)?;
        let result=self.reason_graph(expected,graph,limits)?;
        let payload=result.outputs[0].payload.to_vec();
        let target=Revision::from_payload(output.clone(),&payload)?;
        let mut premises:BTreeMap<ObjectKey,Revision>=BTreeMap::new();
        for node in &graph.nodes{
            if let GraphNode::Input(r)=node{premises.insert(r.key.clone(),r.clone());}
        }
        premises.insert(recipe.clone(),Revision::from_payload(recipe.clone(),&encoded)?);
        let edge=Derivation{target,premises:premises.into_values().collect()}.into_edit()?;
        Ok(self.commit(branch,expected,vec![Edit::Put(output,payload),Edit::Put(recipe,encoded),edge],message)?)
    }

    /// Independent replay from the stored graph and exact historical inputs.
    pub fn verify_stored_graph(&self,at:CommitId,output:&ObjectKey,limits:GraphLimits)
        ->Result<bool,ReasonError>{
        let audit=self.audit_knowledge(at,limits.reason.knowledge)?;
        self.verify_graph_with_states(at,output,limits,&audit.states)
    }
    /// Independently replay the computation without expression caches,
    /// reusing only the exact snapshot-bound freshness review.
    pub fn verify_stored_graph_indexed(&self,at:CommitId,output:&ObjectKey,index:&ReviewIndex,limits:GraphLimits)
        ->Result<bool,ReasonError>{
        self.check_review_index(at,index,limits.reason.knowledge)?;
        self.verify_graph_with_states(at,output,limits,index.states())
    }
    fn verify_graph_with_states(&self,at:CommitId,output:&ObjectKey,limits:GraphLimits,
        states:&BTreeMap<ObjectKey,ReviewState>)->Result<bool,ReasonError>{
        knowledge::check_key(output)?;
        if output.kind!=ObjectKind::State{return Err(ReasonError::Invalid("output kind must be state"));}
        let recipe=graph_recipe_key(output);knowledge::check_key(&recipe)?;
        for key in [output,&recipe]{
            let state=states.get(key).copied().unwrap_or(ReviewState::Missing);
            if !matches!(state,ReviewState::Current|ReviewState::Untracked){
                return Err(ReasonError::ReviewRequired(key.clone(),state));
            }
        }
        let encoded=self.get(at,&recipe)?.ok_or(ReasonError::Invalid("missing graph recipe"))?;
        let graph=ReasonGraph::decode_recipe(encoded,limits)?;
        let stored=self.get(at,output)?.ok_or(ReasonError::Invalid("missing graph result"))?;
        if stored.len()>limits.reason.max_output_bytes||stored.len()>limits.max_result_bytes{
            return Err(ReasonError::Limit("graph result bytes"));
        }
        let replay=self.reason_graph_with_states(at,&graph,limits,false,states)?;
        Ok(stored==replay.outputs[0].payload.as_ref())
    }
}

#[cfg(test)]
mod indexed_tests{
    use super::*;
    #[test]
    fn indexed_reasoning_preserves_revision_and_freshness_gates(){
        let mut s=VersionStore::new();let l=GraphLimits::default();
        let x=ObjectKey::new(ObjectKind::State,"x");
        let y=ObjectKey::new(ObjectKind::State,"y");
        let a=s.commit("main",s.genesis(),vec![Edit::Put(x.clone(),ReasonValue::Integer(3).to_payload())],"input").unwrap();
        let graph=ReasonGraph{nodes:vec![GraphNode::Input(s.revision(a,&x).unwrap()),
            GraphNode::Integer(2),GraphNode::Apply{operation:GraphOp::IntegerAdd,operands:vec![0,1]}],outputs:vec![2]};
        let b=s.reason_graph_commit("main",a,&graph,y.clone(),"result",l).unwrap();
        let mut index=s.review_index(b,ReviewLimits::default()).unwrap();
        assert_eq!(s.reason_graph_indexed(b,&graph,&index,l).unwrap().outputs,s.reason_graph(b,&graph,l).unwrap().outputs);
        assert!(s.verify_stored_graph_indexed(b,&y,&index,l).unwrap());
        let c=s.commit("main",b,vec![Edit::Put(x.clone(),ReasonValue::Integer(9).to_payload())],"edit").unwrap();
        assert!(s.reason_graph_indexed(c,&graph,&index,l).is_err());
        index.advance(&s,c).unwrap();
        assert!(matches!(s.reason_graph_indexed(c,&graph,&index,l),Err(ReasonError::StaleRevision(_))));
        assert!(matches!(s.verify_stored_graph_indexed(c,&y,&index,l),Err(ReasonError::ReviewRequired(..))));
        let (next,_)=s.rebind_graph(b,c,&graph,l).unwrap();
        assert_eq!(s.reason_graph_indexed(c,&next,&index,l).unwrap().outputs,s.reason_graph(c,&next,l).unwrap().outputs);
        let reopened=VersionStore::from_archive(&s.to_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert!(reopened.reason_graph_indexed(c,&next,&index,l).is_err());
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
    fn incremental_graph_rebind_only_recomputes_affected_operations(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![Edit::Put(k("x"),encode_i64_vector(&[2,3])),
            Edit::Put(k("y"),encode_i64_vector(&[5,7]))],"inputs").unwrap();
        let x=s.revision(a,&k("x")).unwrap();let y=s.revision(a,&k("y")).unwrap();
        let graph=ReasonGraph{nodes:vec![GraphNode::Input(x),GraphNode::Input(y),
            op(GraphOp::Kernel(ReasonOp::Sum),&[0]),op(GraphOp::Kernel(ReasonOp::Sum),&[1]),
            op(GraphOp::IntegerMultiply,&[2,3])],outputs:vec![4]};
        let l=GraphLimits::default();
        let first=s.reason_graph(a,&graph,l).unwrap();
        assert_eq!(first.stats.executed_operations,3);
        assert_eq!(first.stats.cache_hits,0);
        let same=s.reason_graph(a,&graph,GraphLimits{max_work_bytes:0,..l}).unwrap();
        assert_eq!(same.stats.executed_operations,0);assert_eq!(same.stats.cache_hits,3);
        assert_eq!(same.outputs,first.outputs);
        let b=s.commit("main",a,vec![Edit::Put(k("x"),encode_i64_vector(&[2,4]))],"change").unwrap();
        assert!(matches!(s.reason_graph(b,&graph,l),Err(ReasonError::StaleRevision(_))));
        let (next,changes)=s.rebind_graph(a,b,&graph,l).unwrap();
        assert_eq!(changes.len(),1);assert_eq!(changes[0].node,0);
        let r=s.reason_graph(b,&next,l).unwrap();
        assert_eq!(r.stats.executed_operations,2);assert_eq!(r.stats.cache_hits,1);
        assert_eq!(integer(&r.outputs[0].payload).unwrap(),72);
        assert!(s.verify_reason_graph(&next,&r,l).unwrap());
        assert!(s.rebind_graph(b,b,&graph,l).is_err());
        let reopened=VersionStore::from_archive(&s.to_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.graph_cache_stats().unwrap(),GraphCacheStats::default());
    }

    #[test]
    fn graph_cache_reuses_equal_values_without_losing_expression_identity(){
        let s=VersionStore::new();let a=s.genesis();let l=GraphLimits::default();
        let first=ReasonGraph{nodes:vec![GraphNode::Integer(3),GraphNode::Integer(4),
            op(GraphOp::IntegerMultiply,&[0,1])],outputs:vec![2]};
        let r=s.reason_graph(a,&first,l).unwrap();
        let second=ReasonGraph{nodes:vec![GraphNode::Integer(1),GraphNode::Integer(2),
            op(GraphOp::IntegerAdd,&[0,1]),GraphNode::Integer(4),
            op(GraphOp::IntegerMultiply,&[2,3])],outputs:vec![4]};
        let t=s.reason_graph(a,&second,l).unwrap();
        assert_eq!(r.outputs[0].payload,t.outputs[0].payload);
        assert_ne!(r.outputs[0].expression,t.outputs[0].expression);
        assert_eq!(t.stats.cache_hits,1);assert_eq!(t.stats.executed_operations,1);
        assert!(s.verify_reason_graph(&second,&t,l).unwrap());
    }

    #[test]
    fn warm_graph_cache_does_not_weaken_raw_limits(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![Edit::Put(k("x"),encode_i64_vector(&[1,2,3]))],"input").unwrap();
        let graph=ReasonGraph{nodes:vec![GraphNode::Input(s.revision(a,&k("x")).unwrap()),
            op(GraphOp::Kernel(ReasonOp::Sum),&[0])],outputs:vec![1]};
        let l=GraphLimits::default();
        s.reason_graph(a,&graph,l).unwrap();
        for reason in [ReasonLimits{max_lanes:2,..l.reason},ReasonLimits{max_input_bytes:39,..l.reason},
            ReasonLimits{max_output_bytes:23,..l.reason}]{
            assert!(matches!(s.reason_graph(a,&graph,GraphLimits{reason,..l}),Err(ReasonError::Limit(_))));
        }
        assert!(matches!(s.reason_graph(a,&graph,GraphLimits{max_retained_bytes:63,..l}),Err(ReasonError::Limit(_))));
        assert_eq!(s.graph_cache_stats().unwrap().hits,0);
        s.reset_graph_cache(GraphCacheLimits{max_entries:0,max_bytes:0});
        s.reason_graph(a,&graph,l).unwrap();assert_eq!(s.graph_cache_stats().unwrap().entries,0);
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
    fn stored_graph_replays_after_archive_and_invalidates_on_change(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![Edit::Put(k("x"),encode_i64_vector(&[2,3]))],"input").unwrap();
        let x=s.revision(a,&k("x")).unwrap();
        let graph=ReasonGraph{nodes:vec![GraphNode::Input(x),op(GraphOp::Kernel(ReasonOp::Sum),&[0]),
            GraphNode::Integer(3),op(GraphOp::IntegerMultiply,&[1,2])],outputs:vec![3]};
        let l=GraphLimits::default();
        let b=s.reason_graph_commit("main",a,&graph,k("answer"),"derive",l).unwrap();
        assert_eq!(integer(s.get(b,&k("answer")).unwrap().unwrap()).unwrap(),15);
        assert!(s.verify_stored_graph(b,&k("answer"),l).unwrap());
        let archive=s.to_compact_archive().unwrap();
        let reopened=VersionStore::from_archive(&archive,ArchiveLimits::default()).unwrap();
        assert!(reopened.verify_stored_graph(b,&k("answer"),l).unwrap());
        let c=s.commit("main",b,vec![Edit::Put(k("x"),encode_i64_vector(&[3,3]))],"change").unwrap();
        assert!(matches!(s.verify_stored_graph(c,&k("answer"),l),Err(ReasonError::ReviewRequired(..))));
        assert!(s.verify_stored_graph(b,&k("answer"),l).unwrap());
    }
    #[test]
    fn graph_recipe_is_bounded_and_rejects_malformed_records(){
        let l=GraphLimits::default();
        let graph=ReasonGraph{nodes:vec![GraphNode::Integer(7),GraphNode::Boolean(true)],outputs:vec![0,1]};
        assert!(graph.encode_recipe(l).is_err());
        let graph=ReasonGraph{nodes:vec![GraphNode::Integer(7),GraphNode::Integer(2),
            op(GraphOp::IntegerSubtract,&[0,1])],outputs:vec![2]};
        let encoded=graph.encode_recipe(l).unwrap();
        assert_eq!(ReasonGraph::decode_recipe(&encoded,l).unwrap(),graph);
        for i in 0..encoded.len(){assert!(ReasonGraph::decode_recipe(&encoded[..i],l).is_err());}
        assert!(ReasonGraph::decode_recipe(&encoded,GraphLimits{max_nodes:1,..l}).is_err());
        let mut extra=encoded.clone();extra.push(0);
        assert!(ReasonGraph::decode_recipe(&extra,l).is_err());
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


// Persistent, content-addressed materializations. The existing graph recipe,
// result and provenance are the storage format; there is no second cache DB.
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct MaterializedGraph{
    pub at:CommitId,
    pub recipe_digest:VersionDigest,
    pub result:Revision,
    pub payload:Arc<[u8]>,
}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum MaterializationStatus{
    Computed,
    ReusedAfterEvaluation,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct MaterializationReceipt{
    pub artifact:MaterializedGraph,
    pub status:MaterializationStatus,
}
fn materialized_key(digest:&VersionDigest)->ObjectKey{
    use std::fmt::Write as _;
    let mut name=String::from("mvc:materialized:v1:");
    for byte in digest{write!(&mut name,"{byte:02x}").expect("String write");}
    ObjectKey::new(ObjectKind::State,name)
}
impl VersionStore{
    /// Resolve an exact stored recipe at a historical snapshot without
    /// executing its arithmetic. This proves structural consistency and
    /// dependency freshness only. A trusted storage writer is required;
    /// arbitrary imports or raw writes can fabricate matching records.
    /// This is a read operation, not a way to bypass execution-work limits.
    pub fn lookup_materialized_graph(&self,at:CommitId,graph:&ReasonGraph,limits:GraphLimits)
        ->Result<Option<MaterializedGraph>,ReasonError>{
        let encoded=graph.encode_recipe(limits)?;
        let digest=Self::payload_digest(&encoded);
        let output=materialized_key(&digest);
        let recipe=graph_recipe_key(&output);
        let metadata=knowledge::metadata_key(0,&output);
        let snapshot=self.get_commit(at)?.snapshot();
        let data=self.get(at,&output)?;
        let saved_recipe=self.get(at,&recipe)?;
        let saved_edge=self.get(at,&metadata)?;
        if data.is_none()&&saved_recipe.is_none()&&saved_edge.is_none(){return Ok(None);}
        let payload=data.ok_or(ReasonError::Invalid("incomplete materialized graph"))?;
        if saved_recipe!=Some(encoded.as_slice()){
            return Err(ReasonError::Invalid("materialized recipe mismatch"));
        }
        if payload.len()>limits.max_result_bytes||payload.len()>limits.reason.max_output_bytes
            ||payload.len()>limits.max_retained_bytes{
            return Err(ReasonError::Limit("materialized result bytes"));
        }
        let audit=self.audit_knowledge(at,limits.reason.knowledge)?;
        // Require an actual derivation for the result, not an untracked raw object.
        let state=audit.states.get(&output).copied().unwrap_or(ReviewState::Missing);
        if state!=ReviewState::Current{return Err(ReasonError::ReviewRequired(output,state));}
        let state=audit.states.get(&recipe).copied().unwrap_or(ReviewState::Missing);
        if !matches!(state,ReviewState::Current|ReviewState::Untracked){
            return Err(ReasonError::ReviewRequired(recipe,state));
        }
        let mut premises=BTreeMap::new();
        let mut ids=BTreeSet::new();
        let mut input_bytes=0usize;
        for node in &graph.nodes{
            if let GraphNode::Input(r)=node{
                if r.key==output||r.key==recipe{
                    return Err(ReasonError::Invalid("materialized self dependency"));
                }
                let state=audit.states.get(&r.key).copied().unwrap_or(ReviewState::Missing);
                if !matches!(state,ReviewState::Current|ReviewState::Untracked){
                    return Err(ReasonError::ReviewRequired(r.key.clone(),state));
                }
                let id=*snapshot.get(&r.key).ok_or_else(||ReasonError::StaleRevision(r.key.clone()))?;
                if self.content_digest(id)!=Some(r.digest){return Err(ReasonError::StaleRevision(r.key.clone()));}
                if ids.insert(id){
                    charge(&mut input_bytes,self.content(id).expect("snapshot content").len(),
                        limits.reason.max_input_bytes,"graph input bytes")?;
                }
                premises.insert(r.key.clone(),r.clone());
            }
        }
        premises.insert(recipe.clone(),Revision::from_payload(recipe.clone(),&encoded)?);
        let result=Revision::from_payload(output.clone(),payload)?;
        let expected=Derivation{target:result.clone(),premises:premises.into_values().collect()}.into_edit()?;
        let Edit::Put(_,expected)=expected else{unreachable!()};
        if saved_edge!=Some(expected.as_slice()){
            return Err(ReasonError::Invalid("materialized provenance mismatch"));
        }
        let id=*snapshot.get(&output).expect("materialized output");
        Ok(Some(MaterializedGraph{at,recipe_digest:digest,result,payload:Arc::clone(&self.content[id.0])}))
    }

    /// Idempotent materialization. A hit is compared to evaluated arithmetic
    /// using the existing bounded exact execution cache. On archive reopen
    /// this may execute the graph again; no stored claim is trusted by this
    /// method. The separate lookup method explicitly exposes read-only reuse.
    pub fn materialize_graph(&mut self,branch:&str,expected:CommitId,graph:&ReasonGraph,limits:GraphLimits)
        ->Result<MaterializationReceipt,ReasonError>{
        self.check_head(branch,expected)?;
        if let Some(artifact)=self.lookup_materialized_graph(expected,graph,limits)?{
            let run=self.reason_graph(expected,graph,limits)?;
            if run.outputs[0].payload!=artifact.payload{
                return Err(ReasonError::Invalid("materialized result mismatch"));
            }
            return Ok(MaterializationReceipt{artifact,status:MaterializationStatus::ReusedAfterEvaluation});
        }
        let encoded=graph.encode_recipe(limits)?;
        let digest=Self::payload_digest(&encoded);
        let output=materialized_key(&digest);
        // Preflight on a savepoint: a post-commit validation error must not
        // expose a changed branch to embedded callers or the WAL adapter.
        let point=self.savepoint();
        let outcome=(||{
            let at=self.reason_graph_commit(branch,expected,graph,output,"materialize exact graph",limits)?;
            let artifact=self.lookup_materialized_graph(at,graph,limits)?
                .ok_or(ReasonError::Invalid("missing new materialization"))?;
            Ok(MaterializationReceipt{artifact,status:MaterializationStatus::Computed})
        })();
        if outcome.is_err(){self.rollback_to(point);}
        outcome
    }
}

#[cfg(test)]
mod materialized_tests{
    use super::*;
    fn k(name:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,name)}
    fn graph(s:&VersionStore,at:CommitId)->ReasonGraph{
        ReasonGraph{nodes:vec![GraphNode::Input(s.revision(at,&k("x")).unwrap()),GraphNode::Integer(2),
            GraphNode::Apply{operation:GraphOp::IntegerMultiply,operands:vec![0,1]}],outputs:vec![2]}
    }
    #[test]
    fn persistent_lookup_and_idempotent_evaluation(){
        let mut s=VersionStore::new();
        let at=s.commit("main",s.genesis(),vec![Edit::Put(k("x"),ReasonValue::Integer(7).to_payload())],"input").unwrap();
        let g=graph(&s,at);let l=GraphLimits::default();
        assert!(s.lookup_materialized_graph(at,&g,l).unwrap().is_none());
        let first=s.materialize_graph("main",at,&g,l).unwrap();
        assert_eq!(first.status,MaterializationStatus::Computed);
        let head=first.artifact.at;
        let next=s.commit("main",head,vec![Edit::Put(k("unrelated"),vec![1])],"unrelated").unwrap();
        let mut s=VersionStore::from_archive(&s.to_archive().unwrap(),ArchiveLimits::default()).unwrap();
        let stats=s.graph_cache_stats().unwrap();
        let found=s.lookup_materialized_graph(next,&g,l).unwrap().unwrap();
        assert_eq!(found.payload.as_ref(),ReasonValue::Integer(14).to_payload().as_slice());
        assert_eq!(found.result,first.artifact.result);
        assert_eq!(s.graph_cache_stats().unwrap(),stats);
        let commits=s.commit_count();
        let hit=s.materialize_graph("main",next,&g,l).unwrap();
        assert_eq!(hit.status,MaterializationStatus::ReusedAfterEvaluation);
        assert_eq!(s.commit_count(),commits);
        let changed=s.commit("main",next,vec![Edit::Put(k("x"),ReasonValue::Integer(8).to_payload())],"change").unwrap();
        assert!(s.lookup_materialized_graph(changed,&g,l).is_err());
        let fresh=graph(&s,changed);
        let result=s.materialize_graph("main",changed,&fresh,l).unwrap();
        assert_ne!(result.artifact.result.key,found.result.key);
        assert_eq!(result.artifact.payload.as_ref(),ReasonValue::Integer(16).to_payload().as_slice());
        assert_eq!(s.lookup_materialized_graph(head,&g,l).unwrap().unwrap().result,found.result);
    }
    #[test]
    fn forged_current_value_is_not_verified_by_materialize(){
        let mut s=VersionStore::new();
        let at=s.commit("main",s.genesis(),vec![Edit::Put(k("x"),ReasonValue::Integer(7).to_payload())],"input").unwrap();
        let g=graph(&s,at);let l=GraphLimits::default();
        let first=s.materialize_graph("main",at,&g,l).unwrap().artifact;
        let output=first.result.key;
        let recipe=graph_recipe_key(&output);
        let fake=ReasonValue::Integer(999).to_payload();
        let edge=Derivation{target:Revision::from_payload(output.clone(),&fake).unwrap(),
            premises:vec![s.revision(first.at,&k("x")).unwrap(),s.revision(first.at,&recipe).unwrap()]}.into_edit().unwrap();
        let changed=s.commit("main",first.at,vec![Edit::Put(output,fake),edge],"raw write").unwrap();
        assert!(s.lookup_materialized_graph(changed,&g,l).unwrap().is_some());
        assert!(matches!(s.materialize_graph("main",changed,&g,l),Err(ReasonError::Invalid("materialized result mismatch"))));
        assert_eq!(s.head("main").unwrap(),changed);
    }
}
