//! Native natural-factor DAGs stored as ordinary versioned knowledge.
//! The existing checkpoint codec is the only mathematical state format.
//! A separate canonical recipe binds the plan to exact knowledge inputs.
use super::*;
use crate::{Var};
use crate::dependency::{self,DependencyBuilder,DependencyGraph,DependencyError,
    DependencyUpdateStats,FactorOperation,Value};

const MAGIC:&[u8;8]=b"RDFKGR01";
const MAX_NODES:usize=4096;
const MAX_INPUTS:usize=8;
const MAX_SCOPE:usize=32;
const MAX_NAME:usize=4096;

#[derive(Clone,Debug,PartialEq,Eq)]
pub enum FactorGraphNode{
    Input(Revision),
    Join(usize,usize),
    Project{input:usize,retained:Vec<Var>},
    Contract{inputs:Vec<usize>,variable:Var},
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct FactorGraphRecipe{
    pub nodes:Vec<FactorGraphNode>,
    pub output:usize,
}
#[derive(Clone,Copy,Debug)]
pub struct FactorGraphLimits{
    pub knowledge:KnowledgeLimits,
    pub max_nodes:usize,
    pub max_recipe_bytes:usize,
    pub max_input_bytes:usize,
    pub max_checkpoint_bytes:usize,
    pub max_result_bytes:usize,
    pub max_write_bytes:usize,
    pub max_work:usize,
    pub max_verify_work:usize,
}
impl Default for FactorGraphLimits{
    fn default()->Self{
        Self{knowledge:KnowledgeLimits::default(),max_nodes:256,max_recipe_bytes:1024*1024,
            max_input_bytes:16*1024*1024,max_checkpoint_bytes:24*1024*1024,
            max_result_bytes:8*1024*1024,max_write_bytes:32*1024*1024,
            max_work:100_000_000,max_verify_work:100_000_000}
    }
}
#[derive(Debug)]
pub enum FactorGraphError{
    Version(VersionError),Knowledge(KnowledgeError),Math(DependencyError),
    Invalid(&'static str),Limit(&'static str),Conflict(ObjectKey),
    StaleRevision(ObjectKey),ReviewRequired(ObjectKey,ReviewState),
}
impl From<VersionError> for FactorGraphError{fn from(e:VersionError)->Self{Self::Version(e)}}
impl From<KnowledgeError> for FactorGraphError{fn from(e:KnowledgeError)->Self{Self::Knowledge(e)}}
impl From<DependencyError> for FactorGraphError{fn from(e:DependencyError)->Self{Self::Math(e)}}
type Result<T>=std::result::Result<T,FactorGraphError>;
#[derive(Clone,Debug)]
pub struct FactorGraphReceipt{
    pub at:CommitId,
    pub result:Revision,
    pub graph_version:u64,
    pub nodes:usize,
    pub result_rows:usize,
    pub checkpoint_bytes:usize,
    pub update:Option<DependencyUpdateStats>,
    pub created_commit:bool,
}
fn invalid(s:&'static str)->FactorGraphError{FactorGraphError::Invalid(s)}
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<()>{
    *total=total.checked_add(n).ok_or(FactorGraphError::Limit(label))?;
    if *total>max{return Err(FactorGraphError::Limit(label));}
    Ok(())
}
fn keys(output:&ObjectKey)->Result<[ObjectKey;3]>{
    knowledge::check_key(output)?;
    if output.kind!=ObjectKind::State||output.name.starts_with("mvc:")||output.name.len()>1024{
        return Err(invalid("factor graph output must be a public state key"));
    }
    Ok([output.clone(),ObjectKey::new(ObjectKind::Procedure,format!("mvc:factor-plan:v1:{}",output.name)),
        ObjectKey::new(ObjectKind::State,format!("mvc:factor-checkpoint:v1:{}",output.name))])
}
fn op(node:&FactorGraphNode)->FactorOperation{
    match node{
        FactorGraphNode::Input(_)=>FactorOperation::Source,
        FactorGraphNode::Join(a,b)=>FactorOperation::Join(*a.min(b),*a.max(b)),
        FactorGraphNode::Project{input,retained}=>FactorOperation::Project(*input,retained.clone()),
        FactorGraphNode::Contract{inputs,variable}=>{
            let mut ids=inputs.clone();ids.sort_unstable();FactorOperation::Contract(ids,*variable)
        }
    }
}
impl FactorGraphRecipe{
    fn validate(&self,l:FactorGraphLimits)->Result<()>{
        if self.nodes.is_empty()||self.nodes.len()>l.max_nodes.min(MAX_NODES)||self.output>=self.nodes.len(){
            return Err(invalid("factor graph shape"));
        }
        let mut pins=BTreeMap::new();
        for (i,node) in self.nodes.iter().enumerate(){
            match node{
                FactorGraphNode::Input(r)=>{
                    knowledge::check_key(&r.key)?;
                    if r.key.name.len()>MAX_NAME||r.key.name.starts_with("mvc:"){
                        return Err(invalid("factor input key"));
                    }
                    if pins.insert(&r.key,r.digest).is_some_and(|d|d!=r.digest){
                        return Err(invalid("inconsistent input revisions"));
                    }
                }
                FactorGraphNode::Join(a,b) if *a<i&&*b<i=>{},
                FactorGraphNode::Project{input,retained} if *input<i&&retained.len()<=MAX_SCOPE&&
                    !retained.windows(2).any(|p|p[0]>=p[1])=>{},
                FactorGraphNode::Contract{inputs,..} if !inputs.is_empty()&&inputs.len()<=MAX_INPUTS&&
                    inputs.iter().all(|n|*n<i)=>{},
                _=>return Err(invalid("factor graph topological order or scope")),
            }
        }
        Ok(())
    }
    fn encode(&self,l:FactorGraphLimits)->Result<Vec<u8>>{
        self.validate(l)?;
        let mut w=Writer{bytes:Vec::new(),max:l.max_recipe_bytes};
        w.put(MAGIC)?;w.count(self.nodes.len())?;w.count(self.output)?;
        for node in &self.nodes{
            match node{
                FactorGraphNode::Input(r)=>{
                    w.put(&[0,reason::key_tag(r.key.kind)])?;
                    w.count(r.key.name.len())?;w.put(r.key.name.as_bytes())?;w.put(&r.digest)?;
                }
                FactorGraphNode::Join(a,b)=>{w.put(&[1])?;w.count(*a)?;w.count(*b)?;}
                FactorGraphNode::Project{input,retained}=>{
                    w.put(&[2])?;w.count(*input)?;w.count(retained.len())?;
                    for v in retained{w.put(&v.to_le_bytes())?;}
                }
                FactorGraphNode::Contract{inputs,variable}=>{
                    w.put(&[3])?;w.put(&variable.to_le_bytes())?;w.count(inputs.len())?;
                    for n in inputs{w.count(*n)?;}
                }
            }
        }
        Ok(w.bytes)
    }
    fn decode(bytes:&[u8],l:FactorGraphLimits)->Result<Self>{
        if bytes.len()>l.max_recipe_bytes{return Err(FactorGraphError::Limit("factor recipe bytes"));}
        let mut r=Reader(bytes);
        if r.take(8)?!=MAGIC{return Err(invalid("factor recipe magic"));}
        let n=r.count(l.max_nodes.min(MAX_NODES))?;
        let output=r.count(n.saturating_sub(1))?;
        let mut nodes=Vec::with_capacity(n);
        for i in 0..n{
            let node=match r.byte()?{
                0=>{
                    let kind=reason::key_kind(r.byte()?).map_err(|_|invalid("factor input kind"))?;
                    let n=r.count(MAX_NAME)?;
                    let name=std::str::from_utf8(r.take(n)?).map_err(|_|invalid("factor input UTF-8"))?;
                    let digest=r.take(32)?.try_into().unwrap();
                    FactorGraphNode::Input(Revision{key:ObjectKey::new(kind,name),digest})
                }
                1=>FactorGraphNode::Join(r.count(i)?,r.count(i)?),
                2=>{
                    let input=r.count(i)?;let n=r.count(MAX_SCOPE)?;
                    let retained=(0..n).map(|_|r.u32()).collect::<Result<Vec<_>>>()?;
                    FactorGraphNode::Project{input,retained}
                }
                3=>{
                    let variable=r.u32()?;let n=r.count(MAX_INPUTS)?;
                    let inputs=(0..n).map(|_|r.count(i)).collect::<Result<Vec<_>>>()?;
                    FactorGraphNode::Contract{inputs,variable}
                }
                _=>return Err(invalid("factor recipe operator")),
            };
            nodes.push(node);
        }
        if !r.0.is_empty(){return Err(invalid("trailing factor recipe bytes"));}
        let recipe=Self{nodes,output};recipe.validate(l)?;Ok(recipe)
    }
}
struct Writer{bytes:Vec<u8>,max:usize}
impl Writer{
    fn put(&mut self,b:&[u8])->Result<()>{
        if b.len()>self.max.saturating_sub(self.bytes.len()){return Err(FactorGraphError::Limit("factor recipe bytes"));}
        self.bytes.extend_from_slice(b);Ok(())
    }
    fn count(&mut self,n:usize)->Result<()>{self.put(&u32::try_from(n)
        .map_err(|_|FactorGraphError::Limit("factor recipe ordinal"))?.to_le_bytes())}
}
struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a>{
    fn take(&mut self,n:usize)->Result<&'a [u8]>{
        if n>self.0.len(){return Err(invalid("truncated factor recipe"));}
        let (head,rest)=self.0.split_at(n);self.0=rest;Ok(head)
    }
    fn byte(&mut self)->Result<u8>{Ok(self.take(1)?[0])}
    fn u32(&mut self)->Result<u32>{Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))}
    fn count(&mut self,max:usize)->Result<usize>{
        let n=self.u32()? as usize;
        if n>max{return Err(FactorGraphError::Limit("factor recipe count"));}
        Ok(n)
    }
}
fn require_state(audit:&KnowledgeAudit,key:&ObjectKey,derived:bool)->Result<()>{
    let state=audit.states.get(key).copied().unwrap_or(ReviewState::Missing);
    if state==ReviewState::Current||(!derived&&state==ReviewState::Untracked){Ok(())}
    else{Err(FactorGraphError::ReviewRequired(key.clone(),state))}
}
fn payload<'a>(s:&'a VersionStore,at:CommitId,key:&ObjectKey,max:usize)->Result<&'a [u8]>{
    let b=s.get(at,key)?.ok_or_else(||FactorGraphError::Conflict(key.clone()))?;
    if b.len()>max{return Err(FactorGraphError::Limit("factor object bytes"));}
    Ok(b)
}
fn input_values(s:&VersionStore,at:CommitId,recipe:&FactorGraphRecipe,keys:&[ObjectKey;3],
    audit:&KnowledgeAudit,l:FactorGraphLimits)->Result<BTreeMap<usize,Value>>{
    let mut total=0usize;let mut values=BTreeMap::new();
    for (i,node) in recipe.nodes.iter().enumerate(){
        let FactorGraphNode::Input(r)=node else{continue;};
        if keys.contains(&r.key){return Err(invalid("factor graph self-dependency"));}
        require_state(audit,&r.key,false)?;
        let b=payload(s,at,&r.key,l.max_input_bytes)?;
        charge(&mut total,b.len(),l.max_input_bytes,"factor input bytes")?;
        if VersionStore::payload_digest(b)!=r.digest{return Err(FactorGraphError::StaleRevision(r.key.clone()));}
        values.insert(i,dependency::decode_factor_payload(b)?);
    }
    Ok(values)
}
fn build(recipe:&FactorGraphRecipe,mut values:BTreeMap<usize,Value>,l:FactorGraphLimits)->Result<DependencyGraph>{
    let mut b=DependencyBuilder::new(l.max_work);let mut ids=Vec::new();
    for (i,node) in recipe.nodes.iter().enumerate(){
        let id=match node{
            FactorGraphNode::Input(_)=>b.source(values.remove(&i).ok_or(invalid("missing factor input"))?)?,
            FactorGraphNode::Join(a,c)=>b.join(ids[*a],ids[*c])?,
            FactorGraphNode::Project{input,retained}=>b.project(ids[*input],retained)?,
            FactorGraphNode::Contract{inputs,variable}=>{
                let inputs=inputs.iter().map(|&i|ids[i]).collect::<Vec<_>>();
                b.contract(&inputs,*variable)?
            }
        };
        // One recipe ordinal corresponds to exactly one native node.
        // Repeated references are allowed; duplicate operator definitions
        // must be shared by reference instead of creating fake ordinals.
        if id.index()!=i{return Err(invalid("duplicate native operator; reuse its node ordinal"));}
        ids.push(id);
    }
    Ok(b.finish())
}
fn edges(recipe:&FactorGraphRecipe,keys:&[ObjectKey;3],plan:&[u8],checkpoint:&[u8],result:&[u8])
    ->Result<[Edit;2]>{
    let plan=Revision::from_payload(keys[1].clone(),plan)?;
    let checkpoint=Revision::from_payload(keys[2].clone(),checkpoint)?;
    let result=Revision::from_payload(keys[0].clone(),result)?;
    let mut premises=BTreeMap::new();
    premises.insert(plan.key.clone(),plan);
    for node in &recipe.nodes{
        if let FactorGraphNode::Input(r)=node{premises.insert(r.key.clone(),r.clone());}
    }
    Ok([Derivation{target:checkpoint.clone(),premises:premises.into_values().collect()}.into_edit()?,
        Derivation{target:result,premises:vec![checkpoint]}.into_edit()?])
}
fn assert_edge(s:&VersionStore,at:CommitId,edge:Edit)->Result<()>{
    let Edit::Put(key,bytes)=edge else{return Err(invalid("factor derivation edit"));};
    if s.get(at,&key)?!=Some(bytes.as_slice()){return Err(FactorGraphError::Conflict(key));}
    Ok(())
}
fn receipt(at:CommitId,keys:&[ObjectKey;3],recipe:&FactorGraphRecipe,graph:&DependencyGraph,
    result:&[u8],checkpoint_bytes:usize,update:Option<DependencyUpdateStats>,created_commit:bool)
    ->Result<FactorGraphReceipt>{
    let id=graph.node_id(recipe.output).ok_or(invalid("factor output ordinal"))?;
    Ok(FactorGraphReceipt{at,result:Revision::from_payload(keys[0].clone(),result)?,
        graph_version:graph.version(),nodes:graph.node_count(),result_rows:graph.value(id)?.rows().len(),
        checkpoint_bytes,update,created_commit})
}
/// Opaque verified baseline for repeated embedded refreshes. The
/// underlying immutable graph and recipe cannot be mutated by callers.
/// It is tied to the exact knowledge snapshot digest and result key.
#[derive(Clone,Debug)]
pub struct VerifiedFactorGraph{
    recipe:FactorGraphRecipe,
    graph:DependencyGraph,
    receipt:FactorGraphReceipt,
    snapshot:VersionDigest,
}
impl VerifiedFactorGraph{
    pub fn receipt(&self)->&FactorGraphReceipt{&self.receipt}
    pub fn snapshot_digest(&self)->VersionDigest{self.snapshot}
}
impl VersionStore{
    /// Store the exact native computation, its plan and its selected
    /// factor output together in one existing knowledge commit.
    pub fn materialize_factor_graph(&mut self,branch:&str,expected:CommitId,recipe:&FactorGraphRecipe,
        output:ObjectKey,l:FactorGraphLimits)->Result<FactorGraphReceipt>{
        self.check_head(branch,expected)?;
        let keys=keys(&output)?;
        let audit=self.audit_knowledge(expected,l.knowledge)?;
        for key in &keys{
            for k in [key.clone(),knowledge::metadata_key(0,key),knowledge::metadata_key(1,key)]{
                if self.get(expected,&k)?.is_some(){return Err(FactorGraphError::Conflict(k));}
            }
        }
        let plan=recipe.encode(l)?;
        let values=input_values(self,expected,recipe,&keys,&audit,l)?;
        let graph=build(recipe,values,l)?;
        Ok(self.publish_factor_graph(branch,expected,&keys,recipe,plan,&graph,None,l)?.0)
    }
    fn publish_factor_graph(&mut self,branch:&str,expected:CommitId,keys:&[ObjectKey;3],
        recipe:&FactorGraphRecipe,plan:Vec<u8>,graph:&DependencyGraph,update:Option<DependencyUpdateStats>,
        l:FactorGraphLimits)->Result<(FactorGraphReceipt,VersionDigest)>{
        let checkpoint=graph.checkpoint_bytes()?;
        let id=graph.node_id(recipe.output).ok_or(invalid("factor output ordinal"))?;
        let result=dependency::encode_factor_payload(graph.value(id)?)?;
        if checkpoint.len()>l.max_checkpoint_bytes||result.len()>l.max_result_bytes{
            return Err(FactorGraphError::Limit("factor materialization bytes"));
        }
        let declarations=edges(recipe,keys,&plan,&checkpoint,&result)?;
        let mut bytes=0;
        for n in [plan.len(),checkpoint.len(),result.len()]{charge(&mut bytes,n,l.max_write_bytes,"factor write bytes")?;}
        for edit in &declarations{
            if let Edit::Put(_,b)=edit{charge(&mut bytes,b.len(),l.max_write_bytes,"factor write bytes")?;}
        }
        let mut out=receipt(expected,keys,recipe,graph,&result,checkpoint.len(),update,true)?;
        let point=self.savepoint();
        let outcome=(||{
            let at=self.commit(branch,expected,vec![
                Edit::Put(keys[0].clone(),result),Edit::Put(keys[1].clone(),plan),
                Edit::Put(keys[2].clone(),checkpoint),
                declarations[0].clone(),declarations[1].clone()
            ],"materialize native factor graph")?;
            let audit=self.audit_knowledge(at,l.knowledge)?;
            require_state(&audit,&keys[0],true)?;require_state(&audit,&keys[2],true)?;
            if audit.states.get(&keys[1])!=Some(&ReviewState::Untracked){
                return Err(invalid("factor recipe review state"));
            }
            out.at=at;Ok((out,self.snapshot_digest(at)?))
        })();
        if outcome.is_err(){self.rollback_to(point);}
        outcome
    }
    fn verified_factor_graph(&self,at:CommitId,keys:&[ObjectKey;3],l:FactorGraphLimits)->Result<VerifiedFactorGraph>{
        let audit=self.audit_knowledge(at,l.knowledge)?;
        require_state(&audit,&keys[0],true)?;require_state(&audit,&keys[2],true)?;
        if audit.states.get(&keys[1])!=Some(&ReviewState::Untracked){
            return Err(invalid("factor recipe review state"));
        }
        let plan=payload(self,at,&keys[1],l.max_recipe_bytes)?;
        let recipe=FactorGraphRecipe::decode(plan,l)?;
        let checkpoint=payload(self,at,&keys[2],l.max_checkpoint_bytes)?;
        let result=payload(self,at,&keys[0],l.max_result_bytes)?;
        for edge in edges(&recipe,keys,plan,checkpoint,result)?{assert_edge(self,at,edge)?;}
        let values=input_values(self,at,&recipe,keys,&audit,l)?;
        // Native verified restore recomputes all stored operator values
        // within its explicit work limit, not just a checksum.
        let graph=DependencyGraph::restore_verified(checkpoint,l.max_verify_work)?;
        if graph.node_count()!=recipe.nodes.len(){return Err(invalid("factor checkpoint plan size"));}
        for (i,node) in recipe.nodes.iter().enumerate(){
            let id=graph.node_id(i).ok_or(invalid("factor checkpoint ordinal"))?;
            if graph.operation(id)?!=op(node){return Err(invalid("factor checkpoint plan mismatch"));}
            if let Some(value)=values.get(&i){
                if graph.value(id)?!=value{return Err(invalid("factor checkpoint input mismatch"));}
            }
        }
        let id=graph.node_id(recipe.output).ok_or(invalid("factor checkpoint output"))?;
        if dependency::encode_factor_payload(graph.value(id)?)?.as_slice()!=result{
            return Err(invalid("factor result mismatch"));
        }
        let receipt=receipt(at,keys,&recipe,&graph,result,checkpoint.len(),None,false)?;
        Ok(VerifiedFactorGraph{recipe,graph,receipt,snapshot:self.snapshot_digest(at)?})
    }
    /// Recompute and verify the stored native plan, exact input values,
    /// output bytes and the complete declared provenance at this commit.
    pub fn verify_factor_graph(&self,at:CommitId,output:&ObjectKey,l:FactorGraphLimits)->Result<FactorGraphReceipt>{
        Ok(self.open_verified_factor_graph(at,output,l)?.receipt)
    }
    /// Perform the full replay once, then retain the immutable baseline
    /// for subsequent exact refreshes under caller-owned Rust access.
    pub fn open_verified_factor_graph(&self,at:CommitId,output:&ObjectKey,l:FactorGraphLimits)
        ->Result<VerifiedFactorGraph>{
        self.verified_factor_graph(at,&keys(output)?,l)
    }
    /// Explicit refresh from a verified ancestor. Only unchanged stored
    /// artifacts and metadata may be replaced. Sources are rebound to
    /// their exact current, nonblocked revisions, without changing plan.
    pub fn refresh_factor_graph(&mut self,branch:&str,expected:CommitId,baseline:CommitId,
        output:&ObjectKey,l:FactorGraphLimits)->Result<FactorGraphReceipt>{
        self.check_head(branch,expected)?;
        let verified=self.open_verified_factor_graph(baseline,output,l)?;
        Ok(self.refresh_verified_factor_graph(branch,expected,&verified,l)?.receipt)
    }
    /// Reuse a previously verified native graph. The handle is never
    /// accepted by digest alone as a new source of knowledge: the exact
    /// baseline commit must still exist with the same snapshot identity,
    /// and stored artifacts/metadata must be unchanged at the new head.
    pub fn refresh_verified_factor_graph(&mut self,branch:&str,expected:CommitId,
        verified:&VerifiedFactorGraph,l:FactorGraphLimits)->Result<VerifiedFactorGraph>{
        self.check_head(branch,expected)?;
        let baseline=verified.receipt.at;
        if self.snapshot_digest(baseline)?!=verified.snapshot{
            return Err(invalid("factor verified snapshot mismatch"));
        }
        if self.merge_base(baseline,expected)?!=baseline{return Err(invalid("factor baseline is not ancestor"));}
        let keys=keys(&verified.receipt.result.key)?;
        // A handle created with wider limits must still meet the current
        // recipe/input/checkpoint/result admission limits.
        let mut recipe=verified.recipe.clone();
        let graph=&verified.graph;
        recipe.validate(l)?;
        payload(self,baseline,&keys[1],l.max_recipe_bytes)?;
        payload(self,baseline,&keys[2],l.max_checkpoint_bytes)?;
        payload(self,baseline,&keys[0],l.max_result_bytes)?;
        for key in &keys{
            for k in [key.clone(),knowledge::metadata_key(0,key),knowledge::metadata_key(1,key)]{
                if self.get(baseline,&k)?!=self.get(expected,&k)?{
                    return Err(FactorGraphError::Conflict(k));
                }
            }
        }
        let previous=&verified.receipt;
        let audit=self.audit_knowledge(expected,l.knowledge)?;
        let mut rebound=false;
        for node in &mut recipe.nodes{
            if let FactorGraphNode::Input(r)=node{
                require_state(&audit,&r.key,false)?;
                let current=self.revision(expected,&r.key)?;
                rebound|=*r!=current;*r=current;
            }
        }
        let plan=recipe.encode(l)?;
        let values=input_values(self,expected,&recipe,&keys,&audit,l)?;
        if !rebound{
            require_state(&audit,&keys[0],true)?;require_state(&audit,&keys[2],true)?;
            let mut receipt=previous.clone();receipt.at=expected;receipt.created_commit=false;receipt.update=None;
            return Ok(VerifiedFactorGraph{recipe,graph:graph.clone(),receipt,snapshot:self.snapshot_digest(expected)?});
        }
        let mut edits=Vec::new();
        for (i,value) in values{
            let id=graph.node_id(i).ok_or(invalid("factor source ordinal"))?;
            if graph.value(id)?!=&value{edits.push((id,value));}
        }
        let (next,stats)=graph.apply(edits,l.max_work)?;
        let (receipt,snapshot)=self.publish_factor_graph(branch,expected,&keys,&recipe,plan,&next,Some(stats),l)?;
        Ok(VerifiedFactorGraph{recipe,graph:next,receipt,snapshot})
    }
}


#[cfg(test)]
mod tests{
    use super::*;
    fn source(name:&str)->ObjectKey{ObjectKey::new(ObjectKind::Source,name)}
    fn state(name:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,name)}
    fn factor(scope:Vec<Var>,rows:Vec<(Vec<u64>,u128)>)->Vec<u8>{
        dependency::encode_factor_payload(&crate::Factor::new(scope,rows).unwrap()).unwrap()
    }
    fn setup()->(VersionStore,CommitId,ObjectKey,ObjectKey,FactorGraphRecipe){
        let mut s=VersionStore::new();
        let a=source("a");let b=source("b");
        let at=s.commit("main",s.genesis(),vec![
            Edit::Put(a.clone(),factor(vec![0,1],(0..256).map(|k|(vec![k,k],2)).collect())),
            Edit::Put(b.clone(),factor(vec![0,2],(0..256).map(|k|(vec![k,k+1000],3)).collect()))
        ],"inputs").unwrap();
        let graph=FactorGraphRecipe{nodes:vec![
            FactorGraphNode::Input(s.revision(at,&a).unwrap()),
            FactorGraphNode::Input(s.revision(at,&b).unwrap()),
            FactorGraphNode::Contract{inputs:vec![0,1],variable:0},
            FactorGraphNode::Project{input:2,retained:vec![]},
        ],output:3};
        (s,at,a,b,graph)
    }
    #[test]
    fn stored_factor_graph_refresh_preserves_historical_result_and_delta_reuse(){
        let (mut s,at,a,_,graph)=setup();let l=FactorGraphLimits::default();let output=state("count");
        let first=s.materialize_factor_graph("main",at,&graph,output.clone(),l).unwrap();
        let old=s.get(first.at,&output).unwrap().unwrap().to_vec();
        assert_eq!(dependency::decode_factor_payload(&old).unwrap(),Value::scalar(1536));
        assert_eq!(s.verify_factor_graph(first.at,&output,l).unwrap().result,first.result);
        let mut a_new=dependency::decode_factor_payload(s.get(first.at,&a).unwrap().unwrap()).unwrap()
            .rows().clone();
        a_new.insert(vec![7,7],4);
        let a_new=dependency::encode_factor_payload(&crate::Factor::new(vec![0,1],a_new).unwrap()).unwrap();
        let changed=s.commit("main",first.at,vec![Edit::Put(a,a_new)],"one source weight").unwrap();
        assert_eq!(s.audit_knowledge(changed,l.knowledge).unwrap().states[&output],ReviewState::NeedsReview);
        assert!(s.verify_factor_graph(changed,&output,l).is_err());
        let next=s.refresh_factor_graph("main",changed,first.at,&output,l).unwrap();
        let stats=next.update.unwrap();
        assert_eq!(stats.changed_sources,1);assert_eq!(stats.delta.contracted_keys,1);
        assert_eq!(dependency::decode_factor_payload(s.get(next.at,&output).unwrap().unwrap()).unwrap(),Value::scalar(1542));
        assert_eq!(s.get(first.at,&output).unwrap().unwrap(),old.as_slice());
        assert_eq!(s.verify_factor_graph(next.at,&output,l).unwrap().result,next.result);
        let no_op=s.refresh_factor_graph("main",next.at,next.at,&output,l).unwrap();
        assert!(!no_op.created_commit);assert_eq!(no_op.at,next.at);
        let archive=s.to_structural_archive().unwrap();
        let reopened=VersionStore::from_archive(&archive,ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.verify_factor_graph(first.at,&output,l).unwrap().result,first.result);
        assert_eq!(reopened.verify_factor_graph(next.at,&output,l).unwrap().result,next.result);
    }

    #[test]
    fn verified_factor_graph_handle_reuses_baseline_without_full_replay(){
        let (mut s,at,a,_,graph)=setup();let l=FactorGraphLimits::default();let output=state("count");
        let first=s.materialize_factor_graph("main",at,&graph,output.clone(),l).unwrap();
        let handle=s.open_verified_factor_graph(first.at,&output,l).unwrap();
        let mut rows=dependency::decode_factor_payload(s.get(first.at,&a).unwrap().unwrap()).unwrap().rows().clone();
        rows.insert(vec![7,7],4);
        let change=s.commit("main",first.at,vec![Edit::Put(a.clone(),
            dependency::encode_factor_payload(&crate::Factor::new(vec![0,1],rows.clone()).unwrap()).unwrap())],"source").unwrap();
        let delta=FactorGraphLimits{max_verify_work:0,max_work:50_000,..l};
        assert!(s.verify_factor_graph(first.at,&output,delta).is_err());
        let next=s.refresh_verified_factor_graph("main",change,&handle,delta).unwrap();
        assert_eq!(next.receipt().update.unwrap().delta.contracted_keys,1);
        assert_eq!(s.verify_factor_graph(next.receipt().at,&output,l).unwrap().result,next.receipt().result);
        rows.insert(vec![8,8],9);
        let change=s.commit("main",next.receipt().at,vec![Edit::Put(a,
            dependency::encode_factor_payload(&crate::Factor::new(vec![0,1],rows).unwrap()).unwrap())],"source").unwrap();
        assert!(s.refresh_verified_factor_graph("main",change,&handle,delta).is_err());
        let latest=s.refresh_verified_factor_graph("main",change,&next,delta).unwrap();
        assert_eq!(latest.receipt().graph_version,2);
        assert_eq!(latest.snapshot_digest(),s.snapshot_digest(latest.receipt().at).unwrap());
        assert_eq!(dependency::decode_factor_payload(s.get(latest.receipt().at,&output).unwrap().unwrap()).unwrap(),Value::scalar(1563));
        assert_eq!(s.verify_factor_graph(latest.receipt().at,&output,l).unwrap().result,latest.receipt().result);
        let mut foreign=VersionStore::new();
        for i in 0..=first.at.0{
            let at=foreign.head("main").unwrap();
            foreign.commit("main",at,vec![Edit::Put(source("foreign"),vec![i as u8])],"foreign").unwrap();
        }
        let at=foreign.head("main").unwrap();
        assert!(matches!(foreign.refresh_verified_factor_graph("main",at,&handle,delta),
            Err(FactorGraphError::Invalid("factor verified snapshot mismatch"))));
        assert_eq!(foreign.head("main").unwrap(),at);
    }

    #[test]
    fn factor_graph_rejects_stale_input_wrong_plan_and_forged_result(){
        let (mut s,at,a,_,graph)=setup();let l=FactorGraphLimits::default();let output=state("out");
        let mut stale=graph.clone();
        let FactorGraphNode::Input(r)=&mut stale.nodes[0]else{panic!("input")};
        r.digest=[0;32];
        assert!(matches!(s.materialize_factor_graph("main",at,&stale,output.clone(),l),
            Err(FactorGraphError::StaleRevision(_))));
        assert_eq!(s.head("main").unwrap(),at);
        let first=s.materialize_factor_graph("main",at,&graph,output.clone(),l).unwrap();
        let names=keys(&output).unwrap();
        let plan=s.get(first.at,&names[1]).unwrap().unwrap().to_vec();
        let checkpoint=s.get(first.at,&names[2]).unwrap().unwrap().to_vec();
        let forged=factor(vec![],vec![(vec![],1)]);
        let declarations=edges(&graph,&names,&plan,&checkpoint,&forged).unwrap();
        // Raw knowledge writes may forge matching digests and declarations.
        // Freshness alone is not mathematical verification.
        let forged_at=s.commit("main",first.at,vec![Edit::Put(output.clone(),forged),
            declarations[0].clone(),declarations[1].clone()],"forged value").unwrap();
        assert_eq!(s.audit_knowledge(forged_at,l.knowledge).unwrap().states[&output],ReviewState::Current);
        assert!(matches!(s.verify_factor_graph(forged_at,&output,l),Err(FactorGraphError::Invalid("factor result mismatch"))));
        let changed=s.commit("main",forged_at,vec![Edit::Put(a,factor(vec![0,1],vec![(vec![0,0],7)]))],"source edit").unwrap();
        assert!(matches!(s.refresh_factor_graph("main",changed,first.at,&output,l),Err(FactorGraphError::Conflict(_))));
        assert_eq!(s.head("main").unwrap(),changed);
        assert!(s.verify_factor_graph(first.at,&output,l).is_ok());
    }

    #[test]
    fn factor_graph_limits_and_shape_failure_never_publish(){
        let (mut s,at,_,_,graph)=setup();let output=state("out");let l=FactorGraphLimits::default();
        for limits in [
            FactorGraphLimits{max_write_bytes:1,..l},
            FactorGraphLimits{max_work:1,..l},
            FactorGraphLimits{max_input_bytes:1,..l},
            FactorGraphLimits{max_checkpoint_bytes:1,..l},
        ]{
            let before=(s.commit_count(),s.content_count());
            assert!(s.materialize_factor_graph("main",at,&graph,output.clone(),limits).is_err());
            assert_eq!(s.head("main").unwrap(),at);
            assert_eq!((s.commit_count(),s.content_count()),before);
        }
        let mut duplicate=graph.clone();duplicate.nodes.push(graph.nodes[2].clone());
        assert!(s.materialize_factor_graph("main",at,&duplicate,output.clone(),l).is_err());
        let mut forward=graph.clone();forward.nodes[2]=FactorGraphNode::Join(2,1);
        assert!(s.materialize_factor_graph("main",at,&forward,output.clone(),l).is_err());
        let first=s.materialize_factor_graph("main",at,&graph,output.clone(),l).unwrap();
        assert!(s.verify_factor_graph(first.at,&output,FactorGraphLimits{max_verify_work:1,..l}).is_err());
        assert_eq!(s.head("main").unwrap(),first.at);
    }

    #[test]
    fn typed_factor_json_roundtrip_and_batch_rollback(){
        let mut s=VersionStore::new();let l=MemoryJsonLimits::default();
        let put=r#"{"op":"put_factor","branch":"main","expected":"0","key":{"kind":"source","name":"a"},"factor":{"scope":["1"],"rows":[{"key":["2"],"weight":"3"},{"key":["4"],"weight":"5"}]}}"#;
        s.execute_memory_json(put,l).unwrap();
        let a=source("a");let output=state("total");
        let pin=s.revision(CommitId(1),&a).unwrap().digest.iter().map(|b|format!("{b:02x}")).collect::<Vec<_>>().join("");
        let graph=format!(r#"{{"op":"materialize_factor_graph","branch":"main","expected":"1","output":{{"kind":"state","name":"total"}},"graph":{{"nodes":[{{"type":"input","revision":{{"key":{{"kind":"source","name":"a"}},"digest":"{pin}"}}}},{{"type":"project","input":"0","retained":[]}}],"output":"1"}}}}"#);
        assert!(s.execute_batch_json(&[&graph,r#"{"op":"not_an_operation"}"#],BatchLimits::default()).is_err());
        assert_eq!(s.head("main").unwrap(),CommitId(1));
        assert!(s.get(CommitId(1),&output).unwrap().is_none());
        s.execute_memory_json(&graph,l).unwrap();
        let read=s.execute_memory_json(r#"{"op":"read_factor","at":"2","key":{"kind":"state","name":"total"}}"#,l).unwrap();
        assert!(read.contains(r#""weight":"8""#));
        let verify=s.execute_memory_json(r#"{"op":"verify_factor_graph","at":"2","output":{"kind":"state","name":"total"}}"#,l).unwrap();
        assert!(verify.contains(r#""created_commit":false"#));
        let update=put.replace(r#""expected":"0""#,r#""expected":"2""#).replace(r#""weight":"3""#,r#""weight":"7""#);
        s.execute_memory_json(&update,l).unwrap();
        let refresh=s.execute_memory_json(r#"{"op":"refresh_factor_graph","branch":"main","expected":"3","baseline":"2","output":{"kind":"state","name":"total"}}"#,l).unwrap();
        assert!(refresh.contains(r#""changed_sources":"1""#));
        let read=s.execute_memory_json(r#"{"op":"read_factor","at":"4","key":{"kind":"state","name":"total"}}"#,l).unwrap();
        assert!(read.contains(r#""weight":"12""#));
        let overwrite=update.replace(r#""expected":"2""#,r#""expected":"4""#)
            .replace(r#""kind":"source","name":"a""#,r#""kind":"state","name":"total""#);
        assert!(s.execute_memory_json(&overwrite,l).is_err());
        assert_eq!(s.head("main").unwrap(),CommitId(4));
    }
}
