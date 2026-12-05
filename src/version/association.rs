//! Explicit typed associations between immutable knowledge revisions.
//! Association records live in the existing version store. Their dependency
//! metadata tracks freshness; association traversal is not logical inference.
//! Raw writers are trusted and may fabricate declarations. No embedding model.
use super::*;
use std::collections::VecDeque;
use std::fmt::Write as _;

const PREFIX:&str="mvc:association:v1:";
const MAGIC:&[u8;8]=b"RDASSOC1";
const MAX_LABEL:usize=256;
const MAX_RECORD:usize=132*1024;

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct Association{
    pub source:Revision,
    pub target:Revision,
    pub label:String,
}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum AssociationDirection{Outgoing,Incoming,Both}
#[derive(Clone,Copy,Debug)]
pub struct AssociationLimits{
    pub knowledge:KnowledgeLimits,
    pub max_records:usize,
    pub max_record_bytes:usize,
    pub max_depth:usize,
    pub max_visited:usize,
    pub max_edge_visits:usize,
}
impl Default for AssociationLimits{
    fn default()->Self{
        Self{knowledge:KnowledgeLimits::default(),max_records:16384,
            max_record_bytes:32*1024*1024,max_depth:16,max_visited:4096,max_edge_visits:65536}
    }
}
#[derive(Debug)]
pub enum AssociationError{
    Version(VersionError),
    Knowledge(KnowledgeError),
    Invalid(&'static str),
    Limit(&'static str),
    StaleRevision(ObjectKey),
    ReviewRequired(ObjectKey,ReviewState),
    ForeignSnapshot,
}
impl From<VersionError> for AssociationError{fn from(e:VersionError)->Self{Self::Version(e)}}
impl From<KnowledgeError> for AssociationError{fn from(e:KnowledgeError)->Self{Self::Knowledge(e)}}
type Result<T>=std::result::Result<T,AssociationError>;
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<()>{
    let next=total.checked_add(n).ok_or(AssociationError::Limit(label))?;
    if next>max{return Err(AssociationError::Limit(label));}
    *total=next;Ok(())
}
pub(super) fn is_association(k:&ObjectKey)->bool{k.kind==ObjectKind::Relation&&k.name.starts_with(PREFIX)}
fn check_endpoint(k:&ObjectKey)->Result<()>{
    knowledge::check_key(k)?;
    if is_association(k){return Err(AssociationError::Invalid("association endpoint"));}
    Ok(())
}
fn check_label(label:&str)->Result<()>{
    if label.trim().is_empty()||label.len()>MAX_LABEL||label.chars().any(char::is_control){
        return Err(AssociationError::Invalid("association label"));
    }
    Ok(())
}
fn key_for(bytes:&[u8])->ObjectKey{
    let mut name=String::from(PREFIX);
    for b in VersionStore::payload_digest(bytes){write!(&mut name,"{b:02x}").expect("String write");}
    ObjectKey::new(ObjectKind::Relation,name)
}
fn write_revision(out:&mut Vec<u8>,r:&Revision)->Result<()>{
    check_endpoint(&r.key)?;
    out.push(reason::key_tag(r.key.kind));
    out.extend_from_slice(&(r.key.name.len() as u32).to_le_bytes());
    out.extend_from_slice(r.key.name.as_bytes());out.extend_from_slice(&r.digest);
    Ok(())
}
fn take<'a>(input:&mut &'a [u8],n:usize)->Result<&'a [u8]>{
    if n>input.len(){return Err(AssociationError::Invalid("truncated association"));}
    let (a,b)=input.split_at(n);*input=b;Ok(a)
}
fn number(input:&mut &[u8])->Result<usize>{Ok(u32::from_le_bytes(take(input,4)?.try_into().unwrap()) as usize)}
fn string(input:&mut &[u8],max:usize)->Result<String>{
    let n=number(input)?;
    if n>max{return Err(AssociationError::Limit("association string"));}
    Ok(std::str::from_utf8(take(input,n)?).map_err(|_|AssociationError::Invalid("association UTF-8"))?.to_owned())
}
fn read_revision(input:&mut &[u8])->Result<Revision>{
    let kind=reason::key_kind(take(input,1)?[0]).map_err(|_|AssociationError::Invalid("association kind"))?;
    let key=ObjectKey::new(kind,string(input,64*1024)?);
    check_endpoint(&key)?;
    Ok(Revision{key,digest:take(input,32)?.try_into().unwrap()})
}
impl Association{
    fn encode(&self)->Result<Vec<u8>>{
        check_label(&self.label)?;
        if self.source.key==self.target.key{return Err(AssociationError::Invalid("self association"));}
        let mut bytes=MAGIC.to_vec();
        bytes.extend_from_slice(&(self.label.len() as u32).to_le_bytes());
        bytes.extend_from_slice(self.label.as_bytes());
        write_revision(&mut bytes,&self.source)?;write_revision(&mut bytes,&self.target)?;
        if bytes.len()>MAX_RECORD{return Err(AssociationError::Limit("association record"));}
        Ok(bytes)
    }
    pub(super) fn decode(mut bytes:&[u8])->Result<Self>{
        if bytes.len()>MAX_RECORD{return Err(AssociationError::Limit("association record"));}
        if take(&mut bytes,8)?!=MAGIC{return Err(AssociationError::Invalid("association version"));}
        let label=string(&mut bytes,MAX_LABEL)?;
        check_label(&label)?;
        let source=read_revision(&mut bytes)?;let target=read_revision(&mut bytes)?;
        if !bytes.is_empty()||source.key==target.key{return Err(AssociationError::Invalid("association shape"));}
        Ok(Self{source,target,label})
    }
    pub fn key(&self)->Result<ObjectKey>{Ok(key_for(&self.encode()?))}
    pub(super) fn edge(&self,key:&ObjectKey,bytes:&[u8])->Result<Edit>{
        Ok(Derivation{target:Revision::from_payload(key.clone(),bytes)?,
            premises:vec![self.source.clone(),self.target.clone()]}.into_edit()?)
    }
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct AssociationWriteReceipt{
    pub commit:CommitId,
    pub relation:Revision,
    pub created:bool,
}
fn check_revision(store:&VersionStore,at:CommitId,r:&Revision,audit:&KnowledgeAudit)->Result<()>{
    check_endpoint(&r.key)?;
    let state=audit.states.get(&r.key).copied().unwrap_or(ReviewState::Missing);
    if !matches!(state,ReviewState::Current|ReviewState::Untracked){
        return Err(AssociationError::ReviewRequired(r.key.clone(),state));
    }
    if store.revision(at,&r.key)?!=*r{return Err(AssociationError::StaleRevision(r.key.clone()));}
    Ok(())
}

#[derive(Clone,Debug,Eq,PartialEq)]
struct Neighbor{key:ObjectKey,relation:Revision,label:String,forward:bool}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct AssociationIndexStats{
    pub records:usize,
    pub active:usize,
    pub inactive:usize,
    pub record_bytes:usize,
}
#[derive(Debug)]
pub struct AssociationIndex{
    at:CommitId,
    snapshot:Arc<Snapshot>,
    adjacency:BTreeMap<ObjectKey,Vec<Neighbor>>,
    states:BTreeMap<ObjectKey,ReviewState>,
    stats:AssociationIndexStats,
    limits:AssociationLimits,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct AssociationHit{
    pub revision:Revision,
    pub distance:usize,
    pub parent:ObjectKey,
    pub relation:Revision,
    pub label:String,
    /// true: source -> target, false: target -> source.
    pub forward:bool,
}
#[derive(Debug)]
pub struct AssociationRecall{
    pub at:CommitId,
    pub seed:Revision,
    pub hits:Vec<AssociationHit>,
    pub edge_visits:usize,
}
impl AssociationIndex{
    pub fn at(&self)->CommitId{self.at}
    pub fn stats(&self)->AssociationIndexStats{self.stats}
    /// Bounded deterministic breadth-first retrieval. A parent is either
    /// the seed or an earlier hit. A path is a retrieval witness, not proof.
    pub fn recall(&self,store:&VersionStore,seed:&ObjectKey,direction:AssociationDirection,
        label:Option<&str>,depth:usize,limit:usize)->Result<AssociationRecall>{
        if !Arc::ptr_eq(&self.snapshot,&store.get_commit(self.at)?.snapshot){
            return Err(AssociationError::ForeignSnapshot);
        }
        check_endpoint(seed)?;
        if let Some(label)=label{check_label(label)?;}
        if depth>self.limits.max_depth||limit>=self.limits.max_visited{
            return Err(AssociationError::Limit("association recall"));
        }
        let state=self.states.get(seed).copied().unwrap_or(ReviewState::Missing);
        if !matches!(state,ReviewState::Current|ReviewState::Untracked){
            return Err(AssociationError::ReviewRequired(seed.clone(),state));
        }
        let seed_revision=store.revision(self.at,seed)?;
        let mut result=AssociationRecall{at:self.at,seed:seed_revision,hits:Vec::new(),edge_visits:0};
        if limit==0||depth==0{return Ok(result);}
        let mut seen=BTreeSet::from([seed.clone()]);
        let mut queue=VecDeque::from([(seed.clone(),0usize)]);
        while let Some((parent,distance))=queue.pop_front(){
            if distance>=depth{continue;}
            for edge in self.adjacency.get(&parent).into_iter().flatten(){
                charge(&mut result.edge_visits,1,self.limits.max_edge_visits,"association edge visits")?;
                if matches!(direction,AssociationDirection::Outgoing)&&!edge.forward||
                    matches!(direction,AssociationDirection::Incoming)&&edge.forward||
                    label.is_some_and(|label|label!=edge.label.as_str())||
                    seen.contains(&edge.key){continue;}
                let revision=store.revision(self.at,&edge.key)?;
                seen.insert(edge.key.clone());
                result.hits.push(AssociationHit{revision,distance:distance+1,parent:parent.clone(),
                    relation:edge.relation.clone(),label:edge.label.clone(),forward:edge.forward});
                if result.hits.len()==limit{return Ok(result);}
                queue.push_back((edge.key.clone(),distance+1));
            }
        }
        Ok(result)
    }
}
impl VersionStore{
    /// Store the relation and its exact endpoint pins in one commit.
    /// No implicit overwrite or retargeting of an existing relation.
    pub fn write_association(&mut self,branch:&str,expected:CommitId,association:&Association,
        limits:AssociationLimits)->Result<AssociationWriteReceipt>{
        self.check_head(branch,expected)?;
        let bytes=association.encode()?;
        let key=key_for(&bytes);
        let edge=association.edge(&key,&bytes)?;
        let Edit::Put(meta,edge_bytes)=&edge else{unreachable!()};
        if bytes.len().saturating_add(edge_bytes.len())>limits.max_record_bytes||limits.max_records==0{
            return Err(AssociationError::Limit("association write bytes or records"));
        }
        let audit=self.audit_knowledge(expected,limits.knowledge)?;
        check_revision(self,expected,&association.source,&audit)?;
        check_revision(self,expected,&association.target,&audit)?;
        let relation=Revision::from_payload(key.clone(),&bytes)?;
        let existing=self.get(expected,&key)?;
        if existing.is_some()||self.get(expected,meta)?.is_some()||audit.states.contains_key(&key){
            if existing!=Some(bytes.as_slice())||self.get(expected,meta)?!=Some(edge_bytes.as_slice()){
                return Err(AssociationError::Invalid("association identity conflict"));
            }
            let state=audit.states.get(&key).copied().unwrap_or(ReviewState::Missing);
            if state!=ReviewState::Current{return Err(AssociationError::ReviewRequired(key,state));}
            return Ok(AssociationWriteReceipt{commit:expected,relation,created:false});
        }
        let commit=self.commit(branch,expected,vec![Edit::Put(key,bytes),edge],"associate knowledge")?;
        Ok(AssociationWriteReceipt{commit,relation,created:true})
    }

    /// Build a detached, immutable index. Invalid/stale relations never
    /// become traversal edges. The existing knowledge audit is authoritative.
    pub fn association_index(&self,at:CommitId,limits:AssociationLimits)->Result<AssociationIndex>{
        let snapshot=Arc::clone(&self.get_commit(at)?.snapshot);
        let audit=self.audit_knowledge(at,limits.knowledge)?;
        let mut adjacency=BTreeMap::<ObjectKey,Vec<Neighbor>>::new();
        let mut stats=AssociationIndexStats::default();
        for (key,id) in snapshot.iter().filter(|(k,_)|is_association(k)){
            charge(&mut stats.records,1,limits.max_records,"association records")?;
            let bytes=self.content(*id).expect("snapshot content");
            charge(&mut stats.record_bytes,bytes.len(),limits.max_record_bytes,"association record bytes")?;
            let a=Association::decode(bytes)?;
            if key_for(bytes)!=*key{return Err(AssociationError::Invalid("association identity mismatch"));}
            let edge=a.edge(key,bytes)?;
            let Edit::Put(meta,edge_bytes)=edge else{unreachable!()};
            if self.get(at,&meta)?!=Some(edge_bytes.as_slice()){
                return Err(AssociationError::Invalid("association provenance mismatch"));
            }
            if audit.states.get(key)!=Some(&ReviewState::Current){stats.inactive+=1;continue;}
            check_revision(self,at,&a.source,&audit)?;
            check_revision(self,at,&a.target,&audit)?;
            let relation=Revision::from_payload(key.clone(),bytes)?;
            adjacency.entry(a.source.key.clone()).or_default().push(Neighbor{
                key:a.target.key.clone(),relation:relation.clone(),label:a.label.clone(),forward:true});
            adjacency.entry(a.target.key).or_default().push(Neighbor{
                key:a.source.key,relation,label:a.label,forward:false});
            stats.active+=1;
        }
        for edges in adjacency.values_mut(){
            edges.sort_unstable_by(|a,b|a.key.cmp(&b.key).then_with(||a.relation.key.cmp(&b.relation.key)));
        }
        Ok(AssociationIndex{at,snapshot,adjacency,states:audit.states,stats,limits})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::Fact,s)}
    fn link(s:&mut VersionStore,at:CommitId,a:&str,b:&str,label:&str)->AssociationWriteReceipt{
        let association=Association{source:s.revision(at,&k(a)).unwrap(),
            target:s.revision(at,&k(b)).unwrap(),label:label.into()};
        s.write_association("main",at,&association,AssociationLimits::default()).unwrap()
    }
    #[test]
    fn directed_paths_and_historical_invalidation(){
        let mut s=VersionStore::new();let l=AssociationLimits::default();
        let at=s.commit("main",s.genesis(),["a","b","c","d"].into_iter()
            .map(|x|Edit::Put(k(x),x.as_bytes().to_vec())).collect(),"facts").unwrap();
        let b=link(&mut s,at,"a","b","supports").commit;
        let c=link(&mut s,b,"b","c","supports").commit;
        let d=link(&mut s,c,"a","d","related").commit;
        let ix=s.association_index(d,l).unwrap();
        let hits=ix.recall(&s,&k("a"),AssociationDirection::Outgoing,Some("supports"),3,10).unwrap().hits;
        assert_eq!(hits.iter().map(|h|(h.revision.key.clone(),h.distance)).collect::<Vec<_>>(),vec![(k("b"),1),(k("c"),2)]);
        assert_eq!(hits[1].parent,k("b"));
        assert!(ix.recall(&s,&k("c"),AssociationDirection::Outgoing,None,3,10).unwrap().hits.is_empty());
        assert_eq!(ix.recall(&s,&k("c"),AssociationDirection::Incoming,None,3,10).unwrap().hits.len(),2);
        let e=s.commit("main",d,vec![Edit::Put(k("b"),b"new".to_vec())],"change").unwrap();
        let current=s.association_index(e,l).unwrap();
        assert_eq!(current.stats().inactive,2);
        assert!(current.recall(&s,&k("a"),AssociationDirection::Both,Some("supports"),3,10).unwrap().hits.is_empty());
        assert_eq!(ix.recall(&s,&k("a"),AssociationDirection::Outgoing,Some("supports"),3,10).unwrap().hits.len(),2);
        let reopened=VersionStore::from_archive(&s.to_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert!(matches!(ix.recall(&reopened,&k("a"),AssociationDirection::Both,None,3,10),Err(AssociationError::ForeignSnapshot)));
        assert_eq!(reopened.association_index(d,l).unwrap().stats(),ix.stats());
    }
    #[test]
    fn exact_identity_and_work_limits(){
        let mut s=VersionStore::new();let l=AssociationLimits::default();
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("a"),vec![1]),Edit::Put(k("b"),vec![2])],"facts").unwrap();
        let b=link(&mut s,a,"a","b","related");
        let again=link(&mut s,b.commit,"a","b","related");
        assert!(!again.created);assert_eq!(again.commit,b.commit);assert_eq!(again.relation,b.relation);
        let index=s.association_index(b.commit,AssociationLimits{max_edge_visits:0,..l}).unwrap();
        assert!(matches!(index.recall(&s,&k("a"),AssociationDirection::Both,None,1,1),Err(AssociationError::Limit(_))));
        assert_eq!(s.head("main").unwrap(),b.commit);
    }
}
