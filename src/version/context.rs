//! Exact context selection and content-addressed transfer for knowledge consumers.
//! Explicit roots and declared edges only. No relevance inference, proof
//! verification, access control, network transport or token-count claim.
use super::*;
use super::knowledge::{self, Record};
use std::collections::VecDeque;
use sha2::{Digest,Sha256};
mod planner;
pub use planner::{ContextCandidate, ContextPlanLimits, ContextPlanError, ContextOmission,
    ContextDecision, ContextPlanStats, ContextPlan, Criticality, CognitiveCandidate, CognitiveLimits,
    CognitiveDisposition, CognitiveReceipt, CognitivePlan, CognitiveError};

#[derive(Clone, Copy, Debug)]
pub struct ContextLimits {
    pub max_objects: usize,
    pub max_edges: usize,
    pub max_key_bytes: usize,
    pub max_logical_payload_bytes: usize,
    pub max_transfer_bytes: usize,
    pub max_inventory: usize,
    pub knowledge: KnowledgeLimits,
}
impl Default for ContextLimits {
    fn default() -> Self {
        Self { max_objects:4096, max_edges:32768, max_key_bytes:8*1024*1024,
            max_logical_payload_bytes:32*1024*1024, max_transfer_bytes:8*1024*1024,
            max_inventory:65536, knowledge:KnowledgeLimits::default() }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContextPolicy {
    Diagnostic,
    /// Untracked is permitted but never means verified.
    CurrentOnly,
}
#[derive(Debug)]
pub enum ContextError {
    Version(VersionError),
    Knowledge(KnowledgeError),
    Limit(&'static str),
    ReviewRequired(ObjectKey,ReviewState),
    MissingPayload(VersionDigest),
    DigestMismatch(VersionDigest),
    HashCollision(VersionDigest),
    StaleManifest { expected:VersionDigest, actual:VersionDigest },
    InvalidPatch,
}
impl From<VersionError> for ContextError {
    fn from(e:VersionError)->Self { Self::Version(e) }
}
impl From<KnowledgeError> for ContextError {
    fn from(e:KnowledgeError)->Self { Self::Knowledge(e) }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContextEntry {
    pub state: ReviewState,
    pub digest: Option<VersionDigest>,
    pub derivation: Option<Derivation>,
    pub refutation: Option<Refutation>,
}

/// CommitId is local to the originating store, not a global event identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContextManifest {
    commit: CommitId,
    roots: BTreeSet<ObjectKey>,
    entries: BTreeMap<ObjectKey,ContextEntry>,
}
impl ContextManifest {
    pub fn commit(&self)->CommitId { self.commit }
    pub fn roots(&self)->&BTreeSet<ObjectKey> { &self.roots }
    pub fn entries(&self)->&BTreeMap<ObjectKey,ContextEntry> { &self.entries }

    /// Deterministic session-state digest, including local commit identity.
    /// This is a stale-update guard, not a proof of membership in a global
    /// commit or an authenticated signature.
    pub fn fingerprint(&self)->VersionDigest {
        let mut h=Sha256::new();
        h.update(b"RustedDuck/MVC/context/v1\0");
        h.update((self.commit.0 as u64).to_le_bytes());
        h.update((self.roots.len() as u64).to_le_bytes());
        for key in &self.roots { hash_key(&mut h,key); }
        h.update((self.entries.len() as u64).to_le_bytes());
        for (key,entry) in &self.entries {
            hash_key(&mut h,key);
            h.update([match entry.state {
                ReviewState::Untracked=>0,ReviewState::Current=>1,
                ReviewState::NeedsReview=>2,ReviewState::DeclaredRefuted=>3,ReviewState::Missing=>4,
            }]);
            match entry.digest {
                Some(d)=>{h.update([1]);h.update(d);}
                None=>h.update([0]),
            }
            match &entry.derivation {
                Some(d)=>{
                    h.update([1]);hash_revision(&mut h,&d.target);
                    h.update((d.premises.len() as u64).to_le_bytes());
                    for p in &d.premises {hash_revision(&mut h,p);}
                }
                None=>h.update([0]),
            }
            match &entry.refutation {
                Some(r)=>{h.update([1]);hash_revision(&mut h,&r.target);hash_revision(&mut h,&r.evidence);}
                None=>h.update([0]),
            }
        }
        h.finalize().into()
    }
    /// Compare complete scoped manifests, including metadata and state changes
    /// without content changes. Caller selects the intended session/scope.
    pub fn delta(&self,next:&Self)->ContextDelta {
        let changed=next.entries.iter().filter(|(k,v)|self.entries.get(*k)!=Some(*v))
            .map(|(k,v)|(k.clone(),v.clone())).collect();
        let removed=self.entries.keys().filter(|k|!next.entries.contains_key(*k)).cloned().collect();
        ContextDelta {changed,removed,roots_changed:self.roots!=next.roots}
    }
}
#[derive(Debug, Eq, PartialEq)]
pub struct ContextDelta {
    pub changed:BTreeMap<ObjectKey,ContextEntry>,
    pub removed:BTreeSet<ObjectKey>,
    pub roots_changed:bool,
}
#[derive(Debug)]
pub struct ContextPackage {
    manifest:ContextManifest,
    payloads:BTreeMap<VersionDigest,Arc<[u8]>>,
    logical_bytes:usize,
    transfer_bytes:usize,
}
impl ContextPackage {
    pub fn manifest(&self)->&ContextManifest { &self.manifest }
    pub fn payloads(&self)->&BTreeMap<VersionDigest,Arc<[u8]>> { &self.payloads }
    /// Distinct payload bytes before inventory filtering.
    pub fn logical_payload_bytes(&self)->usize { self.logical_bytes }
    /// Distinct payload bytes sent, excluding manifest and wire framing.
    pub fn transfer_payload_bytes(&self)->usize { self.transfer_bytes }
}

fn hash_key(h:&mut Sha256,key:&ObjectKey){
    h.update([match key.kind {
        ObjectKind::Fact=>0,ObjectKind::Rule=>1,ObjectKind::Theorem=>2,
        ObjectKind::Proof=>3,ObjectKind::Witness=>4,ObjectKind::Constraint=>5,
        ObjectKind::Procedure=>6,ObjectKind::State=>7,ObjectKind::Obligation=>8,
        ObjectKind::Source=>9,ObjectKind::Relation=>10,
    }]);
    h.update((key.name.len() as u64).to_le_bytes());
    h.update(key.name.as_bytes());
}
fn hash_revision(h:&mut Sha256,r:&Revision){
    hash_key(h,&r.key); h.update(r.digest);
}

fn charge(total:&mut usize,n:usize,limit:usize,label:&'static str)->Result<(),ContextError>{
    let next=total.checked_add(n).ok_or(ContextError::Limit(label))?;
    if next>limit {return Err(ContextError::Limit(label));}
    *total=next; Ok(())
}
fn enqueue(key:&ObjectKey,seen:&mut BTreeSet<ObjectKey>,queue:&mut VecDeque<ObjectKey>,
    bytes:&mut usize,limits:ContextLimits)->Result<(),ContextError>{
    knowledge::check_key(key)?;
    if !seen.contains(key){
        if seen.len()>=limits.max_objects {return Err(ContextError::Limit("context objects"));}
        charge(bytes,key.name.len(),limits.max_key_bytes,"context key bytes")?;
        seen.insert(key.clone()); queue.push_back(key.clone());
    } Ok(())
}

impl VersionStore {
    /// Complete upstream dependency closure of explicit roots, including
    /// counterevidence. Limits fail explicitly rather than truncate premises.
    /// The full historical knowledge audit supplies conservative review states.
    pub fn recall_context(&self,at:CommitId,roots:&[ObjectKey],
        known:&BTreeSet<VersionDigest>,policy:ContextPolicy,limits:ContextLimits)
        ->Result<ContextPackage,ContextError>{
        if roots.len()>limits.max_objects {return Err(ContextError::Limit("roots"));}
        if known.len()>limits.max_inventory {return Err(ContextError::Limit("inventory"));}
        let snapshot=self.get_commit(at)?.snapshot();
        let audit=self.audit_knowledge(at,limits.knowledge)?;
        let mut seen=BTreeSet::new();
        let mut queue=VecDeque::new();
        let mut key_bytes=0usize;
        let mut edges=0usize;
        let mut entries=BTreeMap::new();
        let mut payloads=BTreeMap::new();
        let mut hashed=BTreeMap::<ContentId,VersionDigest>::new();
        let mut distinct=BTreeMap::<VersionDigest,ContentId>::new();
        let mut logical_bytes=0usize;
        let mut transfer_bytes=0usize;
        for root in roots {enqueue(root,&mut seen,&mut queue,&mut key_bytes,limits)?;}
        let root_set=seen.clone();
        while let Some(key)=queue.pop_front(){
            let state=audit.states.get(&key).copied().unwrap_or(ReviewState::Missing);
            if policy==ContextPolicy::CurrentOnly &&
                !matches!(state,ReviewState::Current|ReviewState::Untracked){
                return Err(ContextError::ReviewRequired(key,state));
            }
            let digest=if let Some(&id)=snapshot.get(&key){
                let digest=if let Some(d)=hashed.get(&id){*d}else{
                    let bytes=&self.content[id.0];
                    charge(&mut logical_bytes,bytes.len(),limits.max_logical_payload_bytes,
                        "logical payload bytes")?;
                    let digest=self.content_digest(id).expect("snapshot content reference");
                    if let Some(old)=distinct.insert(digest,id){
                        if old!=id{return Err(ContextError::HashCollision(digest));}
                    }
                    hashed.insert(id,digest);
                    if !known.contains(&digest){
                        charge(&mut transfer_bytes,bytes.len(),limits.max_transfer_bytes,"transfer bytes")?;
                        payloads.insert(digest,Arc::clone(bytes));
                    }
                    digest
                }; Some(digest)
            }else{None};
            let mut derivation=None;
            let mut refutation=None;
            for mode in [0,1]{
                let mkey=knowledge::metadata_key(mode,&key);
                let Some(&id)=snapshot.get(&mkey) else {continue;};
                let bytes=self.content(id).expect("snapshot content reference");
                charge(&mut key_bytes,bytes.len(),limits.max_key_bytes,"context key bytes")?;
                match knowledge::decode(&mkey,bytes)?{
                    Record::Derivation(d)=>{
                        charge(&mut edges,d.premises.len(),limits.max_edges,"context edges")?;
                        for premise in &d.premises{
                            enqueue(&premise.key,&mut seen,&mut queue,&mut key_bytes,limits)?;
                        }
                        derivation=Some(d);
                    }
                    Record::Refutation(r)=>{
                        charge(&mut edges,1,limits.max_edges,"context edges")?;
                        enqueue(&r.evidence.key,&mut seen,&mut queue,&mut key_bytes,limits)?;
                        refutation=Some(r);
                    }
                }
            }
            entries.insert(key,ContextEntry{state,digest,derivation,refutation});
        }
        Ok(ContextPackage{manifest:ContextManifest{commit:at,roots:root_set,entries},
            payloads,logical_bytes,transfer_bytes})
    }
}

/// Receiver cache. Verify supplied bytes and all inventory references before
/// publishing; no eviction, persistence, authentication or network protocol.
#[derive(Debug,Default)]
pub struct ContextCache {
    contents:BTreeMap<VersionDigest,Arc<[u8]>>,
    bytes:usize,
}
impl ContextCache {
    pub fn inventory(&self)->BTreeSet<VersionDigest>{self.contents.keys().copied().collect()}
    pub fn payload(&self,digest:&VersionDigest)->Option<&[u8]>{
        self.contents.get(digest).map(|p|p.as_ref())
    }
    pub fn bytes(&self)->usize{self.bytes}
    pub fn retain_manifest(&mut self,manifest:&ContextManifest){
        let needed:BTreeSet<_>=manifest.entries.values().filter_map(|e|e.digest).collect();
        self.contents.retain(|d,_|needed.contains(d));
        self.bytes=self.contents.values().map(|p|p.len()).sum();
    }
    pub fn apply(&mut self,package:&ContextPackage,max_bytes:usize,max_objects:usize)
        ->Result<(),ContextError>{
        let mut bytes=self.bytes;
        let mut count=self.contents.len();
        if bytes>max_bytes||count>max_objects{return Err(ContextError::Limit("cache size"));}
        for (digest,payload) in &package.payloads{
            if VersionStore::payload_digest(payload.as_ref())!=*digest{
                return Err(ContextError::DigestMismatch(*digest));
            }
            if let Some(old)=self.contents.get(digest){
                if old.as_ref()!=payload.as_ref(){return Err(ContextError::HashCollision(*digest));}
            }else{
                charge(&mut bytes,payload.len(),max_bytes,"cache bytes")?;
                charge(&mut count,1,max_objects,"cache objects")?;
            }
        }
        for digest in package.manifest.entries.values().filter_map(|e|e.digest){
            if !package.payloads.contains_key(&digest)&&!self.contents.contains_key(&digest){
                return Err(ContextError::MissingPayload(digest));
            }
        }
        for (digest,payload) in &package.payloads{
            self.contents.entry(*digest).or_insert_with(||Arc::clone(payload));
        }
        self.bytes=bytes; Ok(())
    }
}

/// Incremental logical transfer: changed manifest entries, removed keys,
/// target roots and only the payloads selected by the sender's inventory.
/// This is an in-process representation, not a serialized wire format.
#[derive(Debug)]
pub struct ContextPatch {
    base:VersionDigest,
    target:VersionDigest,
    commit:CommitId,
    roots:BTreeSet<ObjectKey>,
    delta:ContextDelta,
    payloads:BTreeMap<VersionDigest,Arc<[u8]>>,
    logical_bytes:usize,
    transfer_bytes:usize,
}
impl ContextPatch {
    pub fn between(base:&ContextManifest,next:ContextPackage)->Self {
        let target=next.manifest.fingerprint();
        let delta=base.delta(&next.manifest);
        Self {base:base.fingerprint(),target,commit:next.manifest.commit,
            roots:next.manifest.roots,delta,payloads:next.payloads,
            logical_bytes:next.logical_bytes,transfer_bytes:next.transfer_bytes}
    }
    pub fn base(&self)->VersionDigest{self.base}
    pub fn target(&self)->VersionDigest{self.target}
    pub fn delta(&self)->&ContextDelta{&self.delta}
    pub fn transfer_payload_bytes(&self)->usize{self.transfer_bytes}
}

/// A single consumer context with compare-and-set patch application.
/// Full replacement is explicit; patches must match the current manifest.
#[derive(Debug)]
pub struct ContextSession {
    manifest:ContextManifest,
    cache:ContextCache,
}
impl ContextSession {
    pub fn open(package:ContextPackage,max_bytes:usize,max_objects:usize)
        ->Result<Self,ContextError>{
        if package.manifest.entries.len()>max_objects{return Err(ContextError::Limit("manifest objects"));}
        let mut cache=ContextCache::default();
        cache.apply(&package,max_bytes,max_objects)?;
        Ok(Self{manifest:package.manifest,cache})
    }
    pub fn manifest(&self)->&ContextManifest{&self.manifest}
    pub fn cache(&self)->&ContextCache{&self.cache}
    pub fn prune_cache(&mut self){self.cache.retain_manifest(&self.manifest);}
    /// Validate the complete candidate and all payload references before
    /// changing either the manifest or cache. No partial patch publication.
    pub fn apply_patch(&mut self,patch:ContextPatch,max_bytes:usize,max_objects:usize)
        ->Result<(),ContextError>{
        let actual=self.manifest.fingerprint();
        if patch.base!=actual{
            return Err(ContextError::StaleManifest{expected:patch.base,actual});
        }
        let mut entries=self.manifest.entries.clone();
        if patch.delta.roots_changed!=(self.manifest.roots!=patch.roots){
            return Err(ContextError::InvalidPatch);
        }
        for key in &patch.delta.removed{
            if patch.delta.changed.contains_key(key)||entries.remove(key).is_none(){
                return Err(ContextError::InvalidPatch);
            }
        }
        for (key,entry) in patch.delta.changed{
            if entries.get(&key)==Some(&entry){return Err(ContextError::InvalidPatch);}
            entries.insert(key,entry);
        }
        let manifest=ContextManifest{commit:patch.commit,roots:patch.roots,entries};
        if manifest.fingerprint()!=patch.target{return Err(ContextError::InvalidPatch);}
        // Bound manifest entry count as well as payload-cache entry count.
        if manifest.entries.len()>max_objects{return Err(ContextError::Limit("manifest objects"));}
        let package=ContextPackage{manifest,payloads:patch.payloads,
            logical_bytes:patch.logical_bytes,transfer_bytes:patch.transfer_bytes};
        self.cache.apply(&package,max_bytes,max_objects)?;
        self.manifest=package.manifest;
        Ok(())
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn k(name:&str)->ObjectKey{ObjectKey::new(ObjectKind::Theorem,name)}
    fn put(name:&str,b:&[u8])->Edit{Edit::Put(k(name),b.to_vec())}
    fn fixture()->(VersionStore,CommitId){
        let mut s=VersionStore::new();
        let root=s.genesis();
        let a=s.commit("main",root,vec![put("a",b"same"),put("b",b"same"),
            put("c",b"result"),put("outside",b"unrelated")],"base").unwrap();
        let d1=s.derivation_edit(a,&k("b"),&[k("a")]).unwrap();
        let d2=s.derivation_edit(a,&k("c"),&[k("a"),k("b")]).unwrap();
        let b=s.commit("main",a,vec![d1,d2],"chain").unwrap();(s,b)
    }
    #[test]
    fn exact_scope_and_payload_deduplication(){
        let(s,b)=fixture();
        let p=s.recall_context(b,&[k("c"),k("c")],&BTreeSet::new(),
            ContextPolicy::CurrentOnly,ContextLimits::default()).unwrap();
        assert_eq!(p.manifest.entries.len(),3);
        assert_eq!(p.manifest.roots,BTreeSet::from([k("c")]));
        assert!(!p.manifest.entries.contains_key(&k("outside")));
        assert_eq!(p.payloads.len(),2);
        assert_eq!(p.logical_payload_bytes(),10);
        assert_eq!(p.transfer_payload_bytes(),10);
        assert_eq!(p.manifest.entries[&k("c")].derivation.as_ref().unwrap().premises.len(),2);
    }
    #[test]
    fn cache_inventory_omits_only_existing_content(){
        let(s,b)=fixture();
        let mut cache=ContextCache::default();
        let p=s.recall_context(b,&[k("c")],&cache.inventory(),ContextPolicy::CurrentOnly,
            ContextLimits::default()).unwrap();
        cache.apply(&p,100,10).unwrap();
        let next=s.recall_context(b,&[k("c")],&cache.inventory(),ContextPolicy::CurrentOnly,
            ContextLimits::default()).unwrap();
        assert_eq!(next.transfer_payload_bytes(),0);
        cache.apply(&next,100,10).unwrap();
        let mut empty=ContextCache::default();
        assert!(matches!(empty.apply(&next,100,10),Err(ContextError::MissingPayload(_))));
        assert_eq!(empty.bytes(),0);
    }
    #[test]
    fn changed_state_without_repeating_payload(){
        let(mut s,b)=fixture();
        let p=s.recall_context(b,&[k("c")],&BTreeSet::new(),ContextPolicy::CurrentOnly,
            ContextLimits::default()).unwrap();
        let mut cache=ContextCache::default(); cache.apply(&p,100,10).unwrap();
        let c=s.commit("main",b,vec![put("a",b"new")],"edit").unwrap();
        assert!(matches!(s.recall_context(c,&[k("c")],&cache.inventory(),
            ContextPolicy::CurrentOnly,ContextLimits::default()),Err(ContextError::ReviewRequired(_,_))));
        let next=s.recall_context(c,&[k("c")],&cache.inventory(),ContextPolicy::Diagnostic,
            ContextLimits::default()).unwrap();
        assert_eq!(p.manifest.delta(&next.manifest).changed.len(),3);
        assert_eq!(next.manifest.entries[&k("c")].state,ReviewState::NeedsReview);
        assert_eq!(next.payloads.len(),1);
        assert_eq!(next.transfer_payload_bytes(),3);
        cache.apply(&next,100,10).unwrap();
        let smaller=s.recall_context(c,&[k("a")],&cache.inventory(),ContextPolicy::Diagnostic,
            ContextLimits::default()).unwrap();
        assert_eq!(next.manifest.delta(&smaller.manifest).removed,BTreeSet::from([k("b"),k("c")]));
        cache.retain_manifest(&smaller.manifest); assert_eq!(cache.bytes(),3);
    }
    #[test]
    fn diagnostic_evidence_and_missing_roots(){
        let(mut s,b)=fixture();
        let r=s.refutation_edit(b,&k("c"),&k("outside")).unwrap();
        let c=s.commit("main",b,vec![r],"refutation").unwrap();
        let p=s.recall_context(c,&[k("c"),k("missing")],&BTreeSet::new(),
            ContextPolicy::Diagnostic,ContextLimits::default()).unwrap();
        assert_eq!(p.manifest.entries[&k("missing")].state,ReviewState::Missing);
        assert_eq!(p.manifest.entries[&k("c")].state,ReviewState::DeclaredRefuted);
        assert!(p.manifest.entries.contains_key(&k("outside")));
        assert_eq!(p.manifest.entries.len(),5);
    }
    #[test]
    fn session_patches_are_incremental_and_compare_and_set(){
        let(mut s,b)=fixture();
        let p=s.recall_context(b,&[k("c")],&BTreeSet::new(),ContextPolicy::CurrentOnly,
            ContextLimits::default()).unwrap();
        let mut session=ContextSession::open(p,100,10).unwrap();
        let old=session.manifest().clone();
        let c=s.commit("main",b,vec![put("a",b"new")],"edit").unwrap();
        let next=s.recall_context(c,&[k("c")],&session.cache().inventory(),ContextPolicy::Diagnostic,
            ContextLimits::default()).unwrap();
        let target=next.manifest().clone();
        let patch=ContextPatch::between(&old,next);
        assert_eq!(patch.delta.changed.len(),3);
        assert_eq!(patch.transfer_payload_bytes(),3);
        let duplicate=ContextPatch::between(&old,s.recall_context(c,&[k("c")],
            &session.cache().inventory(),ContextPolicy::Diagnostic,ContextLimits::default()).unwrap());
        session.apply_patch(patch,100,10).unwrap();
        assert_eq!(session.manifest(),&target);
        assert!(matches!(session.apply_patch(duplicate,100,10),Err(ContextError::StaleManifest{..})));
        let smaller=s.recall_context(c,&[k("a")],&session.cache().inventory(),ContextPolicy::Diagnostic,
            ContextLimits::default()).unwrap();
        let patch=ContextPatch::between(session.manifest(),smaller);
        assert_eq!(patch.delta.removed.len(),2);
        assert_eq!(patch.transfer_payload_bytes(),0);
        session.apply_patch(patch,100,10).unwrap();
        session.prune_cache();
        assert_eq!(session.cache().bytes(),3);
    }
    #[test]
    fn bad_patch_never_advances_session(){
        let(mut s,b)=fixture();
        let p=s.recall_context(b,&[k("c")],&BTreeSet::new(),ContextPolicy::CurrentOnly,
            ContextLimits::default()).unwrap();
        let mut session=ContextSession::open(p,100,10).unwrap();
        let old=session.manifest().clone();
        let c=s.commit("main",b,vec![put("a",b"new")],"edit").unwrap();
        let next=s.recall_context(c,&[k("c")],&session.cache().inventory(),ContextPolicy::Diagnostic,
            ContextLimits::default()).unwrap();
        let mut patch=ContextPatch::between(&old,next);
        patch.target[0]^=1;
        assert!(matches!(session.apply_patch(patch,100,10),Err(ContextError::InvalidPatch)));
        assert_eq!(session.manifest(),&old);
        assert_eq!(session.cache().bytes(),10);
        let next=s.recall_context(c,&[k("c")],&session.cache().inventory(),ContextPolicy::Diagnostic,
            ContextLimits::default()).unwrap();
        let mut patch=ContextPatch::between(&old,next);
        patch.payloads.clear();
        assert!(matches!(session.apply_patch(patch,100,10),Err(ContextError::MissingPayload(_))));
        assert_eq!(session.manifest(),&old);
        assert_eq!(session.cache().bytes(),10);
    }

    #[test]
    fn budget_rejection_and_cache_atomicity(){
        let(s,b)=fixture();
        for limits in [
            ContextLimits{max_objects:2,..ContextLimits::default()},
            ContextLimits{max_edges:1,..ContextLimits::default()},
            ContextLimits{max_key_bytes:1,..ContextLimits::default()},
            ContextLimits{max_logical_payload_bytes:1,..ContextLimits::default()},
            ContextLimits{max_transfer_bytes:1,..ContextLimits::default()},
        ]{
            assert!(matches!(s.recall_context(b,&[k("c")],&BTreeSet::new(),
                ContextPolicy::Diagnostic,limits),Err(ContextError::Limit(_))));
        }
        let mut p=s.recall_context(b,&[k("c")],&BTreeSet::new(),ContextPolicy::Diagnostic,
            ContextLimits::default()).unwrap();
        let mut cache=ContextCache::default();
        assert!(cache.apply(&p,1,100).is_err()); assert_eq!(cache.bytes(),0);
        let id=*p.payloads.keys().next().unwrap();
        p.payloads.insert(id,Arc::from(&b"bad"[..]));
        assert!(matches!(cache.apply(&p,100,100),Err(ContextError::DigestMismatch(_))));
        assert_eq!(cache.bytes(),0);
    }
}
