//! Database-native work state; inspired by MangoMe's N/O/J/V distinction.
//! Uses the existing version store, provenance graph and durable transaction
//! machinery. No scheduling, model calls, identity provider or tool execution.
//! A verifier is a declared actor, not an authenticated identity. Freshness
//! is not a proof of truth. Raw object writes remain a trusted-caller API.
use super::*;
use sha2::{Digest,Sha256};

const PREFIX:&str="mvc:work:v1:";
const MAGIC:&[u8;8]=b"RDWORK01";
const MAX_ID:usize=1024;
const MAX_PAYLOAD:usize=1024*1024;
const MAX_EVIDENCE:usize=128;

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum WorkSlot{Normative,Observed,Judgment,Verification}
impl WorkSlot{
    pub const ALL:[Self;4]=[Self::Normative,Self::Observed,Self::Judgment,Self::Verification];
    fn name(self)->&'static str{match self{
        Self::Normative=>"n",Self::Observed=>"o",Self::Judgment=>"j",Self::Verification=>"v",
    }}
    fn prerequisites(self)->&'static [Self]{match self{
        Self::Normative|Self::Observed=>&[],
        Self::Judgment=>&[Self::Normative,Self::Observed],
        Self::Verification=>&[Self::Normative,Self::Observed,Self::Judgment],
    }}
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct WorkIdentity(String);
impl WorkIdentity{
    pub fn new(id:impl Into<String>)->Result<Self,WorkStateError>{
        let id=id.into();
        if id.trim().is_empty()||id.len()>MAX_ID||id.chars().any(char::is_control){
            return Err(WorkStateError::Invalid("work identity"));
        }
        Ok(Self(id))
    }
    pub fn as_str(&self)->&str{&self.0}
    pub fn key(&self,slot:WorkSlot)->ObjectKey{
        // Length prefix makes arbitrary valid IDs unambiguous.
        ObjectKey::new(ObjectKind::State,format!("{PREFIX}{}:{}:{}",self.0.len(),self.0,slot.name()))
    }
}

#[derive(Debug)]
pub enum WorkStateError{
    Invalid(&'static str),
    Version(VersionError),
    Knowledge(KnowledgeError),
    Missing(ObjectKey),
    Stale(ObjectKey),
    ReviewRequired(ObjectKey,ReviewState),
    #[cfg(unix)] Durable(DurableVersionError),
}
impl From<VersionError> for WorkStateError{fn from(e:VersionError)->Self{Self::Version(e)}}
impl From<KnowledgeError> for WorkStateError{fn from(e:KnowledgeError)->Self{Self::Knowledge(e)}}
#[cfg(unix)]
impl From<DurableVersionError> for WorkStateError{fn from(e:DurableVersionError)->Self{Self::Durable(e)}}
#[cfg(unix)]
impl From<ObjectTxError> for WorkStateError{
    fn from(e:ObjectTxError)->Self{Self::Durable(DurableVersionError::ObjectTx(e))}
}

pub struct WorkStateWrite<'a>{
    pub work:&'a WorkIdentity,
    pub slot:WorkSlot,
    pub actor:&'a str,
    pub value:&'a [u8],
    /// Explicit source/evidence revisions; they must match the base snapshot.
    pub evidence:&'a [Revision],
}

#[derive(Debug)]
pub struct WorkStateEntry<'a>{
    pub slot:WorkSlot,
    pub revision:Revision,
    pub review:ReviewState,
    pub actor:&'a str,
    pub value:&'a [u8],
}
#[derive(Debug)]
pub struct WorkStateView<'a>{
    pub at:CommitId,
    pub entries:Vec<WorkStateEntry<'a>>,
}
impl WorkStateView<'_>{
    /// Feed these roots into the existing context compiler. Its policy
    /// controls whether stale or refuted entries may be transferred.
    pub fn context_roots(&self)->Vec<ObjectKey>{
        self.entries.iter().map(|e|e.revision.key.clone()).collect()
    }
    pub fn entry(&self,slot:WorkSlot)->Option<&WorkStateEntry<'_>>{
        self.entries.iter().find(|e|e.slot==slot)
    }
}

fn kind_tag(k:ObjectKind)->u8{match k{
    ObjectKind::Fact=>0,ObjectKind::Rule=>1,ObjectKind::Theorem=>2,
    ObjectKind::Proof=>3,ObjectKind::Witness=>4,ObjectKind::Constraint=>5,
    ObjectKind::Procedure=>6,ObjectKind::State=>7,ObjectKind::Obligation=>8,
    ObjectKind::Source=>9,ObjectKind::Relation=>10,
}}
fn hash_premises(premises:&BTreeMap<ObjectKey,Revision>)->VersionDigest{
    let mut h=Sha256::new();
    h.update(b"RustedDuck/work/premises/v1\0");
    h.update((premises.len() as u64).to_le_bytes());
    for (key,revision) in premises{
        h.update([kind_tag(key.kind)]);
        h.update((key.name.len() as u64).to_le_bytes());
        h.update(key.name.as_bytes());h.update(revision.digest);
    }
    h.finalize().into()
}
fn decode(bytes:&[u8])->Result<(&str,&[u8]),WorkStateError>{
    if bytes.len()<48||!bytes.starts_with(MAGIC){return Err(WorkStateError::Invalid("state record"));}
    let n=u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
    let m=u32::from_le_bytes(bytes[12..16].try_into().unwrap()) as usize;
    if n==0||n>MAX_ID||m>MAX_PAYLOAD||48+n+m!=bytes.len(){
        return Err(WorkStateError::Invalid("state record length"));
    }
    let actor=std::str::from_utf8(&bytes[48..48+n]).map_err(|_|WorkStateError::Invalid("actor encoding"))?;
    if actor.trim().is_empty()||actor.chars().any(char::is_control){
        return Err(WorkStateError::Invalid("actor"));
    }
    Ok((actor,&bytes[48+n..]))
}
fn encode(w:&WorkStateWrite<'_>,premises:&BTreeMap<ObjectKey,Revision>)->Vec<u8>{
    let mut bytes=Vec::with_capacity(48+w.actor.len()+w.value.len());
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&(w.actor.len() as u32).to_le_bytes());
    bytes.extend_from_slice(&(w.value.len() as u32).to_le_bytes());
    // Changes in evidence identity also change the state revision, even
    // when the declared value and actor remain identical.
    bytes.extend_from_slice(&hash_premises(premises));
    bytes.extend_from_slice(w.actor.as_bytes());bytes.extend_from_slice(w.value);
    bytes
}
fn checked_revision(store:&VersionStore,at:CommitId,key:&ObjectKey,audit:&KnowledgeAudit)
    ->Result<Revision,WorkStateError>{
    let bytes=store.get(at,key)?.ok_or_else(||WorkStateError::Missing(key.clone()))?;
    let state=audit.states.get(key).copied().unwrap_or(ReviewState::Missing);
    if !matches!(state,ReviewState::Current|ReviewState::Untracked){
        return Err(WorkStateError::ReviewRequired(key.clone(),state));
    }
    Ok(Revision::from_payload(key.clone(),bytes)?)
}
impl VersionStore{
    pub fn read_work_state(&self,at:CommitId,work:&WorkIdentity,limits:KnowledgeLimits)
        ->Result<WorkStateView<'_>,WorkStateError>{
        let audit=self.audit_knowledge(at,limits)?;
        let mut entries=Vec::with_capacity(4);
        for slot in WorkSlot::ALL{
            let key=work.key(slot);
            if let Some(bytes)=self.get(at,&key)?{
                let (actor,value)=decode(bytes)?;
                let review=audit.states.get(&key).copied().unwrap_or(ReviewState::Missing);
                let revision=Revision::from_payload(key,bytes)?;
                entries.push(WorkStateEntry{slot,revision,review,actor,value});
            }
        }
        Ok(WorkStateView{at,entries})
    }

    /// Build a value and its provenance hyperedge in the same commit.
    /// No implicit promotion of a judgment to verification.
    pub(super) fn prepare_work_state(&self,at:CommitId,w:WorkStateWrite<'_>,limits:KnowledgeLimits)
        ->Result<Vec<Edit>,WorkStateError>{
        if w.actor.trim().is_empty()||w.actor.len()>MAX_ID||w.actor.chars().any(char::is_control){
            return Err(WorkStateError::Invalid("actor"));
        }
        if w.value.len()>MAX_PAYLOAD||w.evidence.len()>MAX_EVIDENCE{
            return Err(WorkStateError::Invalid("state limits"));
        }
        if matches!(w.slot,WorkSlot::Observed|WorkSlot::Verification)&&w.evidence.is_empty(){
            return Err(WorkStateError::Invalid("evidence required"));
        }
        let audit=self.audit_knowledge(at,limits)?;
        let key=w.work.key(w.slot);
        let mut premises=BTreeMap::new();
        for slot in w.slot.prerequisites(){
            let k=w.work.key(*slot);
            let revision=checked_revision(self,at,&k,&audit)?;
            let bytes=self.get(at,&k)?.ok_or_else(||WorkStateError::Missing(k.clone()))?;
            let (actor,_)=decode(bytes)?;
            if w.slot==WorkSlot::Verification&&*slot==WorkSlot::Judgment&&actor==w.actor{
                return Err(WorkStateError::Invalid("verifier must differ from judgment actor"));
            }
            premises.insert(k,revision);
        }
        for evidence in w.evidence{
            // The four reserved work slots can only enter through the
            // declared prerequisite hierarchy; other knowledge is explicit.
            if evidence.key.kind==ObjectKind::State&&evidence.key.name.starts_with(PREFIX){
                return Err(WorkStateError::Invalid("work slot as external evidence"));
            }
            let actual=checked_revision(self,at,&evidence.key,&audit)?;
            if actual!=*evidence{return Err(WorkStateError::Stale(evidence.key.clone()));}
            if premises.insert(actual.key.clone(),actual).is_some(){
                return Err(WorkStateError::Invalid("duplicate evidence"));
            }
        }
        // Reject indirect cycles before publishing: a new target -> premise
        // edge must not point at any existing downstream dependent.
        let downstream=audit.affected_by([key.clone()]);
        if premises.keys().any(|k|downstream.contains(k)){
            return Err(WorkStateError::Invalid("cyclic provenance"));
        }
        let bytes=encode(&w,&premises);
        let target=Revision::from_payload(key.clone(),&bytes)?;
        let edge=Derivation{target,premises:premises.into_values().collect()}.into_edit()?;
        Ok(vec![Edit::Put(key,bytes),edge])
    }

    pub fn write_work_state(&mut self,branch:&str,expected:CommitId,w:WorkStateWrite<'_>,
        limits:KnowledgeLimits)->Result<CommitId,WorkStateError>{
        self.check_head(branch,expected)?;
        let edits=self.prepare_work_state(expected,w,limits)?;
        Ok(self.commit(branch,expected,edits,"work state")?)
    }
}

#[cfg(unix)]
impl DurableVersionStore{
    /// Same logical state operation, using the existing durable WAL and
    /// optimistic transaction API. No new store or journal is created.
    pub fn write_work_state(&mut self,branch:&str,expected:CommitId,w:WorkStateWrite<'_>,
        knowledge:KnowledgeLimits,view:ReadViewLimits,tx_limits:ObjectTxLimits)
        ->Result<ObjectTxReceipt,WorkStateError>{
        let store=self.store()?;
        store.check_head(branch,expected)?;
        let edits=store.prepare_work_state(expected,w,knowledge)?;
        let mut tx=self.begin_object_transaction(branch,view,tx_limits)?;
        tx.guard_snapshot();
        for edit in edits{match edit{
            Edit::Put(key,value)=>tx.put(key,value)?,
            Edit::Remove(key)=>tx.remove(key)?,
        }}
        Ok(self.commit_object_transaction(tx,"work state",tx_limits)?)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn write(store:&mut VersionStore,work:&WorkIdentity,slot:WorkSlot,actor:&str,value:&[u8],
        evidence:&[Revision])->Result<CommitId,WorkStateError>{
        let at=store.head("main").unwrap();
        store.write_work_state("main",at,WorkStateWrite{work,slot,actor,value,evidence},KnowledgeLimits::default())
    }
    #[test]
    fn state_history_and_transitive_invalidation(){
        let mut s=VersionStore::new();
        let work=WorkIdentity::new("repo:task/1").unwrap();
        let source=ObjectKey::new(ObjectKind::Source,"test-result");
        let at=s.genesis();
        let at=s.commit("main",at,vec![Edit::Put(source.clone(),b"test evidence".to_vec())],"evidence").unwrap();
        let ev=s.revision(at,&source).unwrap();
        assert!(write(&mut s,&work,WorkSlot::Verification,"reviewer",b"pass",&[ev.clone()]).is_err());
        write(&mut s,&work,WorkSlot::Normative,"owner",b"spec v1",&[]).unwrap();
        write(&mut s,&work,WorkSlot::Observed,"worker",b"observed",&[ev.clone()]).unwrap();
        write(&mut s,&work,WorkSlot::Judgment,"worker",b"pass",&[]).unwrap();
        let before=s.head("main").unwrap();
        assert!(write(&mut s,&work,WorkSlot::Verification,"worker",b"pass",&[ev.clone()]).is_err());
        assert_eq!(s.head("main").unwrap(),before);
        let verified=write(&mut s,&work,WorkSlot::Verification,"reviewer",b"pass",&[ev]).unwrap();
        let old=s.read_work_state(verified,&work,KnowledgeLimits::default()).unwrap();
        assert_eq!(old.context_roots().len(),4);
        assert_eq!(old.entry(WorkSlot::Verification).unwrap().review,ReviewState::Current);
        let next=write(&mut s,&work,WorkSlot::Normative,"owner",b"spec v2",&[]).unwrap();
        let view=s.read_work_state(next,&work,KnowledgeLimits::default()).unwrap();
        assert_eq!(view.entry(WorkSlot::Judgment).unwrap().review,ReviewState::NeedsReview);
        assert_eq!(view.entry(WorkSlot::Verification).unwrap().review,ReviewState::NeedsReview);
        assert_eq!(s.read_work_state(verified,&work,KnowledgeLimits::default()).unwrap()
            .entry(WorkSlot::Verification).unwrap().review,ReviewState::Current);
    }
    #[test]
    fn stale_branch_and_evidence_fail_without_publication(){
        let mut s=VersionStore::new();
        let work=WorkIdentity::new("a:b").unwrap();
        let other=WorkIdentity::new("a").unwrap();
        assert_ne!(work.key(WorkSlot::Normative),other.key(WorkSlot::Normative));
        let k=ObjectKey::new(ObjectKind::Source,"source");
        let initial=s.genesis();
        let at=s.commit("main",initial,vec![Edit::Put(k.clone(),vec![1])],"source").unwrap();
        let revision=s.revision(at,&k).unwrap();
        let next=s.commit("main",at,vec![Edit::Put(k,vec![2])],"changed").unwrap();
        let w=WorkStateWrite{work:&work,slot:WorkSlot::Observed,actor:"worker",value:b"x",evidence:std::slice::from_ref(&revision)};
        assert!(matches!(s.write_work_state("main",at,w,KnowledgeLimits::default()),Err(WorkStateError::Version(VersionError::StaleHead{..}))));
        assert!(matches!(write(&mut s,&work,WorkSlot::Observed,"worker",b"x",&[revision]),Err(WorkStateError::Stale(_))));
        assert_eq!(s.head("main").unwrap(),next);
    }
}
