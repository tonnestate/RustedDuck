//! Version-bound knowledge dependencies and conservative review propagation.
//!
//! Metadata is stored as ordinary versioned Relation objects in a reserved
//! namespace. Every dependency pins both its object key and exact SHA-256
//! payload digest. A matching record establishes freshness, not truth.
//! A refutation is an explicit declaration, not a proof verified here.

use super::*;
use std::collections::VecDeque;

const PREFIX: &str = "mvc:knowledge:v1:";
const MAGIC: &[u8; 8] = b"RDKNOW01";
const MAX_NAME: usize = 64 * 1024;
const MAX_INPUTS: usize = 65_536;
const MAX_RECORD_BYTES: usize = 8 * 1024 * 1024;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Revision {
    pub key: ObjectKey,
    pub digest: VersionDigest,
}

impl Revision {
    /// Pin bytes before a transaction commits them. This permits an object
    /// and its exact derivation metadata to be installed in one commit.
    pub fn from_payload(key: ObjectKey, payload: &[u8]) -> Result<Self, KnowledgeError> {
        check_key(&key)?;
        Ok(Self { key, digest: VersionStore::payload_digest(payload) })
    }
}

/// Dependency impact between two immutable commits. The closure is the
/// union of the old and new graph closures, not a proof of semantic change.
#[derive(Debug)]
pub struct KnowledgeDelta {
    pub changed_objects: BTreeSet<ObjectKey>,
    pub changed_metadata_targets: BTreeSet<ObjectKey>,
    pub affected: BTreeSet<ObjectKey>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Derivation {
    pub target: Revision,
    pub premises: Vec<Revision>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Refutation {
    pub target: Revision,
    pub evidence: Revision,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KnowledgeError {
    Version(VersionError),
    InvalidRecord(&'static str),
    MissingObject(ObjectKey),
    Limit(&'static str),
}

impl From<VersionError> for KnowledgeError {
    fn from(error: VersionError) -> Self { Self::Version(error) }
}

#[derive(Debug)]
pub enum CheckedMergeError {
    Version(VersionError),
    Knowledge(KnowledgeError),
    ReviewRequired(KnowledgeAudit),
}
impl From<VersionError> for CheckedMergeError {
    fn from(error: VersionError) -> Self { Self::Version(error) }
}
impl From<KnowledgeError> for CheckedMergeError {
    fn from(error: KnowledgeError) -> Self { Self::Knowledge(error) }
}

/// Explicit bounds on the logical graph, independent of archive limits.
#[derive(Clone, Copy, Debug)]
pub struct KnowledgeLimits {
    pub max_objects: usize,
    pub max_edges: usize,
    pub max_metadata_bytes: usize,
    /// Total logical bytes hashed during one audit (deduplicated by ContentId).
    pub max_hashed_payload_bytes: usize,
}

impl Default for KnowledgeLimits {
    fn default() -> Self {
        Self { max_objects: 1_000_000, max_edges: 2_000_000,
            max_metadata_bytes: 64 * 1024 * 1024, max_hashed_payload_bytes: 256 * 1024 * 1024 }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReviewState {
    /// No derivation metadata. No assertion about correctness.
    Untracked,
    /// All declared dependency revisions match and no blocker is reachable.
    Current,
    /// Changed/missing revision, stale evidence, or circular dependency.
    NeedsReview,
    /// Explicit refutation references matching current target and evidence.
    DeclaredRefuted,
    Missing,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReviewIssue {
    TargetChanged(ObjectKey),
    PremiseChanged { target: ObjectKey, premise: ObjectKey },
    EvidenceChanged { target: ObjectKey, evidence: ObjectKey },
    RefutationDeclared { target: ObjectKey, evidence: ObjectKey },
    /// A node in a directed dependency cycle or downstream of one.
    CycleBlocked(ObjectKey),
}

#[derive(Debug)]
pub struct KnowledgeAudit {
    pub states: BTreeMap<ObjectKey, ReviewState>,
    pub issues: Vec<ReviewIssue>,
    reverse: BTreeMap<ObjectKey, Vec<ObjectKey>>,
}

impl KnowledgeAudit {
    /// Strict freshness gate. Untracked objects are allowed, but do not
    /// become verified. Missing, stale, circular and refuted objects block.
    pub fn is_clear(&self) -> bool {
        self.states.values().all(|s| matches!(s, ReviewState::Current | ReviewState::Untracked))
    }

    /// Downstream closure, including all changed seed objects. This walks
    /// only declared dependencies and terminates on cycles.
    pub fn affected_by(&self, seeds: impl IntoIterator<Item = ObjectKey>) -> BTreeSet<ObjectKey> {
        let mut affected = BTreeSet::new();
        let mut queue = VecDeque::new();
        for seed in seeds {
            if affected.insert(seed.clone()) { queue.push_back(seed); }
        }
        while let Some(key) = queue.pop_front() {
            if let Some(children) = self.reverse.get(&key) {
                for child in children {
                    if affected.insert(child.clone()) { queue.push_back(child.clone()); }
                }
            }
        }
        affected
    }
}

fn tag(kind: ObjectKind) -> u8 {
    match kind {
        ObjectKind::Fact => 0, ObjectKind::Rule => 1,
        ObjectKind::Theorem => 2, ObjectKind::Proof => 3,
        ObjectKind::Witness => 4, ObjectKind::Constraint => 5,
        ObjectKind::Procedure => 6, ObjectKind::State => 7,
        ObjectKind::Obligation => 8, ObjectKind::Source => 9,
        ObjectKind::Relation => 10,
    }
}

fn kind(tag: u8) -> Result<ObjectKind, KnowledgeError> {
    Ok(match tag {
        0 => ObjectKind::Fact, 1 => ObjectKind::Rule,
        2 => ObjectKind::Theorem, 3 => ObjectKind::Proof,
        4 => ObjectKind::Witness, 5 => ObjectKind::Constraint,
        6 => ObjectKind::Procedure, 7 => ObjectKind::State,
        8 => ObjectKind::Obligation, 9 => ObjectKind::Source,
        10 => ObjectKind::Relation,
        _ => return Err(KnowledgeError::InvalidRecord("object kind")),
    })
}

pub(super) fn is_metadata(key: &ObjectKey) -> bool {
    key.kind == ObjectKind::Relation && key.name.starts_with(PREFIX)
}

pub(super) fn check_key(key: &ObjectKey) -> Result<(), KnowledgeError> {
    if key.name.len() > MAX_NAME { return Err(KnowledgeError::Limit("key bytes")); }
    if key.name.trim().is_empty() || is_metadata(key) {
        return Err(KnowledgeError::InvalidRecord("invalid knowledge key"));
    }
    Ok(())
}

pub(super) fn metadata_key(mode: u8, key: &ObjectKey) -> ObjectKey {
    ObjectKey::new(ObjectKind::Relation,
        format!("{PREFIX}{mode}:{}:{}", tag(key.kind), key.name))
}

fn write_revision(out: &mut Vec<u8>, revision: &Revision) -> Result<(), KnowledgeError> {
    check_key(&revision.key)?;
    let needed = 1 + 4 + revision.key.name.len() + 32;
    if out.len().saturating_add(needed) > MAX_RECORD_BYTES {
        return Err(KnowledgeError::Limit("record bytes"));
    }
    out.push(tag(revision.key.kind));
    out.extend_from_slice(&(revision.key.name.len() as u32).to_le_bytes());
    out.extend_from_slice(revision.key.name.as_bytes());
    out.extend_from_slice(&revision.digest);
    Ok(())
}

impl Derivation {
    /// Encode a deterministic single AND-hyperedge per target. Multiple
    /// alternative derivations can be represented as distinct Proof objects.
    pub fn into_edit(mut self) -> Result<Edit, KnowledgeError> {
        if self.premises.len() > MAX_INPUTS { return Err(KnowledgeError::Limit("premises")); }
        self.premises.sort_by(|a,b| a.key.cmp(&b.key));
        if self.premises.windows(2).any(|p| p[0].key == p[1].key) {
            return Err(KnowledgeError::InvalidRecord("duplicate premise"));
        }
        let key = metadata_key(0, &self.target.key);
        let mut out = MAGIC.to_vec();
        out.push(0);
        write_revision(&mut out, &self.target)?;
        out.extend_from_slice(&(self.premises.len() as u32).to_le_bytes());
        for premise in &self.premises { write_revision(&mut out, premise)?; }
        Ok(Edit::Put(key, out))
    }

    pub fn removal(target: &ObjectKey) -> Edit { Edit::Remove(metadata_key(0, target)) }
}

impl Refutation {
    pub fn into_edit(self) -> Result<Edit, KnowledgeError> {
        if self.target.key == self.evidence.key {
            return Err(KnowledgeError::InvalidRecord("self evidence"));
        }
        let key = metadata_key(1, &self.target.key);
        let mut out = MAGIC.to_vec();
        out.push(1);
        write_revision(&mut out, &self.target)?;
        write_revision(&mut out, &self.evidence)?;
        Ok(Edit::Put(key, out))
    }
    pub fn removal(target: &ObjectKey) -> Edit { Edit::Remove(metadata_key(1, target)) }
}

#[derive(Debug)]
pub(super) enum Record { Derivation(Derivation), Refutation(Refutation) }

struct Reader<'a> { rest: &'a [u8] }
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], KnowledgeError> {
        if n > self.rest.len() { return Err(KnowledgeError::InvalidRecord("truncated metadata")); }
        let (value, rest) = self.rest.split_at(n);
        self.rest = rest;
        Ok(value)
    }
    fn byte(&mut self) -> Result<u8, KnowledgeError> { Ok(self.take(1)?[0]) }
    fn number(&mut self) -> Result<usize, KnowledgeError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().expect("fixed size")) as usize)
    }
    fn revision(&mut self) -> Result<Revision, KnowledgeError> {
        let kind = kind(self.byte()?)?;
        let n = self.number()?;
        if n > MAX_NAME { return Err(KnowledgeError::Limit("key bytes")); }
        let name = std::str::from_utf8(self.take(n)?)
            .map_err(|_| KnowledgeError::InvalidRecord("key UTF-8"))?.to_owned();
        let key = ObjectKey { kind, name };
        check_key(&key)?;
        let digest = self.take(32)?.try_into().expect("fixed size");
        Ok(Revision { key, digest })
    }
}

pub(super) fn decode(key: &ObjectKey, bytes: &[u8]) -> Result<Record, KnowledgeError> {
    if bytes.len() > MAX_RECORD_BYTES { return Err(KnowledgeError::Limit("record bytes")); }
    let mut r = Reader { rest: bytes };
    if r.take(8)? != MAGIC { return Err(KnowledgeError::InvalidRecord("metadata version")); }
    let mode = r.byte()?;
    let target = r.revision()?;
    if *key != metadata_key(mode, &target.key) {
        return Err(KnowledgeError::InvalidRecord("metadata key mismatch"));
    }
    let result = match mode {
        0 => {
            let n = r.number()?;
            if n > MAX_INPUTS { return Err(KnowledgeError::Limit("premises")); }
            if n > r.rest.len() / 37 { return Err(KnowledgeError::InvalidRecord("premise count")); }
            let mut premises: Vec<Revision> = Vec::with_capacity(n);
            for _ in 0..n {
                let p = r.revision()?;
                if premises.last().map_or(false, |prev| prev.key >= p.key) {
                    return Err(KnowledgeError::InvalidRecord("noncanonical premises"));
                }
                premises.push(p);
            }
            Record::Derivation(Derivation { target, premises })
        }
        1 => {
            let evidence = r.revision()?;
            if evidence.key == target.key { return Err(KnowledgeError::InvalidRecord("self evidence")); }
            Record::Refutation(Refutation { target, evidence })
        }
        _ => return Err(KnowledgeError::InvalidRecord("metadata mode")),
    };
    if !r.rest.is_empty() { return Err(KnowledgeError::InvalidRecord("trailing metadata")); }
    Ok(result)
}

impl VersionStore {
    /// Prepare, audit and only then publish a merge. Also audits fast-forward
    /// and already-merged states; rejection never moves a branch or adds a
    /// commit. Untracked objects are allowed, not certified.
    pub fn merge_knowledge_checked(&mut self, branch: &str, expected: CommitId,
        source: CommitId, message: impl Into<String>, limits: KnowledgeLimits)
        -> Result<CommitId, CheckedMergeError>
    {
        let plan = self.prepare_merge(branch,expected,source)?;
        // Object-level merge conflict checks alone cannot detect a
        // provider declaration on one side contradicting a pin on the
        // other. Validate the candidate before any branch publication.
        let candidate=match &plan{
            MergePlan::Existing(id)=>self.get_commit(*id)?.snapshot(),
            MergePlan::New(snapshot)=>snapshot.as_ref(),
        };
        self.audit_external_snapshot(candidate,limits.max_objects,limits.max_metadata_bytes,None)
            .map_err(|e|match e{
                ExternalReferenceError::Invalid(s)=>KnowledgeError::InvalidRecord(s),
                ExternalReferenceError::Limit(s)=>KnowledgeError::Limit(s),
                ExternalReferenceError::Version(e)=>KnowledgeError::Version(e),
            })?;
        let audit = match &plan {
            MergePlan::Existing(id) => self.audit_knowledge(*id,limits)?,
            MergePlan::New(snapshot) => self.audit_snapshot(snapshot.as_ref(),limits)?,
        };
        if !audit.is_clear() { return Err(CheckedMergeError::ReviewRequired(audit)); }
        Ok(self.apply_merge(branch,expected,source,message.into(),plan))
    }

    /// Capture an exact revision from a historical state.
    pub fn revision(&self, at: CommitId, key: &ObjectKey) -> Result<Revision, KnowledgeError> {
        check_key(key)?;
        let id = self.get_commit(at)?.snapshot().get(key)
            .ok_or_else(|| KnowledgeError::MissingObject(key.clone()))?;
        let digest = self.content_digest(*id)
            .ok_or_else(|| KnowledgeError::MissingObject(key.clone()))?;
        Ok(Revision { key: key.clone(), digest })
    }

    pub fn derivation_edit(&self, at: CommitId, target: &ObjectKey, premises: &[ObjectKey])
        -> Result<Edit, KnowledgeError>
    {
        if premises.len() > MAX_INPUTS { return Err(KnowledgeError::Limit("premises")); }
        Derivation { target: self.revision(at, target)?,
            premises: premises.iter().map(|p| self.revision(at,p)).collect::<Result<_,_>>()? }
            .into_edit()
    }

    pub fn refutation_edit(&self, at: CommitId, target: &ObjectKey, evidence: &ObjectKey)
        -> Result<Edit, KnowledgeError>
    {
        Refutation { target: self.revision(at,target)?, evidence: self.revision(at,evidence)? }
            .into_edit()
    }

    pub fn audit_knowledge(&self, at: CommitId, limits: KnowledgeLimits)
        -> Result<KnowledgeAudit, KnowledgeError>
    {
        self.audit_snapshot(self.get_commit(at)?.snapshot(), limits)
    }

    /// Compute the impacted knowledge set for an agent moving between two
    /// commits. Metadata changes seed their logical target. Both graphs
    /// are traversed so deleted and newly introduced dependencies count.
    pub fn knowledge_delta(&self, before: CommitId, after: CommitId, limits: KnowledgeLimits)
        -> Result<KnowledgeDelta, KnowledgeError>
    {
        let old = self.audit_knowledge(before,limits)?;
        let new = self.audit_knowledge(after,limits)?;
        let mut changed_objects = BTreeSet::new();
        let mut changed_metadata_targets = BTreeSet::new();
        for change in self.diff(before,after)? {
            if !is_metadata(&change.key) {
                changed_objects.insert(change.key);
                continue;
            }
            for id in [change.before,change.after].into_iter().flatten() {
                let payload = self.content(id).expect("snapshot content reference");
                let target = match decode(&change.key,payload)? {
                    Record::Derivation(d) => d.target.key,
                    Record::Refutation(r) => r.target.key,
                };
                changed_metadata_targets.insert(target);
            }
        }
        let seeds: BTreeSet<_> = changed_objects.union(&changed_metadata_targets).cloned().collect();
        let mut affected = old.affected_by(seeds.iter().cloned());
        affected.extend(new.affected_by(seeds));
        Ok(KnowledgeDelta { changed_objects, changed_metadata_targets, affected })
    }

    /// Exact graph review of a prospective or historical snapshot. All
    /// metadata is interpreted against this snapshot, not against HEAD.
    pub(super) fn audit_snapshot(&self, snapshot: &Snapshot, limits: KnowledgeLimits)
        -> Result<KnowledgeAudit, KnowledgeError>
    {
        if snapshot.len() > limits.max_objects { return Err(KnowledgeError::Limit("objects")); }
        let mut states: BTreeMap<ObjectKey, ReviewState> = BTreeMap::new();
        let mut reverse: BTreeMap<ObjectKey, Vec<ObjectKey>> = BTreeMap::new();
        let mut indegree: BTreeMap<ObjectKey, usize> = BTreeMap::new();
        let mut hashes = BTreeMap::<ContentId, VersionDigest>::new();
        let mut issues = Vec::new();
        let mut edge_count = 0usize;
        let mut metadata_bytes = 0usize;
        for key in snapshot.keys().filter(|k| !is_metadata(k)) {
            states.insert(key.clone(), ReviewState::Untracked);
            indegree.insert(key.clone(), 0);
        }

        let mut hashed_bytes = 0usize;
        let mut matches = |revision: &Revision| -> Result<bool, KnowledgeError> {
            let Some(id) = snapshot.get(&revision.key) else { return Ok(false); };
            let digest = match hashes.entry(*id) {
                std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    let bytes = self.content(*id).expect("snapshot content reference");
                    hashed_bytes = hashed_bytes.checked_add(bytes.len())
                        .ok_or(KnowledgeError::Limit("hashed payload bytes"))?;
                    if hashed_bytes > limits.max_hashed_payload_bytes {
                        return Err(KnowledgeError::Limit("hashed payload bytes"));
                    }
                    *entry.insert(self.content_digest(*id).expect("snapshot content reference"))
                }
            };
            Ok(digest == revision.digest)
        };

        // Preserve declarations of refutation even if a derivation is
        // encountered later. Defer applying these until after all edges.
        let mut refutations = Vec::new();
        for (key, id) in snapshot.iter().filter(|(k,_)| is_metadata(k)) {
            let bytes = self.content(*id).expect("snapshot content reference");
            metadata_bytes = metadata_bytes.checked_add(bytes.len())
                .ok_or(KnowledgeError::Limit("metadata bytes"))?;
            if metadata_bytes > limits.max_metadata_bytes {
                return Err(KnowledgeError::Limit("metadata bytes"));
            }
            match decode(key,bytes)? {
                Record::Derivation(d) => {
                    let target = d.target.key.clone();
                    add_node(&target, snapshot, &mut states, &mut indegree, limits)?;
                    if !matches(&d.target)? {
                        mark_review(&mut states,&target);
                        issues.push(ReviewIssue::TargetChanged(target.clone()));
                    } else { states.insert(target.clone(), ReviewState::Current); }
                    for p in d.premises {
                        add_node(&p.key,snapshot,&mut states,&mut indegree,limits)?;
                        add_edge(&p.key,&target,&mut reverse,&mut indegree,&mut edge_count,limits)?;
                        if !matches(&p)? {
                            mark_review(&mut states,&target);
                            issues.push(ReviewIssue::PremiseChanged { target:target.clone(), premise:p.key });
                        }
                    }
                }
                Record::Refutation(r) => {
                    add_node(&r.target.key,snapshot,&mut states,&mut indegree,limits)?;
                    add_node(&r.evidence.key,snapshot,&mut states,&mut indegree,limits)?;
                    add_edge(&r.evidence.key,&r.target.key,&mut reverse,&mut indegree,&mut edge_count,limits)?;
                    refutations.push(r);
                }
            }
        }
        for r in refutations {
            // A declaration is about a particular target revision, not
            // every future version. Outdated declarations need review.
            if !matches(&r.target)? {
                mark_review(&mut states,&r.target.key);
                issues.push(ReviewIssue::TargetChanged(r.target.key));
            } else if !matches(&r.evidence)? {
                mark_review(&mut states,&r.target.key);
                issues.push(ReviewIssue::EvidenceChanged { target:r.target.key,evidence:r.evidence.key });
            } else {
                states.insert(r.target.key.clone(), ReviewState::DeclaredRefuted);
                issues.push(ReviewIssue::RefutationDeclared { target:r.target.key,evidence:r.evidence.key });
            }
        }

        // Kahn elimination: residual nodes are cycles or descendants of
        // cycles. Do not claim that every residual node is itself cyclic.
        let mut queue: VecDeque<_> = indegree.iter().filter(|(_,n)| **n == 0)
            .map(|(key,_)| key.clone()).collect();
        while let Some(key) = queue.pop_front() {
            if let Some(children) = reverse.get(&key) {
                for child in children {
                    let n = indegree.get_mut(child).expect("registered child");
                    *n -= 1;
                    if *n == 0 { queue.push_back(child.clone()); }
                }
            }
        }
        for (key,n) in &indegree {
            if *n != 0 {
                mark_review(&mut states,key);
                issues.push(ReviewIssue::CycleBlocked(key.clone()));
            }
        }
        // Least fixed point of conservative invalidation. Each vertex is
        // enqueued at most once even when many premises fail.
        let mut seen: BTreeSet<_> = states.iter().filter(|(_,s)| matches!(s,
            ReviewState::NeedsReview | ReviewState::DeclaredRefuted | ReviewState::Missing))
            .map(|(k,_)| k.clone()).collect();
        let mut queue: VecDeque<_> = seen.iter().cloned().collect();
        while let Some(key) = queue.pop_front() {
            if let Some(children) = reverse.get(&key) {
                for child in children {
                    mark_review(&mut states,child);
                    if seen.insert(child.clone()) { queue.push_back(child.clone()); }
                }
            }
        }
        Ok(KnowledgeAudit { states,issues,reverse })
    }
}

fn add_node(key: &ObjectKey, snapshot: &Snapshot,
    states: &mut BTreeMap<ObjectKey,ReviewState>, indegree: &mut BTreeMap<ObjectKey,usize>,
    limits: KnowledgeLimits) -> Result<(),KnowledgeError>
{
    if !states.contains_key(key) {
        if states.len() >= limits.max_objects { return Err(KnowledgeError::Limit("objects")); }
        let state = if snapshot.contains_key(key) { ReviewState::Untracked } else { ReviewState::Missing };
        states.insert(key.clone(),state);
        indegree.insert(key.clone(),0);
    }
    Ok(())
}

fn add_edge(from: &ObjectKey, to: &ObjectKey,
    reverse: &mut BTreeMap<ObjectKey,Vec<ObjectKey>>, indegree: &mut BTreeMap<ObjectKey,usize>,
    edges: &mut usize, limits: KnowledgeLimits) -> Result<(),KnowledgeError>
{
    if *edges >= limits.max_edges { return Err(KnowledgeError::Limit("edges")); }
    *edges += 1;
    reverse.entry(from.clone()).or_default().push(to.clone());
    *indegree.get_mut(to).expect("registered target") += 1;
    Ok(())
}

fn mark_review(states: &mut BTreeMap<ObjectKey,ReviewState>, key: &ObjectKey) {
    let state = states.get_mut(key).expect("registered object");
    if matches!(*state,ReviewState::Current | ReviewState::Untracked) {
        *state = ReviewState::NeedsReview;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn k(name:&str)->ObjectKey { ObjectKey::new(ObjectKind::Theorem,name) }
    fn put(name:&str,bytes:&[u8])->Edit { Edit::Put(k(name),bytes.to_vec()) }
    fn base()->(VersionStore,CommitId) {
        let mut s=VersionStore::new();
        let root=s.genesis();
        let a=s.commit("main",root,vec![put("a",b"a"),put("b",b"b"),put("c",b"c"),put("d",b"d")],"base").unwrap();
        (s,a)
    }
    fn chain(s:&mut VersionStore,a:CommitId)->CommitId {
        let edits=vec![s.derivation_edit(a,&k("b"),&[k("a")]).unwrap(),
                       s.derivation_edit(a,&k("c"),&[k("b")]).unwrap()];
        s.commit("main",a,edits,"chain").unwrap()
    }
    #[test]
    fn exact_revision_invalidation_and_history() {
        let (mut s,a)=base();
        let b=chain(&mut s,a);
        let report=s.audit_knowledge(b,KnowledgeLimits::default()).unwrap();
        assert!(report.is_clear());
        assert_eq!(report.states[&k("a")],ReviewState::Untracked);
        assert_eq!(report.states[&k("c")],ReviewState::Current);
        assert_eq!(report.affected_by([k("a")]),BTreeSet::from([k("a"),k("b"),k("c")]));
        let c=s.commit("main",b,vec![put("a",b"changed")],"change").unwrap();
        let report=s.audit_knowledge(c,KnowledgeLimits::default()).unwrap();
        assert!(!report.is_clear());
        assert_eq!(report.states[&k("b")],ReviewState::NeedsReview);
        assert_eq!(report.states[&k("c")],ReviewState::NeedsReview);
        assert_eq!(report.states[&k("d")],ReviewState::Untracked);
        assert!(s.audit_knowledge(b,KnowledgeLimits::default()).unwrap().is_clear());
        let d=s.commit("main",c,vec![put("a",b"a")],"restore exact revision").unwrap();
        assert!(s.audit_knowledge(d,KnowledgeLimits::default()).unwrap().is_clear());
    }
    #[test]
    fn deletion_and_declared_refutation() {
        let (mut s,a)=base();
        let b=chain(&mut s,a);
        let edit=s.refutation_edit(b,&k("a"),&k("d")).unwrap();
        let c=s.commit("main",b,vec![edit],"counterexample").unwrap();
        let report=s.audit_knowledge(c,KnowledgeLimits::default()).unwrap();
        assert_eq!(report.states[&k("a")],ReviewState::DeclaredRefuted);
        assert_eq!(report.states[&k("c")],ReviewState::NeedsReview);
        let d=s.commit("main",c,vec![Edit::Remove(k("d"))],"lost evidence").unwrap();
        let report=s.audit_knowledge(d,KnowledgeLimits::default()).unwrap();
        assert_eq!(report.states[&k("a")],ReviewState::NeedsReview);
        assert_eq!(report.states[&k("d")],ReviewState::Missing);
        let e=s.commit("main",d,vec![Refutation::removal(&k("a")),Edit::Remove(k("a"))],"remove premise").unwrap();
        let report=s.audit_knowledge(e,KnowledgeLimits::default()).unwrap();
        assert_eq!(report.states[&k("a")],ReviewState::Missing);
        assert_eq!(report.states[&k("c")],ReviewState::NeedsReview);
    }
    #[test]
    fn cycles_and_descendants_are_not_current() {
        let (mut s,a)=base();
        let b=chain(&mut s,a);
        let edit=s.derivation_edit(b,&k("a"),&[k("b")]).unwrap();
        let c=s.commit("main",b,vec![edit],"cycle").unwrap();
        let report=s.audit_knowledge(c,KnowledgeLimits::default()).unwrap();
        for name in ["a","b","c"] { assert_eq!(report.states[&k(name)],ReviewState::NeedsReview); }
        assert_eq!(report.states[&k("d")],ReviewState::Untracked);
        assert_eq!(report.affected_by([k("a")]).len(),3);
    }
    #[test]
    fn canonical_metadata_and_archive_roundtrip() {
        let (mut s,a)=base();
        let first=s.derivation_edit(a,&k("c"),&[k("b"),k("a")]).unwrap();
        let second=s.derivation_edit(a,&k("c"),&[k("a"),k("b")]).unwrap();
        assert_eq!(first,second);
        assert!(s.derivation_edit(a,&k("c"),&[k("a"),k("a")]).is_err());
        let b=s.commit("main",a,vec![first],"hyperedge").unwrap();
        let bytes=s.to_compact_archive().unwrap();
        let reopened=VersionStore::from_archive(&bytes,ArchiveLimits::default()).unwrap();
        assert!(reopened.audit_knowledge(b,KnowledgeLimits::default()).unwrap().is_clear());
        let malformed=Edit::Put(metadata_key(0,&k("b")),b"broken".to_vec());
        let c=s.commit("main",b,vec![malformed],"bad").unwrap();
        assert!(s.audit_knowledge(c,KnowledgeLimits::default()).is_err());
    }
    #[test]
    fn branch_merge_can_create_stale_dependency_without_byte_conflict() {
        let (mut s,a)=base();
        s.create_branch("agent",a).unwrap();
        let edit=s.derivation_edit(a,&k("b"),&[k("a")]).unwrap();
        let b=s.commit("agent",a,vec![edit],"derivation").unwrap();
        let c=s.commit("main",a,vec![put("a",b"changed")],"premise").unwrap();
        let m=s.merge("main",c,b,"merge").unwrap();
        let report=s.audit_knowledge(m,KnowledgeLimits::default()).unwrap();
        assert_eq!(report.states[&k("b")],ReviewState::NeedsReview);
        assert!(s.audit_knowledge(b,KnowledgeLimits::default()).unwrap().is_clear());
    }
    #[test]
    fn checked_merge_rejects_cross_branch_staleness_without_publication() {
        let (mut s,a)=base();
        s.create_branch("agent",a).unwrap();
        let edit=s.derivation_edit(a,&k("b"),&[k("a")]).unwrap();
        let b=s.commit("agent",a,vec![edit],"derivation").unwrap();
        let c=s.commit("main",a,vec![put("a",b"changed")],"premise").unwrap();
        let count=s.commit_count();
        match s.merge_knowledge_checked("main",c,b,"blocked",KnowledgeLimits::default()) {
            Err(CheckedMergeError::ReviewRequired(report)) =>
                assert_eq!(report.states[&k("b")],ReviewState::NeedsReview),
            other => panic!("unexpected merge result: {other:?}"),
        }
        assert_eq!(s.head("main").unwrap(),c);
        assert_eq!(s.commit_count(),count);
        let d=s.commit("main",c,vec![put("a",b"a")],"restore").unwrap();
        let m=s.merge_knowledge_checked("main",d,b,"valid",KnowledgeLimits::default()).unwrap();
        assert_eq!(s.get_commit(m).unwrap().parents(),&[d,b]);
        assert!(s.audit_knowledge(m,KnowledgeLimits::default()).unwrap().is_clear());
    }

    #[test]
    fn checked_merge_also_checks_fast_forward_and_malformed_metadata() {
        let (mut s,a)=base();
        s.create_branch("agent",a).unwrap();
        let edit=s.derivation_edit(a,&k("b"),&[k("a")]).unwrap();
        let b=s.commit("agent",a,vec![edit],"derivation").unwrap();
        let c=s.commit("agent",b,vec![put("a",b"changed")],"change").unwrap();
        assert!(matches!(s.merge_knowledge_checked("main",a,c,"blocked ff",KnowledgeLimits::default()),
            Err(CheckedMergeError::ReviewRequired(_))));
        assert_eq!(s.head("main").unwrap(),a);
        assert_eq!(s.merge_knowledge_checked("main",a,b,"clear ff",KnowledgeLimits::default()).unwrap(),b);
        let malformed=Edit::Put(metadata_key(0,&k("c")),b"broken".to_vec());
        let d=s.commit("agent",c,vec![malformed],"bad").unwrap();
        assert!(matches!(s.merge_knowledge_checked("main",b,d,"blocked bad",KnowledgeLimits::default()),
            Err(CheckedMergeError::Knowledge(_))));
        assert_eq!(s.head("main").unwrap(),b);
    }

    #[test]
    fn prospective_revision_can_be_installed_atomically() {
        let (mut s,a)=base();
        let target=Revision::from_payload(k("new"),b"new theorem").unwrap();
        let premise=Revision::from_payload(k("a"),b"new premise").unwrap();
        let edit=Derivation {target,premises:vec![premise]}.into_edit().unwrap();
        let b=s.commit("main",a,vec![put("new",b"new theorem"),put("a",b"new premise"),edit],"atomic").unwrap();
        assert_eq!(s.audit_knowledge(b,KnowledgeLimits::default()).unwrap().states[&k("new")],ReviewState::Current);
    }

    #[test]
    fn knowledge_delta_covers_removed_and_added_edges() {
        let (mut s,a)=base();
        let b=chain(&mut s,a);
        let c=s.commit("main",b,vec![put("a",b"changed"),Derivation::removal(&k("b"))],"change").unwrap();
        let delta=s.knowledge_delta(b,c,KnowledgeLimits::default()).unwrap();
        assert_eq!(delta.changed_objects,BTreeSet::from([k("a")]));
        assert_eq!(delta.changed_metadata_targets,BTreeSet::from([k("b")]));
        assert_eq!(delta.affected,BTreeSet::from([k("a"),k("b"),k("c")]));
        assert_eq!(s.knowledge_delta(c,b,KnowledgeLimits::default()).unwrap().affected,delta.affected);
        assert!(s.knowledge_delta(b,b,KnowledgeLimits::default()).unwrap().affected.is_empty());
    }

    #[test]
    fn graph_limits_fail_explicitly() {
        let (mut s,a)=base();
        let b=chain(&mut s,a);
        for limits in [
            KnowledgeLimits {max_objects:1,..KnowledgeLimits::default()},
            KnowledgeLimits {max_edges:1,..KnowledgeLimits::default()},
            KnowledgeLimits {max_metadata_bytes:1,..KnowledgeLimits::default()},
            KnowledgeLimits {max_hashed_payload_bytes:1,..KnowledgeLimits::default()},
        ] { assert!(matches!(s.audit_knowledge(b,limits),Err(KnowledgeError::Limit(_)))); }
    }
}
