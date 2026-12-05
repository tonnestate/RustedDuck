//! Experimental native version store for typed knowledge objects.
//!
//! Local IDs intern exact bytes. Canonical SHA-256 digests identify content
//! and logical commits across stores. V1/V2/V3 archives support bounded recovery
//! and single-owner atomic Unix checkpoints. DurableVersionStore adds a
//! separate Unix WAL for JSON mutations.
//! V2 optionally compresses explicitly tagged numerical vectors using
//! verified Newton-polynomial differences or sparse replacements.
//! V3 adds exact structural record deltas and a cost-selected key dictionary.
//! Snapshots share immutable payloads and compressed Merkle trie subtrees.
//! Detached SQL snapshot projections and opt-in Unix atomic paired checkpoints.

mod codec;
mod structural_codec;
mod merkle;
pub use merkle::{Snapshot, SnapshotDiffStats, MerkleRecord, MerkleStep, MerklePage,
    MerkleRequest, MerkleSyncLimits, MerkleSyncError, MerkleNodeCache, MerkleLookup};
mod persistence;
mod replica;
mod external_ref;
mod external_provider;
#[cfg(feature="gitoxide")]
mod external_gitoxide;
#[cfg(feature="gitoxide")]
pub use external_gitoxide::GitoxideProvider;
#[cfg(feature="gitoxide-network")]
mod external_git_network;
#[cfg(feature="gitoxide-network")]
pub use external_git_network::GitNetworkLimits;
mod external_registry;
pub use external_registry::{ExternalProviderSpec,GitTracking,ExternalCatalogStats,external_provider_key,git_tracking_key};
pub use external_provider::{ExternalProvider,GitVersionProvider,ExternalProviders,ExternalVerification,ExternalVerifyError,LocalBlobProvider,LocalGitProvider};
pub use external_ref::{ExternalReference,ExternalIdentity,ExternalObjectKind,ExternalReferenceError,external_reference_key,external_reference_name};
mod semantic_merge;
pub use semantic_merge::{Gf2MergeLimits, Gf2Resolution, Gf2MergeReceipt, Gf2MergeError};
pub use replica::{PortableEdit, PortableCommit, ReplicaInventory, ReplicaBundle, ReplicaLimits, ReplicaError, ReplicaIndexStats};
mod knowledge;
mod association;
mod search;
mod sql_view;
#[cfg(unix)]
mod unified;
#[cfg(unix)]
pub use unified::{UnifiedDatabase, UnifiedLimits, UnifiedError, UnifiedRevision, UnifiedCommand, UnifiedReply, UnifiedReceipt, UnifiedWriteStats, UnifiedStorageStats,
    SqlObservationStatus, SqlAffectedObject, SqlFreshnessReport, SqlObservationCheck};
pub use sql_view::{KnowledgeSqlLimits, KnowledgeSqlError, KnowledgeSqlStats, KnowledgeSqlView};
pub use search::{KnowledgeSearchLimits, KnowledgeSearchError, KnowledgeSearchIndex, KnowledgeSearchIndexStats,
    SearchMatch, KnowledgeSearchQuery, SearchPath, KnowledgeSearchHit, KnowledgeSearchStats, KnowledgeSearchResult,
    SearchCompileLimits, SearchCompileError, SearchCompileResult};
pub use association::{Association, AssociationDirection, AssociationLimits, AssociationError, AssociationWriteReceipt,
    AssociationIndex, AssociationIndexStats, AssociationHit, AssociationRecall};
mod work_state;
pub use work_state::{WorkIdentity,WorkSlot,WorkStateWrite,WorkStateEntry,WorkStateView,WorkStateError};
mod knowledge_index;
mod refresh;
pub use refresh::{RefreshLimits, RefreshError, GraphRefreshEntry, RefreshReceipt, DemandRefreshPlan, DemandRefreshReceipt};
pub use knowledge_index::{KnowledgeIndex, KnowledgeImpact, ImpactLimits, ImpactStats, ImpactError};
pub use knowledge_index::{ReviewIndex, ReviewLimits, ReviewAdvance, ReviewTransition, ReviewStats,
    ReviewCertificateLimits, ReviewCertificateError};
mod context;
mod protocol;
mod transaction;
mod object_tx;
pub use object_tx::{ObjectTransaction, ObjectTxLimits, ObjectTxError, ObjectTxConflict, ObjectTxReceipt};
pub use transaction::{BatchLimits, BatchError, ReadView, ReadViewLimits, ReadViewError};
mod reason;
mod reason_cache;
mod normal;
mod reason_graph;
mod factor_graph;
pub use factor_graph::{FactorGraphNode,FactorGraphRecipe,FactorGraphLimits,FactorGraphError,FactorGraphReceipt,VerifiedFactorGraph};
mod graph_cache;
pub use graph_cache::{GraphCacheLimits, GraphCacheStats};
pub use reason_graph::{GraphOp, GraphNode, ReasonGraph, GraphLimits, GraphStats, GraphOutput, GraphReceipt, GraphRebinding,
    MaterializedGraph, MaterializationReceipt, MaterializationStatus};
pub use normal::Gf2NormalForm;
pub use reason_cache::{ReasonCacheLimits, ReasonCacheStats};
pub use reason::{ReasonOp, ReasonLimits, ReasonError, ReasonValue, ReasonReceipt,
    encode_gf2_rows, decode_gf2_rows};
pub use protocol::{MemoryJsonLimits, MemoryJsonError, decode_merkle_payload_json};
pub use context::{ContextLimits, ContextPolicy, ContextError, ContextEntry,
    ContextManifest, ContextDelta, ContextPackage, ContextCache, ContextPatch, ContextSession,
    ContextCandidate, ContextPlanLimits, ContextPlanError, ContextOmission, ContextDecision, ContextPlanStats, ContextPlan,
    Criticality, CognitiveCandidate, CognitiveLimits, CognitiveDisposition, CognitiveReceipt, CognitivePlan, CognitiveError};
pub use codec::{decode_i64_vector, encode_i64_vector};
pub use persistence::{ArchiveError, ArchiveLimits, VersionDigest};
#[cfg(unix)]
pub use persistence::{DurableVersionStore, DurableVersionLimits, DurableVersionError,
    DurableRevision, AgentReadView, SharedDurableVersionStore, DurableObjectTransaction};
pub use knowledge::{Derivation, Refutation, Revision, KnowledgeAudit, KnowledgeError,
    KnowledgeLimits, KnowledgeDelta, ReviewIssue, ReviewState, CheckedMergeError};

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ObjectKind {
    Fact, Rule, Theorem, Proof, Witness, Constraint, Procedure,
    State, Obligation, Source, Relation,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ObjectKey {
    pub kind: ObjectKind,
    pub name: String,
}

impl ObjectKey {
    pub fn new(kind: ObjectKind, name: impl Into<String>) -> Self {
        Self { kind, name: name.into() }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ContentId(usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct CommitId(usize);

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Edit {
    Put(ObjectKey, Vec<u8>),
    Remove(ObjectKey),
}

impl Edit {
    fn key(&self) -> &ObjectKey {
        match self { Self::Put(key, _) | Self::Remove(key) => key }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Change {
    pub key: ObjectKey,
    pub before: Option<ContentId>,
    pub after: Option<ContentId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Conflict {
    pub key: ObjectKey,
    pub base: Option<ContentId>,
    pub target: Option<ContentId>,
    pub source: Option<ContentId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum VersionError {
    UnknownCommit,
    UnknownBranch,
    BranchExists,
    InvalidName,
    StaleHead { expected: CommitId, actual: CommitId },
    DuplicateEdit(ObjectKey),
    MissingObject(ObjectKey),
    AmbiguousMergeBase,
    MergeConflict(Vec<Conflict>),
}

#[derive(Debug)]
pub struct Commit {
    parents: Vec<CommitId>,
    message: String,
    snapshot: Arc<Snapshot>,
}

impl Commit {
    pub fn parents(&self) -> &[CommitId] { &self.parents }
    pub fn message(&self) -> &str { &self.message }
    pub fn snapshot(&self) -> &Snapshot { &self.snapshot }
}

enum MergePlan {
    Existing(CommitId),
    New(Arc<Snapshot>),
}

/// All mutations require exclusive Rust access. Rejected logical operations
/// never publish a commit or move a branch. This is not a durable transaction.
#[derive(Debug)]
pub struct VersionStore {
    content: Vec<Arc<[u8]>>,
    content_hashes: Vec<std::sync::OnceLock<VersionDigest>>,
    interned: BTreeMap<Arc<[u8]>, ContentId>,
    commits: Vec<Commit>,
    branches: BTreeMap<String, CommitId>,
    reason_cache: std::sync::Mutex<reason_cache::ReasonCache>,
    graph_cache: std::sync::Mutex<graph_cache::GraphCache>,
    replica_index: std::sync::Mutex<replica::Index>,
}

impl Default for VersionStore {
    fn default() -> Self { Self::new() }
}

impl VersionStore {
    pub fn new() -> Self {
        let root = Commit {
            parents: Vec::new(),
            message: String::from("genesis"),
            snapshot: Arc::new(Snapshot::new()),
        };
        Self {
            content: Vec::new(),
            content_hashes: Vec::new(),
            interned: BTreeMap::new(),
            commits: vec![root],
            branches: BTreeMap::from([(String::from("main"), CommitId(0))]),
            reason_cache: std::sync::Mutex::new(reason_cache::ReasonCache::default()),
            graph_cache: std::sync::Mutex::new(graph_cache::GraphCache::default()),
            replica_index: std::sync::Mutex::new(replica::Index::default()),
        }
    }

    pub fn genesis(&self) -> CommitId { CommitId(0) }

    pub fn head(&self, branch: &str) -> Result<CommitId, VersionError> {
        self.branches.get(branch).copied().ok_or(VersionError::UnknownBranch)
    }

    pub fn get_commit(&self, id: CommitId) -> Result<&Commit, VersionError> {
        self.commits.get(id.0).ok_or(VersionError::UnknownCommit)
    }

    pub fn content(&self, id: ContentId) -> Option<&[u8]> {
        self.content.get(id.0).map(|p| p.as_ref())
    }

    pub fn content_count(&self) -> usize { self.content.len() }
    pub fn commit_count(&self) -> usize { self.commits.len() }

    pub fn get(&self, at: CommitId, key: &ObjectKey)
        -> Result<Option<&[u8]>, VersionError>
    {
        let snapshot = self.get_commit(at)?.snapshot();
        Ok(snapshot.get(key).and_then(|id| self.content(*id)))
    }

    pub fn create_branch(&mut self, name: &str, at: CommitId)
        -> Result<(), VersionError>
    {
        if name.trim().is_empty() { return Err(VersionError::InvalidName); }
        self.get_commit(at)?;
        if self.branches.contains_key(name) { return Err(VersionError::BranchExists); }
        self.branches.insert(name.to_owned(), at);
        Ok(())
    }

    fn check_head(&self, branch: &str, expected: CommitId)
        -> Result<(), VersionError>
    {
        let actual = self.head(branch)?;
        if actual != expected { return Err(VersionError::StaleHead { expected, actual }); }
        Ok(())
    }

    fn intern(&mut self, bytes: Vec<u8>) -> ContentId {
        if let Some(id) = self.interned.get(bytes.as_slice()) { return *id; }
        let bytes: Arc<[u8]> = bytes.into();
        let id = ContentId(self.content.len());
        self.content.push(Arc::clone(&bytes));
        self.content_hashes.push(std::sync::OnceLock::new());
        self.interned.insert(bytes, id);
        id
    }

    fn publish(&mut self, branch: &str, parents: Vec<CommitId>,
        message: String, snapshot: Arc<Snapshot>) -> CommitId
    {
        let id = CommitId(self.commits.len());
        self.commits.push(Commit { parents, message, snapshot });
        // Only called after validating this existing branch.
        *self.branches.get_mut(branch).expect("validated branch") = id;
        id
    }

    /// Compare-and-set commit. Duplicate edits and absent deletions are
    /// rejected before interning any bytes. Empty commits are allowed.
    pub fn commit(&mut self, branch: &str, expected: CommitId,
        edits: Vec<Edit>, message: impl Into<String>) -> Result<CommitId, VersionError>
    {
        self.check_head(branch, expected)?;
        let base = Arc::clone(&self.get_commit(expected)?.snapshot);
        let mut seen = BTreeSet::new();
        for edit in &edits {
            let key = edit.key();
            if key.name.trim().is_empty() { return Err(VersionError::InvalidName); }
            if !seen.insert(key) { return Err(VersionError::DuplicateEdit(key.clone())); }
            if matches!(edit, Edit::Remove(_)) && !base.contains_key(key) {
                return Err(VersionError::MissingObject(key.clone()));
            }
        }
        let mut next = base;
        for edit in edits {
            match edit {
                Edit::Put(key, bytes) => {
                    let id = self.intern(bytes);
                    if next.get(&key) != Some(&id) {
                        let digest = self.content_digest(id).expect("interned content");
                        Arc::make_mut(&mut next).insert(key, id, digest);
                    }
                }
                Edit::Remove(key) => { Arc::make_mut(&mut next).remove(&key); }
            }
        }
        Ok(self.publish(branch, vec![expected], message.into(), next))
    }

    /// Exact object-level diff, in canonical key order. No byte or semantic
    /// delta is inferred; equality follows from exact content interning.
    pub fn diff(&self, from: CommitId, to: CommitId)
        -> Result<Vec<Change>, VersionError>
    {
        Ok(self.diff_with_stats(from,to)?.0)
    }

    /// Exact diff with structural sharing diagnostics. Identical pointers
    /// skip complete subtrees; equal digests alone never skip comparison.
    pub fn diff_with_stats(&self,from:CommitId,to:CommitId)
        ->Result<(Vec<Change>,SnapshotDiffStats),VersionError>{
        let a=self.get_commit(from)?.snapshot();
        let b=self.get_commit(to)?.snapshot();
        Ok(a.changes(b))
    }

    pub fn snapshot_digest(&self,at:CommitId)->Result<VersionDigest,VersionError>{
        Ok(self.get_commit(at)?.snapshot().merkle_digest())
    }

    fn ancestors(&self, id: CommitId) -> Result<BTreeSet<CommitId>, VersionError> {
        self.get_commit(id)?;
        let mut seen = BTreeSet::new();
        let mut stack = vec![id];
        while let Some(node) = stack.pop() {
            if seen.insert(node) {
                stack.extend(self.get_commit(node)?.parents().iter().copied());
            }
        }
        Ok(seen)
    }

    /// Return the unique maximal common ancestor. Criss-cross histories
    /// require an explicit future policy instead of an arbitrary base.
    pub fn merge_base(&self, a: CommitId, b: CommitId) -> Result<CommitId, VersionError> {
        let aa = self.ancestors(a)?;
        let bb = self.ancestors(b)?;
        let common: BTreeSet<_> = aa.intersection(&bb).copied().collect();
        let mut maximal = common.clone();
        for id in common {
            for parent in self.get_commit(id)?.parents() { maximal.remove(parent); }
        }
        if maximal.len() != 1 { return Err(VersionError::AmbiguousMergeBase); }
        maximal.into_iter().next().ok_or(VersionError::AmbiguousMergeBase)
    }

    /// Prepare a three-way merge without publishing any changes.
    fn prepare_merge(&self, branch: &str, expected: CommitId, source: CommitId)
        -> Result<MergePlan, VersionError>
    {
        self.check_head(branch, expected)?;
        let base_id = self.merge_base(expected, source)?;
        if base_id == source { return Ok(MergePlan::Existing(expected)); }
        if base_id == expected { return Ok(MergePlan::Existing(source)); }
        let target = &self.get_commit(expected)?.snapshot;
        let mut merged = Arc::clone(target);
        let mut conflicts = Vec::new();
        // Only source-side changes can modify the target or cause conflicts.
        // The trie diff skips shared source/base subtrees.
        for change in self.diff(base_id,source)? {
            let b=change.before;
            let t=target.get(&change.key).copied();
            let s=change.after;
            if t==s{continue;}
            if t!=b{
                conflicts.push(Conflict{key:change.key,base:b,target:t,source:s});
                continue;
            }
            match s{
                Some(id)=>{
                    let digest=self.content_digest(id).expect("snapshot content");
                    Arc::make_mut(&mut merged).insert(change.key,id,digest);
                }
                None=>{Arc::make_mut(&mut merged).remove(&change.key);}
            }
        }
        if !conflicts.is_empty(){return Err(VersionError::MergeConflict(conflicts));}
        Ok(MergePlan::New(merged))
    }

    fn apply_merge(&mut self, branch: &str, expected: CommitId, source: CommitId,
        message: String, plan: MergePlan) -> CommitId
    {
        match plan {
            MergePlan::Existing(id) => {
                *self.branches.get_mut(branch).expect("validated branch") = id;
                id
            }
            MergePlan::New(snapshot) => self.publish(branch, vec![expected,source],message,snapshot),
        }
    }

    /// Exact three-way merge at typed object granularity. Conflicts are
    /// returned without a commit or branch change. This unchecked path
    /// does not establish semantic validity; see merge_knowledge_checked.
    pub fn merge(&mut self, branch: &str, expected: CommitId, source: CommitId,
        message: impl Into<String>) -> Result<CommitId, VersionError>
    {
        let plan = self.prepare_merge(branch,expected,source)?;
        Ok(self.apply_merge(branch,expected,source,message.into(),plan))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn key(name: &str) -> ObjectKey { ObjectKey::new(ObjectKind::Fact, name) }
    fn put(name: &str, bytes: &[u8]) -> Edit { Edit::Put(key(name), bytes.to_vec()) }

    #[test]
    fn history_and_exact_payload_sharing() {
        let mut store = VersionStore::new();
        let root = store.genesis();
        let a = store.commit("main", root, vec![put("a", b"x"), put("b", b"x")], "a").unwrap();
        let b = store.commit("main", a, vec![put("a", b"y")], "b").unwrap();
        assert_eq!(store.content_count(), 2);
        assert_eq!(store.get(a, &key("a")).unwrap(), Some(&b"x"[..]));
        assert_eq!(store.get(b, &key("a")).unwrap(), Some(&b"y"[..]));
        assert_eq!(store.diff(a, b).unwrap().len(), 1);
        assert_eq!(store.diff(root, b).unwrap().len(), 2);
        assert_eq!(store.get_commit(b).unwrap().parents(), &[a]);
    }

    #[test]
    fn streaming_diff_matches_key_union_and_reverse() {
        let mut store = VersionStore::new();
        let root = store.genesis();
        let a = store.commit("main", root, vec![put("a", b"x"), put("c", b"y"), put("e", b"z")], "a").unwrap();
        let b = store.commit("main", a, vec![Edit::Remove(key("a")), put("b", b"x"), put("c", b"z"), put("f", b"y")], "b").unwrap();
        let empty = store.commit("main", b, vec![], "note").unwrap();
        let l = store.get_commit(a).unwrap().snapshot();
        let r = store.get_commit(b).unwrap().snapshot();
        let keys: BTreeSet<_> = l.keys().chain(r.keys()).collect();
        let expected: Vec<_> = keys.into_iter().filter_map(|k| {
            let before = l.get(k).copied();
            let after = r.get(k).copied();
            (before != after).then(|| Change { key:k.clone(), before, after })
        }).collect();
        assert_eq!(store.diff(a,b).unwrap(), expected);
        let reverse: Vec<_> = expected.into_iter().map(|c| Change { key:c.key, before:c.after, after:c.before }).collect();
        assert_eq!(store.diff(b,a).unwrap(), reverse);
        assert!(store.diff(b,empty).unwrap().is_empty());
        assert!(store.diff(b,b).unwrap().is_empty());
    }

    #[test]
    fn merkle_snapshot_sharing_and_merge_history(){
        let mut s=VersionStore::new();let root=s.genesis();
        let edits=(0..1024).map(|i|put(&format!("object-{i:04}"),b"base")).collect();
        let a=s.commit("main",root,edits,"base").unwrap();
        s.create_branch("agent",a).unwrap();
        let b=s.commit("main",a,vec![put("object-0042",b"main")],"main").unwrap();
        let c=s.commit("agent",a,vec![put("object-0111",b"agent")],"agent").unwrap();
        let m=s.merge("main",b,c,"merge").unwrap();
        let (diff,stats)=s.diff_with_stats(b,m).unwrap();
        assert_eq!(diff.len(),1);assert_eq!(stats.skipped_entries,1023);
        assert_eq!(s.get(m,&key("object-0042")).unwrap(),Some(&b"main"[..]));
        assert_eq!(s.get(m,&key("object-0111")).unwrap(),Some(&b"agent"[..]));
        let empty=s.commit("main",m,vec![],"empty").unwrap();
        assert_eq!(s.snapshot_digest(m).unwrap(),s.snapshot_digest(empty).unwrap());
        assert_eq!(s.diff_with_stats(m,empty).unwrap().1.skipped_entries,1024);
        let bytes=s.to_structural_archive().unwrap();
        let reopened=VersionStore::from_archive(&bytes,ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.snapshot_digest(m).unwrap(),s.snapshot_digest(m).unwrap());
        assert_eq!(reopened.commit_digest(m).unwrap(),s.commit_digest(m).unwrap());
        assert_eq!(reopened.diff_with_stats(b,m).unwrap().1.skipped_entries,1023);
    }

    #[test]
    fn rejected_commit_has_no_side_effects() {
        let mut store = VersionStore::new();
        let root = store.genesis();
        let a = store.commit("main", root, vec![put("a", b"x")], "a").unwrap();
        assert!(matches!(store.commit("main", root, vec![put("a", b"z")], "stale"),
            Err(VersionError::StaleHead { .. })));
        assert!(matches!(store.commit("main", a, vec![put("b", b"z"), Edit::Remove(key("missing"))], "bad"),
            Err(VersionError::MissingObject(_))));
        assert!(matches!(store.commit("main", a, vec![put("b", b"z"), put("b", b"w")], "dup"),
            Err(VersionError::DuplicateEdit(_))));
        assert_eq!(store.content_count(), 1);
        assert_eq!(store.commit_count(), 2);
        assert_eq!(store.head("main").unwrap(), a);
    }

    #[test]
    fn merge_independent_edits_and_delete() {
        let mut store = VersionStore::new();
        let root = store.genesis();
        let base = store.commit("main", root, vec![put("a", b"x")], "base").unwrap();
        store.create_branch("agent", base).unwrap();
        let a = store.commit("main", base, vec![put("b", b"y")], "target").unwrap();
        let b = store.commit("agent", base, vec![Edit::Remove(key("a"))], "source").unwrap();
        let m = store.merge("main", a, b, "merge").unwrap();
        assert_eq!(store.get_commit(m).unwrap().parents(), &[a, b]);
        assert_eq!(store.get(m, &key("a")).unwrap(), None);
        assert_eq!(store.get(m, &key("b")).unwrap(), Some(&b"y"[..]));
        assert_eq!(store.head("agent").unwrap(), b);
        assert_eq!(store.get(base, &key("a")).unwrap(), Some(&b"x"[..]));
    }

    #[test]
    fn merge_conflict_and_fast_forward() {
        let mut store = VersionStore::new();
        let root = store.genesis();
        store.create_branch("agent", root).unwrap();
        let a = store.commit("main", root, vec![put("x", b"a")], "a").unwrap();
        let b = store.commit("agent", root, vec![put("x", b"b")], "b").unwrap();
        assert!(matches!(store.merge("main", a, b, "conflict"),
            Err(VersionError::MergeConflict(c)) if c.len() == 1));
        assert_eq!(store.head("main").unwrap(), a);
        assert_eq!(store.commit_count(), 3);
        store.create_branch("fresh", root).unwrap();
        assert_eq!(store.merge("fresh", root, a, "ff").unwrap(), a);
        assert_eq!(store.merge("fresh", a, root, "noop").unwrap(), a);
        assert_eq!(store.commit_count(), 3);
    }

    #[test]
    fn criss_cross_base_is_not_arbitrarily_selected() {
        let mut store = VersionStore::new();
        let root = store.genesis();
        store.create_branch("agent", root).unwrap();
        let a = store.commit("main", root, vec![put("a", b"x")], "a").unwrap();
        let b = store.commit("agent", root, vec![put("b", b"y")], "b").unwrap();
        let m1 = store.merge("main", a, b, "m1").unwrap();
        let m2 = store.merge("agent", b, a, "m2").unwrap();
        assert_eq!(store.merge_base(m1, m2), Err(VersionError::AmbiguousMergeBase));
        assert_eq!(store.merge("main", m1, m2, "ambiguous"), Err(VersionError::AmbiguousMergeBase));
        assert_eq!(store.head("main").unwrap(), m1);
    }
}
