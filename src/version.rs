//! Experimental native version store for typed knowledge objects.
//!
//! Local IDs intern exact bytes. Canonical SHA-256 digests identify content
//! and logical commits across stores. V1/V2/V3 archives support bounded recovery
//! and single-owner atomic Unix checkpoints, not automatic WAL durability.
//! V2 optionally compresses explicitly tagged numerical vectors using
//! verified Newton-polynomial differences or sparse replacements.
//! V3 adds exact structural record deltas and a cost-selected key dictionary.
//! Snapshots share immutable payloads but currently copy their ordered map.
//! No SQL integration, semantic equivalence or concurrent writer protocol.

mod codec;
mod structural_codec;
mod persistence;
mod knowledge;
mod context;
mod protocol;
mod reason;
mod reason_cache;
mod normal;
mod reason_graph;
mod graph_cache;
pub use graph_cache::{GraphCacheLimits, GraphCacheStats};
pub use reason_graph::{GraphOp, GraphNode, ReasonGraph, GraphLimits, GraphStats, GraphOutput, GraphReceipt, GraphRebinding};
pub use normal::Gf2NormalForm;
pub use reason_cache::{ReasonCacheLimits, ReasonCacheStats};
pub use reason::{ReasonOp, ReasonLimits, ReasonError, ReasonValue, ReasonReceipt,
    encode_gf2_rows, decode_gf2_rows};
pub use protocol::{MemoryJsonLimits, MemoryJsonError};
pub use context::{ContextLimits, ContextPolicy, ContextError, ContextEntry,
    ContextManifest, ContextDelta, ContextPackage, ContextCache, ContextPatch, ContextSession};
pub use codec::{decode_i64_vector, encode_i64_vector};
pub use persistence::{ArchiveError, ArchiveLimits, VersionDigest};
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

pub type Snapshot = BTreeMap<ObjectKey, ContentId>;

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
}

impl Default for VersionStore {
    fn default() -> Self { Self::new() }
}

impl VersionStore {
    pub fn new() -> Self {
        let root = Commit {
            parents: Vec::new(),
            message: String::from("genesis"),
            snapshot: Arc::new(BTreeMap::new()),
        };
        Self {
            content: Vec::new(),
            content_hashes: Vec::new(),
            interned: BTreeMap::new(),
            commits: vec![root],
            branches: BTreeMap::from([(String::from("main"), CommitId(0))]),
            reason_cache: std::sync::Mutex::new(reason_cache::ReasonCache::default()),
            graph_cache: std::sync::Mutex::new(graph_cache::GraphCache::default()),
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
                    if next.get(&key) != Some(&id) { Arc::make_mut(&mut next).insert(key, id); }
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
        let a = &self.get_commit(from)?.snapshot;
        let b = &self.get_commit(to)?.snapshot;
        if Arc::ptr_eq(a, b) { return Ok(Vec::new()); }
        // Both maps are canonically ordered. Merge their iterators rather
        // than allocating a key union and performing repeated tree lookups.
        let mut left = a.iter().peekable();
        let mut right = b.iter().peekable();
        let mut result = Vec::new();
        loop {
            let order = match (left.peek(), right.peek()) {
                (Some((l, _)), Some((r, _))) => l.cmp(r),
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (None, None) => break,
            };
            match order {
                std::cmp::Ordering::Less => {
                    let (key, value) = left.next().expect("peeked entry");
                    result.push(Change { key: key.clone(), before: Some(*value), after: None });
                }
                std::cmp::Ordering::Greater => {
                    let (key, value) = right.next().expect("peeked entry");
                    result.push(Change { key: key.clone(), before: None, after: Some(*value) });
                }
                std::cmp::Ordering::Equal => {
                    let (key, before) = left.next().expect("peeked entry");
                    let (_, after) = right.next().expect("peeked entry");
                    if before != after {
                        result.push(Change { key: key.clone(), before: Some(*before), after: Some(*after) });
                    }
                }
            }
        }
        Ok(result)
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
        let base = self.get_commit(base_id)?.snapshot();
        let target = self.get_commit(expected)?.snapshot();
        let other = self.get_commit(source)?.snapshot();
        let keys: BTreeSet<_> = base.keys().chain(target.keys()).chain(other.keys()).collect();
        let mut merged = BTreeMap::new();
        let mut conflicts = Vec::new();
        for key in keys {
            let b = base.get(key).copied();
            let t = target.get(key).copied();
            let s = other.get(key).copied();
            let value = if t == s || s == b { t }
                else if t == b { s }
                else {
                    conflicts.push(Conflict { key: key.clone(), base: b, target: t, source: s });
                    continue;
                };
            if let Some(id) = value { merged.insert(key.clone(), id); }
        }
        if !conflicts.is_empty() { return Err(VersionError::MergeConflict(conflicts)); }
        Ok(MergePlan::New(Arc::new(merged)))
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
