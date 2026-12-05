//! Canonical SHA-256 identities and bounded version archives V1/V2/V3.
//! Archive entries store payloads once and commits as first-parent deltas.
//! The complete archive is checkpointed atomically on Unix, not appended
//! transactionally. The checksum is not an authentication signature.

use super::*;
use super::codec::{self, Codec, Vector};
use super::structural_codec::{self, Patch};
use sha2::{Digest, Sha256};
use std::io::{self, Read};
use std::path::Path;

#[cfg(unix)]
mod durable;
#[cfg(unix)]
pub(super) use durable::{encode_paired_delta, PairedDeltaBudget};
#[cfg(unix)]
pub use durable::{DurableVersionStore, DurableVersionLimits, DurableVersionError,
    DurableRevision, AgentReadView, SharedDurableVersionStore, DurableObjectTransaction};

const MAGIC: &[u8; 8] = b"RDMVC001";
const COMPACT_MAGIC: &[u8; 8] = b"RDMVC002";
const STRUCTURAL_MAGIC: &[u8; 8] = b"RDMVC003";
const CONTENT_DOMAIN: &[u8] = b"RustedDuck/MVC/content/v1\0";
const COMMIT_DOMAIN: &[u8] = b"RustedDuck/MVC/commit/v1\0";
const ARCHIVE_DOMAIN: &[u8] = b"RustedDuck/MVC/archive/v1\0";

pub type VersionDigest = [u8; 32];

#[derive(Debug)]
pub enum ArchiveError {
    Invalid(&'static str),
    Limit(&'static str),
    DigestMismatch,
    HashCollision,
    Version(VersionError),
    Io(io::Error),
    /// Rename succeeded but directory synchronization failed.
    PublicationUncertain(io::Error),
}

impl From<VersionError> for ArchiveError {
    fn from(error: VersionError) -> Self { Self::Version(error) }
}
impl From<io::Error> for ArchiveError {
    fn from(error: io::Error) -> Self { Self::Io(error) }
}

#[derive(Clone, Copy, Debug)]
pub struct ArchiveLimits {
    pub max_file_bytes: usize,
    /// Independent cap for payloads, commits, branches and each delta.
    pub max_records: usize,
    pub max_payload_bytes: usize,
    /// Total logical bytes across distinct reconstructed payloads, including V2 expansion.
    pub max_decoded_payload_bytes: usize,
    pub max_string_bytes: usize,
    /// Conservative cumulative logical entries across changed snapshots.
    pub max_snapshot_entries: usize,
    /// Conservative cumulative logical key bytes across changed snapshots.
    pub max_snapshot_key_bytes: usize,
}

impl Default for ArchiveLimits {
    fn default() -> Self {
        Self {
            max_file_bytes: 256 * 1024 * 1024,
            max_records: 1_000_000,
            max_payload_bytes: 32 * 1024 * 1024,
            max_decoded_payload_bytes: 256 * 1024 * 1024,
            max_string_bytes: 64 * 1024,
            max_snapshot_entries: 8_000_000,
            max_snapshot_key_bytes: 256 * 1024 * 1024,
        }
    }
}

fn hash(domain: &[u8], data: &[u8]) -> VersionDigest {
    let mut h = Sha256::new();
    h.update(domain);
    h.update(data);
    h.finalize().into()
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

fn kind(tag: u8) -> Result<ObjectKind, ArchiveError> {
    Ok(match tag {
        0 => ObjectKind::Fact, 1 => ObjectKind::Rule,
        2 => ObjectKind::Theorem, 3 => ObjectKind::Proof,
        4 => ObjectKind::Witness, 5 => ObjectKind::Constraint,
        6 => ObjectKind::Procedure, 7 => ObjectKind::State,
        8 => ObjectKind::Obligation, 9 => ObjectKind::Source,
        10 => ObjectKind::Relation,
        _ => return Err(ArchiveError::Invalid("object kind")),
    })
}

fn number(out: &mut Vec<u8>, value: usize) {
    out.extend_from_slice(&(value as u64).to_le_bytes());
}
fn bytes(out: &mut Vec<u8>, value: &[u8]) {
    number(out, value.len());
    out.extend_from_slice(value);
}
fn key_bytes(out: &mut Vec<u8>, key: &ObjectKey) {
    out.push(tag(key.kind));
    bytes(out, key.name.as_bytes());
}

/// Hash only the canonical logical delta, message and ordered parent hashes.
/// Local numeric identifiers and branch names are deliberately excluded.
fn hash_commit(parents: &[VersionDigest], message: &str,
    delta: &[Change], contents: &[VersionDigest]) -> VersionDigest
{
    let mut h = Sha256::new();
    h.update(COMMIT_DOMAIN);
    h.update([parents.len() as u8]);
    for parent in parents { h.update(parent); }
    h.update((message.len() as u64).to_le_bytes());
    h.update(message.as_bytes());
    h.update((delta.len() as u64).to_le_bytes());
    for change in delta {
        h.update([tag(change.key.kind)]);
        h.update((change.key.name.len() as u64).to_le_bytes());
        h.update(change.key.name.as_bytes());
        match change.after {
            None => h.update([0]),
            Some(id) => {
                h.update([1]);
                h.update(contents[id.0]);
            }
        }
    }
    h.finalize().into()
}

impl VersionStore {
    /// Domain-separated content hash, independent of local ContentId.
    /// The exact-byte interner remains the authority for local equality.
    pub fn content_digest(&self, id: ContentId) -> Option<VersionDigest> {
        let payload = self.content(id)?;
        let slot = self.content_hashes.get(id.0).expect("aligned content digest slots");
        Some(*slot.get_or_init(|| Self::payload_digest(payload)))
    }

    /// The same stable identity for a payload not yet committed.
    pub fn payload_digest(payload: &[u8]) -> VersionDigest {
        hash(CONTENT_DOMAIN, payload)
    }

    fn content_digests(&self) -> Result<Vec<VersionDigest>, ArchiveError> {
        let mut digests = Vec::with_capacity(self.content.len());
        let mut seen = BTreeSet::new();
        for i in 0..self.content.len() {
            let digest = self.content_digest(ContentId(i)).expect("content reference");
            if !seen.insert(digest) { return Err(ArchiveError::HashCollision); }
            digests.push(digest);
        }
        Ok(digests)
    }

    fn commit_delta(&self, id: CommitId) -> Result<Vec<Change>, ArchiveError> {
        let commit = self.get_commit(id)?;
        match commit.parents.first() {
            Some(parent) => Ok(self.diff(*parent, id)?),
            None => Ok(Vec::new()),
        }
    }

    /// Stable commit digest for the logical history, even if equivalent
    /// archives assign different local IDs. Identical commit events may
    /// have the same digest; this is not an event UUID or signature.
    pub fn commit_digest(&self, id: CommitId) -> Result<VersionDigest, ArchiveError> {
        self.get_commit(id)?;
        let contents = self.content_digests()?;
        let mut commits = Vec::with_capacity(id.0 + 1);
        for i in 0..=id.0 {
            let commit = &self.commits[i];
            let parents: Vec<_> = commit.parents.iter().map(|p| commits[p.0]).collect();
            let delta = self.commit_delta(CommitId(i))?;
            commits.push(hash_commit(&parents, &commit.message, &delta, &contents));
        }
        Ok(commits[id.0])
    }

    /// Complete checkpoint encoded as deduplicated payloads and object deltas.
    /// This currently constructs a contiguous buffer; it is not an append WAL.
    pub fn to_archive(&self) -> Result<Vec<u8>, ArchiveError> {
        self.encode_archive(1)
    }

    /// V2: exact numerical codecs, with V1 commit identities unchanged.
    /// Non-numeric payloads and unprofitable candidates remain raw.
    pub fn to_compact_archive(&self) -> Result<Vec<u8>, ArchiveError> {
        self.encode_archive(2)
    }

    /// V3: numerical codecs, structural record deltas and optional exact
    /// object-key dictionary. Logical payload and commit digests are unchanged.
    pub fn to_structural_archive(&self) -> Result<Vec<u8>, ArchiveError> {
        self.encode_archive(3)
    }

    fn encode_archive(&self, version: u8) -> Result<Vec<u8>, ArchiveError> {
        let contents = self.content_digests()?;
        let mut out = match version { 1=>MAGIC.to_vec(),2=>COMPACT_MAGIC.to_vec(),
            3=>STRUCTURAL_MAGIC.to_vec(),_=>unreachable!() };
        number(&mut out, self.content.len());
        let mut previous: BTreeMap<usize, usize> = BTreeMap::new();
        let mut structures = BTreeMap::<[u8;8],usize>::new();
        for (i, (payload, digest)) in self.content.iter().zip(&contents).enumerate() {
            out.extend_from_slice(digest);
            if version == 1 {
                bytes(&mut out, payload.as_ref());
                continue;
            }
            if version == 3 {
                if let Some(family)=structural_codec::family(payload) {
                    let prior=structures.insert(family,i);
                    if let Some(base)=prior {
                        if let Some(patch)=structural_codec::choose(&self.content[base],payload) {
                            match patch {
                                Patch::Splice{prefix,suffix,middle}=>{
                                    out.push(4);number(&mut out,base);
                                    number(&mut out,prefix);number(&mut out,suffix);bytes(&mut out,middle);
                                }
                                Patch::Runs(runs)=>{
                                    out.push(5);number(&mut out,base);number(&mut out,runs.len());
                                    for (offset,run) in runs {number(&mut out,offset);bytes(&mut out,run);}
                                }
                            }
                            continue;
                        }
                    }
                }
            }
            let vector = Vector::parse(payload.as_ref());
            let base = vector.and_then(|v| previous.get(&v.len()))
                .and_then(|&id| Vector::parse(self.content[id].as_ref()).map(|b| (id, b)));
            match codec::choose(payload.as_ref(), base) {
                Codec::Raw => { out.push(0); bytes(&mut out, payload.as_ref()); }
                Codec::Polynomial { count, coefficients } => {
                    out.push(1);
                    number(&mut out, count);
                    for c in coefficients { out.extend_from_slice(&c.to_le_bytes()); }
                }
                Codec::Relative { base, coefficients } => {
                    out.push(2);
                    number(&mut out, base);
                    for c in coefficients { out.extend_from_slice(&c.to_le_bytes()); }
                }
                Codec::Sparse { base, edits } => {
                    out.push(3);
                    number(&mut out, base);
                    number(&mut out, edits.len());
                    for (index, value) in edits {
                        number(&mut out, index);
                        out.extend_from_slice(&value.to_le_bytes());
                    }
                }
            }
            if let Some(v) = vector { previous.insert(v.len(), i); }
        }
        // Count actual delta key occurrences. Use the dictionary only
        // when its complete encoding is smaller than repeated raw keys.
        let mut key_ids=BTreeMap::<ObjectKey,usize>::new();
        if version==3 {
            let mut raw_cost=0u128;
            let mut indexed_cost=8u128;
            for i in 0..self.commits.len(){
                for change in self.commit_delta(CommitId(i))?{
                    let cost=9u128+change.key.name.len() as u128;
                    raw_cost+=cost;
                    indexed_cost+=8;
                    if !key_ids.contains_key(&change.key){
                        indexed_cost+=cost;key_ids.insert(change.key,0);
                    }
                }
            }
            if indexed_cost<raw_cost{
                out.push(1);number(&mut out,key_ids.len());
                for (i,(key,id)) in key_ids.iter_mut().enumerate(){*id=i;key_bytes(&mut out,key);}
            }else{out.push(0);key_ids.clear();}
        }
        number(&mut out, self.commits.len());
        let mut digests: Vec<VersionDigest> = Vec::with_capacity(self.commits.len());
        for (i, commit) in self.commits.iter().enumerate() {
            let parents: Vec<_> = commit.parents.iter().map(|p| digests[p.0]).collect();
            let delta = self.commit_delta(CommitId(i))?;
            let digest = hash_commit(&parents, &commit.message, &delta, &contents);
            digests.push(digest);
            out.extend_from_slice(&digest);
            out.push(commit.parents.len() as u8);
            for p in &commit.parents { number(&mut out, p.0); }
            bytes(&mut out, commit.message.as_bytes());
            number(&mut out, delta.len());
            for change in delta {
                if key_ids.is_empty(){key_bytes(&mut out,&change.key);}
                else{number(&mut out,key_ids[&change.key]);}
                match change.after {
                    None => out.push(0),
                    Some(id) => { out.push(1); number(&mut out, id.0); }
                }
            }
        }
        number(&mut out, self.branches.len());
        for (name, id) in &self.branches {
            bytes(&mut out, name.as_bytes());
            number(&mut out, id.0);
        }
        let checksum = hash(ARCHIVE_DOMAIN, &out);
        out.extend_from_slice(&checksum);
        Ok(out)
    }

    /// Validate every payload and commit, then reconstruct the complete store.
    /// No partially validated state escapes. Limits also bound snapshot
    /// expansion from compact histories; allocator overhead is not measured.
    pub fn from_archive(input: &[u8], limits: ArchiveLimits)
        -> Result<Self, ArchiveError>
    {
        if input.len() > limits.max_file_bytes {
            return Err(ArchiveError::Limit("file bytes"));
        }
        let body_len = input.len().checked_sub(32)
            .ok_or(ArchiveError::Invalid("short archive"))?;
        let (body, footer) = input.split_at(body_len);
        if hash(ARCHIVE_DOMAIN, body).as_slice() != footer {
            return Err(ArchiveError::DigestMismatch);
        }
        let mut r = Reader { remaining: body, limits };
        let magic = r.take(MAGIC.len())?;
        let version = if magic == MAGIC.as_slice() { 1 }
            else if magic == COMPACT_MAGIC.as_slice() { 2 }
            else if magic == STRUCTURAL_MAGIC.as_slice() { 3 }
            else { return Err(ArchiveError::Invalid("archive version")); };
        let compact=version>=2;

        let mut store = VersionStore::new();
        store.commits.clear();
        store.branches.clear();
        let n = r.count(if compact { 41 } else { 40 })?;
        let mut contents = Vec::with_capacity(n);
        let mut seen = BTreeSet::new();
        let mut decoded_bytes = 0usize;
        for i in 0..n {
            let expected = r.digest()?;
            let payload = if compact {
                read_compact_payload(&mut r, &store, &mut decoded_bytes,version)?
            } else {
                let raw = r.blob(limits.max_payload_bytes)?;
                charge_payload(raw.len(), &mut decoded_bytes, limits)?;
                raw.to_vec()
            };
            if hash(CONTENT_DOMAIN, &payload) != expected {
                return Err(ArchiveError::DigestMismatch);
            }
            if !seen.insert(expected) {
                if store.interned.contains_key(payload.as_slice()) {
                    return Err(ArchiveError::Invalid("duplicate payload"));
                }
                return Err(ArchiveError::HashCollision);
            }
            if store.intern(payload) != ContentId(i) {
                return Err(ArchiveError::Invalid("duplicate payload"));
            }
            // The archive loader already validated this digest from exact bytes.
            store.content_hashes[i].set(expected).expect("new content digest slot");
            contents.push(expected);
        }

        let mut dictionary=Vec::<ObjectKey>::new();
        let mut dictionary_bytes=0usize;
        if version==3 {
            match r.byte()? {
                0=>{},
                1=>{
                    let n=r.count(9)?;
                    if n==0{return Err(ArchiveError::Invalid("empty key dictionary"));}
                    dictionary.reserve(n);
                    for _ in 0..n{
                        let key=ObjectKey{kind:kind(r.byte()?)?,name:r.string()?};
                        if key.name.trim().is_empty()||dictionary.last().map_or(false,|p|p>=&key){
                            return Err(ArchiveError::Invalid("noncanonical key dictionary"));
                        }
                        dictionary_bytes=dictionary_bytes.checked_add(key.name.len())
                            .ok_or(ArchiveError::Limit("snapshot key bytes"))?;
                        if dictionary_bytes>limits.max_snapshot_key_bytes{
                            return Err(ArchiveError::Limit("snapshot key bytes"));
                        }
                        dictionary.push(key);
                    }
                }
                _=>return Err(ArchiveError::Invalid("key dictionary mode")),
            }
        }
        let n = r.count(49)?;
        if n == 0 { return Err(ArchiveError::Invalid("missing genesis")); }
        let mut digests: Vec<VersionDigest> = Vec::with_capacity(n);
        let mut allocated_entries = 0usize;
        let mut allocated_key_bytes = dictionary_bytes;
        let mut snapshot_key_bytes: Vec<usize> = Vec::with_capacity(n);
        for i in 0..n {
            let expected = r.digest()?;
            let parent_count = r.byte()? as usize;
            if (i == 0 && parent_count != 0) || (i != 0 && !(1..=2).contains(&parent_count)) {
                return Err(ArchiveError::Invalid("parent count"));
            }
            let mut parents = Vec::with_capacity(parent_count);
            for _ in 0..parent_count {
                let p = CommitId(r.number()?);
                if p.0 >= i || parents.contains(&p) {
                    return Err(ArchiveError::Invalid("parent order"));
                }
                parents.push(p);
            }
            let message = r.string()?;
            let edits = r.count(if dictionary.is_empty(){10}else{9})?;
            if i == 0 && (message != "genesis" || edits != 0) {
                return Err(ArchiveError::Invalid("genesis"));
            }
            let base = match parents.first() {
                Some(p) => Arc::clone(&store.commits[p.0].snapshot),
                None => Arc::new(Snapshot::new()),
            };
            let mut delta: Vec<Change> = Vec::with_capacity(edits);
            let mut delta_key_bytes=0usize;
            let mut next_len = base.len();
            let base_key_bytes = parents.first().map_or(0, |p| snapshot_key_bytes[p.0]);
            let mut next_key_bytes = base_key_bytes;
            for _ in 0..edits {
                // Dictionary references can expand a short archive into
                // many large owned names before snapshot validation. Bound
                // the temporary delta names before cloning dictionary keys.
                let key = if dictionary.is_empty(){
                    let key=ObjectKey { kind:kind(r.byte()?)?,name:r.string()? };
                    delta_key_bytes=delta_key_bytes.checked_add(key.name.len())
                        .ok_or(ArchiveError::Limit("delta key bytes"))?;
                    if delta_key_bytes>limits.max_snapshot_key_bytes{return Err(ArchiveError::Limit("delta key bytes"));}
                    key
                }else{
                    let key=dictionary.get(r.number()?).ok_or(ArchiveError::Invalid("key dictionary reference"))?;
                    delta_key_bytes=delta_key_bytes.checked_add(key.name.len())
                        .ok_or(ArchiveError::Limit("delta key bytes"))?;
                    if delta_key_bytes>limits.max_snapshot_key_bytes{return Err(ArchiveError::Limit("delta key bytes"));}
                    key.clone()
                };
                if key.name.trim().is_empty() {
                    return Err(ArchiveError::Invalid("empty object name"));
                }
                if delta.last().map_or(false, |prev| prev.key >= key) {
                    return Err(ArchiveError::Invalid("noncanonical delta"));
                }
                let before = base.get(&key).copied();
                let after = match r.byte()? {
                    0 => None,
                    1 => {
                        let id = ContentId(r.number()?);
                        if id.0 >= contents.len() {
                            return Err(ArchiveError::Invalid("content reference"));
                        }
                        Some(id)
                    }
                    _ => return Err(ArchiveError::Invalid("delta opcode")),
                };
                if before == after {
                    return Err(ArchiveError::Invalid("redundant delta"));
                }
                match (before, after) {
                    (None, Some(_)) => {
                        next_len = next_len.checked_add(1)
                            .ok_or(ArchiveError::Limit("snapshot entries"))?;
                        next_key_bytes = next_key_bytes.checked_add(key.name.len())
                            .ok_or(ArchiveError::Limit("snapshot key bytes"))?;
                    }
                    (Some(_), None) => {
                        next_len -= 1;
                        next_key_bytes -= key.name.len();
                    }
                    _ => {}
                }
                delta.push(Change { key, before, after });
            }
            let parent_hashes: Vec<_> = parents.iter().map(|p| digests[p.0]).collect();
            if hash_commit(&parent_hashes, &message, &delta, &contents) != expected {
                return Err(ArchiveError::DigestMismatch);
            }

            // Preserve the conservative logical expansion limits of V1-V3.
            // Actual snapshot updates now copy only Merkle trie paths.
            let snapshot = if delta.is_empty() { base } else {
                let peak_entries = base.len().max(next_len);
                allocated_entries = allocated_entries.checked_add(peak_entries)
                    .ok_or(ArchiveError::Limit("snapshot entries"))?;
                if allocated_entries > limits.max_snapshot_entries {
                    return Err(ArchiveError::Limit("snapshot entries"));
                }
                allocated_key_bytes = allocated_key_bytes.checked_add(base_key_bytes.max(next_key_bytes))
                    .ok_or(ArchiveError::Limit("snapshot key bytes"))?;
                if allocated_key_bytes > limits.max_snapshot_key_bytes {
                    return Err(ArchiveError::Limit("snapshot key bytes"));
                }
                let mut next = base;
                // Delete first so temporary entry count never exceeds max.
                for change in &delta {
                    if change.after.is_none() {
                        Arc::make_mut(&mut next).remove(&change.key);
                    }
                }
                for change in delta {
                    if let Some(id) = change.after {
                        Arc::make_mut(&mut next).insert(change.key, id, contents[id.0]);
                    }
                }
                next
            };
            digests.push(expected);
            snapshot_key_bytes.push(next_key_bytes);
            store.commits.push(Commit { parents, message, snapshot });
        }

        let n = r.count(16)?;
        for _ in 0..n {
            let name = r.string()?;
            let id = CommitId(r.number()?);
            if name.trim().is_empty() || id.0 >= store.commits.len()
                || store.branches.keys().next_back().map_or(false, |prev| prev >= &name)
            {
                return Err(ArchiveError::Invalid("branch reference"));
            }
            store.branches.insert(name, id);
        }
        if !store.branches.contains_key("main") || !r.remaining.is_empty() {
            return Err(ArchiveError::Invalid("branch table or trailing data"));
        }
        Ok(store)
    }

    /// Read at most max_file_bytes + 1 bytes, including concurrent growth.
    pub fn load_archive(path: impl AsRef<Path>, limits: ArchiveLimits)
        -> Result<Self, ArchiveError>
    {
        let file = std::fs::File::open(path)?;
        let mut reader = file.take((limits.max_file_bytes as u64).saturating_add(1));
        let mut input = Vec::new();
        reader.read_to_end(&mut input)?;
        Self::from_archive(&input, limits)
    }

    /// Single-owner Unix checkpoint: write a fresh temporary sibling, sync
    /// file, atomically rename, sync the directory. No concurrent-writer
    /// arbitration or compare-and-set across processes is provided.
    #[cfg(unix)]
    pub fn save_archive_atomic(&self, path: impl AsRef<Path>)
        -> Result<(), ArchiveError>
    {
        self.save_encoded_archive(path.as_ref(), self.to_archive()?)
    }

    /// Atomic Unix checkpoint using the V2 numerical codecs.
    #[cfg(unix)]
    pub fn save_compact_archive_atomic(&self, path: impl AsRef<Path>)
        -> Result<(), ArchiveError>
    {
        self.save_encoded_archive(path.as_ref(), self.to_compact_archive()?)
    }

    /// Atomic Unix checkpoint using V3 structural codecs.
    #[cfg(unix)]
    pub fn save_structural_archive_atomic(&self,path:impl AsRef<Path>)->Result<(),ArchiveError>{
        self.save_encoded_archive(path.as_ref(),self.to_structural_archive()?)
    }

    #[cfg(unix)]
    fn save_encoded_archive(&self, path: &Path, input: Vec<u8>)
        -> Result<(), ArchiveError>
    {
        use std::fs::{File, OpenOptions};
        use std::io::Write;
        use std::os::unix::fs::OpenOptionsExt;
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);

        let name = path.file_name().ok_or(ArchiveError::Invalid("archive path"))?;
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let directory = File::open(parent)?;
        let mut opened = None;
        for _ in 0..64 {
            let mut temp = std::ffi::OsString::from(".");
            temp.push(name);
            temp.push(format!(".mvc-{}-{}.tmp", std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)));
            let temp = parent.join(temp);
            match OpenOptions::new().write(true).create_new(true).mode(0o600).open(&temp) {
                Ok(file) => { opened = Some((temp, file)); break; }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(e.into()),
            }
        }
        let (temp, mut file) = opened.ok_or_else(|| io::Error::new(
            io::ErrorKind::AlreadyExists, "temporary checkpoint names exhausted"))?;
        let write_result = file.write_all(&input).and_then(|_| file.sync_all());
        drop(file);
        if let Err(e) = write_result {
            let _ = std::fs::remove_file(&temp);
            return Err(e.into());
        }
        if let Err(e) = std::fs::rename(&temp, path) {
            let _ = std::fs::remove_file(&temp);
            return Err(e.into());
        }
        directory.sync_all().map_err(ArchiveError::PublicationUncertain)
    }
}

fn charge_payload(size: usize, total: &mut usize, limits: ArchiveLimits)
    -> Result<(), ArchiveError>
{
    if size > limits.max_payload_bytes {
        return Err(ArchiveError::Limit("payload bytes"));
    }
    let next = total.checked_add(size).ok_or(ArchiveError::Limit("decoded payload bytes"))?;
    if next > limits.max_decoded_payload_bytes {
        return Err(ArchiveError::Limit("decoded payload bytes"));
    }
    *total = next;
    Ok(())
}

fn read_compact_payload(r: &mut Reader<'_>, store: &VersionStore, total: &mut usize,version:u8)
    -> Result<Vec<u8>, ArchiveError>
{
    let limits = r.limits;
    let mode = r.byte()?;
    if mode == 0 {
        let raw = r.blob(limits.max_payload_bytes)?;
        charge_payload(raw.len(), total, limits)?;
        return Ok(raw.to_vec());
    }
    if mode == 1 {
        let n = r.number()?;
        if n < 3 { return Err(ArchiveError::Invalid("short polynomial")); }
        let size = codec::encoded_len(n).ok_or(ArchiveError::Limit("payload bytes"))?;
        charge_payload(size, total, limits)?;
        return codec::reconstruct(n, r.coefficients()?, None)
            .ok_or(ArchiveError::Invalid("polynomial payload"));
    }
    if version==3 && (mode==4||mode==5){
        let base=store.content(ContentId(r.number()?))
            .ok_or(ArchiveError::Invalid("structural base reference"))?;
        if structural_codec::family(base).is_none(){
            return Err(ArchiveError::Invalid("structural base family"));
        }
        if mode==4{
            let prefix=r.number()?;let suffix=r.number()?;
            let middle=r.blob(limits.max_payload_bytes)?;
            let size=structural_codec::splice_len(base.len(),prefix,suffix,middle.len())
                .ok_or(ArchiveError::Invalid("structural splice bounds"))?;
            charge_payload(size,total,limits)?;
            return structural_codec::splice(base,prefix,suffix,middle)
                .ok_or(ArchiveError::Invalid("structural splice"));
        }
        charge_payload(base.len(),total,limits)?;
        let n=r.count(17)?;
        if n==0||n>base.len(){return Err(ArchiveError::Invalid("structural run count"));}
        let mut runs=Vec::with_capacity(n);
        for _ in 0..n{let offset=r.number()?;let run=r.blob(limits.max_payload_bytes)?;runs.push((offset,run));}
        return structural_codec::apply_runs(base,&runs).ok_or(ArchiveError::Invalid("structural runs"));
    }
    if mode != 2 && mode != 3 {
        return Err(ArchiveError::Invalid("payload codec"));
    }
    // Only earlier fully validated contents exist in store.
    let id = ContentId(r.number()?);
    let base = store.content(id).and_then(Vector::parse)
        .ok_or(ArchiveError::Invalid("numeric base reference"))?;
    let size = codec::encoded_len(base.len()).ok_or(ArchiveError::Limit("payload bytes"))?;
    charge_payload(size, total, limits)?;
    if mode == 2 {
        if base.len() < 3 { return Err(ArchiveError::Invalid("short relative polynomial")); }
        codec::reconstruct(base.len(), r.coefficients()?, Some(base))
            .ok_or(ArchiveError::Invalid("relative polynomial payload"))
    } else {
        let n = r.count(16)?;
        if n == 0 || n > base.len() { return Err(ArchiveError::Invalid("sparse edit count")); }
        let mut edits = Vec::with_capacity(n);
        for _ in 0..n {
            let index = r.number()?;
            let value = i64::from_le_bytes(r.take(8)?.try_into().expect("fixed-size lane"));
            edits.push((index, value));
        }
        codec::reconstruct_sparse(base, &edits).ok_or(ArchiveError::Invalid("sparse payload"))
    }
}

struct Reader<'a> {
    remaining: &'a [u8],
    limits: ArchiveLimits,
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], ArchiveError> {
        if n > self.remaining.len() {
            return Err(ArchiveError::Invalid("truncated record"));
        }
        let (value, rest) = self.remaining.split_at(n);
        self.remaining = rest;
        Ok(value)
    }
    fn byte(&mut self) -> Result<u8, ArchiveError> { Ok(self.take(1)?[0]) }
    fn digest(&mut self) -> Result<VersionDigest, ArchiveError> {
        Ok(self.take(32)?.try_into().expect("fixed-size digest"))
    }
    fn coefficients(&mut self) -> Result<[i128; 3], ArchiveError> {
        let mut result = [0; 3];
        for value in &mut result {
            *value = i128::from_le_bytes(self.take(16)?.try_into().expect("fixed-size coefficient"));
        }
        Ok(result)
    }
    fn number(&mut self) -> Result<usize, ArchiveError> {
        let n = u64::from_le_bytes(self.take(8)?.try_into().expect("fixed-size integer"));
        usize::try_from(n).map_err(|_| ArchiveError::Limit("integer width"))
    }
    fn count(&mut self, min_record_bytes: usize) -> Result<usize, ArchiveError> {
        let n = self.number()?;
        if n > self.limits.max_records {
            return Err(ArchiveError::Limit("record count"));
        }
        if n > self.remaining.len() / min_record_bytes {
            return Err(ArchiveError::Invalid("record count exceeds input"));
        }
        Ok(n)
    }
    fn blob(&mut self, max: usize) -> Result<&'a [u8], ArchiveError> {
        let n = self.number()?;
        if n > max { return Err(ArchiveError::Limit("blob length")); }
        self.take(n)
    }
    fn string(&mut self) -> Result<String, ArchiveError> {
        let max = self.limits.max_string_bytes;
        let s = std::str::from_utf8(self.blob(max)?)
            .map_err(|_| ArchiveError::Invalid("invalid UTF-8"))?;
        Ok(s.to_owned())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn key(name: &str) -> ObjectKey { ObjectKey::new(ObjectKind::Fact, name) }
    fn put(name: &str, value: &[u8]) -> Edit { Edit::Put(key(name), value.to_vec()) }
    fn resign(bytes: &mut Vec<u8>) {
        bytes.truncate(bytes.len() - 32);
        let digest = hash(ARCHIVE_DOMAIN, bytes);
        bytes.extend_from_slice(&digest);
    }

    #[test]
    fn v3_structural_history_roundtrip_and_smaller_archive(){
        let mut s=VersionStore::new();
        let name="a-long-repeated-knowledge-object-key-for-graph-history";
        let mut payload=b"RDGRAPH1".to_vec();
        payload.extend((0..4000).map(|i|(i%251) as u8));
        let root=s.genesis();
        let mut head=s.commit("main",root,vec![put(name,&payload)],"initial").unwrap();
        for i in 0..20 {
            payload[100+i]^=1;payload[3000+i]^=2;
            head=s.commit("main",head,vec![put(name,&payload)],"revision").unwrap();
        }
        let v1=s.to_archive().unwrap();
        let v2=s.to_compact_archive().unwrap();
        let v3=s.to_structural_archive().unwrap();
        assert!(v3.len()<v2.len()/5);
        assert!(v3.len()<v1.len()/5);
        let reopened=VersionStore::from_archive(&v3,ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.to_archive().unwrap(),v1);
        assert_eq!(reopened.to_structural_archive().unwrap(),v3);
        assert_eq!(reopened.commit_digest(head).unwrap(),s.commit_digest(head).unwrap());
        assert_eq!(reopened.get(head,&key(name)).unwrap(),Some(payload.as_slice()));
        let mut r=Reader{remaining:&v3[8..v3.len()-32],limits:ArchiveLimits::default()};
        let n=r.number().unwrap();
        let mut prior=VersionStore::new();let mut total=0;
        for i in 0..n{
            r.digest().unwrap();
            let decoded=read_compact_payload(&mut r,&prior,&mut total,3).unwrap();
            assert_eq!(prior.intern(decoded),ContentId(i));
        }
        assert_eq!(r.byte().unwrap(),1);
        assert_eq!(r.number().unwrap(),1);
    }

    #[test]
    fn v3_splice_and_run_decoding_rejects_bad_references_and_expansion(){
        let mut prior=VersionStore::new();
        let base=b"RDGRAPH1abcdefghijklmnop".to_vec();
        prior.intern(base.clone());
        let limits=ArchiveLimits::default();
        let mut patch=vec![4];number(&mut patch,0);number(&mut patch,10);
        number(&mut patch,10);bytes(&mut patch,b"xyz");
        let mut r=Reader{remaining:&patch,limits};let mut total=0;
        let result=read_compact_payload(&mut r,&prior,&mut total,3).unwrap();
        assert_eq!(result,structural_codec::splice(&base,10,10,b"xyz").unwrap());
        assert_eq!(total,result.len());
        let mut r=Reader{remaining:&patch,limits:ArchiveLimits{max_decoded_payload_bytes:1,..limits}};
        assert!(matches!(read_compact_payload(&mut r,&prior,&mut 0,3),Err(ArchiveError::Limit(_))));
        let mut r=Reader{remaining:&patch,limits};
        assert!(read_compact_payload(&mut r,&prior,&mut 0,2).is_err());
        let mut bad=patch.clone();bad[1..9].copy_from_slice(&99u64.to_le_bytes());
        let mut r=Reader{remaining:&bad,limits};
        assert!(read_compact_payload(&mut r,&prior,&mut 0,3).is_err());
        let mut bad=vec![5];number(&mut bad,0);number(&mut bad,2);
        number(&mut bad,10);bytes(&mut bad,b"xx");
        number(&mut bad,11);bytes(&mut bad,b"y");
        let mut r=Reader{remaining:&bad,limits};
        assert!(read_compact_payload(&mut r,&prior,&mut 0,3).is_err());
    }

    #[test]
    fn v3_replays_real_graph_recipes_after_reopening(){
        let mut s=VersionStore::new();
        let k=ObjectKey::new(ObjectKind::State,"input");
        let root=s.genesis();
        let mut head=root;
        let limits=GraphLimits::default();
        for i in 1..=8i128{
            head=s.commit("main",head,vec![Edit::Put(k.clone(),ReasonValue::Integer(i).to_payload())],"input").unwrap();
            let input=s.revision(head,&k).unwrap();
            let mut nodes=vec![GraphNode::Input(input),GraphNode::Integer(1)];
            let mut previous=0;
            for _ in 0..128{
                nodes.push(GraphNode::Apply{operation:GraphOp::IntegerAdd,operands:vec![previous,1]});
                previous=nodes.len()-1;
            }
            let graph=ReasonGraph{nodes,outputs:vec![previous]};
            let output=ObjectKey::new(ObjectKind::State,format!("result-{i}"));
            head=s.reason_graph_commit("main",head,&graph,output,"derive",limits).unwrap();
        }
        let v2=s.to_compact_archive().unwrap();
        let v3=s.to_structural_archive().unwrap();
        assert!(v3.len()<v2.len());
        let reopened=VersionStore::from_archive(&v3,ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.to_archive().unwrap(),s.to_archive().unwrap());
        for i in 1..=8usize{
            let at=CommitId(i*2);
            let output=ObjectKey::new(ObjectKind::State,format!("result-{i}"));
            assert!(reopened.verify_stored_graph(at,&output,limits).unwrap());
        }
    }

    #[test]
    fn v3_omits_unprofitable_dictionary_and_preserves_old_readers(){
        let mut s=VersionStore::new();
        s.commit("main",s.genesis(),vec![put("a",b"plain")],"one").unwrap();
        let v3=s.to_structural_archive().unwrap();
        let mut r=Reader{remaining:&v3[8..v3.len()-32],limits:ArchiveLimits::default()};
        assert_eq!(r.number().unwrap(),1);
        r.digest().unwrap();
        let prior=VersionStore::new();
        assert_eq!(read_compact_payload(&mut r,&prior,&mut 0,3).unwrap(),b"plain");
        assert_eq!(r.byte().unwrap(),0);
        for bytes in [s.to_archive().unwrap(),s.to_compact_archive().unwrap(),v3]{
            let reopened=VersionStore::from_archive(&bytes,ArchiveLimits::default()).unwrap();
            assert_eq!(reopened.to_archive().unwrap(),s.to_archive().unwrap());
        }
    }

    #[test]
    fn stable_identity_excludes_local_ids() {
        let mut a = VersionStore::new();
        let mut b = VersionStore::new();
        let root = a.genesis();
        let c1 = a.commit("main", root, vec![put("a", b"one"), put("b", b"two")], "same").unwrap();
        let c2 = b.commit("main", root, vec![put("b", b"two"), put("a", b"one")], "same").unwrap();
        let id1 = a.get_commit(c1).unwrap().snapshot()[&key("a")];
        let id2 = b.get_commit(c2).unwrap().snapshot()[&key("a")];
        assert_ne!(id1, id2);
        assert_eq!(a.content_digest(id1), b.content_digest(id2));
        assert_eq!(a.commit_digest(c1).unwrap(), b.commit_digest(c2).unwrap());
    }

    #[test]
    fn archive_roundtrip_preserves_history_branches_and_merge() {
        let mut s = VersionStore::new();
        let root = s.genesis();
        let base = s.commit("main", root, vec![put("x", b"a"), put("y", b"a")], "base").unwrap();
        s.create_branch("agent", base).unwrap();
        let l = s.commit("main", base, vec![Edit::Remove(key("x"))], "left").unwrap();
        let r = s.commit("agent", base, vec![put("z", b"b")], "right").unwrap();
        let m = s.merge("main", l, r, "merge").unwrap();
        let empty = s.commit("main", m, vec![], "note").unwrap();
        let encoded = s.to_archive().unwrap();
        let t = VersionStore::from_archive(&encoded, ArchiveLimits::default()).unwrap();
        assert_eq!(t.to_archive().unwrap(), encoded);
        assert_eq!(t.head("main").unwrap(), empty);
        assert_eq!(t.head("agent").unwrap(), r);
        assert_eq!(t.get_commit(m).unwrap().parents(), &[l, r]);
        assert_eq!(t.get(base, &key("x")).unwrap(), Some(&b"a"[..]));
        assert_eq!(t.get(m, &key("x")).unwrap(), None);
        assert_eq!(t.get(m, &key("z")).unwrap(), Some(&b"b"[..]));
        assert_eq!(t.content_count(), 2);
        assert_eq!(t.commit_digest(empty).unwrap(), s.commit_digest(empty).unwrap());
        assert!(Arc::ptr_eq(&t.commits[m.0].snapshot, &t.commits[empty.0].snapshot));
    }

    #[test]
    fn archive_and_inner_digest_tampering_rejected() {
        let mut s = VersionStore::new();
        s.commit("main", s.genesis(), vec![put("x", b"abc")], "entry").unwrap();
        let bytes = s.to_archive().unwrap();
        let mut corrupt = bytes.clone();
        // first content payload: magic, count, digest, length
        corrupt[8 + 8 + 32 + 8] ^= 1;
        assert!(matches!(VersionStore::from_archive(&corrupt, ArchiveLimits::default()),
            Err(ArchiveError::DigestMismatch)));
        resign(&mut corrupt);
        assert!(matches!(VersionStore::from_archive(&corrupt, ArchiveLimits::default()),
            Err(ArchiveError::DigestMismatch)));
        for i in [0, 8, 32, bytes.len() - 1] {
            assert!(VersionStore::from_archive(&bytes[..i], ArchiveLimits::default()).is_err());
        }
    }

    #[test]
    fn invalid_genesis_rejected_even_with_recomputed_footer() {
        let mut bytes = VersionStore::new().to_archive().unwrap();
        // magic, zero content count, commit count, genesis digest
        bytes[8 + 8 + 8 + 32] = 1;
        resign(&mut bytes);
        assert!(matches!(VersionStore::from_archive(&bytes, ArchiveLimits::default()),
            Err(ArchiveError::Invalid("parent count"))));
    }

    #[test]
    fn bounded_reconstruction_and_record_limits() {
        let mut s = VersionStore::new();
        let a = s.commit("main", s.genesis(), vec![put("a", b"x"), put("b", b"x")], "a").unwrap();
        s.commit("main", a, vec![put("a", b"y")], "b").unwrap();
        let bytes = s.to_archive().unwrap();
        for limits in [
            ArchiveLimits { max_file_bytes: bytes.len() - 1, ..ArchiveLimits::default() },
            ArchiveLimits { max_records: 1, ..ArchiveLimits::default() },
            ArchiveLimits { max_snapshot_entries: 3, ..ArchiveLimits::default() },
            ArchiveLimits { max_snapshot_key_bytes: 3, ..ArchiveLimits::default() },
            ArchiveLimits { max_payload_bytes: 0, ..ArchiveLimits::default() },
            ArchiveLimits { max_string_bytes: 0, ..ArchiveLimits::default() },
        ] {
            assert!(matches!(VersionStore::from_archive(&bytes, limits), Err(ArchiveError::Limit(_))));
        }
    }

    #[test]
    fn one_payload_and_one_delta_per_revision() {
        let mut s = VersionStore::new();
        let initial: Vec<_> = (0..1000).map(|i| put(&format!("obj-{i:04}"), b"same")).collect();
        let mut head = s.commit("main", s.genesis(), initial, "base").unwrap();
        let base_size = s.to_archive().unwrap().len();
        for i in 0..100 {
            head = s.commit("main", head, vec![put("obj-0000", if i % 2 == 0 { b"new" } else { b"same" })], "delta").unwrap();
        }
        let archive = s.to_archive().unwrap();
        assert_eq!(s.content_count(), 2);
        assert!(archive.len() - base_size < 12_000);
        let restored = VersionStore::from_archive(&archive, ArchiveLimits::default()).unwrap();
        assert_eq!(restored.head("main").unwrap(), head);
        assert_eq!(restored.get(head, &key("obj-0000")).unwrap(), Some(&b"same"[..]));
    }

    #[test]
    fn compact_archive_roundtrip_and_identical_commit_digests() {
        let mut s = VersionStore::new();
        let mut head = s.genesis();
        let mut values: Vec<i64> = (0..4096).map(|i| i*i*i + i%3).collect();
        head = s.commit("main", head, vec![Edit::Put(key("vector"), codec::encode_i64_vector(&values))], "base").unwrap();
        for i in 0..8 {
            for (j, v) in values.iter_mut().enumerate() { *v += i + j as i64; }
            head = s.commit("main", head, vec![Edit::Put(key("vector"), codec::encode_i64_vector(&values))], "delta").unwrap();
        }
        values[100] = i64::MIN;
        head = s.commit("main", head, vec![Edit::Put(key("vector"), codec::encode_i64_vector(&values))], "sparse").unwrap();
        let direct: Vec<i64> = (0..4096).map(|i| 5 + i*i).collect();
        head = s.commit("main", head, vec![Edit::Put(key("direct"), codec::encode_i64_vector(&direct))], "polynomial").unwrap();
        let raw = s.to_archive().unwrap();
        let compressed = s.to_compact_archive().unwrap();
        assert!(compressed.len() < raw.len() / 4);
        let reopened = VersionStore::from_archive(&compressed, ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.to_archive().unwrap(), raw);
        assert_eq!(reopened.to_compact_archive().unwrap(), compressed);
        assert_eq!(reopened.commit_digest(head).unwrap(), s.commit_digest(head).unwrap());
        assert_eq!(codec::decode_i64_vector(reopened.get(head, &key("vector")).unwrap().unwrap()), Some(values));
        assert_eq!(codec::decode_i64_vector(reopened.get(head, &key("direct")).unwrap().unwrap()), Some(direct));
    }

    #[test]
    fn compact_archive_rejects_amplification_and_malformed_payload() {
        let mut s = VersionStore::new();
        let values = vec![7; 4096];
        s.commit("main", s.genesis(), vec![Edit::Put(key("vector"), codec::encode_i64_vector(&values))], "vector").unwrap();
        let mut archive = s.to_compact_archive().unwrap();
        let limits = ArchiveLimits { max_decoded_payload_bytes: 1024, ..ArchiveLimits::default() };
        assert!(matches!(VersionStore::from_archive(&archive, limits), Err(ArchiveError::Limit("decoded payload bytes"))));
        let limits = ArchiveLimits { max_payload_bytes: 1024, ..ArchiveLimits::default() };
        assert!(matches!(VersionStore::from_archive(&archive, limits), Err(ArchiveError::Limit("payload bytes"))));
        // Change constant polynomial coefficient; outer checksum alone
        // does not authenticate the reconstructed payload.
        let mode = 8 + 8 + 32;
        assert_eq!(archive[mode], 1);
        archive[mode + 1 + 8] ^= 1;
        resign(&mut archive);
        assert!(matches!(VersionStore::from_archive(&archive, ArchiveLimits::default()), Err(ArchiveError::DigestMismatch)));
    }

    #[cfg(unix)]
    #[test]
    fn atomic_checkpoint_replaces_complete_archive() {
        let dir = std::env::temp_dir().join(format!("rd-mvc-test-{}", std::process::id()));
        // This fixture is unique within this test binary.
        std::fs::create_dir(&dir).unwrap();
        let path = dir.join("history.mvc");
        let mut s = VersionStore::new();
        s.save_archive_atomic(&path).unwrap();
        let head = s.commit("main", s.genesis(), vec![put("x", b"new")], "next").unwrap();
        s.save_archive_atomic(&path).unwrap();
        let reopened = VersionStore::load_archive(&path, ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.head("main").unwrap(), head);
        assert_eq!(reopened.get(head, &key("x")).unwrap(), Some(&b"new"[..]));
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
