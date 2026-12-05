//! External immutable object references. The store versions only metadata;
//! resolving, retaining and authenticating the external object is the
//! responsibility of the registered storage provider. No network I/O.
use super::*;

const PREFIX: &str = "external-ref:v1:";
const MAGIC: &str = "RDEXREF1";
const MAX_NAME: usize = 1024;
const MAX_STORAGE: usize = 1024;
const MAX_RECORD: usize = 4096;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExternalIdentity {
    GitSha1, GitSha256, BlobSha256,
}
impl ExternalIdentity {
    pub fn parse(s: &str) -> Option<Self> {
        match s { "git-sha1"=>Some(Self::GitSha1), "git-sha256"=>Some(Self::GitSha256),
            "blob-sha256"=>Some(Self::BlobSha256), _=>None }
    }
    pub fn as_str(self) -> &'static str {
        match self { Self::GitSha1=>"git-sha1", Self::GitSha256=>"git-sha256",
            Self::BlobSha256=>"blob-sha256" }
    }
    fn hex_len(self) -> usize { if self==Self::GitSha1 {40} else {64} }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExternalObjectKind { Commit, Tree, Blob, Tag }
impl ExternalObjectKind {
    pub fn parse(s: &str) -> Option<Self> {
        match s { "commit"=>Some(Self::Commit), "tree"=>Some(Self::Tree),
            "blob"=>Some(Self::Blob), "tag"=>Some(Self::Tag), _=>None }
    }
    pub fn as_str(self) -> &'static str {
        match self { Self::Commit=>"commit", Self::Tree=>"tree", Self::Blob=>"blob", Self::Tag=>"tag" }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExternalReference {
    storage: String,
    identity: ExternalIdentity,
    kind: ExternalObjectKind,
    oid: String,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExternalReferenceError {
    Invalid(&'static str),
    Limit(&'static str),
    Version(VersionError),
}
impl From<VersionError> for ExternalReferenceError {
    fn from(e: VersionError) -> Self { Self::Version(e) }
}
type Result<T> = std::result::Result<T, ExternalReferenceError>;

fn token(s: &str, max: usize) -> bool {
    !s.is_empty() && s.len()<=max && s.bytes().all(|b|
        b.is_ascii_alphanumeric() || matches!(b,b'_'|b'-'|b'.'|b'/'))
        && s.split('/').all(|p| !p.is_empty() && p!="." && p!="..")
}

pub fn external_reference_key(name: &str) -> Result<ObjectKey> {
    if !token(name, MAX_NAME) {return Err(ExternalReferenceError::Invalid("external reference name"));}
    Ok(ObjectKey::new(ObjectKind::Source, format!("{PREFIX}{name}")))
}
pub fn external_reference_name(key: &ObjectKey) -> Option<&str> {
    if key.kind!=ObjectKind::Source {return None;}
    key.name.strip_prefix(PREFIX)
}

impl ExternalReference {
    /// storage is a logical provider ID, never a URL, secret or resolved path.
    /// oid is the external object's identity, not RustedDuck's metadata digest.
    pub fn new(storage: &str, identity: ExternalIdentity, kind: ExternalObjectKind, oid: &str)
        -> Result<Self>
    {
        if !token(storage,MAX_STORAGE) {return Err(ExternalReferenceError::Invalid("external storage id"));}
        if identity==ExternalIdentity::BlobSha256 && kind!=ExternalObjectKind::Blob {
            return Err(ExternalReferenceError::Invalid("blob identity requires blob kind"));
        }
        if oid.len()!=identity.hex_len() || !oid.bytes().all(|b|b.is_ascii_hexdigit()) ||
            oid.bytes().all(|b|b==b'0') {
            return Err(ExternalReferenceError::Invalid("external object id"));
        }
        Ok(Self{storage:storage.into(),identity,kind,oid:oid.to_ascii_lowercase()})
    }
    pub fn storage(&self)->&str{&self.storage}
    pub fn identity(&self)->ExternalIdentity{self.identity}
    pub fn kind(&self)->ExternalObjectKind{self.kind}
    pub fn oid(&self)->&str{&self.oid}
    pub fn encode(&self)->Vec<u8>{
        format!("{MAGIC}\n{}\n{}\n{}\n{}",self.storage,self.identity.as_str(),self.kind.as_str(),self.oid).into_bytes()
    }
    pub fn decode(bytes:&[u8])->Result<Self>{
        if bytes.len()>MAX_RECORD{return Err(ExternalReferenceError::Limit("external reference record"));}
        let text=std::str::from_utf8(bytes).map_err(|_|ExternalReferenceError::Invalid("external reference encoding"))?;
        let mut fields=text.split('\n');
        if fields.next()!=Some(MAGIC){return Err(ExternalReferenceError::Invalid("external reference magic"));}
        let storage=fields.next().ok_or(ExternalReferenceError::Invalid("external storage id"))?;
        let identity=fields.next().and_then(ExternalIdentity::parse).ok_or(ExternalReferenceError::Invalid("external identity"))?;
        let kind=fields.next().and_then(ExternalObjectKind::parse).ok_or(ExternalReferenceError::Invalid("external object kind"))?;
        let oid=fields.next().ok_or(ExternalReferenceError::Invalid("external object id"))?;
        let value=Self::new(storage,identity,kind,oid)?;
        if fields.next().is_some() || value.oid()!=oid{return Err(ExternalReferenceError::Invalid("noncanonical external reference"));}
        Ok(value)
    }
}

impl VersionStore {
    /// Prepare all edits before publishing. Identical pins are no-ops;
    /// conflicting names within one batch are rejected even if identical.
    /// This does not assert availability, ownership or content verification.
    pub fn pin_external_refs(&mut self,branch:&str,expected:CommitId,
        entries:&[(String,ExternalReference)],message:&str,max_entries:usize,
        max_metadata_bytes:usize)->Result<CommitId>
    {
        self.check_head(branch,expected)?;
        if entries.len()>max_entries{return Err(ExternalReferenceError::Limit("external references"));}
        let mut seen=BTreeSet::new();
        let mut edits=Vec::new();
        let mut charged=0usize;
        for (name,value) in entries {
            let key=external_reference_key(name)?;
            if !seen.insert(key.clone()){return Err(ExternalReferenceError::Invalid("duplicate external reference name"));}
            self.validate_external_pin(expected,name,value)?;
            let bytes=value.encode();
            charged=charged.checked_add(key.name.len()).and_then(|n|n.checked_add(bytes.len()))
                .ok_or(ExternalReferenceError::Limit("external reference bytes"))?;
            if charged>max_metadata_bytes{return Err(ExternalReferenceError::Limit("external reference bytes"));}
            if self.get(expected,&key)?!=Some(bytes.as_slice()){edits.push(Edit::Put(key,bytes));}
        }
        if edits.is_empty(){return Ok(expected);}
        Ok(self.commit(branch,expected,edits,message)?)
    }
    pub fn external_ref(&self,at:CommitId,name:&str)->Result<Option<ExternalReference>>{
        let key=external_reference_key(name)?;
        self.get(at,&key)?.map(ExternalReference::decode).transpose()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn git(oid:&str)->ExternalReference{
        ExternalReference::new("repo/project",ExternalIdentity::GitSha1,ExternalObjectKind::Commit,oid).unwrap()
    }
    #[test]
    fn history_and_no_payload_copy(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=git(&"a".repeat(40));let b=git(&"b".repeat(40));
        let one=s.pin_external_refs("main",root,&[("code".into(),a.clone())],"pin",10,4096).unwrap();
        let same=s.pin_external_refs("main",one,&[("code".into(),a.clone())],"repeat",10,4096).unwrap();
        assert_eq!(one,same);
        let two=s.pin_external_refs("main",one,&[("code".into(),b.clone())],"update",10,4096).unwrap();
        assert_eq!(s.external_ref(root,"code").unwrap(),None);
        assert_eq!(s.external_ref(one,"code").unwrap(),Some(a));
        assert_eq!(s.external_ref(two,"code").unwrap(),Some(b.clone()));
        assert_eq!(s.diff(one,two).unwrap().len(),1);
        assert_eq!(s.content_count(),2);
        let restored=VersionStore::from_archive(&s.to_structural_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert_eq!(restored.external_ref(two,"code").unwrap(),Some(b));
        assert_eq!(restored.snapshot_digest(two).unwrap(),s.snapshot_digest(two).unwrap());
    }
    #[test]
    fn invalid_or_stale_batch_is_atomic(){
        let mut s=VersionStore::new();let root=s.genesis();let a=git(&"a".repeat(40));
        for entries in [vec![("ok".into(),a.clone()),("../bad".into(),a.clone())],
            vec![("ok".into(),a.clone()),("ok".into(),a.clone())]] {
            assert!(s.pin_external_refs("main",root,&entries,"bad",10,4096).is_err());
            assert_eq!(s.head("main").unwrap(),root);
            assert_eq!(s.content_count(),0);
        }
        assert!(s.pin_external_refs("main",root,&[("ok".into(),a.clone())],"limit",10,1).is_err());
        let next=s.pin_external_refs("main",root,&[("ok".into(),a.clone())],"ok",10,4096).unwrap();
        assert!(s.pin_external_refs("main",root,&[("other".into(),a)],"stale",10,4096).is_err());
        assert_eq!(s.head("main").unwrap(),next);
    }
    #[test]
    fn strict_identities_and_canonical_metadata(){
        let x=git(&"A".repeat(40));assert_eq!(x.oid(), "a".repeat(40));
        assert_eq!(ExternalReference::decode(&x.encode()).unwrap(),x);
        assert!(ExternalReference::new("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Commit,&"0".repeat(40)).is_err());
        assert!(ExternalReference::new("repo",ExternalIdentity::BlobSha256,ExternalObjectKind::Tree,&"a".repeat(64)).is_err());
        assert!(ExternalReference::new("https://example",ExternalIdentity::GitSha1,ExternalObjectKind::Commit,&"a".repeat(40)).is_err());
        let mut bad=x.encode();bad.push(b'\n');assert!(ExternalReference::decode(&bad).is_err());
    }
}
