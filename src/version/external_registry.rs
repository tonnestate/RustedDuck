//! Versioned logical provider catalog and Git branch tracking.
//! Physical locations are trusted host bindings, never replicated metadata.
use super::*;

const PROVIDER_PREFIX:&str="external-provider:v1:";
const TRACK_PREFIX:&str="external-track:v1:";
type Result<T>=std::result::Result<T,ExternalReferenceError>;

pub fn external_provider_key(id:&str)->Result<ObjectKey>{
    external_reference_key(id)?;
    Ok(ObjectKey::new(ObjectKind::Source,format!("{PROVIDER_PREFIX}{id}")))
}
pub fn git_tracking_key(name:&str)->Result<ObjectKey>{
    external_reference_key(name)?;
    Ok(ObjectKey::new(ObjectKind::Source,format!("{TRACK_PREFIX}{name}")))
}
fn invalid(s:&'static str)->ExternalReferenceError{ExternalReferenceError::Invalid(s)}
fn charge(key:&ObjectKey,bytes:&[u8],max:usize)->Result<()>{
    if key.name.len().saturating_add(bytes.len())>max{
        return Err(ExternalReferenceError::Limit("external registry bytes"));
    }
    Ok(())
}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ExternalProviderSpec{pub identity:ExternalIdentity}
impl ExternalProviderSpec{
    pub fn encode(self)->Vec<u8>{format!("RDPROV01\n{}",self.identity.as_str()).into_bytes()}
    pub fn decode(bytes:&[u8])->Result<Self>{
        let s=std::str::from_utf8(bytes).map_err(|_|invalid("provider encoding"))?;
        let identity=s.strip_prefix("RDPROV01\n").and_then(ExternalIdentity::parse)
            .ok_or(invalid("provider identity"))?;
        Ok(Self{identity})
    }
}
/// Restrict synchronization to explicit local branch and remote-tracking
/// refs. No revision expressions, tags, HEAD, wildcards or option tokens.
pub(super) fn validate_git_tracking_ref(s:&str)->Result<()>{
    if s.len()>1024 || !(s.starts_with("refs/heads/")||s.starts_with("refs/remotes/"))
        || s.contains("..") || s.ends_with('.') ||
        !s.bytes().all(|b|b.is_ascii_alphanumeric()||matches!(b,b'/'|b'-'|b'_'|b'.')) ||
        s.split('/').any(|p|p.is_empty()||p.starts_with('.')||p.ends_with(".lock")){
        return Err(invalid("unsupported Git tracking ref"));
    }
    Ok(())
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct GitTracking{storage:String,git_ref:String}
impl GitTracking{
    pub fn new(storage:&str,git_ref:&str)->Result<Self>{
        external_provider_key(storage)?;validate_git_tracking_ref(git_ref)?;
        Ok(Self{storage:storage.into(),git_ref:git_ref.into()})
    }
    pub fn storage(&self)->&str{&self.storage}
    pub fn git_ref(&self)->&str{&self.git_ref}
    pub fn encode(&self)->Vec<u8>{format!("RDTRACK1\n{}\n{}",self.storage,self.git_ref).into_bytes()}
    pub fn decode(bytes:&[u8])->Result<Self>{
        if bytes.len()>4096{return Err(ExternalReferenceError::Limit("Git tracking record"));}
        let s=std::str::from_utf8(bytes).map_err(|_|invalid("Git tracking encoding"))?;
        let mut f=s.split('\n');
        if f.next()!=Some("RDTRACK1"){return Err(invalid("Git tracking magic"));}
        let storage=f.next().ok_or(invalid("Git tracking storage"))?;
        let git_ref=f.next().ok_or(invalid("Git tracking ref"))?;
        if f.next().is_some(){return Err(invalid("Git tracking trailing fields"));}
        Self::new(storage,git_ref)
    }
}
/// A bounded audit of one immutable metadata snapshot. Legacy unregistered
/// pins are counted separately; availability is never inferred from metadata.
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ExternalCatalogStats{
    pub providers:usize,
    pub tracking:usize,
    pub references:usize,
    pub unregistered_references:usize,
    pub metadata_bytes:usize,
}
fn provider_name(key:&ObjectKey)->Option<&str>{
    if key.kind==ObjectKind::Source{key.name.strip_prefix(PROVIDER_PREFIX)}else{None}
}
fn tracking_name(key:&ObjectKey)->Option<&str>{
    if key.kind==ObjectKind::Source{key.name.strip_prefix(TRACK_PREFIX)}else{None}
}
fn validate_pin(value:&ExternalReference,spec:Option<ExternalProviderSpec>,
    tracking:Option<&GitTracking>)->Result<()>{
    if let Some(spec)=spec{
        if spec.identity!=value.identity(){return Err(invalid("external provider identity conflict"));}
    }
    if let Some(track)=tracking{
        if value.storage()!=track.storage()||value.kind()!=ExternalObjectKind::Commit||
            value.identity()==ExternalIdentity::BlobSha256{
            return Err(invalid("external pin incompatible with Git tracking"));
        }
    }
    Ok(())
}
impl VersionStore{
    /// Check only the catalog rows addressed by a typed pin, keeping the
    /// common single-pin update independent of total snapshot cardinality.
    pub(super) fn validate_external_pin(&self,at:CommitId,name:&str,value:&ExternalReference)->Result<()>{
        let spec=self.external_provider(at,value.storage())?;
        let tracking=self.git_tracking(at,name)?;
        if let Some(track)=tracking.as_ref(){
            let identity=self.tracking_identity(at,track)?;
            if identity!=value.identity(){return Err(invalid("tracked Git identity conflict"));}
        }
        validate_pin(value,spec,tracking.as_ref())
    }

    /// Check all typed external records and cross-record invariants. This
    /// never reads a provider or materializes external objects.
    pub fn audit_external_catalog(&self,at:CommitId,max_objects:usize,max_bytes:usize)
        ->Result<ExternalCatalogStats>{
        self.audit_external_snapshot(self.get_commit(at)?.snapshot(),max_objects,max_bytes,None)
    }
    /// Pending provider is used to validate registration against old pins
    /// before interning anything. A merge can pass a detached candidate.
    pub(super) fn audit_external_snapshot(&self,snapshot:&Snapshot,max_objects:usize,max_bytes:usize,
        pending:Option<(&str,ExternalProviderSpec)>)->Result<ExternalCatalogStats>{
        if snapshot.len()>max_objects{return Err(ExternalReferenceError::Limit("external catalog objects"));}
        let mut providers=BTreeMap::new();
        let mut tracking=BTreeMap::new();
        let mut references=BTreeMap::new();
        let mut stats=ExternalCatalogStats::default();
        for (key,id) in snapshot.iter(){
            let provider=provider_name(key);
            let track=tracking_name(key);
            let reference=external_reference_name(key);
            if provider.is_none()&&track.is_none()&&reference.is_none(){continue;}
            let bytes=self.content(*id).ok_or(invalid("external catalog content"))?;
            stats.metadata_bytes=stats.metadata_bytes.checked_add(key.name.len())
                .and_then(|n|n.checked_add(bytes.len())).ok_or(ExternalReferenceError::Limit("external catalog bytes"))?;
            if stats.metadata_bytes>max_bytes{return Err(ExternalReferenceError::Limit("external catalog bytes"));}
            if let Some(name)=provider{
                if external_provider_key(name)?!=*key{return Err(invalid("external provider key"));}
                providers.insert(name,ExternalProviderSpec::decode(bytes)?);
            }else if let Some(name)=track{
                if git_tracking_key(name)?!=*key{return Err(invalid("Git tracking key"));}
                tracking.insert(name,GitTracking::decode(bytes)?);
            }else if let Some(name)=reference{
                if external_reference_key(name)?!=*key{return Err(invalid("external reference key"));}
                references.insert(name,ExternalReference::decode(bytes)?);
            }
        }
        if let Some((id,spec))=pending{
            if providers.get(id).is_some_and(|old|*old!=spec){return Err(invalid("provider identity conflict"));}
            if !providers.contains_key(id){
                let key=external_provider_key(id)?;
                stats.metadata_bytes=stats.metadata_bytes.checked_add(key.name.len())
                    .and_then(|n|n.checked_add(spec.encode().len())).ok_or(ExternalReferenceError::Limit("external catalog bytes"))?;
                if stats.metadata_bytes>max_bytes||snapshot.len()>=max_objects{
                    return Err(ExternalReferenceError::Limit("external catalog admission"));
                }
                providers.insert(id,spec);
            }
        }
        for track in tracking.values(){
            let spec=providers.get(track.storage()).ok_or(invalid("unregistered tracked provider"))?;
            if spec.identity==ExternalIdentity::BlobSha256{return Err(invalid("Git provider required"));}
        }
        for (name,value) in &references{
            let spec=providers.get(value.storage()).copied();
            let track=tracking.get(name);
            if let Some(track)=track{
                let domain=providers.get(track.storage()).ok_or(invalid("unregistered tracked provider"))?;
                if domain.identity!=value.identity(){return Err(invalid("tracked Git identity conflict"));}
            }
            validate_pin(value,spec,track)?;
            if spec.is_none(){stats.unregistered_references+=1;}
        }
        stats.providers=providers.len();stats.tracking=tracking.len();stats.references=references.len();
        Ok(stats)
    }
    pub fn external_provider(&self,at:CommitId,id:&str)->Result<Option<ExternalProviderSpec>>{
        self.get(at,&external_provider_key(id)?)?.map(ExternalProviderSpec::decode).transpose()
    }
    pub fn git_tracking(&self,at:CommitId,name:&str)->Result<Option<GitTracking>>{
        self.get(at,&git_tracking_key(name)?)?.map(GitTracking::decode).transpose()
    }
    /// Provider identity domains cannot be silently changed by this API.
    /// This is a trusted metadata interface, not an authorization boundary.
    pub fn register_external_provider(&mut self,branch:&str,expected:CommitId,id:&str,
        spec:ExternalProviderSpec,max:usize)->Result<CommitId>{
        self.register_external_provider_bounded(branch,expected,id,spec,max,KnowledgeLimits::default())
    }
    /// The caller can tighten the scan limits independently of the size
    /// of the single new provider record.
    pub fn register_external_provider_bounded(&mut self,branch:&str,expected:CommitId,id:&str,
        spec:ExternalProviderSpec,max:usize,limits:KnowledgeLimits)->Result<CommitId>{
        self.check_head(branch,expected)?;
        let key=external_provider_key(id)?;let bytes=spec.encode();charge(&key,&bytes,max)?;
        self.audit_external_snapshot(self.get_commit(expected)?.snapshot(),limits.max_objects,
            limits.max_metadata_bytes,Some((id,spec)))?;
        if let Some(old)=self.external_provider(expected,id)?{
            if old==spec{return Ok(expected);}
            return Err(invalid("provider identity conflict"));
        }
        Ok(self.commit(branch,expected,vec![Edit::Put(key,bytes)],"register external provider")?)
    }
    fn tracking_identity(&self,at:CommitId,tracking:&GitTracking)->Result<ExternalIdentity>{
        let spec=self.external_provider(at,tracking.storage())?.ok_or(invalid("unregistered provider"))?;
        if spec.identity==ExternalIdentity::BlobSha256{return Err(invalid("Git provider required"));}
        Ok(spec.identity)
    }
    pub fn track_git_ref(&mut self,branch:&str,expected:CommitId,name:&str,tracking:GitTracking,max:usize)
        ->Result<CommitId>{
        self.check_head(branch,expected)?;
        let identity=self.tracking_identity(expected,&tracking)?;
        let key=git_tracking_key(name)?;let bytes=tracking.encode();charge(&key,&bytes,max)?;
        // Do not silently retarget an already pinned name. A new tracking
        // relationship requires a new logical name if the old mapping differs.
        if let Some(pin)=self.external_ref(expected,name)?{
            if pin.storage()!=tracking.storage() || pin.identity()!=identity ||
                pin.kind()!=ExternalObjectKind::Commit{
                return Err(invalid("existing pin incompatible with Git tracking"));
            }
        }
        if let Some(old)=self.git_tracking(expected,name)?{
            if old==tracking{return Ok(expected);}
            return Err(invalid("Git tracking conflict"));
        }
        Ok(self.commit(branch,expected,vec![Edit::Put(key,bytes)],"track Git ref")?)
    }
    pub(super) fn tracked_git_identity(&self,at:CommitId,name:&str)->Result<(GitTracking,ExternalIdentity)>{
        let tracking=self.git_tracking(at,name)?.ok_or(invalid("untracked Git reference"))?;
        let identity=self.tracking_identity(at,&tracking)?;
        Ok((tracking,identity))
    }
    /// Publish an observed OID against the exact tracked metadata snapshot.
    /// This operation itself does not verify external availability. The
    /// local synchronization adapter resolves and hashes before invoking it.
    pub fn record_tracked_git(&mut self,branch:&str,expected:CommitId,name:&str,oid:&str,max:usize)
        ->Result<CommitId>{
        self.check_head(branch,expected)?;
        let (tracking,identity)=self.tracked_git_identity(expected,name)?;
        let value=ExternalReference::new(tracking.storage(),identity,ExternalObjectKind::Commit,oid)?;
        self.pin_external_refs(branch,expected,&[(name.to_owned(),value)],"observe Git ref",1,max)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn registry_tracking_and_pins_share_history(){
        let mut s=VersionStore::new();let root=s.genesis();
        let spec=ExternalProviderSpec{identity:ExternalIdentity::GitSha1};
        let a=s.register_external_provider("main",root,"repo",spec,4096).unwrap();
        assert_eq!(s.register_external_provider("main",a,"repo",spec,4096).unwrap(),a);
        let track=GitTracking::new("repo","refs/heads/main").unwrap();
        let b=s.track_git_ref("main",a,"project",track.clone(),4096).unwrap();
        let c=s.record_tracked_git("main",b,"project",&"a".repeat(40),4096).unwrap();
        let d=s.record_tracked_git("main",c,"project",&"b".repeat(40),4096).unwrap();
        assert_eq!(s.external_provider(root,"repo").unwrap(),None);
        assert_eq!(s.git_tracking(a,"project").unwrap(),None);
        assert_eq!(s.git_tracking(d,"project").unwrap(),Some(track));
        assert_eq!(s.external_ref(c,"project").unwrap().unwrap().oid(),"a".repeat(40));
        assert_eq!(s.external_ref(d,"project").unwrap().unwrap().oid(),"b".repeat(40));
        assert_eq!(s.record_tracked_git("main",d,"project",&"b".repeat(40),4096).unwrap(),d);
        let reopened=VersionStore::from_archive(&s.to_structural_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.external_provider(d,"repo").unwrap(),Some(spec));
        assert_eq!(reopened.snapshot_digest(d).unwrap(),s.snapshot_digest(d).unwrap());
    }
    #[test]
    fn conflicting_or_invalid_tracking_does_not_publish(){
        let mut s=VersionStore::new();let root=s.genesis();
        for bad in ["HEAD","refs/tags/v1","refs/heads/a..b","refs/heads/-x^","refs/heads/a.lock","refs/heads/.hidden","refs/heads/"]{
            assert!(GitTracking::new("repo",bad).is_err());
        }
        let track=GitTracking::new("repo","refs/heads/main").unwrap();
        assert!(s.track_git_ref("main",root,"project",track.clone(),4096).is_err());
        let a=s.register_external_provider("main",root,"repo",ExternalProviderSpec{identity:ExternalIdentity::GitSha256},4096).unwrap();
        assert!(s.register_external_provider("main",a,"repo",ExternalProviderSpec{identity:ExternalIdentity::GitSha1},4096).is_err());
        let b=s.track_git_ref("main",a,"project",track,4096).unwrap();
        assert!(s.track_git_ref("main",b,"project",GitTracking::new("repo","refs/heads/other").unwrap(),4096).is_err());
        assert!(s.record_tracked_git("main",b,"project",&"a".repeat(40),4096).is_err());
        assert!(s.record_tracked_git("main",a,"project",&"a".repeat(64),4096).is_err());
        assert_eq!(s.head("main").unwrap(),b);
    }
}

#[cfg(test)]
mod catalog_integrity_tests{
    use super::*;
    fn pin(storage:&str,identity:ExternalIdentity,kind:ExternalObjectKind)->ExternalReference{
        let oid="a".repeat(if identity==ExternalIdentity::GitSha1{40}else{64});
        ExternalReference::new(storage,identity,kind,&oid).unwrap()
    }
    fn spec(identity:ExternalIdentity)->ExternalProviderSpec{ExternalProviderSpec{identity}}
    #[test]
    fn legacy_pins_are_admitted_but_incompatible_registration_is_atomic(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.pin_external_refs("main",root,&[("code".into(),pin("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Commit))],
            "legacy pin",1,4096).unwrap();
        let before=s.to_structural_archive().unwrap();
        assert_eq!(s.audit_external_catalog(a,100,4096).unwrap().unregistered_references,1);
        assert!(s.register_external_provider("main",a,"repo",spec(ExternalIdentity::GitSha256),4096).is_err());
        assert_eq!(s.to_structural_archive().unwrap(),before);
        let b=s.register_external_provider("main",a,"repo",spec(ExternalIdentity::GitSha1),4096).unwrap();
        let stats=s.audit_external_catalog(b,100,4096).unwrap();
        assert_eq!((stats.providers,stats.references,stats.unregistered_references),(1,1,0));
        assert!(s.audit_external_catalog(b,1,4096).is_err());
        assert!(s.audit_external_catalog(b,100,1).is_err());
    }
    #[test]
    fn typed_pin_batches_cannot_contradict_registered_domain_or_tracking(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.register_external_provider("main",root,"repo",spec(ExternalIdentity::GitSha1),4096).unwrap();
        let b=s.track_git_ref("main",a,"code",GitTracking::new("repo","refs/heads/main").unwrap(),4096).unwrap();
        let before=s.to_structural_archive().unwrap();
        for (name,bad) in [
            ("code",pin("other",ExternalIdentity::GitSha1,ExternalObjectKind::Commit)),
            ("code",pin("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Blob)),
            ("untracked",pin("repo",ExternalIdentity::GitSha256,ExternalObjectKind::Commit)),
        ]{
            let entries=[("valid".into(),pin("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Commit)),(name.into(),bad)];
            assert!(s.pin_external_refs("main",b,&entries,"bad batch",2,8192).is_err());
            assert_eq!(s.to_structural_archive().unwrap(),before);
        }
        let c=s.record_tracked_git("main",b,"code",&"b".repeat(40),4096).unwrap();
        assert_eq!(s.audit_external_catalog(c,100,4096).unwrap().references,1);
    }
    #[test]
    fn individually_valid_branches_may_not_publish_incompatible_merge(){
        let mut s=VersionStore::new();let root=s.genesis();
        s.create_branch("agent",root).unwrap();
        let a=s.register_external_provider("main",root,"repo",spec(ExternalIdentity::GitSha1),4096).unwrap();
        let b=s.pin_external_refs("agent",root,&[("code".into(),pin("repo",ExternalIdentity::GitSha256,ExternalObjectKind::Commit))],
            "independent pin",1,4096).unwrap();
        assert!(s.audit_external_catalog(a,100,4096).is_ok());
        assert!(s.audit_external_catalog(b,100,4096).is_ok());
        let before=s.to_structural_archive().unwrap();
        assert!(s.merge_knowledge_checked("main",a,b,"inconsistent",KnowledgeLimits::default()).is_err());
        assert_eq!(s.to_structural_archive().unwrap(),before);
        let good=s.pin_external_refs("agent",b,&[("code".into(),pin("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Commit))],
            "compatible pin",1,4096).unwrap();
        let merged=s.merge_knowledge_checked("main",a,good,"compatible",KnowledgeLimits::default()).unwrap();
        assert_eq!(s.audit_external_catalog(merged,100,4096).unwrap().unregistered_references,0);
    }
    #[test]
    fn malformed_reserved_records_and_dangling_tracking_reject_checked_merge(){
        let mut s=VersionStore::new();let root=s.genesis();s.create_branch("agent",root).unwrap();
        let a=s.commit("agent",root,vec![Edit::Put(git_tracking_key("code").unwrap(),
            GitTracking::new("missing","refs/heads/main").unwrap().encode())],"unchecked").unwrap();
        assert!(s.audit_external_catalog(a,100,4096).is_err());
        assert!(s.merge_knowledge_checked("main",root,a,"fast forward",KnowledgeLimits::default()).is_err());
        assert_eq!(s.head("main").unwrap(),root);
        let b=s.commit("agent",a,vec![Edit::Put(external_provider_key("missing").unwrap(),b"malformed".to_vec())],"unchecked").unwrap();
        assert!(s.audit_external_catalog(b,100,4096).is_err());
    }
}
