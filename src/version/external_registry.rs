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
impl VersionStore{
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
        self.check_head(branch,expected)?;
        let key=external_provider_key(id)?;let bytes=spec.encode();charge(&key,&bytes,max)?;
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
        if let Some(old)=self.git_tracking(expected,name)?{
            if old==tracking{return Ok(expected);}
            return Err(invalid("Git tracking conflict"));
        }
        if let Some(pin)=self.external_ref(expected,name)?{
            if pin.storage()!=tracking.storage() || pin.identity()!=identity ||
                pin.kind()!=ExternalObjectKind::Commit{
                return Err(invalid("existing pin incompatible with Git tracking"));
            }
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
