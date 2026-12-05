//! Explicit, caller-owned external provider bindings. Only pinned metadata
//! enters the version store. Verification reads the external bytes in a
//! bounded stream; it never installs objects, fetches or writes Git refs.
use super::*;
use crate::blob::Sha1State;
use sha2::{Digest,Sha256};
use std::io::{self,BufRead,BufReader,Read,Write};
use std::path::{Path,PathBuf};
use std::process::{Command,Stdio};

#[derive(Debug)]
pub enum ExternalVerifyError{
    Reference(ExternalReferenceError),
    MissingReference,UnknownProvider,DuplicateProvider,WrongIdentity,
    MissingObject,WrongKind,HashMismatch,Limit,MalformedGitOutput,GitFailed,RetentionConflict,RemoteRejected,AuthenticationRejected,NetworkTimeout,IsolationUnavailable,IsolationFailed,
    Io(io::Error),
}
impl From<io::Error> for ExternalVerifyError{
    fn from(e:io::Error)->Self{Self::Io(e)}
}
impl From<ExternalReferenceError> for ExternalVerifyError{
    fn from(e:ExternalReferenceError)->Self{Self::Reference(e)}
}
impl ExternalVerifyError{
    pub fn code(&self)->&'static str{
        match self{
            Self::Reference(_)=>"invalid_reference",Self::MissingReference=>"missing_reference",
            Self::UnknownProvider=>"unknown_provider",Self::DuplicateProvider=>"duplicate_provider",
            Self::WrongIdentity=>"wrong_identity",Self::MissingObject=>"missing_object",
            Self::WrongKind=>"wrong_kind",Self::HashMismatch=>"hash_mismatch",Self::Limit=>"limit",
            Self::MalformedGitOutput=>"malformed_git_output",Self::GitFailed=>"git_failed",
            Self::RetentionConflict=>"retention_conflict",Self::RemoteRejected=>"remote_rejected",
            Self::AuthenticationRejected=>"authentication_rejected",Self::NetworkTimeout=>"network_timeout",
            Self::IsolationUnavailable=>"isolation_unavailable",Self::IsolationFailed=>"isolation_failed",
            Self::Io(_)=>"io_error",
        }
    }
}
type Result<T>=std::result::Result<T,ExternalVerifyError>;

/// A successful read establishes a hash match for the bytes observed at
/// this instant, not future availability, authenticity, ACL or ownership.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ExternalVerification{pub bytes:u64}
pub trait ExternalProvider{
    fn verify(&self,reference:&ExternalReference,max_bytes:u64)->Result<ExternalVerification>;
}

/// Git version management operations shared by the external executable
/// adapter and the optional fully native object/ref provider. Remote fetch
/// retains the returned commit before metadata publication.
pub trait GitVersionProvider:ExternalProvider{
    fn resolve_commit_ref(&self,storage:&str,identity:ExternalIdentity,git_ref:&str,max_bytes:u64)
        ->Result<ExternalReference>;
    fn retain(&self,reference:&ExternalReference,max_bytes:u64)->Result<String>;
    fn fetch_retained(&self,storage:&str,identity:ExternalIdentity,remote:&str,source:&str,max_bytes:u64)
        ->Result<ExternalReference>;
}

#[derive(Default)]
pub struct ExternalProviders{providers:BTreeMap<String,Box<dyn ExternalProvider>>}
impl ExternalProviders{
    pub fn new()->Self{Self::default()}
    /// Bind provider IDs in trusted host configuration, not from untrusted
    /// stored metadata. Never silently replace an existing binding.
    pub fn register(&mut self,id:&str,provider:impl ExternalProvider+'static)->Result<()>{
        external_reference_key(id)?;
        if self.providers.contains_key(id){return Err(ExternalVerifyError::DuplicateProvider);}
        self.providers.insert(id.into(),Box::new(provider));Ok(())
    }
    pub fn verify(&self,reference:&ExternalReference,max_bytes:u64)->Result<ExternalVerification>{
        self.providers.get(reference.storage()).ok_or(ExternalVerifyError::UnknownProvider)?
            .verify(reference,max_bytes)
    }
}
/// Do not let an incorrectly bound provider silently reinterpret a
/// returned OID under a different storage, identity domain or object kind.
fn check_git_observation(pin:&ExternalReference,storage:&str,identity:ExternalIdentity)->Result<()>{
    if pin.storage()!=storage||pin.identity()!=identity{return Err(ExternalVerifyError::WrongIdentity);}
    if pin.kind()!=ExternalObjectKind::Commit{return Err(ExternalVerifyError::WrongKind);}
    Ok(())
}
impl VersionStore{
    /// Build a metadata-only publication request for a verified local Git
    /// observation. Caller must publish against the same branch head.
    pub fn prepare_tracked_git_sync(&self,branch:&str,expected:&str,name:&str,provider_id:&str,
        provider:&dyn GitVersionProvider,max_bytes:u64)->Result<String>{
        self.prepare_git_sync_inner(branch,expected,name,provider_id,provider,max_bytes,false)
    }
    /// Explicit opt-in: create a GC root before publishing the metadata.
    pub fn prepare_retained_git_sync(&self,branch:&str,expected:&str,name:&str,provider_id:&str,
        provider:&dyn GitVersionProvider,max_bytes:u64)->Result<String>{
        self.prepare_git_sync_inner(branch,expected,name,provider_id,provider,max_bytes,true)
    }
    fn prepare_git_sync_inner(&self,branch:&str,expected:&str,name:&str,provider_id:&str,
        provider:&dyn GitVersionProvider,max_bytes:u64,retain:bool)->Result<String>{
        // These bounded identifier rules also make JSON interpolation safe.
        external_reference_key(branch)?;external_reference_key(name)?;
        external_provider_key(provider_id)?;
        if expected.is_empty()||(expected.len()>1&&expected.starts_with('0'))||
            !expected.bytes().all(|b|b.is_ascii_digit()){
            return Err(ExternalReferenceError::Invalid("commit id").into());
        }
        let at=CommitId(expected.parse().map_err(|_|ExternalReferenceError::Invalid("commit id"))?);
        self.check_head(branch,at).map_err(ExternalReferenceError::from)?;
        let (tracking,identity)=self.tracked_git_identity(at,name)?;
        if tracking.storage()!=provider_id{return Err(ExternalVerifyError::WrongIdentity);}
        let pin=provider.resolve_commit_ref(provider_id,identity,tracking.git_ref(),max_bytes)?;
        check_git_observation(&pin,provider_id,identity)?;
        if retain{provider.retain(&pin,max_bytes)?;}
        Ok(format!(r#"{{"op":"record_tracked_git","branch":"{branch}","expected":"{expected}","name":"{name}","oid":"{}"}}"#,pin.oid()))
    }
    /// Remote observation is explicitly host-authorized. The configured
    /// remote-tracking name selects the source branch, not the network URL.
    /// Fetch writes only a dedicated local staging ref and Git object store.
    pub fn prepare_remote_git_sync(&self,branch:&str,expected:&str,name:&str,provider_id:&str,
        provider:&dyn GitVersionProvider,remote:&str,max_bytes:u64)->Result<String>{
        external_reference_key(branch)?;external_reference_key(name)?;external_provider_key(provider_id)?;
        if expected.is_empty()||(expected.len()>1&&expected.starts_with('0'))||
            !expected.bytes().all(|b|b.is_ascii_digit()){
            return Err(ExternalReferenceError::Invalid("commit id").into());
        }
        let at=CommitId(expected.parse().map_err(|_|ExternalReferenceError::Invalid("commit id"))?);
        self.check_head(branch,at).map_err(ExternalReferenceError::from)?;
        let (tracking,identity)=self.tracked_git_identity(at,name)?;
        if tracking.storage()!=provider_id{return Err(ExternalVerifyError::WrongIdentity);}
        let tracked=tracking.git_ref().strip_prefix("refs/remotes/").ok_or(ExternalVerifyError::RemoteRejected)?;
        let (_,branch_name)=tracked.split_once('/').ok_or(ExternalVerifyError::RemoteRejected)?;
        let source=format!("refs/heads/{branch_name}");
        external_registry::validate_git_tracking_ref(&source)?;
        let pin=provider.fetch_retained(provider_id,identity,remote,&source,max_bytes)?;
        check_git_observation(&pin,provider_id,identity)?;
        Ok(format!(r#"{{"op":"record_tracked_git","branch":"{branch}","expected":"{expected}","name":"{name}","oid":"{}"}}"#,pin.oid()))
    }
    /// Keep a historical BLOB alive under a separate protected external
    /// directory. This does not add payloads or commits to RustedDuck.
    pub fn retain_external_blob_at_id(&self,id:&str,name:&str,provider_id:&str,
        source:&LocalBlobProvider,retained:&LocalBlobProvider,max_bytes:u64)->Result<ExternalVerification>{
        if id.is_empty()||(id.len()>1&&id.starts_with('0'))||!id.bytes().all(|b|b.is_ascii_digit()){
            return Err(ExternalReferenceError::Invalid("commit id").into());
        }
        let at=CommitId(id.parse().map_err(|_|ExternalReferenceError::Invalid("commit id"))?);
        let reference=self.external_ref(at,name)?.ok_or(ExternalVerifyError::MissingReference)?;
        if reference.storage()!=provider_id{return Err(ExternalVerifyError::WrongIdentity);}
        source.retain_in(&reference,retained,max_bytes)
    }
    /// Retain an already recorded historical object using an explicitly
    /// bound local Git repository. This does not publish a new MVC commit.
    pub fn retain_external_git_at_id(&self,id:&str,name:&str,provider_id:&str,
        provider:&dyn GitVersionProvider,max_bytes:u64)->Result<String>{
        if id.is_empty()||(id.len()>1&&id.starts_with('0'))||!id.bytes().all(|b|b.is_ascii_digit()){
            return Err(ExternalReferenceError::Invalid("commit id").into());
        }
        let at=CommitId(id.parse().map_err(|_|ExternalReferenceError::Invalid("commit id"))?);
        let reference=self.external_ref(at,name)?.ok_or(ExternalVerifyError::MissingReference)?;
        if reference.storage()!=provider_id{return Err(ExternalVerifyError::WrongIdentity);}
        provider.retain(&reference,max_bytes)
    }
    /// Decimal local commit ID for CLI callers. Not a Git object ID.
    pub fn verify_external_ref_at_id(&self,id:&str,name:&str,providers:&ExternalProviders,max_bytes:u64)
        ->Result<ExternalVerification>{
        if id.is_empty() || (id.len()>1 && id.starts_with('0')) || !id.bytes().all(|b|b.is_ascii_digit()){
            return Err(ExternalReferenceError::Invalid("commit id").into());
        }
        let at=CommitId(id.parse().map_err(|_|ExternalReferenceError::Invalid("commit id"))?);
        self.verify_external_ref(at,name,providers,max_bytes)
    }
    pub fn verify_external_ref(&self,at:CommitId,name:&str,providers:&ExternalProviders,max_bytes:u64)
        ->Result<ExternalVerification>{
        let reference=self.external_ref(at,name)?.ok_or(ExternalVerifyError::MissingReference)?;
        providers.verify(&reference,max_bytes)
    }
}

pub(super) fn hex_matches(bytes:&[u8],expected:&str)->bool{
    const HEX:&[u8;16]=b"0123456789abcdef";
    expected.len()==bytes.len()*2 && bytes.iter().zip(expected.as_bytes().chunks_exact(2))
        .all(|(&b,p)|p[0]==HEX[usize::from(b>>4)] && p[1]==HEX[usize::from(b&15)])
}
fn read_exact_bytes(reader:&mut impl Read,mut left:u64,mut consume:impl FnMut(&[u8]))->Result<()>{
    let mut block=[0u8;64*1024];
    while left>0{
        let n=left.min(block.len() as u64) as usize;
        reader.read_exact(&mut block[..n])?;
        consume(&block[..n]);left-=n as u64;
    }
    Ok(())
}
fn require_eof(reader:&mut impl Read)->Result<()>{
    let mut extra=[0u8;1];
    if reader.read(&mut extra)?!=0{return Err(ExternalVerifyError::MalformedGitOutput);}
    Ok(())
}

/// Trusted local, content-addressed directory, one regular file per
/// lower-case raw SHA-256 digest. Directory security is host-owned.
pub struct LocalBlobProvider{root:PathBuf}
impl LocalBlobProvider{
    pub fn new(root:impl AsRef<Path>)->Result<Self>{
        let root=root.as_ref().canonicalize()?;
        if !root.is_dir(){return Err(ExternalVerifyError::WrongKind);}
        Ok(Self{root})
    }
}
impl LocalBlobProvider{
    /// Hard-link immutable content into a protected external root. Existing
    /// valid retained objects are idempotent, even after source removal.
    /// No replacement. Same-device retention shares the inode; cross-device
    /// retention uses a bounded verified copy into the external directory.
    pub fn retain_in(&self,reference:&ExternalReference,retained:&LocalBlobProvider,max_bytes:u64)
        ->Result<ExternalVerification>{
        if self.root==retained.root{return Err(ExternalVerifyError::RetentionConflict);}
        match retained.verify(reference,max_bytes){
            Ok(found)=>{
                retained.sync_retained(reference)?;return Ok(found);
            },
            Err(ExternalVerifyError::MissingObject)=>{},
            Err(e)=>return Err(e),
        }
        self.verify(reference,max_bytes)?;
        let target=retained.root.join(reference.oid());
        match std::fs::hard_link(self.root.join(reference.oid()),&target){
            Ok(())=>{},
            Err(e) if e.kind()==io::ErrorKind::AlreadyExists=>{},
            Err(e) if e.kind()==io::ErrorKind::CrossesDevices=>{
                self.copy_retained(reference,retained,max_bytes)?;
            },
            Err(e)=>return Err(e.into()),
        }
        let result=retained.verify(reference,max_bytes)?;
        retained.sync_retained(reference)?;
        Ok(result)
    }
    fn sync_retained(&self,reference:&ExternalReference)->Result<()>{
        std::fs::File::open(self.root.join(reference.oid()))?.sync_all()?;
        #[cfg(unix)]
        std::fs::File::open(&self.root)?.sync_all()?;
        Ok(())
    }
    fn copy_retained(&self,reference:&ExternalReference,retained:&LocalBlobProvider,max_bytes:u64)->Result<()>{
        if reference.identity()!=ExternalIdentity::BlobSha256{return Err(ExternalVerifyError::WrongIdentity);}
        let from=self.root.join(reference.oid());
        let meta=std::fs::symlink_metadata(&from)?;
        if !meta.file_type().is_file(){return Err(ExternalVerifyError::WrongKind);}
        let mut input=std::fs::File::open(from)?;
        let meta=input.metadata()?;
        if !meta.is_file(){return Err(ExternalVerifyError::WrongKind);}
        let size=meta.len();
        if size>max_bytes{return Err(ExternalVerifyError::Limit);}
        let mut nonce=[0u8;16];getrandom::getrandom(&mut nonce).map_err(|_|ExternalVerifyError::RetentionConflict)?;
        let suffix=nonce.iter().map(|b|format!("{b:02x}")).collect::<Vec<_>>().join("");
        let path=retained.root.join(format!(".rd-copy-{suffix}"));
        let mut options=std::fs::OpenOptions::new();options.create_new(true).write(true);
        #[cfg(unix)]
        {use std::os::unix::fs::OpenOptionsExt;options.mode(0o600);}
        let mut output=options.open(&path)?;
        struct Temp(PathBuf);
        impl Drop for Temp{fn drop(&mut self){let _=std::fs::remove_file(&self.0);}}
        let temp=Temp(path);
        let mut hash=Sha256::new();let mut remaining=size;let mut block=[0u8;64*1024];
        while remaining>0{
            let count=remaining.min(block.len() as u64) as usize;
            input.read_exact(&mut block[..count])?;
            hash.update(&block[..count]);output.write_all(&block[..count])?;
            remaining-=count as u64;
        }
        let mut extra=[0u8;1];
        if input.read(&mut extra)?!=0||!hex_matches(&hash.finalize(),reference.oid()){
            return Err(ExternalVerifyError::HashMismatch);
        }
        output.sync_all()?;drop(output);
        // Link within the destination filesystem for atomic no-replace
        // publication. Never rename over a pre-existing retained object.
        match std::fs::hard_link(&temp.0,retained.root.join(reference.oid())){
            Ok(())=>{},
            Err(e) if e.kind()==io::ErrorKind::AlreadyExists=>{},
            Err(e)=>return Err(e.into()),
        }
        drop(temp);
        Ok(())
    }
}
impl ExternalProvider for LocalBlobProvider{
    fn verify(&self,reference:&ExternalReference,max_bytes:u64)->Result<ExternalVerification>{
        if reference.identity()!=ExternalIdentity::BlobSha256{return Err(ExternalVerifyError::WrongIdentity);}
        let path=self.root.join(reference.oid());
        let meta=match std::fs::symlink_metadata(&path){
            Ok(m)=>m,Err(e) if e.kind()==io::ErrorKind::NotFound=>return Err(ExternalVerifyError::MissingObject),
            Err(e)=>return Err(e.into()),
        };
        if !meta.file_type().is_file(){return Err(ExternalVerifyError::WrongKind);}
        let mut file=std::fs::File::open(path)?;
        let meta=file.metadata()?;
        if !meta.is_file(){return Err(ExternalVerifyError::WrongKind);}
        let size=meta.len();
        if size>max_bytes{return Err(ExternalVerifyError::Limit);}
        let mut hash=Sha256::new();
        read_exact_bytes(&mut file,size,|b|hash.update(b))?;
        let mut extra=[0u8;1];
        if file.read(&mut extra)?!=0{return Err(ExternalVerifyError::HashMismatch);}
        if !hex_matches(&hash.finalize(),reference.oid()){return Err(ExternalVerifyError::HashMismatch);}
        Ok(ExternalVerification{bytes:size})
    }
}

/// Read-only adapter for an existing local Git repository (actual .git or
/// bare directory). Git handles loose/packed objects and alternates; the
/// Rust verifier independently computes the pinned object hash. No shell,
/// revision expressions, replacement objects, lazy fetch or network.
pub struct LocalGitProvider{git_dir:PathBuf}
impl LocalGitProvider{
    pub fn new(git_dir:impl AsRef<Path>)->Result<Self>{
        let git_dir=git_dir.as_ref().canonicalize()?;
        if !git_dir.is_dir(){return Err(ExternalVerifyError::WrongKind);}
        Ok(Self{git_dir})
    }
    fn base_command(&self)->Command{
        let mut cmd=Command::new("git");
        for (key,_) in std::env::vars_os(){
            if key.to_string_lossy().to_ascii_uppercase().starts_with("GIT_"){cmd.env_remove(key);}
        }
        cmd.env("GIT_NO_LAZY_FETCH","1").env("GIT_CONFIG_NOSYSTEM","1")
            .env("GIT_CONFIG_GLOBAL",if cfg!(windows){"NUL"}else{"/dev/null"})
            .env("GIT_TERMINAL_PROMPT","0")
            .arg("--no-replace-objects").arg("--git-dir").arg(&self.git_dir)
            .args(["-c","protocol.allow=never"]);
        cmd
    }
    /// Create an immutable local GC root for an independently checked
    /// Git object. Never replace or delete an existing reference.
    pub fn retain(&self,reference:&ExternalReference,max_bytes:u64)->Result<String>{
        self.verify(reference,max_bytes)?;
        self.retain_verified(reference)
    }
    // A dangling symbolic ref is NOT absent: Git's null-old-OID CAS
    // may replace one even with --no-deref. Check before any mutation.
    // The host must exclude concurrent arbitrary ref writers in our
    // managed namespace; the CLI's OID CAS alone cannot express this
    // symbolic-target precondition atomically on all supported Git versions.
    fn require_direct_or_absent(&self,name:&str)->Result<()>{
        let status=self.base_command().args(["symbolic-ref","--no-recurse","-q",name])
            .stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status()?;
        match status.code(){
            Some(1)=>Ok(()),
            Some(0)=>Err(ExternalVerifyError::RetentionConflict),
            _=>Err(ExternalVerifyError::GitFailed),
        }
    }
    fn retain_verified(&self,reference:&ExternalReference)->Result<String>{
        if reference.identity()==ExternalIdentity::BlobSha256{return Err(ExternalVerifyError::WrongIdentity);}
        let name=format!("refs/rustedduck/retained/{}",reference.oid());
        self.require_direct_or_absent(&name)?;
        let absent="0".repeat(reference.oid().len());
        // CAS against an absent ref; --no-deref avoids writing through
        // a symbolic reference. No user-supplied revision expressions.
        let created=self.base_command().args(["-c",if cfg!(windows){"core.hooksPath=NUL"}else{"core.hooksPath=/dev/null"},
            "update-ref","--no-deref",&name,reference.oid(),&absent])
            .stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status()?;
        // Both a fresh creation and an existing identical direct ref
        // must pass the postcondition. Never overwrite a conflict.
        self.require_direct_or_absent(&name)?;
        let mut child=self.base_command().args(["show-ref","--verify","--hash","--",&name])
            .stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn()?;
        let mut bytes=Vec::new();
        let read=child.stdout.take().ok_or(ExternalVerifyError::GitFailed)
            .and_then(|stdout|stdout.take(129).read_to_end(&mut bytes).map_err(ExternalVerifyError::Io));
        if read.is_err()||bytes.len()>=129{
            let _=child.kill();let _=child.wait();read?;
            return Err(ExternalVerifyError::MalformedGitOutput);
        }
        if !child.wait()?.success(){
            return Err(if created.success(){ExternalVerifyError::RetentionConflict}else{ExternalVerifyError::GitFailed});
        }
        if bytes!=format!("{}\n",reference.oid()).as_bytes(){return Err(ExternalVerifyError::RetentionConflict);}
        Ok(name)
    }
    fn command(&self)->Command{
        let mut cmd=self.base_command();
        cmd.args(["cat-file","--batch"]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
        cmd
    }
    /// Fetch one explicit remote branch into an isolated, random staging
    /// ref. No FETCH_HEAD, tags, submodules, pruning or local branch writes.
    /// Host must trust repository configuration and remote. HTTPS or an
    /// absolute local path for local mirrors; no arbitrary remote helpers.
    pub fn fetch_retained(&self,storage:&str,identity:ExternalIdentity,remote:&str,
        source:&str,max_bytes:u64)->Result<ExternalReference>{
        external_provider_key(storage)?;
        external_registry::validate_git_tracking_ref(source)?;
        if !source.starts_with("refs/heads/")||identity==ExternalIdentity::BlobSha256{
            return Err(ExternalVerifyError::RemoteRejected);
        }
        let https=remote.strip_prefix("https://").is_some_and(|tail|{
            let host=tail.split('/').next().unwrap_or("");
            !host.is_empty()&&!remote.bytes().any(|b|b.is_ascii_whitespace()||b.is_ascii_control()||
                matches!(b,b'@'|b'?'|b'#'|b'\\'))&&!host.starts_with('-')
        });
        let file=Path::new(remote).is_absolute() && Path::new(remote).is_dir();
        if (!https&&!file)||remote.len()>4096{return Err(ExternalVerifyError::RemoteRejected);}
        let mut nonce=[0u8;16];getrandom::getrandom(&mut nonce).map_err(|_|ExternalVerifyError::GitFailed)?;
        let hex=nonce.iter().map(|b|format!("{b:02x}")).collect::<Vec<_>>().join("");
        let stage=format!("refs/rustedduck/fetch/{hex}");
        self.require_direct_or_absent(&stage)?;
        let refspec=format!("{source}:{stage}");
        let transport=if https{"protocol.https.allow=always"}else{"protocol.file.allow=always"};
        let status=self.base_command().args(["-c",transport,"-c","fetch.fsckObjects=true",
            "-c",if cfg!(windows){"core.hooksPath=NUL"}else{"core.hooksPath=/dev/null"},
            "-c","http.followRedirects=false","-c","http.sslVerify=true",
            "fetch","--no-tags","--no-write-fetch-head","--no-recurse-submodules",
            "--no-auto-maintenance","--no-prune","--refmap=","--",remote,&refspec])
            .stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status()?;
        if !status.success(){return Err(ExternalVerifyError::GitFailed);}
        let pin=self.resolve_direct_commit(storage,identity,&stage,max_bytes)?;
        self.retain_verified(&pin)?;
        // Delete only our own temporary ref with the expected OID. Failure
        // leaves a harmless GC root; never drop the retained reference.
        self.require_direct_or_absent(&stage)?;
        let cleaned=self.base_command().args(["-c",if cfg!(windows){"core.hooksPath=NUL"}else{"core.hooksPath=/dev/null"},
            "update-ref","--no-deref","-d",&stage,pin.oid()])
            .stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status()?;
        if !cleaned.success(){return Err(ExternalVerifyError::RetentionConflict);}
        Ok(pin)
    }
    /// Resolve exactly one configured branch/ref; verify the returned
    /// immutable commit independently. Never fetch, checkout or mutate.
    pub fn resolve_commit_ref(&self,storage:&str,identity:ExternalIdentity,git_ref:&str,max_bytes:u64)
        ->Result<ExternalReference>{
        external_registry::validate_git_tracking_ref(git_ref)?;
        self.resolve_direct_commit(storage,identity,git_ref,max_bytes)
    }
    fn resolve_direct_commit(&self,storage:&str,identity:ExternalIdentity,git_ref:&str,max_bytes:u64)
        ->Result<ExternalReference>{
        if identity==ExternalIdentity::BlobSha256{return Err(ExternalVerifyError::WrongIdentity);}
        self.require_direct_or_absent(git_ref)?;
        let mut child=self.base_command().args(["show-ref","--verify","--hash","--",git_ref])
            .stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn()?;
        let mut bytes=Vec::new();
        let read=child.stdout.take().ok_or(ExternalVerifyError::GitFailed)
            .and_then(|stdout|stdout.take(129).read_to_end(&mut bytes).map_err(ExternalVerifyError::Io));
        if read.is_err()||bytes.len()>=129{
            let _=child.kill();let _=child.wait();
            read?;return Err(ExternalVerifyError::MalformedGitOutput);
        }
        if !child.wait()?.success(){return Err(ExternalVerifyError::GitFailed);}
        if bytes.pop()!=Some(b'\n'){return Err(ExternalVerifyError::MalformedGitOutput);}
        let oid=std::str::from_utf8(&bytes).map_err(|_|ExternalVerifyError::MalformedGitOutput)?;
        let pin=ExternalReference::new(storage,identity,ExternalObjectKind::Commit,oid)?;
        self.require_direct_or_absent(git_ref)?;
        self.verify(&pin,max_bytes)?;
        Ok(pin)
    }

}
impl GitVersionProvider for LocalGitProvider{
    fn resolve_commit_ref(&self,storage:&str,identity:ExternalIdentity,git_ref:&str,max_bytes:u64)->Result<ExternalReference>{
        LocalGitProvider::resolve_commit_ref(self,storage,identity,git_ref,max_bytes)
    }
    fn retain(&self,reference:&ExternalReference,max_bytes:u64)->Result<String>{
        LocalGitProvider::retain(self,reference,max_bytes)
    }
    fn fetch_retained(&self,storage:&str,identity:ExternalIdentity,remote:&str,source:&str,max_bytes:u64)->Result<ExternalReference>{
        LocalGitProvider::fetch_retained(self,storage,identity,remote,source,max_bytes)
    }
}
fn verify_git_stream(reader:&mut impl BufRead,reference:&ExternalReference,max_bytes:u64)
    ->Result<ExternalVerification>{
    let mut header=Vec::new();
    (&mut *reader).take(256).read_until(b'\n',&mut header)?;
    if header.pop()!=Some(b'\n'){return Err(ExternalVerifyError::MalformedGitOutput);}
    let line=std::str::from_utf8(&header).map_err(|_|ExternalVerifyError::MalformedGitOutput)?;
    let fields:Vec<_>=line.split(' ').collect();
    if fields.as_slice()==[reference.oid(),"missing"]{
        require_eof(reader)?;return Err(ExternalVerifyError::MissingObject);
    }
    if fields.len()!=3 || fields[0]!=reference.oid(){return Err(ExternalVerifyError::MalformedGitOutput);}
    if fields[1]!=reference.kind().as_str(){return Err(ExternalVerifyError::WrongKind);}
    let size=fields[2].parse::<u64>().map_err(|_|ExternalVerifyError::MalformedGitOutput)?;
    if fields[2]!=size.to_string(){return Err(ExternalVerifyError::MalformedGitOutput);}
    if size>max_bytes{return Err(ExternalVerifyError::Limit);}
    // Git hashes the object type, decimal body length, NUL, then raw bytes.
    let prefix=format!("{} {}\0",reference.kind().as_str(),size);
    let matches=match reference.identity(){
        ExternalIdentity::GitSha1=>{
            let mut hash=Sha1State::new();hash.update(prefix.as_bytes());
            read_exact_bytes(reader,size,|b|hash.update(b))?;
            hex_matches(&hash.finish(),reference.oid())
        }
        ExternalIdentity::GitSha256=>{
            let mut hash=Sha256::new();hash.update(prefix.as_bytes());
            read_exact_bytes(reader,size,|b|hash.update(b))?;
            hex_matches(&hash.finalize(),reference.oid())
        }
        ExternalIdentity::BlobSha256=>return Err(ExternalVerifyError::WrongIdentity),
    };
    let mut ending=[0u8;1];reader.read_exact(&mut ending)?;
    if ending[0]!=b'\n'{return Err(ExternalVerifyError::MalformedGitOutput);}
    require_eof(reader)?;
    if !matches{return Err(ExternalVerifyError::HashMismatch);}
    Ok(ExternalVerification{bytes:size})
}
impl ExternalProvider for LocalGitProvider{
    fn verify(&self,reference:&ExternalReference,max_bytes:u64)->Result<ExternalVerification>{
        if reference.identity()==ExternalIdentity::BlobSha256{return Err(ExternalVerifyError::WrongIdentity);}
        let mut child=self.command().spawn()?;
        let result=(||{
            let mut stdin=child.stdin.take().ok_or(ExternalVerifyError::GitFailed)?;
            writeln!(stdin,"{}",reference.oid())?;drop(stdin);
            let stdout=child.stdout.take().ok_or(ExternalVerifyError::GitFailed)?;
            verify_git_stream(&mut BufReader::new(stdout),reference,max_bytes)
        })();
        // On a bounded-read error the child may be blocked on its pipe.
        // On success/missing the entire single response has been consumed.
        if !matches!(&result,Ok(_)|Err(ExternalVerifyError::MissingObject)){
            let _=child.kill();
            let _=child.wait();
            return result;
        }
        if !child.wait()?.success(){return Err(ExternalVerifyError::GitFailed);}
        result
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use std::io::Cursor;
    use std::sync::atomic::{AtomicU64,Ordering};
    static NEXT:AtomicU64=AtomicU64::new(0);
    struct Temp(PathBuf);
    impl Temp{
        fn new()->Self{
            let root=std::env::temp_dir();
            loop{
                let path=root.join(format!("rd-external-{}-{}",std::process::id(),NEXT.fetch_add(1,Ordering::Relaxed)));
                match std::fs::create_dir(&path){
                    Ok(())=>return Self(path),Err(e) if e.kind()==io::ErrorKind::AlreadyExists=>continue,
                    Err(e)=>panic!("{e}"),
                }
            }
        }
    }
    impl Drop for Temp{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
    fn hex(bytes:&[u8])->String{bytes.iter().map(|b|format!("{b:02x}")).collect::<Vec<_>>().join("")}
    #[test]
    fn streaming_sha1_matches_known_vectors_and_split_boundaries(){
        let mut h=Sha1State::new();for b in b"abc"{h.update(&[*b]);}
        assert_eq!(hex(&h.finish()),"a9993e364706816aba3e25717850c26c9cd0d89d");
        let body=vec![b'a';1_000_000];
        for n in [1,55,56,63,64,65,4096]{
            let mut h=Sha1State::new();for block in body.chunks(n){h.update(block);}
            assert_eq!(hex(&h.finish()),"34aa973cd4c4daa4f61eeb2bdbad27316534016f");
        }
    }
    #[test]
    fn blob_pin_verifies_and_detects_changes_limits_and_absence(){
        let temp=Temp::new();let payload=b"external bytes";
        let oid=hex(&Sha256::digest(payload));
        let path=temp.0.join(&oid);std::fs::write(&path,payload).unwrap();
        let value=ExternalReference::new("objects",ExternalIdentity::BlobSha256,ExternalObjectKind::Blob,&oid).unwrap();
        let mut store=VersionStore::new();let root=store.genesis();
        let at=store.pin_external_refs("main",root,&[("report".into(),value)],"pin",1,4096).unwrap();
        let mut registry=ExternalProviders::new();
        assert!(matches!(store.verify_external_ref(at,"report",&registry,100),Err(ExternalVerifyError::UnknownProvider)));
        registry.register("objects",LocalBlobProvider::new(&temp.0).unwrap()).unwrap();
        assert!(matches!(registry.register("objects",LocalBlobProvider::new(&temp.0).unwrap()),Err(ExternalVerifyError::DuplicateProvider)));
        assert_eq!(store.verify_external_ref(at,"report",&registry,100).unwrap().bytes,payload.len() as u64);
        assert!(matches!(store.verify_external_ref(at,"report",&registry,1),Err(ExternalVerifyError::Limit)));
        std::fs::write(&path,b"tampered").unwrap();
        assert!(matches!(store.verify_external_ref(at,"report",&registry,100),Err(ExternalVerifyError::HashMismatch)));
        std::fs::remove_file(path).unwrap();
        assert!(matches!(store.verify_external_ref(at,"report",&registry,100),Err(ExternalVerifyError::MissingObject)));
        assert_eq!(store.head("main").unwrap(),at);
    }
    #[test]
    fn git_wire_checks_oid_kind_length_content_and_framing(){
        let data=b"abc";
        for identity in [ExternalIdentity::GitSha1,ExternalIdentity::GitSha256]{
            let oid=match identity{
                ExternalIdentity::GitSha1=>"f2ba8f84ab5c1bce84a7b441cb1959cfc7093b7f".to_owned(),
                _=>hex(&Sha256::digest(b"blob 3\0abc")),
            };
            let reference=ExternalReference::new("repo",identity,ExternalObjectKind::Blob,&oid).unwrap();
            let wire=|kind:&str,body:&[u8]|{
                let mut out=format!("{oid} {kind} 3\n").into_bytes();out.extend(body);out.push(b'\n');out
            };
            assert_eq!(verify_git_stream(&mut Cursor::new(wire("blob",data)),&reference,3).unwrap().bytes,3);
            assert!(matches!(verify_git_stream(&mut Cursor::new(wire("blob",b"xyz")),&reference,3),Err(ExternalVerifyError::HashMismatch)));
            assert!(matches!(verify_git_stream(&mut Cursor::new(wire("tree",data)),&reference,3),Err(ExternalVerifyError::WrongKind)));
            assert!(matches!(verify_git_stream(&mut Cursor::new(wire("blob",data)),&reference,2),Err(ExternalVerifyError::Limit)));
            let mut extra=wire("blob",data);extra.push(b'x');
            assert!(verify_git_stream(&mut Cursor::new(extra),&reference,3).is_err());
        }
    }
    #[test]
    fn local_git_reads_loose_and_packed_objects_if_git_available(){
        if Command::new("git").arg("--version").output().is_err(){return;}
        let temp=Temp::new();
        assert!(Command::new("git").args(["init","--bare","--object-format=sha1"])
            .arg(&temp.0).output().unwrap().status.success());
        let mut child=Command::new("git").arg("--git-dir").arg(&temp.0)
            .args(["hash-object","-w","--stdin"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(b"abc").unwrap();
        let result=child.wait_with_output().unwrap();assert!(result.status.success());
        let oid=std::str::from_utf8(&result.stdout).unwrap().trim();
        let value=ExternalReference::new("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Blob,oid).unwrap();
        let provider=LocalGitProvider::new(&temp.0).unwrap();
        assert_eq!(provider.verify(&value,3).unwrap().bytes,3);
        // pack-objects --all would omit an unreachable blob; supply its ID.
        let mut pack=Command::new("git").arg("--git-dir").arg(&temp.0)
            .args(["pack-objects","--non-empty"]).arg(temp.0.join("objects/pack/pack"))
            .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        writeln!(pack.stdin.take().unwrap(),"{oid}").unwrap();
        assert!(pack.wait_with_output().unwrap().status.success());
        std::fs::remove_file(temp.0.join("objects").join(&oid[..2]).join(&oid[2..])).unwrap();
        assert_eq!(provider.verify(&value,3).unwrap().bytes,3);
    }
}

#[cfg(test)]
mod retention_tests{
    use super::*;
    #[test]
    fn retained_git_blob_survives_gc_and_is_idempotent(){
        if Command::new("git").arg("--version").output().is_err(){return;}
        let path=std::env::temp_dir().join(format!("rd-retain-{}-{}",std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        std::fs::create_dir(&path).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
        let _cleanup=Cleanup(path.clone());
        assert!(Command::new("git").args(["init","--bare","--object-format=sha1"])
            .arg(&path).output().unwrap().status.success());
        let git=LocalGitProvider::new(&path).unwrap();
        let make=|body:&[u8]|{
            let mut child=git.base_command().args(["hash-object","-w","--stdin"])
                .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
            child.stdin.take().unwrap().write_all(body).unwrap();
            let out=child.wait_with_output().unwrap();assert!(out.status.success());
            ExternalReference::new("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Blob,
                std::str::from_utf8(&out.stdout).unwrap().trim()).unwrap()
        };
        let pin=make(b"abc");let other=make(b"def");
        let name=format!("refs/rustedduck/retained/{}",pin.oid());
        assert!(git.base_command().args(["symbolic-ref",&name,"refs/heads/does-not-exist"])
            .status().unwrap().success());
        // Git update-ref --no-deref with a zero old OID alone would
        // overwrite this dangling symbolic ref. Reject before mutation.
        assert!(matches!(git.retain(&pin,3),Err(ExternalVerifyError::RetentionConflict)));
        let symbolic=git.base_command().args(["symbolic-ref","--no-recurse",&name]).output().unwrap();
        assert!(symbolic.status.success());assert_eq!(symbolic.stdout,b"refs/heads/does-not-exist\n");
        assert!(git.base_command().args(["symbolic-ref","--delete",&name]).status().unwrap().success());
        let refname=git.retain(&pin,3).unwrap();
        assert_eq!(git.retain(&pin,3).unwrap(),refname);
        assert!(git.base_command().args(["gc","--prune=now"]).output().unwrap().status.success());
        assert_eq!(git.verify(&pin,3).unwrap().bytes,3);
        assert!(git.verify(&other,3).is_err());
    }
}

#[cfg(test)]
mod external_remote_blob_tests{
    use super::*;
    struct Temp(PathBuf);
    impl Temp{
        fn new()->Self{
            let path=std::env::temp_dir().join(format!("rd-remote-{}-{}",std::process::id(),
                std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
            std::fs::create_dir(&path).unwrap();Self(path)
        }
    }
    impl Drop for Temp{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
    #[test]
    fn retained_blob_survives_source_unlink_and_is_idempotent(){
        let t=Temp::new();let a=t.0.join("source");let b=t.0.join("retained");
        std::fs::create_dir(&a).unwrap();std::fs::create_dir(&b).unwrap();
        let oid="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
        std::fs::write(a.join(oid),b"abc").unwrap();
        let reference=ExternalReference::new("objects",ExternalIdentity::BlobSha256,ExternalObjectKind::Blob,oid).unwrap();
        let source=LocalBlobProvider::new(&a).unwrap();let retained=LocalBlobProvider::new(&b).unwrap();
        assert_eq!(source.retain_in(&reference,&retained,3).unwrap().bytes,3);
        std::fs::remove_file(a.join(oid)).unwrap();
        assert_eq!(source.retain_in(&reference,&retained,3).unwrap().bytes,3);
        assert_eq!(retained.verify(&reference,3).unwrap().bytes,3);
    }
    #[test]
    fn remote_fetch_only_managed_refs_and_preserves_old_revision(){
        if Command::new("git").arg("--version").output().is_err(){return;}
        let t=Temp::new();let a=t.0.join("remote");let b=t.0.join("local");
        for path in [&a,&b]{
            assert!(Command::new("git").args(["init","--bare","--object-format=sha1"])
                .arg(path).output().unwrap().status.success());
        }
        let remote=LocalGitProvider::new(&a).unwrap();
        let tree=remote.base_command().arg("mktree").stdin(Stdio::null()).output().unwrap();
        assert!(tree.status.success());let tree=std::str::from_utf8(&tree.stdout).unwrap().trim();
        let commit=|msg:&str|{
            let out=remote.base_command().args(["-c","user.name=Test","-c","user.email=test@example.invalid",
                "commit-tree",tree,"-m",msg]).output().unwrap();
            assert!(out.status.success());
            let oid=std::str::from_utf8(&out.stdout).unwrap().trim().to_owned();
            assert!(remote.base_command().args(["update-ref","refs/heads/main",&oid]).status().unwrap().success());oid
        };
        let one=commit("first");let local=LocalGitProvider::new(&b).unwrap();
        let pin=local.fetch_retained("repo",ExternalIdentity::GitSha1,a.to_str().unwrap(),"refs/heads/main",8192).unwrap();
        assert_eq!(pin.oid(),one);
        let two=commit("second");assert_ne!(one,two);
        let next=local.fetch_retained("repo",ExternalIdentity::GitSha1,a.to_str().unwrap(),"refs/heads/main",8192).unwrap();
        assert_eq!(next.oid(),two);
        assert!(local.base_command().args(["gc","--prune=now"]).output().unwrap().status.success());
        assert!(local.verify(&pin,8192).is_ok());
        let refs=local.base_command().arg("show-ref").output().unwrap();
        let refs=std::str::from_utf8(&refs.stdout).unwrap();
        assert!(refs.lines().all(|line|line.contains(" refs/rustedduck/retained/")));
        assert!(!b.join("FETCH_HEAD").exists());
    }
}

#[cfg(test)]
mod external_copy_tests{
    use super::*;
    #[test]
    fn bounded_verified_copy_never_publishes_invalid_content(){
        let path=std::env::temp_dir().join(format!("rd-copy-{}-{}",std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        std::fs::create_dir(&path).unwrap();
        struct Temp(PathBuf);
        impl Drop for Temp{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
        let _cleanup=Temp(path.clone());
        let a=path.join("a");let b=path.join("b");
        std::fs::create_dir(&a).unwrap();std::fs::create_dir(&b).unwrap();
        let oid="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
        let reference=ExternalReference::new("objects",ExternalIdentity::BlobSha256,ExternalObjectKind::Blob,oid).unwrap();
        let source=LocalBlobProvider::new(&a).unwrap();let target=LocalBlobProvider::new(&b).unwrap();
        std::fs::write(a.join(oid),b"bad").unwrap();
        assert!(matches!(source.copy_retained(&reference,&target,3),Err(ExternalVerifyError::HashMismatch)));
        assert!(!b.join(oid).exists());assert_eq!(std::fs::read_dir(&b).unwrap().count(),0);
        std::fs::write(a.join(oid),b"abc").unwrap();
        assert!(matches!(source.copy_retained(&reference,&target,2),Err(ExternalVerifyError::Limit)));
        source.copy_retained(&reference,&target,3).unwrap();
        assert_eq!(target.verify(&reference,3).unwrap().bytes,3);
        std::fs::write(a.join(oid),b"bad").unwrap();
        assert_eq!(source.retain_in(&reference,&target,3).unwrap().bytes,3);
        assert_eq!(std::fs::read_dir(&b).unwrap().count(),1);
    }
}

#[cfg(test)]
mod observation_boundary_tests{
    use super::*;
    struct WrongReceipt(ExternalReference);
    impl ExternalProvider for WrongReceipt{
        fn verify(&self,_:&ExternalReference,_:u64)->Result<ExternalVerification>{panic!("unexpected verify")}
    }
    impl GitVersionProvider for WrongReceipt{
        fn resolve_commit_ref(&self,_:&str,_:ExternalIdentity,_:&str,_:u64)->Result<ExternalReference>{Ok(self.0.clone())}
        fn retain(&self,_:&ExternalReference,_:u64)->Result<String>{panic!("must reject before retention")}
        fn fetch_retained(&self,_:&str,_:ExternalIdentity,_:&str,_:&str,_:u64)->Result<ExternalReference>{Ok(self.0.clone())}
    }
    #[test]
    fn mismatched_provider_receipts_cannot_be_reinterpreted_as_tracked_commits(){
        let mut s=VersionStore::new();let root=s.genesis();
        let reg=s.register_external_provider("main",root,"repo",ExternalProviderSpec{identity:ExternalIdentity::GitSha1},4096).unwrap();
        let at=s.track_git_ref("main",reg,"code",GitTracking::new("repo","refs/remotes/origin/main").unwrap(),4096).unwrap();
        let expected=at.0.to_string();
        let sha1="a".repeat(40);let sha256="a".repeat(64);
        for pin in [
            ExternalReference::new("other",ExternalIdentity::GitSha1,ExternalObjectKind::Commit,&sha1).unwrap(),
            ExternalReference::new("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Blob,&sha1).unwrap(),
            ExternalReference::new("repo",ExternalIdentity::GitSha256,ExternalObjectKind::Commit,&sha256).unwrap(),
        ]{
            let provider=WrongReceipt(pin);
            assert!(s.prepare_tracked_git_sync("main",&expected,"code","repo",&provider,4096).is_err());
            assert!(s.prepare_retained_git_sync("main",&expected,"code","repo",&provider,4096).is_err());
            assert!(s.prepare_remote_git_sync("main",&expected,"code","repo",&provider,"https://example.invalid/repo",4096).is_err());
        }
        assert_eq!(s.head("main").unwrap(),at);
        assert!(s.external_ref(at,"code").unwrap().is_none());
    }
}
