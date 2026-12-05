//! Optional native Gitoxide provider: object reads, CAS retention, local
//! mirror imports and (with gitoxide-network) HTTPS fetch.
use super::*;
use super::external_provider::hex_matches;
use crate::blob::Sha1State;
use sha2::{Digest,Sha256};
use std::path::{Path,PathBuf};
type Result<T>=std::result::Result<T,ExternalVerifyError>;

pub struct GitoxideProvider{
    path:PathBuf,
    #[cfg(feature="gitoxide-network")]
    network:GitNetworkLimits,
    #[cfg(feature="gitoxide-network")]
    credentials:Option<super::external_git_network::HttpsCredentials>,
}
impl GitoxideProvider{
    pub fn new(path:impl AsRef<Path>)->Result<Self>{
        let path=path.as_ref().canonicalize()?;
        let this=Self{path,
            #[cfg(feature="gitoxide-network")]
            network:GitNetworkLimits::default(),
            #[cfg(feature="gitoxide-network")]
            credentials:None,
        };
        this.open()?;
        Ok(this)
    }
    fn open(&self)->Result<gix::Repository>{
        #[allow(unused_mut)]
        let mut overrides=vec![
            "http.sslVerify=true".to_owned(),"http.followRedirects=false".to_owned(),
            "credential.helper=".to_owned(),"credential.interactive=false".to_owned(),
            "core.logAllRefUpdates=false".to_owned(),"gitoxide.tracePacket=false".to_owned(),
        ];
        #[cfg(feature="gitoxide-network")]
        overrides.extend([
            format!("gitoxide.objects.maxDecodeWorkspaceBytes={}",self.network.max_decode_bytes),
            format!("gitoxide.objects.maxPackEntryBytes={}",self.network.max_decode_bytes),
            "gitoxide.objects.cacheLimit=0".to_owned(),"core.deltaBaseCacheLimit=0".to_owned(),
            "pack.threads=1".to_owned(),
        ]);
        gix::open_opts(&self.path,gix::open::Options::isolated().config_overrides(overrides))
            .map_err(|_|ExternalVerifyError::GitFailed)
    }
    #[cfg(feature="gitoxide-network")]
    pub fn with_network_limits(mut self,limits:GitNetworkLimits)->Result<Self>{
        limits.validate()?;self.network=limits;Ok(self)
    }
    /// Supply credentials for exactly one HTTPS repository. No persistence,
    /// helper process, argv, URL userinfo or credential forwarding.
    #[cfg(feature="gitoxide-network")]
    pub fn with_https_credentials(mut self,url:&str,username:String,token:String)->Result<Self>{
        self.credentials=Some(super::external_git_network::HttpsCredentials::new(url,username,token)?);
        Ok(self)
    }
    pub fn resolve_commit_ref(&self,storage:&str,identity:ExternalIdentity,git_ref:&str,max_bytes:u64)
        ->Result<ExternalReference>{
        external_registry::validate_git_tracking_ref(git_ref)?;
        self.resolve_direct(storage,identity,git_ref,max_bytes)
    }
    fn resolve_direct(&self,storage:&str,identity:ExternalIdentity,git_ref:&str,max_bytes:u64)
        ->Result<ExternalReference>{
        let repo=self.open()?;
        let reference=repo.try_find_reference(git_ref).map_err(|_|ExternalVerifyError::GitFailed)?
            .ok_or(ExternalVerifyError::MissingObject)?;
        let id:gix::ObjectId=reference.try_id().ok_or(ExternalVerifyError::WrongKind)?.into();
        let pin=ExternalReference::new(storage,identity,ExternalObjectKind::Commit,&id.to_string())?;
        self.verify(&pin,max_bytes)?;
        Ok(pin)
    }
}
/// Preserve the original serialized object bytes, not a reconstruction of
/// a parsed commit (which could alter signatures or historical encoding).
struct RawObject<'a>{kind:gix::objs::Kind,bytes:&'a [u8]}
impl gix::objs::WriteTo for RawObject<'_>{
    fn write_to(&self,out:&mut dyn std::io::Write)->std::io::Result<()>{out.write_all(self.bytes)}
    fn kind(&self)->gix::objs::Kind{self.kind}
    fn size(&self)->u64{self.bytes.len() as u64}
}
fn oid(reference:&ExternalReference)->Result<gix::ObjectId>{
    gix::ObjectId::from_hex(reference.oid().as_bytes()).map_err(|_|ExternalVerifyError::WrongIdentity)
}
fn raw_matches(identity:ExternalIdentity,kind:gix::objs::Kind,body:&[u8],id:&gix::ObjectId)->bool{
    let name=match kind{
        gix::objs::Kind::Commit=>"commit",gix::objs::Kind::Tree=>"tree",
        gix::objs::Kind::Blob=>"blob",gix::objs::Kind::Tag=>"tag",
    };
    let prefix=format!("{name} {}\0",body.len());
    let expected=id.to_string();
    match identity{
        ExternalIdentity::GitSha1=>{
            let mut h=Sha1State::new();h.update(prefix.as_bytes());h.update(body);hex_matches(&h.finish(),&expected)
        }
        ExternalIdentity::GitSha256=>{
            let mut h=Sha256::new();h.update(prefix.as_bytes());h.update(body);hex_matches(&h.finalize(),&expected)
        }
        ExternalIdentity::BlobSha256=>false,
    }
}
impl GitoxideProvider{
    fn retain_checked(&self,reference:&ExternalReference)->Result<String>{
        use gix::refs::{FullName,Target,transaction::{RefEdit,PreviousValue}};
        let id=oid(reference)?;
        let repo=self.open()?;
        if id.kind()!=repo.object_hash(){return Err(ExternalVerifyError::WrongIdentity);}
        let name=format!("refs/rustedduck/retained/{}",reference.oid());
        // ExistingMustMatch compares the exact direct target. A symbolic
        // target or differing OID fails. Never dereference symbolic refs.
        // Fast path for an already pinned direct ref, and reject
        // symbolic/conflicting refs before attempting a write. The
        // exact-target CAS below also protects the missing-ref race.
        if let Some(old)=repo.try_find_reference(name.as_str()).map_err(|_|ExternalVerifyError::GitFailed)?{
            let observed=old.try_id().map(|id|->gix::ObjectId{id.into()});
            if observed==Some(id){return Ok(name);}
            return Err(ExternalVerifyError::RetentionConflict);
        }
        let full=FullName::try_from(name.as_str()).map_err(|_|ExternalVerifyError::RetentionConflict)?;
        let edit=RefEdit::update(full,id,PreviousValue::ExistingMustMatch(Target::Object(id)),
            "RustedDuck retention").with_deref(false);
        repo.edit_reference(edit).map_err(|_|ExternalVerifyError::RetentionConflict)?;
        let observed=repo.try_find_reference(name.as_str()).map_err(|_|ExternalVerifyError::GitFailed)?
            .and_then(|r|r.try_id().map(|id|->gix::ObjectId{id.into()}));
        if observed!=Some(id){return Err(ExternalVerifyError::RetentionConflict);}
        Ok(name)
    }
    /// Native local-mirror fetch. Read all reachable commit/tree/blob
    /// objects and copy only into the Git object store, never into MVC.
    /// No subprocess (Git's file transport can otherwise use upload-pack).
    /// The aggregate uncompressed byte budget and object count bound traversal.
    fn import_local(&self,storage:&str,identity:ExternalIdentity,remote:&Path,source:&str,max_bytes:u64)
        ->Result<ExternalReference>{
        let remote=Self::new(remote)?;
        if remote.path==self.path{return Err(ExternalVerifyError::RemoteRejected);}
        let pin=remote.resolve_commit_ref(storage,identity,source,max_bytes)?;
        let from=remote.open()?;let to=self.open()?;
        if from.object_hash()!=to.object_hash(){return Err(ExternalVerifyError::WrongIdentity);}
        let root=oid(&pin)?;
        if root.kind()!=to.object_hash(){return Err(ExternalVerifyError::WrongIdentity);}
        use gix::objs::Kind;
        const MAX_OBJECTS:usize=1_000_000;
        let mut seen=BTreeMap::new();let mut stack=Vec::new();
        fn add(seen:&mut BTreeMap<gix::ObjectId,Kind>,stack:&mut Vec<(gix::ObjectId,Kind)>,
            id:gix::ObjectId,kind:Kind)->Result<()>{
            if let Some(old)=seen.get(&id){
                if *old!=kind{return Err(ExternalVerifyError::WrongKind);}
                return Ok(());
            }
            if seen.len()>=MAX_OBJECTS{return Err(ExternalVerifyError::Limit);}
            seen.insert(id,kind);stack.push((id,kind));Ok(())
        }
        add(&mut seen,&mut stack,root,Kind::Commit)?;
        let mut bytes=0u64;
        while let Some((id,kind))=stack.pop(){
            let header=from.try_find_header(id).map_err(|_|ExternalVerifyError::GitFailed)?
                .ok_or(ExternalVerifyError::MissingObject)?;
            if header.kind()!=kind{return Err(ExternalVerifyError::WrongKind);}
            bytes=bytes.checked_add(header.size()).ok_or(ExternalVerifyError::Limit)?;
            if bytes>max_bytes{return Err(ExternalVerifyError::Limit);}
            let object=from.try_find_object(id).map_err(|_|ExternalVerifyError::GitFailed)?
                .ok_or(ExternalVerifyError::MissingObject)?;
            if object.kind!=kind||object.data.len() as u64!=header.size(){return Err(ExternalVerifyError::WrongKind);}
            if !raw_matches(identity,kind,&object.data,&id){return Err(ExternalVerifyError::HashMismatch);}
            let data=gix::objs::Data{kind,object_hash:from.object_hash(),data:&object.data};
            match data.decode().map_err(|_|ExternalVerifyError::MalformedGitOutput)?{
                gix::objs::ObjectRef::Commit(c)=>{
                    add(&mut seen,&mut stack,c.tree(),Kind::Tree)?;
                    for parent in c.parents(){add(&mut seen,&mut stack,parent,Kind::Commit)?;}
                }
                gix::objs::ObjectRef::Tree(t)=>{
                    for entry in t.entries{
                        if entry.mode.is_commit(){continue;} // gitlink to a different repository
                        let child=entry.oid.to_owned();
                        add(&mut seen,&mut stack,child,if entry.mode.is_tree(){Kind::Tree}else{Kind::Blob})?;
                    }
                }
                gix::objs::ObjectRef::Blob(_)=>{},
                _=>return Err(ExternalVerifyError::WrongKind),
            }
            let written:gix::ObjectId=to.write_object(RawObject{kind,bytes:&object.data})
                .map_err(|_|ExternalVerifyError::GitFailed)?.into();
            if written!=id{return Err(ExternalVerifyError::HashMismatch);}
            // write_object may skip existing content, so check the exact
            // destination bytes before considering it successfully imported.
            let check=to.try_find_object(id).map_err(|_|ExternalVerifyError::GitFailed)?
                .ok_or(ExternalVerifyError::MissingObject)?;
            if check.kind!=kind||check.data!=object.data{return Err(ExternalVerifyError::HashMismatch);}
        }
        drop(to);drop(from);
        self.retain(&pin,max_bytes)?;
        Ok(pin)
    }
    #[cfg(feature="gitoxide-network")]
    fn fetch_https(&self,storage:&str,identity:ExternalIdentity,remote:&str,source:&str,max_bytes:u64)
        ->Result<ExternalReference>{
        use gix::refs::{FullName,Target,transaction::{RefEdit,PreviousValue}};
        let repo=self.open()?;
        let mut nonce=[0u8;16];getrandom::getrandom(&mut nonce).map_err(|_|ExternalVerifyError::GitFailed)?;
        let hex=nonce.iter().map(|b|format!("{b:02x}")).collect::<Vec<_>>().join("");
        let stage=format!("refs/rustedduck/fetch/{hex}");
        if repo.try_find_reference(stage.as_str()).map_err(|_|ExternalVerifyError::GitFailed)?.is_some(){
            return Err(ExternalVerifyError::RetentionConflict);
        }
        let spec=format!("{source}:{stage}");
        let remote=repo.remote_at_without_url_rewrite(remote).map_err(|_|ExternalVerifyError::RemoteRejected)?
            .with_fetch_tags(gix::remote::fetch::Tags::None)
            .with_refspecs([spec.as_str()],gix::remote::Direction::Fetch)
            .map_err(|_|ExternalVerifyError::RemoteRejected)?;
        super::external_git_network::fetch(&remote,self.network,self.credentials.as_ref())?;
        drop(remote);drop(repo);
        let pin=self.resolve_direct(storage,identity,&stage,max_bytes)?;
        self.retain_checked(&pin)?;
        let repo=self.open()?;
        let name=FullName::try_from(stage.as_str()).map_err(|_|ExternalVerifyError::RetentionConflict)?;
        let edit=RefEdit::delete(name,PreviousValue::MustExistAndMatch(Target::Object(oid(&pin)?))).with_deref(false);
        repo.edit_reference(edit).map_err(|_|ExternalVerifyError::RetentionConflict)?;
        Ok(pin)
    }
}
impl GitVersionProvider for GitoxideProvider{
    fn resolve_commit_ref(&self,storage:&str,identity:ExternalIdentity,git_ref:&str,max_bytes:u64)->Result<ExternalReference>{
        GitoxideProvider::resolve_commit_ref(self,storage,identity,git_ref,max_bytes)
    }
    fn retain(&self,reference:&ExternalReference,max_bytes:u64)->Result<String>{
        self.verify(reference,max_bytes)?;self.retain_checked(reference)
    }
    fn fetch_retained(&self,storage:&str,identity:ExternalIdentity,remote:&str,source:&str,max_bytes:u64)->Result<ExternalReference>{
        external_provider_key(storage)?;external_registry::validate_git_tracking_ref(source)?;
        if !source.starts_with("refs/heads/")||identity==ExternalIdentity::BlobSha256||remote.len()>4096{
            return Err(ExternalVerifyError::RemoteRejected);
        }
        let path=Path::new(remote);
        if path.is_absolute()&&path.is_dir(){return self.import_local(storage,identity,path,source,max_bytes);}
        let https=remote.strip_prefix("https://").is_some_and(|tail|{
            let host=tail.split('/').next().unwrap_or("");
            !host.is_empty()&&!remote.bytes().any(|b|b.is_ascii_whitespace()||b.is_ascii_control()||
                matches!(b,b'@'|b'?'|b'#'|b'\\'))&&!host.starts_with('-')
        });
        if !https{return Err(ExternalVerifyError::RemoteRejected);}
        #[cfg(feature="gitoxide-network")]
        {self.fetch_https(storage,identity,remote,source,max_bytes)}
        #[cfg(not(feature="gitoxide-network"))]
        {Err(ExternalVerifyError::RemoteRejected)}
    }
}
impl ExternalProvider for GitoxideProvider{
    fn verify(&self,reference:&ExternalReference,max_bytes:u64)->Result<ExternalVerification>{
        if reference.identity()==ExternalIdentity::BlobSha256{return Err(ExternalVerifyError::WrongIdentity);}
        let repo=self.open()?;
        let id=gix::ObjectId::from_hex(reference.oid().as_bytes()).map_err(|_|ExternalVerifyError::WrongIdentity)?;
        if id.kind()!=repo.object_hash(){return Err(ExternalVerifyError::WrongIdentity);}
        let kind=match reference.kind(){
            ExternalObjectKind::Commit=>gix::objs::Kind::Commit,
            ExternalObjectKind::Tree=>gix::objs::Kind::Tree,
            ExternalObjectKind::Blob=>gix::objs::Kind::Blob,
            ExternalObjectKind::Tag=>gix::objs::Kind::Tag,
        };
        let header=repo.try_find_header(id).map_err(|_|ExternalVerifyError::GitFailed)?
            .ok_or(ExternalVerifyError::MissingObject)?;
        if header.kind()!=kind{return Err(ExternalVerifyError::WrongKind);}
        if header.size()>max_bytes{return Err(ExternalVerifyError::Limit);}
        let object=repo.try_find_object(id).map_err(|_|ExternalVerifyError::GitFailed)?
            .ok_or(ExternalVerifyError::MissingObject)?;
        let size=object.data.len() as u64;
        if object.kind!=kind{return Err(ExternalVerifyError::WrongKind);}
        if size!=header.size()||size>max_bytes{return Err(ExternalVerifyError::Limit);}
        let prefix=format!("{} {}\0",reference.kind().as_str(),size);
        let valid=match reference.identity(){
            ExternalIdentity::GitSha1=>{
                let mut h=Sha1State::new();h.update(prefix.as_bytes());h.update(&object.data);
                hex_matches(&h.finish(),reference.oid())
            }
            ExternalIdentity::GitSha256=>{
                let mut h=Sha256::new();h.update(prefix.as_bytes());h.update(&object.data);
                hex_matches(&h.finalize(),reference.oid())
            }
            ExternalIdentity::BlobSha256=>false,
        };
        if !valid{return Err(ExternalVerifyError::HashMismatch);}
        Ok(ExternalVerification{bytes:size})
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn native_loose_blob_without_git_process(){
        let path=std::env::temp_dir().join(format!("rd-gix-{}-{}",std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        std::fs::create_dir(&path).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
        let _cleanup=Cleanup(path.clone());
        let repo=gix::init_bare(&path).unwrap();
        let id:gix::ObjectId=repo.write_blob(b"abc").unwrap().into();
        let reference=ExternalReference::new("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Blob,&id.to_string()).unwrap();
        let provider=GitoxideProvider::new(&path).unwrap();
        assert_eq!(provider.verify(&reference,3).unwrap().bytes,3);
        assert!(matches!(provider.verify(&reference,2),Err(ExternalVerifyError::Limit)));
        let wrong=ExternalReference::new("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Commit,&id.to_string()).unwrap();
        assert!(matches!(provider.verify(&wrong,3),Err(ExternalVerifyError::WrongKind)));
    }
}

#[cfg(test)]
mod native_write_tests{
    use super::*;
    #[test]
    fn native_mirror_import_and_retention_without_external_git(){
        let root=std::env::temp_dir().join(format!("rd-gix-copy-{}-{}",std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        std::fs::create_dir(&root).unwrap();
        struct Temp(PathBuf);
        impl Drop for Temp{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
        let _cleanup=Temp(root.clone());let a=root.join("a");let b=root.join("b");
        let from=gix::init_bare(&a).unwrap();gix::init_bare(&b).unwrap();
        let blob:gix::ObjectId=from.write_blob(b"abc").unwrap().into();
        let mut tree=b"100644 file\0".to_vec();tree.extend_from_slice(blob.as_bytes());
        let tree:gix::ObjectId=from.write_object(RawObject{kind:gix::objs::Kind::Tree,bytes:&tree}).unwrap().into();
        let raw=format!("tree {tree}\nauthor T <t@example.invalid> 0 +0000\ncommitter T <t@example.invalid> 0 +0000\n\ncommit\n");
        let commit:gix::ObjectId=from.write_object(RawObject{kind:gix::objs::Kind::Commit,bytes:raw.as_bytes()}).unwrap().into();
        from.reference("refs/heads/main",commit,gix::refs::transaction::PreviousValue::MustNotExist,"test").unwrap();
        let provider=GitoxideProvider::new(&b).unwrap();
        assert!(matches!(provider.fetch_retained("repo",ExternalIdentity::GitSha1,a.to_str().unwrap(),"refs/heads/main",1),Err(ExternalVerifyError::Limit)));
        let pin=provider.fetch_retained("repo",ExternalIdentity::GitSha1,a.to_str().unwrap(),"refs/heads/main",8192).unwrap();
        assert_eq!(pin.oid(),commit.to_string());
        assert_eq!(provider.retain(&pin,8192).unwrap(),format!("refs/rustedduck/retained/{commit}"));
        assert_eq!(provider.retain(&pin,8192).unwrap(),format!("refs/rustedduck/retained/{commit}"));
        let copied=ExternalReference::new("repo",ExternalIdentity::GitSha1,ExternalObjectKind::Blob,&blob.to_string()).unwrap();
        assert_eq!(provider.verify(&copied,3).unwrap().bytes,3);
        // A dangling symbolic retention ref must remain untouched, even
        // when its desired OID exists as a valid object.
        let name=format!("refs/rustedduck/retained/{blob}");
        let to=provider.open().unwrap();
        use gix::refs::{FullName,Target,transaction::{RefEdit,PreviousValue}};
        let full=FullName::try_from(name.as_str()).unwrap();
        let missing=FullName::try_from("refs/heads/nonexistent").unwrap();
        to.edit_reference(RefEdit::update(full,Target::Symbolic(missing.clone()),PreviousValue::MustNotExist,"test")).unwrap();
        assert!(matches!(provider.retain(&copied,3),Err(ExternalVerifyError::RetentionConflict)));
        let reloaded=provider.open().unwrap();
        assert!(reloaded.try_find_reference(name.as_str()).unwrap().unwrap().try_id().is_none());
        assert!(to.try_find_reference("refs/heads/main").unwrap().is_none());
    }
}
