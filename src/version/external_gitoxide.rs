//! Optional native Gitoxide read-only provider. No subprocess or network.
use super::*;
use super::external_provider::hex_matches;
use crate::blob::Sha1State;
use sha2::{Digest,Sha256};
use std::path::{Path,PathBuf};
type Result<T>=std::result::Result<T,ExternalVerifyError>;

pub struct GitoxideProvider{path:PathBuf}
impl GitoxideProvider{
    pub fn new(path:impl AsRef<Path>)->Result<Self>{
        let path=path.as_ref().canonicalize()?;
        let this=Self{path};
        this.open()?;
        Ok(this)
    }
    fn open(&self)->Result<gix::Repository>{
        gix::open_opts(&self.path,gix::open::Options::isolated()).map_err(|_|ExternalVerifyError::GitFailed)
    }
    pub fn resolve_commit_ref(&self,storage:&str,identity:ExternalIdentity,git_ref:&str,max_bytes:u64)
        ->Result<ExternalReference>{
        external_registry::validate_git_tracking_ref(git_ref)?;
        let repo=self.open()?;
        let reference=repo.try_find_reference(git_ref).map_err(|_|ExternalVerifyError::GitFailed)?
            .ok_or(ExternalVerifyError::MissingObject)?;
        let id:gix::ObjectId=reference.try_id().ok_or(ExternalVerifyError::WrongKind)?.into();
        let pin=ExternalReference::new(storage,identity,ExternalObjectKind::Commit,&id.to_string())?;
        self.verify(&pin,max_bytes)?;
        Ok(pin)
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
