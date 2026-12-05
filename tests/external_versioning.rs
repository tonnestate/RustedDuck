//! End-to-end external Git metadata lifecycle through the actual CLI,
//! durable WAL and unified SQL store. No external network or CI required.
#![cfg(unix)]
use rustedduck::version::{DurableVersionStore,DurableVersionLimits,UnifiedDatabase,UnifiedLimits,
    UnifiedCommand,ExternalIdentity,ExternalObjectKind,CommitId};
use rustedduck::database::{ResultSet,Value};
use std::path::{Path,PathBuf};
use std::process::{Command,Output,Stdio};
use std::io::Write;
use std::sync::atomic::{AtomicU64,Ordering};
struct Temp(PathBuf);
impl Temp{
    fn new()->Self{
        static NEXT:AtomicU64=AtomicU64::new(0);
        loop{
            let p=std::env::temp_dir().join(format!("rd-external-e2e-{}-{}",std::process::id(),NEXT.fetch_add(1,Ordering::Relaxed)));
            match std::fs::create_dir(&p){
                Ok(())=>return Self(p),Err(e) if e.kind()==std::io::ErrorKind::AlreadyExists=>continue,
                Err(e)=>panic!("{e}"),
            }
        }
    }
    fn dir(&self,name:&str)->PathBuf{
        let p=self.0.join(name);std::fs::create_dir(&p).unwrap();p
    }
}
impl Drop for Temp{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
fn git_command(path:&Path)->Command{
    let mut c=Command::new("git");
    for (k,_) in std::env::vars_os(){if k.to_string_lossy().to_ascii_uppercase().starts_with("GIT_"){c.env_remove(k);}}
    c.env("GIT_CONFIG_NOSYSTEM","1").env("GIT_CONFIG_GLOBAL","/dev/null")
        .env("GIT_TERMINAL_PROMPT","0").arg("--git-dir").arg(path);
    c
}
fn checked(out:Output)->String{
    assert!(out.status.success(),"command failed: {}",String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().to_owned()
}
fn git(path:&Path,args:&[&str])->String{checked(git_command(path).args(args).stdin(Stdio::null()).output().unwrap())}
fn git_input(path:&Path,args:&[&str],input:&[u8])->String{
    let mut c=git_command(path).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    c.stdin.take().unwrap().write_all(input).unwrap();checked(c.wait_with_output().unwrap())
}
fn make_commit(path:&Path,body:&[u8],message:&str)->String{
    let blob=git_input(path,&["hash-object","-w","--stdin"],body);
    let tree=git_input(path,&["mktree"],format!("100644 blob {blob}\tfile\n").as_bytes());
    let id=git(path,&["-c","user.name=Test","-c","user.email=test@example.invalid","commit-tree",&tree,"-m",message]);
    git(path,&["update-ref","refs/heads/main",&id]);id
}
fn cli(args:&[&str])->Output{
    Command::new(env!("CARGO_BIN_EXE_rustedduck")).args(args).stdin(Stdio::null()).output().unwrap()
}
fn sync(mode:&str,db:&Path,git_dir:&Path,remote:&Path,flag:&str,expected:&str)->Output{
    cli(&[flag,mode,db.to_str().unwrap(),"main",expected,"project/code","repo",git_dir.to_str().unwrap(),
        "1048576",remote.to_str().unwrap()])
}
fn register(identity:ExternalIdentity)->String{
    format!(r#"{{"op":"register_external_provider","branch":"main","expected":"0","storage":"repo","identity":"{}"}}"#,identity.as_str())
}
const TRACK:&str=r#"{"op":"track_git_ref","branch":"main","expected":"1","name":"project/code","storage":"repo","git_ref":"refs/remotes/origin/main"}"#;
fn run_lifecycle(native:bool,sha256:bool,unified:bool){
    if Command::new("git").arg("--version").output().is_err(){return;}
    let t=Temp::new();let remote=t.dir("remote");let dest=t.dir("dest");let path=t.dir("db");
    let (format,identity)=if sha256{("sha256",ExternalIdentity::GitSha256)}else{("sha1",ExternalIdentity::GitSha1)};
    for p in [&remote,&dest]{git(p,&["init","--bare",&format!("--object-format={format}")]);}
    let flag=if native{"--sync-git-native-remote"}else{"--sync-git-remote"};
    let mode=if unified{"unified"}else{"memory"};
    let registration=register(identity);
    let base:CommitId;
    if unified{
        let mut db=UnifiedDatabase::open(&path,UnifiedLimits::default()).unwrap();
        let revision=db.revision().unwrap();
        db.execute(revision,&[UnifiedCommand::Knowledge(&registration),UnifiedCommand::Knowledge(TRACK)]).unwrap();
        base=db.read_knowledge().unwrap().head("main").unwrap();
    }else{
        let mut db=DurableVersionStore::open(&path,DurableVersionLimits::default()).unwrap();
        db.execute_json(&registration).unwrap();db.execute_json(TRACK).unwrap();
        base=db.store().unwrap().head("main").unwrap();
    }
    let one=make_commit(&remote,b"first","first");
    assert_eq!(checked(sync(mode,&path,&dest,&remote,flag,"2")),r#"{"ok":true,"commit":"3"}"#);
    let first=if unified{
        let db=UnifiedDatabase::open(&path,UnifiedLimits::default()).unwrap();
        db.read_knowledge().unwrap().head("main").unwrap()
    }else{
        let db=DurableVersionStore::open(&path,DurableVersionLimits::default()).unwrap();
        db.store().unwrap().head("main").unwrap()
    };
    assert_ne!(base,first);
    let two=make_commit(&remote,b"second","second");assert_ne!(one,two);
    // Stale DB head must reject before fetching the second remote revision.
    assert!(!sync(mode,&path,&dest,&remote,flag,"2").status.success());
    assert!(!git_command(&dest).args(["cat-file","-e",&two]).output().unwrap().status.success());
    assert_eq!(checked(sync(mode,&path,&dest,&remote,flag,"3")),r#"{"ok":true,"commit":"4"}"#);
    assert_eq!(checked(sync(mode,&path,&dest,&remote,flag,"4")),r#"{"ok":true,"commit":"4"}"#);
    git(&dest,&["gc","--prune=now"]);
    let refs=git(&dest,&["show-ref"]);
    assert_eq!(refs.lines().count(),2);
    for id in [&one,&two]{assert!(refs.contains(&format!("refs/rustedduck/retained/{id}")));git(&dest,&["cat-file","-e",id]);}
    let check=|s:&rustedduck::version::VersionStore|{
        let at=s.head("main").unwrap();
        assert!(s.external_ref(base,"project/code").unwrap().is_none());
        for (c,id) in [(first,&one),(at,&two)]{
            let r=s.external_ref(c,"project/code").unwrap().unwrap();
            assert_eq!(r.storage(),"repo");assert_eq!(r.identity(),identity);
            assert_eq!(r.kind(),ExternalObjectKind::Commit);assert_eq!(r.oid(),id);
        }
    };
    if unified{
        let db=UnifiedDatabase::open(&path,UnifiedLimits::default()).unwrap();
        let s=db.read_knowledge().unwrap();check(&s);let at=s.head("main").unwrap();
        let (r,_)=db.query_federated_sql_between(at,Some(first),false,
            "SELECT before_oid, after_oid FROM external_reference_changes").unwrap();
        let ResultSet::Rows{rows,..}=r else{panic!("rows expected")};
        assert_eq!(rows,vec![vec![Value::Text(one.as_str().into()),Value::Text(two.as_str().into())]]);
    }else{
        let mut db=DurableVersionStore::open(&path,DurableVersionLimits::default()).unwrap();
        check(db.store().unwrap());assert_eq!(db.sequence(),4);
        db.checkpoint().unwrap();drop(db);
        let db=DurableVersionStore::open(&path,DurableVersionLimits::default()).unwrap();check(db.store().unwrap());
        assert_eq!(db.sequence(),4);
    }
    // Both historical pins remain externally verifiable after GC/restart.
    let provider=if native{"gitoxide"}else{"git"};
    for at in ["3","4"]{
        let response=checked(cli(&["--verify-external",mode,path.to_str().unwrap(),at,"project/code","repo",provider,dest.to_str().unwrap(),"1048576"]));
        assert!(response.contains(r#""status":"hash_match""#));
    }
}
#[test]
fn cli_git_sha1_durable_history(){run_lifecycle(false,false,false);}
#[test]
fn cli_git_sha256_unified_history(){run_lifecycle(false,true,true);}
#[cfg(feature="gitoxide")]
#[test]
fn native_git_sha1_unified_history(){run_lifecycle(true,false,true);}
#[cfg(feature="gitoxide")]
#[test]
fn native_git_sha256_durable_history(){run_lifecycle(true,true,false);}
