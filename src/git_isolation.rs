//! Fail-closed Linux worker isolation for native HTTPS synchronization.
//! The parent owns the MVC transaction; the worker can write only inside
//! a host-provisioned bounded bare-repository filesystem. No automatic
//! mounting, privilege escalation, quota manipulation or unbounded fallback.
use rustedduck::version::{ExternalIdentity,ExternalObjectKind,ExternalProvider,ExternalReference,
    ExternalVerification,ExternalVerifyError,GitVersionProvider};
use std::ffi::{CString,OsString};
use std::fs::{self,File};
use std::io::{self,Read};
use std::os::fd::{AsRawFd,FromRawFd,OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path,PathBuf};
use std::process::{Command,Stdio};
use std::time::{Duration,Instant};
type Result<T>=std::result::Result<T,ExternalVerifyError>;

const MIB:u64=1024*1024;
const LIMIT_NAMES:[&str;7]=["RD_GIT_OS_MEMORY_BYTES","RD_GIT_OS_ADDRESS_BYTES",
    "RD_GIT_OS_CPU_SECONDS","RD_GIT_OS_CPU_PERCENT","RD_GIT_OS_PIDS",
    "RD_GIT_OS_WALL_SECONDS","RD_GIT_OS_DISK_BYTES"];
const NET_ENV:[&str;6]=["RD_GIT_TRANSFER_BYTES","RD_GIT_DECODE_BYTES","RD_GIT_MAX_REQUESTS",
    "RD_GIT_TIMEOUT_SECONDS","RD_GIT_HTTPS_USERNAME","RD_GIT_HTTPS_TOKEN"];

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
struct Limits{memory:u64,address:u64,cpu_seconds:u64,cpu_percent:u64,pids:u64,wall:u64,disk:u64}
impl Default for Limits{
    fn default()->Self{Self{memory:1024*MIB,address:4096*MIB,cpu_seconds:120,
        cpu_percent:100,pids:32,wall:180,disk:4096*MIB}}
}
impl Limits{
    fn values(self)->[u64;7]{[self.memory,self.address,self.cpu_seconds,self.cpu_percent,self.pids,self.wall,self.disk]}
    fn from_env()->Result<Self>{
        let mut v=Self::default().values();
        for (i,key) in LIMIT_NAMES.iter().enumerate(){
            match std::env::var(key){
                Ok(s)=>{v[i]=s.parse().map_err(|_|ExternalVerifyError::Limit)?;}
                Err(std::env::VarError::NotPresent)=>{},
                Err(_)=>return Err(ExternalVerifyError::Limit),
            }
        }
        let limits=Self{memory:v[0],address:v[1],cpu_seconds:v[2],cpu_percent:v[3],pids:v[4],wall:v[5],disk:v[6]};
        limits.validate()?;Ok(limits)
    }
    fn validate(self)->Result<()>{
        if self.memory<64*MIB||self.address<self.memory||self.address>i64::MAX as u64||
            self.disk==0||self.disk>i64::MAX as u64||self.cpu_seconds==0||self.cpu_seconds>86400||
            self.wall==0||self.wall>86400||self.cpu_percent==0||self.cpu_percent>6400||
            self.pids==0||self.pids>1024{
            return Err(ExternalVerifyError::Limit);
        }
        Ok(())
    }
}
fn unavailable<T>(_:T)->ExternalVerifyError{ExternalVerifyError::IsolationUnavailable}
fn failed<T>(_:T)->ExternalVerifyError{ExternalVerifyError::IsolationFailed}
fn cpath(path:&Path)->Result<CString>{
    CString::new(path.as_os_str().as_bytes()).map_err(unavailable)
}
fn nonce()->Result<String>{
    let mut bytes=[0u8;16];getrandom::getrandom(&mut bytes).map_err(failed)?;
    Ok(bytes.iter().map(|b|format!("{b:02x}")).collect::<Vec<_>>().join(""))
}
fn octal_path(s:&[u8])->Result<Vec<u8>>{
    let mut out=Vec::with_capacity(s.len());let mut i=0;
    while i<s.len(){
        if s[i]!=b'\\'{out.push(s[i]);i+=1;continue;}
        let digits=s.get(i+1..i+4).ok_or(ExternalVerifyError::IsolationUnavailable)?;
        if !digits.iter().all(|b|(b'0'..=b'7').contains(b)){return Err(ExternalVerifyError::IsolationUnavailable);}
        let n=(u16::from(digits[0]-b'0')<<6)|(u16::from(digits[1]-b'0')<<3)|u16::from(digits[2]-b'0');
        if n>255||n==0{return Err(ExternalVerifyError::IsolationUnavailable);}
        out.push(n as u8);i+=4;
    }
    Ok(out)
}
/// Require the exact repository directory to be a whole filesystem mount,
/// not an arbitrary directory, bind-subtree or unbounded nested mount.
/// Mount topology and capacity are trusted to remain stable during a job.
fn check_mount(info:&[u8],path:&[u8])->Result<()>{
    let mut matches=0usize;
    for line in info.split(|b|*b==b'\n').filter(|l|!l.is_empty()){
        let fields:Vec<_>=line.split(|b|*b==b' ').filter(|s|!s.is_empty()).collect();
        if fields.len()<10{return Err(ExternalVerifyError::IsolationUnavailable);}
        let mount=octal_path(fields[4])?;
        if mount==path{
            matches+=1;
            let separator=fields.iter().position(|v|*v==b"-").ok_or(ExternalVerifyError::IsolationUnavailable)?;
            let fs=fields.get(separator+1).ok_or(ExternalVerifyError::IsolationUnavailable)?;
            if octal_path(fields[3])?!=b"/"||!matches!(*fs,b"ext4"|b"xfs"|b"tmpfs"){
                return Err(ExternalVerifyError::IsolationUnavailable);
            }
            if !fields[5].split(|b|*b==b',').any(|v|v==b"rw"){
                return Err(ExternalVerifyError::IsolationUnavailable);
            }
        }else if mount.starts_with(path)&&mount.get(path.len())==Some(&b'/'){
            return Err(ExternalVerifyError::IsolationUnavailable);
        }
    }
    if matches!=1||path==b"/"{return Err(ExternalVerifyError::IsolationUnavailable);}
    Ok(())
}
fn disk_capacity(path:&Path)->Result<u64>{
    let c=cpath(path)?;
    let mut st=std::mem::MaybeUninit::<libc::statvfs>::uninit();
    // SAFETY: valid NUL-terminated path and writable statvfs structure.
    if unsafe{libc::statvfs(c.as_ptr(),st.as_mut_ptr())}!=0{return Err(ExternalVerifyError::IsolationUnavailable);}
    let st=unsafe{st.assume_init()};
    let total=u128::from(st.f_blocks)*u128::from(st.f_frsize);
    if total==0{return Err(ExternalVerifyError::IsolationUnavailable);}
    u64::try_from(total).map_err(unavailable)
}
fn check_repository(root:&Path,limits:Limits)->Result<()>{
    let info=fs::read("/proc/self/mountinfo").map_err(unavailable)?;
    check_mount(&info,root.as_os_str().as_bytes())?;
    if disk_capacity(root)?>limits.disk{return Err(ExternalVerifyError::Limit);}
    // No linked worktree, alternate object store, or redirected Git directory.
    if !root.join("HEAD").is_file()||!root.join("objects").is_dir()||
        !root.join("refs").is_dir()||root.join("commondir").exists()||
        root.join("objects/info/alternates").exists(){
        return Err(ExternalVerifyError::IsolationUnavailable);
    }
    for name in ["HEAD","config","objects","refs","objects/pack","objects/info"]{
        match fs::symlink_metadata(root.join(name)){
            Ok(meta) if meta.file_type().is_symlink()=>return Err(ExternalVerifyError::IsolationUnavailable),
            Ok(_)=>{},Err(e) if e.kind()==io::ErrorKind::NotFound=>{},
            Err(e)=>return Err(unavailable(e)),
        }
    }
    Ok(())
}
fn cgroup_root()->Result<PathBuf>{
    let root=std::env::var_os("RD_GIT_CGROUP_ROOT").ok_or(ExternalVerifyError::IsolationUnavailable)?;
    let root=PathBuf::from(root).canonicalize().map_err(unavailable)?;
    if !root.starts_with("/sys/fs/cgroup"){return Err(ExternalVerifyError::IsolationUnavailable);}
    let mut st=std::mem::MaybeUninit::<libc::statfs>::uninit();
    let c=cpath(&root)?;
    // SAFETY: valid C path and writable result storage.
    if unsafe{libc::statfs(c.as_ptr(),st.as_mut_ptr())}!=0{return Err(ExternalVerifyError::IsolationUnavailable);}
    if unsafe{st.assume_init()}.f_type as u64!=0x63677270{return Err(ExternalVerifyError::IsolationUnavailable);}
    Ok(root)
}
struct Group{path:PathBuf}
impl Group{
    fn new(root:&Path,l:Limits)->Result<Self>{
        let path=root.join(format!("rd-git-{}",nonce()?));
        fs::create_dir(&path).map_err(unavailable)?;
        let this=Self{path};
        for (key,value) in [("memory.max",l.memory.to_string()),("memory.swap.max","0".into()),
            ("memory.oom.group","1".into()),("cpu.max",format!("{} 100000",l.cpu_percent*1000)),
            ("pids.max",l.pids.to_string())]{
            fs::write(this.path.join(key),value.as_bytes()).map_err(unavailable)?;
        }
        this.check(l)?;
        Ok(this)
    }
    fn check(&self,l:Limits)->Result<()>{
        check_group(&self.path,l)?;
        if !self.path.join("cgroup.kill").is_file(){return Err(ExternalVerifyError::IsolationUnavailable);}
        Ok(())
    }
    fn kill(&self){let _=fs::write(self.path.join("cgroup.kill"),b"1");}
}
impl Drop for Group{
    fn drop(&mut self){self.kill();let _=fs::remove_dir(&self.path);}
}
fn check_group(path:&Path,l:Limits)->Result<()>{
    let read=|name:&str|fs::read_to_string(path.join(name)).map_err(unavailable);
    let num=|name:&str|->Result<u64>{read(name)?.trim().parse().map_err(unavailable)};
    if num("memory.max")?>l.memory||num("memory.swap.max")?!=0||
        num("memory.oom.group")?!=1||num("pids.max")?>l.pids{
        return Err(ExternalVerifyError::IsolationUnavailable);
    }
    let raw=read("cpu.max")?;let mut parts=raw.split_ascii_whitespace();
    let quota=parts.next().and_then(|s|s.parse::<u64>().ok()).ok_or(ExternalVerifyError::IsolationUnavailable)?;
    let period=parts.next().and_then(|s|s.parse::<u64>().ok()).ok_or(ExternalVerifyError::IsolationUnavailable)?;
    if period==0||quota==0||parts.next().is_some()||
        u128::from(quota)*100>u128::from(period)*u128::from(l.cpu_percent){
        return Err(ExternalVerifyError::IsolationUnavailable);
    }
    Ok(())
}
fn join_group(path:&Path,l:Limits)->Result<()>{
    let root=cgroup_root()?;
    if path.parent()!=Some(root.as_path())||
        !path.file_name().and_then(|s|s.to_str()).is_some_and(|s|s.starts_with("rd-git-")){
        return Err(ExternalVerifyError::IsolationUnavailable);
    }
    check_group(path,l)?;
    let pid=std::process::id().to_string();
    fs::write(path.join("cgroup.procs"),pid.as_bytes()).map_err(unavailable)?;
    let members=fs::read_to_string(path.join("cgroup.procs")).map_err(unavailable)?;
    if !members.lines().any(|s|s==pid){return Err(ExternalVerifyError::IsolationUnavailable);}
    Ok(())
}
fn process_limits(l:Limits)->Result<()>{
    // Use libc's platform-specific resource constant types directly.
    macro_rules! cap{($kind:expr,$value:expr)=>{{
        let value=libc::rlim_t::try_from($value).map_err(unavailable)?;
        let limit=libc::rlimit{rlim_cur:value,rlim_max:value};
        // SAFETY: valid resource constant and initialized rlimit.
        if unsafe{libc::setrlimit($kind,&limit)}!=0{return Err(ExternalVerifyError::IsolationUnavailable);}
    }}}
    cap!(libc::RLIMIT_AS,l.address);
    cap!(libc::RLIMIT_CPU,l.cpu_seconds);
    cap!(libc::RLIMIT_FSIZE,l.disk);
    cap!(libc::RLIMIT_CORE,0u64);
    Ok(())
}
// Linux Landlock ABI >= 3 includes REFER and TRUNCATE. Do not silently
// fall back to a weaker policy. Read-only access is intentionally allowed
// for TLS roots, Git objects and runtime files; executable access is denied.
#[repr(C)]
struct RulesetAttr{handled_access_fs:u64}
#[repr(C,packed)]
struct PathBeneathAttr{allowed_access:u64,parent_fd:i32}
fn restrict_writes(root:&Path)->Result<()>{
    const VERSION:u32=1;
    const PATH_BENEATH:u32=1;
    const EXEC:u64=1<<0;const WRITE:u64=1<<1;
    const REMOVE_DIR:u64=1<<4;const REMOVE_FILE:u64=1<<5;const MAKE_CHAR:u64=1<<6;
    const MAKE_DIR:u64=1<<7;const MAKE_REG:u64=1<<8;const MAKE_SOCK:u64=1<<9;
    const MAKE_FIFO:u64=1<<10;const MAKE_BLOCK:u64=1<<11;const MAKE_SYM:u64=1<<12;
    const REFER:u64=1<<13;const TRUNCATE:u64=1<<14;
    const ALLOWED:u64=WRITE|REMOVE_DIR|REMOVE_FILE|MAKE_DIR|MAKE_REG|REFER|TRUNCATE;
    const HANDLED:u64=ALLOWED|EXEC|MAKE_CHAR|MAKE_SOCK|MAKE_FIFO|MAKE_BLOCK|MAKE_SYM;
    // SAFETY: Linux ABI version query has no pointer argument.
    let abi=unsafe{libc::syscall(libc::SYS_landlock_create_ruleset,0usize,0usize,VERSION)};
    if abi<3{return Err(ExternalVerifyError::IsolationUnavailable);}
    let attr=RulesetAttr{handled_access_fs:HANDLED};
    // SAFETY: kernel ABI structs are repr(C), packed as specified for path rule.
    let fd=unsafe{libc::syscall(libc::SYS_landlock_create_ruleset,&attr,
        std::mem::size_of::<RulesetAttr>(),0u32)};
    if fd<0{return Err(ExternalVerifyError::IsolationUnavailable);}
    let rules=unsafe{OwnedFd::from_raw_fd(fd as i32)};
    let directory=File::open(root).map_err(unavailable)?;
    let path=PathBeneathAttr{allowed_access:ALLOWED,parent_fd:directory.as_raw_fd()};
    if unsafe{libc::syscall(libc::SYS_landlock_add_rule,rules.as_raw_fd(),PATH_BENEATH,&path,0u32)}!=0{
        return Err(ExternalVerifyError::IsolationUnavailable);
    }
    if unsafe{libc::prctl(libc::PR_SET_NO_NEW_PRIVS,1 as libc::c_ulong,0 as libc::c_ulong,0 as libc::c_ulong,0 as libc::c_ulong)}!=0{
        return Err(ExternalVerifyError::IsolationUnavailable);
    }
    if unsafe{libc::syscall(libc::SYS_landlock_restrict_self,rules.as_raw_fd(),0u32)}!=0{
        return Err(ExternalVerifyError::IsolationUnavailable);
    }
    Ok(())
}
pub(super) struct IsolatedGitProvider{root:PathBuf,group_root:PathBuf,limits:Limits}
impl IsolatedGitProvider{
    pub(super) fn new(path:PathBuf)->Result<Self>{
        let limits=Limits::from_env()?;
        let root=path.canonicalize().map_err(unavailable)?;
        check_repository(&root,limits)?;
        let group_root=cgroup_root()?;
        Ok(Self{root,group_root,limits})
    }
}
impl ExternalProvider for IsolatedGitProvider{
    fn verify(&self,_:&ExternalReference,_:u64)->Result<ExternalVerification>{Err(ExternalVerifyError::IsolationUnavailable)}
}
impl GitVersionProvider for IsolatedGitProvider{
    fn resolve_commit_ref(&self,_:&str,_:ExternalIdentity,_:&str,_:u64)->Result<ExternalReference>{
        Err(ExternalVerifyError::IsolationUnavailable)
    }
    fn retain(&self,_:&ExternalReference,_:u64)->Result<String>{Err(ExternalVerifyError::IsolationUnavailable)}
    fn fetch_retained(&self,storage:&str,identity:ExternalIdentity,remote:&str,source:&str,max_bytes:u64)
        ->Result<ExternalReference>{
        if !remote.starts_with("https://")||identity==ExternalIdentity::BlobSha256{
            return Err(ExternalVerifyError::RemoteRejected);
        }
        check_repository(&self.root,self.limits)?;
        let group=Group::new(&self.group_root,self.limits)?;
        let exe=std::env::current_exe().map_err(unavailable)?;
        let mut cmd=Command::new(exe);
        cmd.arg("--internal-git-fetch-worker").arg(&group.path).arg(&self.root)
            .args([storage,identity.as_str(),remote,source,&max_bytes.to_string()])
            .env_clear().env("RD_GIT_CGROUP_ROOT",&self.group_root)
            .stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null());
        for (key,value) in LIMIT_NAMES.iter().zip(self.limits.values()){
            cmd.env(key,value.to_string());
        }
        for key in NET_ENV{if let Some(value)=std::env::var_os(key){cmd.env(key,value);}}
        let mut child=cmd.spawn().map_err(unavailable)?;
        let deadline=Instant::now()+Duration::from_secs(self.limits.wall);
        let status=loop{
            match child.try_wait(){
                Ok(Some(status))=>break status,
                Ok(None) if Instant::now()<deadline=>std::thread::sleep(Duration::from_millis(20)),
                Ok(None)=>{
                    group.kill();let _=child.kill();let _=child.wait();
                    return Err(ExternalVerifyError::NetworkTimeout);
                }
                Err(e)=>{
                    group.kill();let _=child.kill();let _=child.wait();return Err(failed(e));
                }
            }
        };
        // Kill any stray process before reading the bounded response.
        group.kill();
        let mut response=Vec::new();
        child.stdout.take().ok_or(ExternalVerifyError::IsolationFailed)?
            .take(128).read_to_end(&mut response).map_err(failed)?;
        parse_response(status.success(),&response,storage,identity)
    }
}
fn parse_response(success:bool,bytes:&[u8],storage:&str,identity:ExternalIdentity)->Result<ExternalReference>{
    let s=std::str::from_utf8(bytes).map_err(failed)?;
    if success{
        let oid=s.strip_prefix("OK ").and_then(|s|s.strip_suffix('\n'))
            .ok_or(ExternalVerifyError::IsolationFailed)?;
        return ExternalReference::new(storage,identity,ExternalObjectKind::Commit,oid).map_err(failed);
    }
    Err(match s{
        "ERR isolation_unavailable\n"=>ExternalVerifyError::IsolationUnavailable,
        "ERR authentication_rejected\n"=>ExternalVerifyError::AuthenticationRejected,
        "ERR remote_rejected\n"=>ExternalVerifyError::RemoteRejected,
        "ERR network_timeout\n"=>ExternalVerifyError::NetworkTimeout,
        "ERR limit\n"=>ExternalVerifyError::Limit,
        "ERR hash_mismatch\n"=>ExternalVerifyError::HashMismatch,
        _=>ExternalVerifyError::IsolationFailed,
    })
}
fn worker(mut args:impl Iterator<Item=OsString>)->Result<ExternalReference>{
    fn path(args:&mut impl Iterator<Item=OsString>)->Result<PathBuf>{
        args.next().map(PathBuf::from).ok_or(ExternalVerifyError::IsolationFailed)
    }
    fn string(args:&mut impl Iterator<Item=OsString>)->Result<String>{
        args.next().and_then(|s|s.into_string().ok()).ok_or(ExternalVerifyError::IsolationFailed)
    }
    let group=path(&mut args)?;let root=path(&mut args)?;
    let storage=string(&mut args)?;
    let identity=ExternalIdentity::parse(&string(&mut args)?).ok_or(ExternalVerifyError::WrongIdentity)?;
    let remote=string(&mut args)?;let source=string(&mut args)?;
    let max=string(&mut args)?.parse::<u64>().map_err(failed)?;
    if args.next().is_some()||!remote.starts_with("https://"){return Err(ExternalVerifyError::RemoteRejected);}
    let limits=Limits::from_env()?;
    // Join and cap before constructing Gitoxide, reqwest or worker threads.
    join_group(&group,limits)?;
    process_limits(limits)?;
    let root=root.canonicalize().map_err(unavailable)?;
    check_repository(&root,limits)?;
    restrict_writes(&root)?;
    let provider=super::git_sync_provider(root,true,Some(&remote))?;
    provider.fetch_retained(&storage,identity,&remote,&source,max)
}
pub(super) fn worker_cli(args:impl Iterator<Item=OsString>)->io::Result<()>{
    match worker(args){
        Ok(pin)=>{println!("OK {}",pin.oid());Ok(())}
        Err(e)=>{println!("ERR {}",e.code());Err(io::Error::other("isolated Git worker failed"))}
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_mount_no_nested_mount_or_bind_subtree(){
        let base=b"1 0 0:1 / / rw - ext4 /dev/a rw\n2 1 0:2 / /git\\040root rw - ext4 /dev/b rw\n";
        assert!(check_mount(base,b"/git root").is_ok());
        assert!(check_mount(base,b"/git root/sub").is_err());
        let mut nested=base.to_vec();nested.extend(b"3 2 0:3 / /git\\040root/objects rw - tmpfs none rw\n");
        assert!(check_mount(&nested,b"/git root").is_err());
        assert!(check_mount(b"2 1 0:2 /sub /repo rw - ext4 /dev/b rw\n",b"/repo").is_err());
        assert!(check_mount(b"2 1 0:2 / /repo rw - overlay overlay rw\n",b"/repo").is_err());
    }
    #[test]
    fn resource_limits_reject_unbounded_or_inconsistent_values(){
        assert!(Limits::default().validate().is_ok());
        for l in [Limits{disk:0,..Limits::default()},Limits{wall:0,..Limits::default()},
            Limits{address:64*MIB,..Limits::default()},Limits{cpu_percent:6401,..Limits::default()}]{
            assert!(l.validate().is_err());
        }
    }
    #[test]
    fn worker_receipt_requires_success_and_exact_oid(){
        let id="a".repeat(40);
        let data=format!("OK {id}\n");
        assert_eq!(parse_response(true,data.as_bytes(),"repo",ExternalIdentity::GitSha1).unwrap().oid(),id);
        assert!(parse_response(false,data.as_bytes(),"repo",ExternalIdentity::GitSha1).is_err());
        assert!(parse_response(true,b"OK bad\n","repo",ExternalIdentity::GitSha1).is_err());
        assert!(matches!(parse_response(false,b"ERR limit\n","repo",ExternalIdentity::GitSha1),Err(ExternalVerifyError::Limit)));
    }
}
