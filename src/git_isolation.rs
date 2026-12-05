//! Fail-closed Linux worker isolation for native HTTPS synchronization.
//! The parent owns the MVC transaction; the worker can write only inside
//! a host-provisioned bounded bare-repository filesystem. No automatic
//! mounting, privilege escalation, quota manipulation or unbounded fallback.
use rustedduck::version::{ExternalIdentity,ExternalObjectKind,ExternalProvider,ExternalReference,
    ExternalVerification,ExternalVerifyError,GitVersionProvider};
use std::ffi::{CString,OsString};
use std::fs::{self,File};
use std::io::{self,Read,Write};
use std::os::fd::{AsRawFd,FromRawFd,OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::process::CommandExt;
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
        // Opening without writing verifies delegation of the kill control.
        fs::OpenOptions::new().write(true).open(self.path.join("cgroup.kill")).map_err(unavailable)?;
        Ok(())
    }
    fn kill(&self)->Result<()>{fs::write(self.path.join("cgroup.kill"),b"1").map_err(failed)}
}
impl Drop for Group{
    fn drop(&mut self){
        let _=self.kill();
        // Dying tasks may remain attached briefly after cgroup.kill.
        for _ in 0..10{
            match fs::remove_dir(&self.path){
                Ok(())=>break,Err(e) if e.kind()==io::ErrorKind::NotFound=>break,
                Err(_)=>std::thread::sleep(Duration::from_millis(10)),
            }
        }
    }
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
fn confirm_group(path:&Path,l:Limits)->Result<()>{
    let root=cgroup_root()?;
    if path.parent()!=Some(root.as_path())||
        !path.file_name().and_then(|s|s.to_str()).is_some_and(|s|s.starts_with("rd-git-")){
        return Err(ExternalVerifyError::IsolationUnavailable);
    }
    check_group(path,l)?;
    let pid=std::process::id().to_string();
    let members=fs::read_to_string(path.join("cgroup.procs")).map_err(unavailable)?;
    if !members.lines().any(|s|s==pid){return Err(ExternalVerifyError::IsolationUnavailable);}
    Ok(())
}
/// Install resource limits in the forked child before exec. The callback
/// uses only async-signal-safe syscalls; it does not allocate or log.
fn arm_child(cmd:&mut Command,group:&Group,l:Limits)->Result<()>{
    let procs=cpath(&group.path.join("cgroup.procs"))?;
    let parent=unsafe{libc::getpid()};
    let values=[
        (libc::RLIMIT_AS,libc::rlim_t::try_from(l.address).map_err(unavailable)?),
        (libc::RLIMIT_CPU,libc::rlim_t::try_from(l.cpu_seconds).map_err(unavailable)?),
        (libc::RLIMIT_FSIZE,libc::rlim_t::try_from(l.disk).map_err(unavailable)?),
        (libc::RLIMIT_CORE,0),
    ];
    // SAFETY: captured values have been validated; no allocator, locks or
    // Rust I/O machinery in the child. The error pipe remains available.
    unsafe{cmd.pre_exec(move ||{
        if libc::prctl(libc::PR_SET_PDEATHSIG,libc::SIGKILL as libc::c_ulong,
            0 as libc::c_ulong,0 as libc::c_ulong,0 as libc::c_ulong)!=0{
            return Err(io::Error::last_os_error());
        }
        // Close the parent-death race before touching any resources.
        if libc::getppid()!=parent{return Err(io::Error::from_raw_os_error(libc::ESRCH));}
        let fd=libc::open(procs.as_ptr(),libc::O_WRONLY|libc::O_CLOEXEC);
        if fd<0{return Err(io::Error::last_os_error());}
        // cgroup v2 interprets PID 0 as the calling process.
        let wrote=libc::write(fd,b"0".as_ptr().cast(),1);
        let err=if wrote!=1{Some(io::Error::last_os_error())}else{None};
        libc::close(fd);
        if let Some(err)=err{return Err(err);}
        for &(kind,value) in &values{
            let limit=libc::rlimit{rlim_cur:value,rlim_max:value};
            if libc::setrlimit(kind,&limit)!=0{return Err(io::Error::last_os_error());}
        }
        // Prevent arbitrary inherited host descriptors from surviving exec.
        // CLOEXEC preserves Rust's own pre-exec error reporting until exec.
        const CLOSE_RANGE_CLOEXEC:libc::c_uint=4;
        if libc::syscall(libc::SYS_close_range,3 as libc::c_uint,
            libc::c_uint::MAX,CLOSE_RANGE_CLOEXEC)!=0{return Err(io::Error::last_os_error());}
        Ok(())
    });}
    Ok(())
}
fn confirm_process_limits(l:Limits)->Result<()>{
    for (kind,max) in [(libc::RLIMIT_AS,l.address),(libc::RLIMIT_CPU,l.cpu_seconds),
        (libc::RLIMIT_FSIZE,l.disk),(libc::RLIMIT_CORE,0)]{
        let mut r=std::mem::MaybeUninit::<libc::rlimit>::uninit();
        if unsafe{libc::getrlimit(kind,r.as_mut_ptr())}!=0{return Err(ExternalVerifyError::IsolationUnavailable);}
        let r=unsafe{r.assume_init()};
        if r.rlim_cur>max as libc::rlim_t||r.rlim_max>max as libc::rlim_t{
            return Err(ExternalVerifyError::IsolationUnavailable);
        }
    }
    let mut sig=0i32;
    if unsafe{libc::prctl(libc::PR_GET_PDEATHSIG,&mut sig as *mut i32,0 as libc::c_ulong,0 as libc::c_ulong,0 as libc::c_ulong)}!=0||sig!=libc::SIGKILL{
        return Err(ExternalVerifyError::IsolationUnavailable);
    }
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
        let (success,response)=run_child(cmd,&group,self.limits)?;
        parse_response(success,&response,storage,identity)
    }
}
/// Drain a strictly bounded receipt while the child runs, not after wait:
/// this prevents a full stdout pipe from deadlocking a worker. Nonblocking
/// reads and an absolute parent deadline also bound descendant-held pipes.
fn run_child(mut cmd:Command,group:&Group,l:Limits)->Result<(bool,Vec<u8>)>{
    arm_child(&mut cmd,group,l)?;
    let mut child=cmd.spawn().map_err(unavailable)?;
    let deadline=Instant::now()+Duration::from_secs(l.wall);
    let operation=(||{
        let mut stdout=child.stdout.take().ok_or(ExternalVerifyError::IsolationFailed)?;
        let fd=stdout.as_raw_fd();
        // SAFETY: fd is live for this scope; preserve existing file flags.
        let flags=unsafe{libc::fcntl(fd,libc::F_GETFL)};
        if flags<0||unsafe{libc::fcntl(fd,libc::F_SETFL,flags|libc::O_NONBLOCK)}<0{
            return Err(ExternalVerifyError::IsolationFailed);
        }
        let mut response=Vec::with_capacity(128);
        let mut exit=None;let mut eof=false;
        loop{
            if Instant::now()>=deadline{return Err(ExternalVerifyError::NetworkTimeout);}
            if !eof{
                let mut buf=[0u8;128];
                match stdout.read(&mut buf){
                    Ok(0)=>eof=true,
                    Ok(n)=>{
                        if response.len()+n>127{return Err(ExternalVerifyError::IsolationFailed);}
                        response.extend_from_slice(&buf[..n]);
                    }
                    Err(e) if matches!(e.kind(),io::ErrorKind::WouldBlock|io::ErrorKind::Interrupted)=>{},
                    Err(e)=>return Err(failed(e)),
                }
            }
            if exit.is_none(){
                exit=child.try_wait().map_err(failed)?;
                // Stop any residual descendants before waiting for pipe EOF.
                if exit.is_some(){group.kill()?;}
            }
            if eof{if let Some(status)=exit{return Ok((status.success(),response));}}
            std::thread::sleep(Duration::from_millis(10));
        }
    })();
    if operation.is_err(){
        let _=group.kill();let _=child.kill();
        // A killed process may briefly remain in uninterruptible kernel
        // sleep. Do not wait without a bound on the caller's critical path.
        let cleanup=Instant::now()+Duration::from_secs(2);
        while Instant::now()<cleanup{
            match child.try_wait(){Ok(Some(_))|Err(_)=>break,_=>std::thread::sleep(Duration::from_millis(10))}
        }
    }
    operation
}
fn parse_response(success:bool,bytes:&[u8],storage:&str,identity:ExternalIdentity)->Result<ExternalReference>{
    let s=std::str::from_utf8(bytes).map_err(failed)?;
    if success{
        let oid=s.strip_prefix("OK ").and_then(|s|s.strip_suffix('\n'))
            .ok_or(ExternalVerifyError::IsolationFailed)?;
        let pin=ExternalReference::new(storage,identity,ExternalObjectKind::Commit,oid).map_err(failed)?;
        if pin.oid()!=oid{return Err(ExternalVerifyError::IsolationFailed);}
        return Ok(pin);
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
/// Local host self-test: same resource launcher, cgroup and Landlock as
/// the network worker, without fetching or publishing a database commit.
pub(super) fn check_cli(mut args:impl Iterator<Item=OsString>)->io::Result<()>{
    let path=args.next().map(PathBuf::from).ok_or_else(||io::Error::new(io::ErrorKind::InvalidInput,
        "usage: rustedduck --check-git-isolation GIT_DIR"))?;
    if args.next().is_some(){return Err(io::Error::new(io::ErrorKind::InvalidInput,"unexpected argument"));}
    match check_host(path){
        Ok(())=>{println!("{{\"ok\":true,\"status\":\"isolation_probe_passed\"}}");Ok(())}
        Err(e)=>{println!("{{\"ok\":false,\"error\":\"{}\"}}",e.code());Err(io::Error::other("Git isolation probe failed"))}
    }
}
struct ProbeDir(PathBuf);
impl Drop for ProbeDir{fn drop(&mut self){let _=fs::remove_dir_all(&self.0);}}
fn check_host(path:PathBuf)->Result<()>{
    let provider=IsolatedGitProvider::new(path)?;
    let group=Group::new(&provider.group_root,provider.limits)?;
    let outside=std::env::temp_dir().canonicalize().map_err(unavailable)?
        .join(format!("rd-isolation-probe-{}",nonce()?));
    if outside.starts_with(&provider.root){return Err(ExternalVerifyError::IsolationUnavailable);}
    let mut dir=fs::DirBuilder::new();
    use std::os::unix::fs::DirBuilderExt;
    dir.mode(0o700).create(&outside).map_err(unavailable)?;
    let outside=ProbeDir(outside);
    let sentinel=outside.0.join("sentinel");
    fs::write(&sentinel,b"unchanged").map_err(unavailable)?;
    let exe=std::env::current_exe().map_err(unavailable)?;
    let mut cmd=Command::new(exe);
    cmd.arg("--internal-git-isolation-probe").arg(&group.path).arg(&provider.root).arg(&sentinel)
        .env_clear().env("RD_GIT_CGROUP_ROOT",&provider.group_root)
        .stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null());
    for (key,value) in LIMIT_NAMES.iter().zip(provider.limits.values()){cmd.env(key,value.to_string());}
    let (success,receipt)=run_child(cmd,&group,provider.limits)?;
    if !success||receipt!=b"OK isolation\n"||fs::read(&sentinel).map_err(failed)?!=b"unchanged"||
        outside.0.join("forbidden").exists(){return Err(ExternalVerifyError::IsolationFailed);}
    Ok(())
}
fn probe(mut args:impl Iterator<Item=OsString>)->Result<()>{
    let mut path=||args.next().map(PathBuf::from).ok_or(ExternalVerifyError::IsolationFailed);
    let group=path()?;let root=path()?;let sentinel=path()?;
    if args.next().is_some(){return Err(ExternalVerifyError::IsolationFailed);}
    let l=Limits::from_env()?;
    confirm_group(&group,l)?;confirm_process_limits(l)?;
    let root=root.canonicalize().map_err(unavailable)?;
    check_repository(&root,l)?;
    if sentinel.starts_with(&root){return Err(ExternalVerifyError::IsolationFailed);}
    restrict_writes(&root)?;
    // Positive control: normal writes inside the bounded filesystem work.
    let inside=root.join(format!(".rd-isolation-probe-{}",nonce()?));
    let mut file=fs::OpenOptions::new().create_new(true).write(true).open(&inside).map_err(failed)?;
    file.write_all(b"probe").map_err(failed)?;drop(file);fs::remove_file(&inside).map_err(failed)?;
    // Negative controls: the caller-owned temporary sentinel is writable
    // before Landlock; neither truncation nor creation outside may work.
    let denied=|r:io::Result<File>|matches!(r,Err(e) if e.kind()==io::ErrorKind::PermissionDenied);
    if !denied(fs::OpenOptions::new().write(true).truncate(true).open(&sentinel))||
        !denied(fs::OpenOptions::new().write(true).create_new(true).open(sentinel.with_file_name("forbidden"))){
        return Err(ExternalVerifyError::IsolationFailed);
    }
    Ok(())
}
pub(super) fn probe_cli(args:impl Iterator<Item=OsString>)->io::Result<()>{
    match probe(args){
        Ok(())=>{println!("OK isolation");Ok(())}
        Err(e)=>{println!("ERR {}",e.code());Err(io::Error::other("isolation probe failed"))}
    }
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
    // The launcher attaches the child before exec. An independently
    // invoked internal command must not self-attach or weaken the caps.
    confirm_group(&group,limits)?;
    confirm_process_limits(limits)?;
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
        assert!(parse_response(true,format!("OK {}\n","A".repeat(40)).as_bytes(),"repo",ExternalIdentity::GitSha1).is_err());
        assert!(parse_response(true,format!("OK {id}\nextra\n").as_bytes(),"repo",ExternalIdentity::GitSha1).is_err());
        assert!(matches!(parse_response(false,b"ERR limit\n","repo",ExternalIdentity::GitSha1),Err(ExternalVerifyError::Limit)));
    }
}
