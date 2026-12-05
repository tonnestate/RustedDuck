//! Native extension host ABI. This module deliberately does not pretend
//! that the RustedDuck client ABI is the upstream DuckDB extension ABI.
//! Trusted local native code can initialize a database connection via a
//! fixed C function table; upstream artifacts are inspected, not executed.
use super::*;
use std::io::{self,Read,Seek,SeekFrom};
use std::path::{Path,PathBuf};

pub const NATIVE_EXTENSION_ABI_V1:u32=1;
pub const DUCKDB_EXTENSION_FOOTER_BYTES:usize=512;
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum DuckDbExtensionAbi{
    Cpp,
    CStableV1,
    CStableV2,
    CUnstable,
    Unknown(String),
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct DuckDbExtensionMetadata{
    pub platform:String,
    pub target_version:String,
    pub extension_version:String,
    pub abi:DuckDbExtensionAbi,
    /// Presence only. Cryptographic signature verification is not implemented.
    pub signature_present:bool,
}
impl DuckDbExtensionMetadata{
    pub fn from_footer(footer:&[u8])->io::Result<Self>{
        let invalid=|s:&str|io::Error::new(io::ErrorKind::InvalidData,s);
        if footer.len()!=DUCKDB_EXTENSION_FOOTER_BYTES{return Err(invalid("invalid DuckDB extension footer size"));}
        // Eight 32-byte fields in reverse order, followed by 256 signature bytes.
        let field=|i:usize|->io::Result<String>{
            let start=(7-i)*32;
            let bytes=&footer[start..start+32];
            let end=bytes.iter().rposition(|&b|b!=0).map_or(0,|p|p+1);
            let value=std::str::from_utf8(&bytes[..end]).map_err(|_|invalid("non-UTF-8 extension metadata"))?;
            if value.chars().any(|c|c.is_control()){return Err(invalid("invalid control character in extension metadata"));}
            Ok(value.into())
        };
        if field(0)?!="4"{return Err(invalid("invalid DuckDB extension footer magic"));}
        let platform=field(1)?;let target_version=field(2)?;let extension_version=field(3)?;
        if platform.is_empty()||target_version.is_empty(){return Err(invalid("missing extension platform or version"));}
        let abi=match field(4)?.as_str(){
            ""|"CPP"=>DuckDbExtensionAbi::Cpp,
            "C_STRUCT_UNSTABLE"=>DuckDbExtensionAbi::CUnstable,
            "C_STRUCT"=>{
                let version=target_version.strip_prefix('v').unwrap_or(&target_version);
                let mut parts=version.split('.');
                let major=parts.next().and_then(|p|p.parse::<u32>().ok());
                let minor=parts.next().and_then(|p|p.parse::<u32>().ok());
                let patch=parts.next().and_then(|p|p.parse::<u32>().ok());
                match (major,minor,patch,parts.next()){
                    (Some(1),Some(_),Some(_),None)=>DuckDbExtensionAbi::CStableV1,
                    (Some(2),Some(_),Some(_),None)=>DuckDbExtensionAbi::CStableV2,
                    _=>DuckDbExtensionAbi::Unknown(format!("C_STRUCT:{target_version}")),
                }
            }
            other=>DuckDbExtensionAbi::Unknown(other.into()),
        };
        Ok(Self{platform,target_version,extension_version,abi,signature_present:footer[256..].iter().any(|&b|b!=0)})
    }
    pub fn read(path:impl AsRef<Path>)->io::Result<Self>{
        let mut file=std::fs::File::open(path)?;
        if file.metadata()?.len()<DUCKDB_EXTENSION_FOOTER_BYTES as u64{
            return Err(io::Error::new(io::ErrorKind::InvalidData,"file too short for DuckDB extension footer"));
        }
        file.seek(SeekFrom::End(-(DUCKDB_EXTENSION_FOOTER_BYTES as i64)))?;
        let mut footer=[0;DUCKDB_EXTENSION_FOOTER_BYTES];
        file.read_exact(&mut footer)?;
        Self::from_footer(&footer)
    }
}

/// Frozen v1 layout, mirrored in include/rustedduck_extension.h.
/// Pointer table is valid for the process lifetime. The native handle
/// and buffer contracts are identical to the existing rd_* C ABI.
#[repr(C)]
pub struct NativeExtensionApiV1{
    pub abi_version:u32,
    pub struct_size:usize,
    pub last_error:unsafe extern "C" fn(*mut u8,usize)->usize,
    pub execute:unsafe extern "C" fn(u64,*const u8,usize,*mut u64)->i32,
    pub execute_typed:unsafe extern "C" fn(u64,*const u8,usize,*mut u64)->i32,
    pub result_close:extern "C" fn(u64)->i32,
    pub result_info:unsafe extern "C" fn(u64,*mut u32,*mut u64,*mut u64,*mut u64)->i32,
    pub column_name:unsafe extern "C" fn(u64,usize,*mut u8,usize,*mut usize)->i32,
    pub column_type:unsafe extern "C" fn(u64,usize,*mut u8,usize,*mut usize)->i32,
    pub cell:unsafe extern "C" fn(u64,usize,usize,*mut u32,*mut u8,usize,*mut usize)->i32,
    pub prepare:unsafe extern "C" fn(u64,*const u8,usize,*mut u64)->i32,
    pub statement_close:extern "C" fn(u64)->i32,
    pub parameter_count:unsafe extern "C" fn(u64,*mut usize)->i32,
    pub parameter_name:unsafe extern "C" fn(u64,usize,*mut u8,usize,*mut usize)->i32,
    pub bind:unsafe extern "C" fn(u64,usize,u32,*const u8,usize)->i32,
    pub clear_bindings:extern "C" fn(u64)->i32,
    pub execute_prepared:unsafe extern "C" fn(u64,*mut u64)->i32,
    pub execute_prepared_typed:unsafe extern "C" fn(u64,*mut u64)->i32,
    pub begin:extern "C" fn(u64)->i32,
    pub commit:extern "C" fn(u64)->i32,
    pub rollback:extern "C" fn(u64)->i32,
    pub transaction_state:unsafe extern "C" fn(u64,*mut u32)->i32,
    pub catalog:unsafe extern "C" fn(u64,u32,*const u8,usize,*mut u64)->i32,
}
static API:NativeExtensionApiV1=NativeExtensionApiV1{
    abi_version:NATIVE_EXTENSION_ABI_V1,struct_size:std::mem::size_of::<NativeExtensionApiV1>(),
    last_error:rd_last_error,execute:rd_execute,execute_typed:rd_execute_typed,
    result_close:rd_result_close,result_info:rd_result_info,column_name:rd_column_name,
    column_type:rd_column_type,cell:rd_cell,prepare:rd_prepare,statement_close:rd_statement_close,
    parameter_count:rd_parameter_count,parameter_name:rd_parameter_name,bind:rd_bind,
    clear_bindings:rd_clear_bindings,execute_prepared:rd_execute_prepared,execute_prepared_typed:rd_execute_prepared_typed,
    begin:rd_begin,commit:rd_commit,rollback:rd_rollback,transaction_state:rd_transaction_state,catalog:rd_catalog,
};
#[no_mangle]
pub extern "C" fn rd_extension_get_api(version:u32,minimum_size:usize)->*const NativeExtensionApiV1{
    if version!=NATIVE_EXTENSION_ABI_V1||minimum_size>API.struct_size{return std::ptr::null();}
    &API
}

/// An extension entry point receives a borrowed connection handle and
/// a process-lifetime function table. Returning nonzero reports failure.
/// No locks are held across extension code. This is native trusted code,
/// not a sandbox or transactional rollback boundary.
pub type NativeExtensionInitV1=unsafe extern "C" fn(*const NativeExtensionApiV1,u64)->i32;

enum CachedSymbol{Loading,Ready(usize),Failed(String)}
static EXTENSIONS:OnceLock<Mutex<BTreeMap<PathBuf,CachedSymbol>>>=OnceLock::new();
const MAX_LIBRARIES:usize=64;

fn library_symbol(path:&Path)->Outcome<usize>{
    let cache=EXTENSIONS.get_or_init(||Mutex::new(BTreeMap::new()));
    {
        let mut cache=cache.lock().map_err(|_|poisoned())?;
        if let Some(state)=cache.get(path){
            return match state{
                CachedSymbol::Ready(p)=>Ok(*p),
                CachedSymbol::Failed(e)=>Err(fault(ERROR,e.clone())),
                CachedSymbol::Loading=>Err(fault(ERROR,"extension is currently being loaded")),
            };
        }
        if cache.len()>=MAX_LIBRARIES{return Err(fault(ERROR,"native extension library limit"));}
        cache.insert(path.to_owned(),CachedSymbol::Loading);
    }
    // Constructors may call back into the host. Never hold the cache lock here.
    let loaded=platform_symbol(path);
    let mut cache=cache.lock().map_err(|_|poisoned())?;
    match loaded{
        Ok(p)=>{cache.insert(path.to_owned(),CachedSymbol::Ready(p));Ok(p)}
        Err(e)=>{cache.insert(path.to_owned(),CachedSymbol::Failed(e.clone()));Err(fault(ERROR,e))}
    }
}

#[cfg(unix)]
fn platform_symbol(path:&Path)->Result<usize,String>{
    use std::ffi::{c_char,c_int,c_void,CStr,CString};
    use std::os::unix::ffi::OsStrExt;
    #[cfg_attr(any(target_os="linux",target_os="android"),link(name="dl"))]
    extern "C"{
        fn dlopen(name:*const c_char,flags:c_int)->*mut c_void;
        fn dlsym(handle:*mut c_void,symbol:*const c_char)->*mut c_void;
        fn dlerror()->*const c_char;
    }
    fn error()->String{
        let p=unsafe{dlerror()};
        if p.is_null(){"dynamic loader failure".into()}else{unsafe{CStr::from_ptr(p)}.to_string_lossy().into_owned()}
    }
    let file=CString::new(path.as_os_str().as_bytes()).map_err(|_|"NUL in extension path".to_owned())?;
    // RTLD_NOW; RTLD_LOCAL is the default when no global flag is supplied.
    let handle=unsafe{dlopen(file.as_ptr(),2)};
    if handle.is_null(){return Err(error());}
    // Keep successfully mapped libraries pinned, including libraries whose
    // initializer is absent or fails: constructors can have side effects.
    unsafe{dlerror();};
    let symbol=unsafe{dlsym(handle,b"rd_extension_init_v1\0".as_ptr().cast())};
    if symbol.is_null(){return Err(error());}
    Ok(symbol as usize)
}
#[cfg(windows)]
fn platform_symbol(path:&Path)->Result<usize,String>{
    use std::ffi::c_void;
    use std::os::windows::ffi::OsStrExt;
    #[link(name="kernel32")]
    extern "system"{
        fn LoadLibraryExW(name:*const u16,file:*mut c_void,flags:u32)->*mut c_void;
        fn GetProcAddress(module:*mut c_void,name:*const u8)->*mut c_void;
    }
    let mut wide=path.as_os_str().encode_wide().collect::<Vec<_>>();
    if wide.contains(&0){return Err("NUL in extension path".into());}
    wide.push(0);
    // Restrict dependent DLL lookup to the library directory and default safe search locations.
    let module=unsafe{LoadLibraryExW(wide.as_ptr(),std::ptr::null_mut(),0x100|0x1000)};
    if module.is_null(){return Err(io::Error::last_os_error().to_string());}
    let symbol=unsafe{GetProcAddress(module,b"rd_extension_init_v1\0".as_ptr())};
    if symbol.is_null(){return Err(io::Error::last_os_error().to_string());}
    Ok(symbol as usize)
}
#[cfg(not(any(unix,windows)))]
fn platform_symbol(_: &Path)->Result<usize,String>{Err("native extension loading unsupported on this platform".into())}

#[no_mangle]
pub unsafe extern "C" fn rd_native_extension_load_v1(connection_id:u64,path:*const u8,len:usize)->i32{
    boundary(||{
        // Hold the connection's Arc, but not its mutex, during the callback.
        let _connection=connection(connection_id)?;
        let path=unsafe{input(path,len,MAX_PATH)?};
        if path.is_empty()||path.contains('\0'){return Err(argument("invalid extension path"));}
        let path=std::fs::canonicalize(path).map_err(|e|fault(ERROR,e.to_string()))?;
        if !path.is_file(){return Err(argument("extension path must be a regular file"));}
        let ext=path.extension().and_then(|s|s.to_str()).unwrap_or("");
        if !matches!(ext,"so"|"dylib"|"dll"){return Err(argument("only native .so, .dylib or .dll extensions are accepted"));}
        if DuckDbExtensionMetadata::read(&path).is_ok(){
            return Err(argument("DuckDB binary extension ABI is not supported by this host"));
        }
        let symbol=library_symbol(&path)?;
        // SAFETY: explicit caller trust and the documented rd_extension_init_v1
        // symbol contract. The OS loader cannot validate foreign signatures.
        let init:NativeExtensionInitV1=unsafe{std::mem::transmute(symbol)};
        LAST_ERROR.with(|v|v.borrow_mut().clear());
        let status=unsafe{init(&API,connection_id)};
        if status!=OK{
            let message=LAST_ERROR.with(|v|v.borrow().clone());
            return Err(fault(ERROR,format!("native extension initializer returned {status}: {message}")));
        }
        Ok(OK)
    })
}

#[cfg(test)]
mod tests{
    use super::*;
    fn footer(abi:&str,version:&str)->[u8;512]{
        let mut f=[0;512];
        for (i,s) in ["4","linux_amd64",version,"v0.1.0",abi].iter().enumerate(){
            let start=(7-i)*32;f[start..start+s.len()].copy_from_slice(s.as_bytes());
        }
        f
    }
    #[test]fn distinguishes_upstream_abi_families_without_claiming_signature_verification(){
        let mut f=footer("C_STRUCT","v1.2.0");
        assert_eq!(DuckDbExtensionMetadata::from_footer(&f).unwrap().abi,DuckDbExtensionAbi::CStableV1);
        assert!(!DuckDbExtensionMetadata::from_footer(&f).unwrap().signature_present);
        f[511]=1;assert!(DuckDbExtensionMetadata::from_footer(&f).unwrap().signature_present);
        assert_eq!(DuckDbExtensionMetadata::from_footer(&footer("C_STRUCT","v2.0.0")).unwrap().abi,DuckDbExtensionAbi::CStableV2);
        assert_eq!(DuckDbExtensionMetadata::from_footer(&footer("C_STRUCT_UNSTABLE","v2.0.0")).unwrap().abi,DuckDbExtensionAbi::CUnstable);
        assert_eq!(DuckDbExtensionMetadata::from_footer(&footer("CPP","v2.0.0")).unwrap().abi,DuckDbExtensionAbi::Cpp);
        f[224]=b'5';assert!(DuckDbExtensionMetadata::from_footer(&f).is_err());
    }
    #[test]fn negotiated_table_executes_native_sql(){
        assert!(rd_extension_get_api(2,0).is_null());
        assert!(rd_extension_get_api(1,std::mem::size_of::<NativeExtensionApiV1>()+1).is_null());
        let api=rd_extension_get_api(1,std::mem::size_of::<NativeExtensionApiV1>());
        assert!(!api.is_null());let api=unsafe{&*api};
        let(mut db,mut conn,mut result)=(0,0,0);
        unsafe{
            assert_eq!(rd_open(std::ptr::null(),0,&mut db),OK);
            assert_eq!(rd_connect(db,&mut conn),OK);
            let sql=b"SELECT 42 AS n";
            assert_eq!((api.execute_typed)(conn,sql.as_ptr(),sql.len(),&mut result),OK);
            let(mut kind,mut rows,mut cols,mut affected)=(0,0,0,0);
            assert_eq!((api.result_info)(result,&mut kind,&mut rows,&mut cols,&mut affected),OK);
            assert_eq!((rows,cols),(1,1));
            assert_eq!((api.result_close)(result),OK);
            assert_eq!(rd_connection_close(conn),OK);
            assert_eq!(rd_database_close(db),OK);
        }
    }
}
