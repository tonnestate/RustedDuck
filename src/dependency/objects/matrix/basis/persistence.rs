//! Independently named immutable algebraic tensor objects. A separate
//! object namespace prevents graph checkpoint GC from reclaiming
//! tensor blocks. The store's exclusive-writer contract applies.
//! Fingerprints are not cryptographic authentication.
use super::{AlgebraicTensor,safe};
use crate::dependency::{charge,DependencyError,Result,MAX_ROWS};
use crate::dependency::objects::{ObjectId,ObjectStorageStats,ObjectGcReport,ensure_directory,intern,read_object,read_bounded,put_id,read_id,sync_dir,bad,io,DIRECTORY};
use crate::dependency::checkpoint::{checksum,put32,put64,Reader,write_atomic};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path,PathBuf};
pub(in crate::dependency) mod dag;
pub use dag::{TensorDependencyBuilder,TensorDependencyGraph,TensorNodeId,TensorDependencyStats};

const DIR:&str="algebraic-tensors";
const MAGIC:&[u8;8]=b"RDTENS01";
const AXIS:&[u8;8]=b"RDTKEY01";
const COEFF:&[u8;8]=b"RDTCOF01";
const BLOCK:usize=256;
const MAX_RANK:usize=3;
const MAX_REFS:usize=4096;
const MAX_MANIFEST:usize=65536;
const MAX_OBJECTS:usize=65536;
const MAX_MARK_BYTES:usize=512*1024*1024;
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct TensorObjectStats{
    pub created:usize,
    pub reused:usize,
    pub object_bytes_written:usize,
    pub manifest_bytes:usize,
    pub logical_cells:usize,
    pub coefficient_cells:usize,
}
fn name_ok(name:&str)->bool{
    !name.is_empty()&&name.len()<=64&&name.bytes().all(|c|c.is_ascii_alphanumeric()||c==b'_'||c==b'-')
}
fn path(root:&Path,name:&str)->Result<PathBuf>{
    if !name_ok(name){return Err(DependencyError::InvalidTensorName);}
    Ok(root.join(format!("{name}.rdtensor")))
}
fn namespace(root:&Path,create:bool)->Result<Option<PathBuf>>{
    let dir=root.join(DIR);
    match fs::symlink_metadata(&dir){
        Ok(m) if m.file_type().is_dir()=>{},
        Ok(_)=>return Err(bad()),
        Err(e) if e.kind()==std::io::ErrorKind::NotFound&&create=>{
            fs::create_dir(&dir).map_err(io)?;sync_dir(root)?;
        },
        Err(e) if e.kind()==std::io::ErrorKind::NotFound=>return Ok(None),
        Err(e)=>return Err(io(e)),
    }
    if create{ensure_directory(&dir)?;}
    else if !fs::symlink_metadata(dir.join(DIRECTORY)).map_err(io)?.file_type().is_dir(){return Err(bad());}
    Ok(Some(dir))
}
fn valid(t:&AlgebraicTensor)->Result<()>{
    if t.scope[0]>=t.scope[1]||!(1..=MAX_RANK).contains(&t.rank){return Err(bad());}
    for (keys,rows) in t.keys.iter().zip([&t.left,&t.right]){
        if keys.is_empty()||keys.len()>MAX_ROWS||keys.len()!=rows.len()||
            keys.windows(2).any(|p|p[0]>=p[1])||rows.iter().any(|r|r.len()!=t.rank){return Err(bad());}
    }
    if safe(&t.left,&t.right,t.rank).is_none(){return Err(bad());}
    Ok(())
}
#[derive(Clone)]
struct AxisRefs{
    n:usize,
    blocks:Vec<(ObjectId,ObjectId)>,
}
struct Manifest{
    scope:[u32;2],
    rank:usize,
    axes:[AxisRefs;2],
}
fn encode_manifest(m:&Manifest)->Result<Vec<u8>>{
    let mut payload=Vec::new();
    for var in m.scope{payload.extend_from_slice(&var.to_le_bytes());}
    put32(&mut payload,m.rank)?;
    for a in &m.axes{
        put32(&mut payload,a.n)?;put32(&mut payload,a.blocks.len())?;
        for &(k,c) in &a.blocks{put_id(&mut payload,k)?;put_id(&mut payload,c)?;}
    }
    let mut bytes=Vec::new();bytes.extend_from_slice(MAGIC);
    put64(&mut bytes,payload.len() as u64);put64(&mut bytes,checksum(&payload));
    bytes.extend_from_slice(&payload);Ok(bytes)
}
fn decode_manifest(bytes:&[u8])->Result<Manifest>{
    if bytes.len()<24||bytes.len()>MAX_MANIFEST{return Err(bad());}
    let mut r=Reader{bytes,pos:0};
    if r.take(8)?!=MAGIC{return Err(bad());}
    let len=usize::try_from(r.u64()?).map_err(|_|bad())?;let hash=r.u64()?;
    if len!=bytes.len()-24{return Err(bad());}
    let payload=r.take(len)?;
    if checksum(payload)!=hash{return Err(bad());}
    let mut r=Reader{bytes:payload,pos:0};
    let scope=[u32::from_le_bytes(r.take(4)?.try_into().map_err(|_|bad())?),
               u32::from_le_bytes(r.take(4)?.try_into().map_err(|_|bad())?)];
    let rank=r.count(MAX_RANK)?;
    if rank==0||scope[0]>=scope[1]{return Err(bad());}
    let mut axis=||->Result<AxisRefs>{
        let n=r.count(MAX_ROWS)?;let count=r.count((MAX_ROWS+BLOCK-1)/BLOCK)?;
        if n==0||count!=(n+BLOCK-1)/BLOCK{return Err(bad());}
        let mut blocks=Vec::with_capacity(count);
        for i in 0..count{
            let k=read_id(&mut r)?;let c=read_id(&mut r)?;
            let n=(n-i*BLOCK).min(BLOCK);
            if k.len as usize!=12+n*8||c.len as usize!=16+n*rank*16{return Err(bad());}
            blocks.push((k,c));
        }
        Ok(AxisRefs{n,blocks})
    };
    let axes=[axis()?,axis()?];
    if r.pos!=payload.len(){return Err(bad());}
    Ok(Manifest{scope,rank,axes})
}
fn store_axis(root:&Path,keys:&[u64],rows:&[Vec<i128>],rank:usize,stats:&mut ObjectStorageStats)->Result<AxisRefs>{
    let mut blocks=Vec::new();
    for (keys,rows) in keys.chunks(BLOCK).zip(rows.chunks(BLOCK)){
        let mut k=Vec::new();k.extend_from_slice(AXIS);put32(&mut k,keys.len())?;
        for &v in keys{put64(&mut k,v);}
        let mut c=Vec::new();c.extend_from_slice(COEFF);put32(&mut c,rows.len())?;put32(&mut c,rank)?;
        for row in rows{for &v in row{c.extend_from_slice(&v.to_le_bytes());}}
        blocks.push((intern(root,&k,stats)?,intern(root,&c,stats)?));
    }
    Ok(AxisRefs{n:keys.len(),blocks})
}
fn load_axis(root:&Path,a:&AxisRefs,rank:usize)->Result<(Vec<u64>,Vec<Vec<i128>>)>{
    let mut keys=Vec::with_capacity(a.n);let mut rows=Vec::with_capacity(a.n);
    for (i,&(ki,ci)) in a.blocks.iter().enumerate(){
        let n=(a.n-i*BLOCK).min(BLOCK);
        let k=read_object(root,ki)?;let c=read_object(root,ci)?;
        let mut kr=Reader{bytes:&k,pos:0};let mut cr=Reader{bytes:&c,pos:0};
        if kr.take(8)?!=AXIS||cr.take(8)?!=COEFF||kr.count(BLOCK)?!=n||cr.count(BLOCK)?!=n||cr.count(MAX_RANK)?!=rank{return Err(bad());}
        for _ in 0..n{
            let key=kr.u64()?;
            if keys.last().is_some_and(|&old|old>=key){return Err(bad());}
            keys.push(key);
            let mut row=Vec::with_capacity(rank);
            for _ in 0..rank{row.push(i128::from_le_bytes(cr.take(16)?.try_into().map_err(|_|bad())?));}
            rows.push(row);
        }
        if kr.pos!=k.len()||cr.pos!=c.len(){return Err(bad());}
    }
    Ok((keys,rows))
}
fn restore(root:&Path,m:&Manifest)->Result<AlgebraicTensor>{
    let (a,left)=load_axis(root,&m.axes[0],m.rank)?;
    let (b,right)=load_axis(root,&m.axes[1],m.rank)?;
    let t=AlgebraicTensor{scope:m.scope,keys:[a,b],left,right,rank:m.rank};
    valid(&t)?;Ok(t)
}
/// Independent conservative natural-value certificate using extrema
/// of each signed coefficient lane. If inconclusive, stream exact
/// output checks under a caller-supplied budget without allocation.
fn verify(t:&AlgebraicTensor,mut work:usize)->Result<()>{verify_budget(t,&mut work)}
fn verify_budget(t:&AlgebraicTensor,work:&mut usize)->Result<()>{
    charge(work,(t.keys[0].len()+t.keys[1].len())*t.rank*2)?;
    let mut lower=0i128;let mut certified=true;
    for k in 0..t.rank{
        let min=|rows:&[Vec<i128>]|rows.iter().map(|r|r[k]).min().unwrap_or(0);
        let max=|rows:&[Vec<i128>]|rows.iter().map(|r|r[k]).max().unwrap_or(0);
        let (a,b,c,d)=(min(&t.left),max(&t.left),min(&t.right),max(&t.right));
        let p=[a.checked_mul(c),a.checked_mul(d),b.checked_mul(c),b.checked_mul(d)];
        let Some(v)=p.into_iter().collect::<Option<Vec<_>>>().and_then(|v|v.into_iter().min())else{certified=false;break;};
        let Some(v)=lower.checked_add(v)else{certified=false;break;};lower=v;
    }
    if certified&&lower>=0{return Ok(());}
    charge(work,t.logical_cells().checked_mul(t.rank+1).ok_or(DependencyError::WorkLimit)?)?;
    for i in 0..t.keys[0].len(){for j in 0..t.keys[1].len(){t.at(i,j).map_err(|_|bad())?;}}
    Ok(())
}
pub(in crate::dependency) fn save(root:&Path,name:&str,t:&AlgebraicTensor)->Result<TensorObjectStats>{
    if !name_ok(name){return Err(DependencyError::InvalidTensorName);}
    valid(t)?;
    let dir=namespace(root,true)?.ok_or_else(bad)?;
    let target=path(&dir,name)?;
    match fs::symlink_metadata(&target){
        Ok(_)=>return Err(DependencyError::TensorAlreadyExists),
        Err(e) if e.kind()==std::io::ErrorKind::NotFound=>{},
        Err(e)=>return Err(io(e)),
    }
    let mut stats=ObjectStorageStats::default();
    let axes=[store_axis(&dir,&t.keys[0],&t.left,t.rank,&mut stats)?,
              store_axis(&dir,&t.keys[1],&t.right,t.rank,&mut stats)?];
    let bytes=encode_manifest(&Manifest{scope:t.scope,rank:t.rank,axes})?;
    if bytes.len()>MAX_MANIFEST{return Err(DependencyError::SizeLimit);}
    write_atomic(&target,&bytes)?;
    Ok(TensorObjectStats{created:stats.created,reused:stats.reused,object_bytes_written:stats.object_bytes_written,
        manifest_bytes:bytes.len(),logical_cells:t.logical_cells(),coefficient_cells:t.coefficient_cells()})
}
pub(in crate::dependency) fn load(root:&Path,name:&str,work:Option<usize>)->Result<AlgebraicTensor>{
    if !name_ok(name){return Err(DependencyError::InvalidTensorName);}
    let dir=namespace(root,false)?.ok_or(DependencyError::Io(std::io::ErrorKind::NotFound))?;
    let t=restore(&dir,&decode_manifest(&read_bounded(&path(&dir,name)?,MAX_MANIFEST)?)?)?;
    if let Some(work)=work{verify(&t,work)?;}
    Ok(t)
}
pub(in crate::dependency) fn remove(root:&Path,name:&str)->Result<()>{
    if !name_ok(name){return Err(DependencyError::InvalidTensorName);}
    let dir=namespace(root,false)?.ok_or(DependencyError::Io(std::io::ErrorKind::NotFound))?;
    let p=path(&dir,name)?;
    if !fs::symlink_metadata(&p).map_err(io)?.file_type().is_file(){return Err(bad());}
    fs::remove_file(p).map_err(io)?;sync_dir(&dir)
}
/// Mark all named roots before deleting anything. A corrupt manifest
/// or reachable block aborts the sweep. Graph GC has a separate root.
pub(in crate::dependency) fn collect(root:&Path)->Result<ObjectGcReport>{
    let Some(dir)=namespace(root,false)?else{return Ok(ObjectGcReport::default());};
    let mut marked=BTreeSet::new();let mut manifests=0;let mut bytes=0usize;
    for entry in fs::read_dir(&dir).map_err(io)?{
        let entry=entry.map_err(io)?;
        let name=entry.file_name();
        let Some(name)=name.to_str()else{continue;};
        let roots=if let Some(name)=name.strip_suffix(".rdtensor"){
            if !name_ok(name){return Err(bad());}
            vec![decode_manifest(&read_bounded(&entry.path(),MAX_MANIFEST)?)?]
        }else if let Some(name)=name.strip_suffix(".rdtdag"){
            if !name_ok(name){return Err(bad());}
            dag::manifest_roots(&entry.path())?
        }else{continue;};
        manifests+=1;if manifests>MAX_REFS{return Err(DependencyError::SizeLimit);}
        for m in roots{
            // Bound total decoding work even if many manifests repeat blocks.
            for axis in &m.axes{for &(k,c) in &axis.blocks{
                for id in [k,c]{
                    bytes=bytes.checked_add(id.len as usize).ok_or(DependencyError::SizeLimit)?;
                    if bytes>MAX_MARK_BYTES{return Err(DependencyError::SizeLimit);}
                    marked.insert(id);if marked.len()>MAX_OBJECTS{return Err(DependencyError::SizeLimit);}
                }
            }}
            restore(&dir,&m)?;
        }
    }
    let mut sweep=Vec::new();let mut scanned=0usize;
    let objects=dir.join(DIRECTORY);
    for entry in fs::read_dir(&objects).map_err(io)?{
        let entry=entry.map_err(io)?;scanned+=1;
        if scanned>MAX_OBJECTS{return Err(DependencyError::SizeLimit);}
        let name=entry.file_name();
        let Some(id)=name.to_str().and_then(ObjectId::parse)else{continue;};
        if !entry.file_type().map_err(io)?.is_file(){return Err(bad());}
        if !marked.contains(&id){sweep.push((entry.path(),entry.metadata().map_err(io)?.len()));}
    }
    let mut out=ObjectGcReport{reachable:marked.len(),..ObjectGcReport::default()};
    for (path,len) in sweep{
        fs::remove_file(path).map_err(io)?;out.removed+=1;out.removed_bytes=out.removed_bytes.saturating_add(len);
    }
    sync_dir(&objects)?;Ok(out)
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::{DependencyBuilder,MathematicalStore};
    use crate::dependency::Value;
    fn tensor()->AlgebraicTensor{
        let keys=(0..600u64).collect::<Vec<_>>();
        let rows=keys.iter().map(|&x|vec![x as i128+1,2]).collect::<Vec<_>>();
        AlgebraicTensor{scope:[1,2],keys:[keys.clone(),keys],left:rows.clone(),right:rows,rank:2}
    }
    #[test]
    fn block_reuse_restart_gc_and_verified_load(){
        let dir=std::env::temp_dir().join(format!("rd-persist-tensor-{}-{:?}",std::process::id(),std::thread::current().id()));
        fs::create_dir(&dir).unwrap();
        let mut b=DependencyBuilder::new(1000);b.source(Value::scalar(1)).unwrap();
        let mut store=MathematicalStore::create(&dir,b.finish(),4096).unwrap();
        let t=tensor();let first=store.save_tensor("v0",&t).unwrap();
        assert_eq!((first.created,first.reused),(6,6));
        let mut changed=t.clone();changed.left[300][0]+=1;
        let s=store.save_tensor("v1",&changed).unwrap();
        assert_eq!((s.created,s.reused),(1,11));
        assert!(matches!(store.save_tensor("v1",&t),Err(DependencyError::TensorAlreadyExists)));
        assert!(store.save_tensor("../bad",&t).is_err());
        assert_eq!(store.load_tensor_verified("v1",10000).unwrap(),changed);
        store.collect_objects().unwrap();
        store.remove_tensor("v0").unwrap();
        assert_eq!(store.collect_tensor_objects().unwrap().removed,0); // old block shared by right
        store.remove_tensor("v1").unwrap();
        assert_eq!(store.collect_tensor_objects().unwrap().removed,7);
        store.save_tensor("v2",&changed).unwrap();
        drop(store);
        let (store,_)=MathematicalStore::open(&dir,4096).unwrap();
        assert_eq!(store.load_tensor_trusted("v2").unwrap(),changed);
        drop(store);fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn verified_restore_rejects_negative_semantics_and_bad_blocks(){
        let mut t=tensor();t.left[300]=vec![-5,0];
        assert!(valid(&t).is_ok());
        assert!(matches!(verify(&t,10000),Err(DependencyError::WorkLimit)));
        assert!(verify(&t,2_000_000).is_err());
        let mut t=tensor();t.left[300]=vec![5,-1];
        assert!(verify(&t,2_000_000).is_ok());
        let dir=std::env::temp_dir().join(format!("rd-tensor-corrupt-{}-{:?}",std::process::id(),std::thread::current().id()));
        fs::create_dir(&dir).unwrap();
        save(&dir,"good",&t).unwrap();
        let ns=namespace(&dir,false).unwrap().unwrap();
        let m=decode_manifest(&fs::read(path(&ns,"good").unwrap()).unwrap()).unwrap();
        let id=m.axes[0].blocks[0].1;
        let mut bytes=fs::read(id.path(&ns)).unwrap();bytes[0]^=1;fs::write(id.path(&ns),bytes).unwrap();
        assert!(load(&dir,"good",None).is_err());
        assert!(collect(&dir).is_err());
        fs::remove_dir_all(dir).unwrap();
    }
}
