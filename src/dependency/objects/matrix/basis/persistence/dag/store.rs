//! Single-writer compressed tensor snapshot store. One manifest
//! publishes the checkpoint generation and its independent WAL.
//! All generations share the tensor block namespace. Exclusive
//! directory access is required; no OS locking or SQL transaction
//! integration is implied. Historical Arc snapshots pin memory,
//! not retired files.
use super::{TensorDependencyGraph,TensorDependencyStats,TensorNodeId,TensorWal};
use super::super::{AlgebraicTensor,TensorObjectStats,namespace,collect};
use crate::dependency::{DependencyError,Result,WalRecovery,ObjectGcReport};
use crate::dependency::objects::{io,sync_dir,read_bounded};
use crate::dependency::checkpoint::{checksum,write_atomic};
use std::fs;
use std::path::{Path,PathBuf};
use std::sync::{Arc,RwLock};

const MAGIC:&[u8;8]=b"RDTMVC01";
const CURRENT:&str="TENSOR_CURRENT";
const PREFIX:&str="rdtensor-gen-";
const WAL:&str="graph.wal";
const MAX_THRESHOLD:usize=64*1024*1024;

fn bad()->DependencyError{DependencyError::InvalidManifest}
fn threshold(n:usize)->Result<()>{
    if !(33..=MAX_THRESHOLD).contains(&n){return Err(DependencyError::InvalidCompactionThreshold);}
    Ok(())
}
fn gen_name(id:u64)->String{format!("{PREFIX}{id:016x}")}
fn generation(root:&Path,id:u64)->PathBuf{root.join(gen_name(id))}
fn base_name(id:u64)->String{format!("base-{id:016x}")}
fn parse_generation(name:&str)->Option<u64>{
    let id=u64::from_str_radix(name.strip_prefix(PREFIX)?,16).ok()?;
    (gen_name(id)==name).then_some(id)
}
fn directory(path:&Path)->Result<()>{
    if !fs::symlink_metadata(path).map_err(io)?.file_type().is_dir(){return Err(bad());}
    Ok(())
}
fn regular(path:&Path)->Result<()>{
    if !fs::symlink_metadata(path).map_err(io)?.file_type().is_file(){return Err(bad());}
    Ok(())
}
fn manifest(id:u64)->[u8;24]{
    let mut bytes=[0u8;24];bytes[..8].copy_from_slice(MAGIC);
    bytes[8..16].copy_from_slice(&id.to_le_bytes());
    let hash=checksum(&bytes[..16]);bytes[16..].copy_from_slice(&hash.to_le_bytes());
    bytes
}
fn decode_manifest(bytes:&[u8])->Result<u64>{
    if bytes.len()!=24||&bytes[..8]!=MAGIC{return Err(bad());}
    let id=u64::from_le_bytes(bytes[8..16].try_into().map_err(|_|bad())?);
    if bytes!=manifest(id).as_slice(){return Err(bad());}
    Ok(id)
}
fn active(root:&Path)->Result<u64>{
    decode_manifest(&read_bounded(&root.join(CURRENT),24)?)
}
fn publish(root:&Path,id:u64)->Result<()>{
    write_atomic(&root.join(CURRENT),&manifest(id))
}
/// Never reuse an interrupted stage or overwrite its WAL. Its
/// checkpoint remains a GC root until explicit retired pruning.
fn stage(root:&Path,mut id:u64,base:&TensorDependencyGraph)->Result<(u64,TensorWal,TensorObjectStats)>{
    loop{
        let dir=generation(root,id);
        match fs::create_dir(&dir){
            Ok(())=>{
                let stats=super::save(root,&base_name(id),base)?;
                let wal=TensorWal::create(dir.join(WAL),base.clone())?;
                sync_dir(&dir)?;sync_dir(root)?;
                return Ok((id,wal,stats));
            },
            Err(e) if e.kind()==std::io::ErrorKind::AlreadyExists=>{
                id=id.checked_add(1).ok_or(DependencyError::SizeLimit)?;
            },
            Err(e)=>return Err(io(e)),
        }
    }
}
#[derive(Clone,Debug)]
pub struct TensorReader{current:Arc<RwLock<Arc<TensorDependencyGraph>>>}
impl TensorReader{
    pub fn snapshot(&self)->Arc<TensorDependencyGraph>{
        self.current.read().unwrap_or_else(|e|e.into_inner()).clone()
    }
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct TensorCompactionReport{
    pub previous_generation:u64,
    pub generation:u64,
    pub checkpoint_version:u64,
    pub previous_log_bytes:usize,
    pub new_log_bytes:usize,
    pub object_storage:TensorObjectStats,
}
#[derive(Debug)]
pub struct TensorStore{
    root:PathBuf,
    generation:u64,
    base:TensorDependencyGraph,
    wal:TensorWal,
    reader:TensorReader,
    threshold:usize,
    poisoned:bool,
}
impl TensorStore{
    /// Use an existing dedicated directory, not the directory of a
    /// separately managed MathematicalStore. The caller must enforce
    /// exclusive access across processes and retain all active files.
    pub fn create(root:impl AsRef<Path>,base:TensorDependencyGraph,compact_at:usize)->Result<Self>{
        threshold(compact_at)?;
        let root=root.as_ref().to_path_buf();directory(&root)?;
        match fs::symlink_metadata(root.join(CURRENT)){
            Ok(_)=>return Err(bad()),
            Err(e) if e.kind()==std::io::ErrorKind::NotFound=>{},
            Err(e)=>return Err(io(e)),
        }
        let (id,wal,_)=stage(&root,0,&base)?;
        publish(&root,id)?;
        Ok(Self::new(root,id,base,wal,compact_at))
    }
    /// Trusted local recovery: complete frames are restored, an
    /// incomplete final frame is truncated. No independent proof of
    /// natural-value semantics or inner sums is attempted here.
    pub fn open(root:impl AsRef<Path>,compact_at:usize)->Result<(Self,WalRecovery)>{
        threshold(compact_at)?;
        let root=root.as_ref().to_path_buf();directory(&root)?;
        let id=active(&root)?;let dir=generation(&root,id);
        directory(&dir)?;regular(&dir.join(WAL))?;
        let base=super::load(&root,&base_name(id),None)?;
        let (wal,report)=TensorWal::open(dir.join(WAL),&base)?;
        Ok((Self::new(root,id,base,wal,compact_at),report))
    }
    fn new(root:PathBuf,generation:u64,base:TensorDependencyGraph,wal:TensorWal,threshold:usize)->Self{
        let reader=TensorReader{current:Arc::new(RwLock::new(Arc::new(wal.graph().clone())))};
        Self{root,generation,base,wal,reader,threshold,poisoned:false}
    }
    fn ready(&self)->Result<()>{
        if self.poisoned||self.wal.needs_recovery(){return Err(DependencyError::WalNeedsRecovery);}
        Ok(())
    }
    pub fn reader(&self)->TensorReader{self.reader.clone()}
    pub fn snapshot(&self)->Arc<TensorDependencyGraph>{self.reader.snapshot()}
    pub fn generation(&self)->u64{self.generation}
    pub fn checkpoint_version(&self)->u64{self.base.version()}
    pub fn log_bytes(&self)->usize{self.wal.log_bytes()}
    /// Compact before the next write when the threshold is reached.
    /// A failed transaction may have changed the physical generation,
    /// but never publishes a different logical graph version.
    pub fn apply(&mut self,expected:u64,edits:Vec<(TensorNodeId,AlgebraicTensor)>,max_work:usize)->Result<TensorDependencyStats>{
        self.ready()?;
        let actual=self.wal.graph().version();
        if expected!=actual{return Err(DependencyError::VersionConflict{expected,actual});}
        if self.wal.log_bytes()>=self.threshold{self.compact()?;}
        let stats=self.wal.apply(expected,edits,max_work)?;
        if self.wal.graph().version()!=actual{
            let next=Arc::new(self.wal.graph().clone());
            *self.reader.current.write().unwrap_or_else(|e|e.into_inner())=next;
        }
        Ok(stats)
    }
    /// Write all required blocks and an empty new WAL, then publish
    /// the generation. Failure after publication may be ambiguous:
    /// poison the writer and require reopening the manifest.
    pub fn compact(&mut self)->Result<TensorCompactionReport>{
        self.ready()?;
        let base=self.wal.graph().clone();
        let previous_generation=self.generation;
        let previous_log_bytes=self.wal.log_bytes();
        let id=previous_generation.checked_add(1).ok_or(DependencyError::SizeLimit)?;
        let (id,wal,storage)=stage(&self.root,id,&base)?;
        self.poisoned=true;
        publish(&self.root,id)?;
        let report=TensorCompactionReport{previous_generation,generation:id,
            checkpoint_version:base.version(),previous_log_bytes,new_log_bytes:wal.log_bytes(),object_storage:storage};
        self.generation=id;self.base=base;self.wal=wal;self.poisoned=false;
        Ok(report)
    }
    /// Only the current checkpoint's WAL history is opened by this
    /// API. Old reader snapshots remain valid in memory after pruning.
    pub fn historical(&self,version:u64)->Result<Arc<TensorDependencyGraph>>{
        self.ready()?;
        if version<self.base.version()||version>self.wal.graph().version(){
            return Err(DependencyError::VersionUnavailable(version));
        }
        if version==self.base.version(){return Ok(Arc::new(self.base.clone()));}
        if version==self.wal.graph().version(){return Ok(self.snapshot());}
        let (g,_)=TensorWal::recover_version(generation(&self.root,self.generation).join(WAL),&self.base,version)?;
        Ok(Arc::new(g))
    }
    /// Explicitly retire older generations, including abandoned
    /// stages whose numbers precede the active generation. Unknown
    /// files are never recursively removed.
    pub fn prune_retired(&mut self)->Result<usize>{
        self.ready()?;
        if active(&self.root)?!=self.generation{return Err(bad());}
        sync_dir(&self.root)?;
        let mut retired=Vec::new();
        for entry in fs::read_dir(&self.root).map_err(io)?{
            let e=entry.map_err(io)?;let name=e.file_name();
            if let Some(id)=name.to_str().and_then(parse_generation){
                if id<self.generation{
                    if !e.file_type().map_err(io)?.is_dir(){return Err(bad());}
                    retired.push((id,e.path()));
                    if retired.len()>4096{return Err(DependencyError::SizeLimit);}
                }
            }
        }
        retired.sort_by_key(|e|e.0);
        let mut removed=0usize;
        for (id,dir) in retired{
            let p=dir.join(WAL);
            match fs::symlink_metadata(&p){
                Ok(m) if m.file_type().is_file()=>fs::remove_file(&p).map_err(io)?,
                Ok(_)=>return Err(bad()),
                Err(e) if e.kind()==std::io::ErrorKind::NotFound=>{},
                Err(e)=>return Err(io(e)),
            }
            sync_dir(&dir)?;
            match super::remove(&self.root,&base_name(id)){
                Ok(())|Err(DependencyError::Io(std::io::ErrorKind::NotFound))=>{},
                Err(e)=>return Err(e),
            }
            fs::remove_dir(&dir).map_err(io)?;sync_dir(&self.root)?;
            removed+=1;
        }
        Ok(removed)
    }
    /// WAL deltas contain inline coefficients, not external roots.
    /// Every retained checkpoint manifest is marked by tensor GC.
    pub fn collect_objects(&mut self)->Result<ObjectGcReport>{
        self.ready()?;
        if active(&self.root)?!=self.generation{return Err(bad());}
        let ns=namespace(&self.root,false)?.ok_or_else(bad)?;
        regular(&super::path(&ns,&base_name(self.generation))?)?;
        // Ensure prior root removals are durable before sweeping.
        sync_dir(&self.root)?;sync_dir(&ns)?;
        collect(&self.root)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use super::super::TensorDependencyBuilder;
    fn tensor(x:u32,y:u32,w:i128)->AlgebraicTensor{
        let keys=(0..64u64).collect::<Vec<_>>();
        AlgebraicTensor{scope:[x,y],keys:[keys.clone(),keys],
            left:vec![vec![w];64],right:vec![vec![1];64],rank:1}
    }
    fn base()->(TensorDependencyGraph,TensorNodeId,TensorNodeId){
        let mut b=TensorDependencyBuilder::new(1_000_000);
        let x=b.source(tensor(1,2,2)).unwrap();
        let y=b.source(tensor(2,3,3)).unwrap();
        let z=b.compose(x,y,2).unwrap();(b.finish(),x,z)
    }
    #[test]
    fn auto_compact_restart_and_pinned_snapshot(){
        let root=std::env::temp_dir().join(format!("rd-tensor-store-{}-{:?}",std::process::id(),std::thread::current().id()));
        fs::create_dir(&root).unwrap();
        let (g,x,z)=base();let mut store=TensorStore::create(&root,g,33).unwrap();
        let pinned=store.reader().snapshot();
        let mut edit=tensor(1,2,2);edit.right[3][0]=2;
        store.apply(0,vec![(x,edit.clone())],1_000_000).unwrap();
        assert_eq!(store.generation(),0);
        edit.right[4][0]=2;
        let s=store.apply(1,vec![(x,edit)],1_000_000).unwrap();
        assert_eq!(s.incremental_cores,1);
        assert_eq!(store.generation(),1);assert_eq!(store.checkpoint_version(),1);
        assert_eq!(store.snapshot().value(z).unwrap().weight(0,0).unwrap(),396);
        assert_eq!(store.historical(1).unwrap().value(z).unwrap().weight(0,0).unwrap(),390);
        let report=store.compact().unwrap();assert_eq!(report.new_log_bytes,32);
        assert!(report.object_storage.reused>0);
        assert_eq!(store.prune_retired().unwrap(),2);
        store.collect_objects().unwrap();
        assert_eq!(pinned.value(z).unwrap().weight(0,0).unwrap(),384);
        assert!(store.historical(1).is_err());
        drop(store);
        let (store,r)=TensorStore::open(&root,33).unwrap();
        assert_eq!(r.frames,0);assert_eq!(store.snapshot().version(),2);
        assert_eq!(store.snapshot().cached_core_count(),1);
        assert_eq!(store.snapshot().value(z).unwrap().weight(0,0).unwrap(),396);
        drop(store);fs::remove_dir_all(root).unwrap();
    }
    #[test]
    fn unpublished_stage_and_corrupt_current(){
        let root=std::env::temp_dir().join(format!("rd-tensor-stage-{}-{:?}",std::process::id(),std::thread::current().id()));
        fs::create_dir(&root).unwrap();
        let (g,x,z)=base();let store=TensorStore::create(&root,g.clone(),4096).unwrap();
        let (id,wal,_)=stage(&root,1,&g).unwrap();assert_eq!(id,1);drop(wal);drop(store);
        let (mut store,_)=TensorStore::open(&root,4096).unwrap();
        assert_eq!(store.generation(),0);
        store.apply(0,vec![(x,tensor(1,2,5))],1_000_000).unwrap();
        assert_eq!(store.snapshot().value(z).unwrap().weight(0,0).unwrap(),960);
        assert_eq!(store.compact().unwrap().generation,2);
        assert_eq!(store.prune_retired().unwrap(),2);
        store.collect_objects().unwrap();drop(store);
        let mut bytes=manifest(2);bytes[8]^=1;fs::write(root.join(CURRENT),bytes).unwrap();
        assert!(TensorStore::open(&root,4096).is_err());
        fs::remove_dir_all(root).unwrap();
    }
}
