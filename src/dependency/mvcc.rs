//! Single-writer mathematical snapshot store with generation-based
//! checkpoint compaction. Readers pin immutable Arc snapshots. A
//! generation becomes active only through the checksummed manifest.
//! The caller supplies exclusive access to the store directory across
//! processes. Not integrated with SQL transaction isolation.
use super::{DependencyError,DependencyGraph,DependencyUpdateStats,MathematicalWal,NodeId,Result,Value,WalRecovery};
use super::checkpoint::checksum;
use super::objects::{self,ObjectStorageStats,ObjectGcReport};
use std::fs::{self,File,OpenOptions};
use std::io::{Read,Write};
use std::path::{Path,PathBuf};
use std::sync::{Arc,RwLock,atomic::{AtomicU64,Ordering}};

const MAGIC:&[u8;8]=b"RDMVCC01";
const MANIFEST:&str="CURRENT";
const CHECKPOINT:&str="graph.rdmath";
const WAL:&str="graph.wal";
const PREFIX:&str="rdmath-gen-";
const MAX_THRESHOLD:usize=32*1024*1024;
static TEMP_ID:AtomicU64=AtomicU64::new(0);

fn io(e:std::io::Error)->DependencyError{DependencyError::Io(e.kind())}
fn bad()->DependencyError{DependencyError::InvalidManifest}
fn check_threshold(n:usize)->Result<()>{
    if !(25..=MAX_THRESHOLD).contains(&n){return Err(DependencyError::InvalidCompactionThreshold);}
    Ok(())
}
fn generation(root:&Path,id:u64)->PathBuf{root.join(format!("{PREFIX}{id:016x}"))}
fn sync_dir(path:&Path)->Result<()>{
    #[cfg(unix)]
    File::open(path).and_then(|d|d.sync_all()).map_err(io)?;
    #[cfg(not(unix))]
    let _=path;
    Ok(())
}
fn manifest_bytes(id:u64)->[u8;24]{
    let mut bytes=[0u8;24];bytes[..8].copy_from_slice(MAGIC);
    bytes[8..16].copy_from_slice(&id.to_le_bytes());
    let digest=checksum(&bytes[..16]);
    bytes[16..].copy_from_slice(&digest.to_le_bytes());bytes
}
fn decode_manifest(bytes:&[u8])->Result<u64>{
    if bytes.len()!=24||&bytes[..8]!=MAGIC{return Err(bad());}
    let id=u64::from_le_bytes(bytes[8..16].try_into().map_err(|_|bad())?);
    let digest=u64::from_le_bytes(bytes[16..24].try_into().map_err(|_|bad())?);
    if checksum(&bytes[..16])!=digest{return Err(bad());}Ok(id)
}
fn active(root:&Path)->Result<u64>{
    let file=File::open(root.join(MANIFEST)).map_err(io)?;
    let mut bytes=Vec::new();file.take(25).read_to_end(&mut bytes).map_err(io)?;
    decode_manifest(&bytes)
}
fn publish(root:&Path,id:u64)->Result<()>{
    let (temp,mut file)=loop{
        let n=TEMP_ID.fetch_add(1,Ordering::Relaxed);
        let path=root.join(format!(".rdmath-current-{}-{n}",std::process::id()));
        match OpenOptions::new().write(true).create_new(true).open(&path){
            Ok(f)=>break (path,f),
            Err(e) if e.kind()==std::io::ErrorKind::AlreadyExists=>continue,
            Err(e)=>return Err(io(e)),
        }
    };
    let result=(||->Result<()>{
        file.write_all(&manifest_bytes(id)).map_err(io)?;
        file.sync_all().map_err(io)?;drop(file);
        fs::rename(&temp,root.join(MANIFEST)).map_err(io)?;
        sync_dir(root)?;
        Ok(())
    })();
    if result.is_err(){let _=fs::remove_file(&temp);}
    result
}
/// Allocate a fresh generation even when a prior interrupted
/// compaction left unreferenced files. Never overwrite an old WAL.
fn stage(root:&Path,mut id:u64,base:&DependencyGraph)->Result<(u64,MathematicalWal,ObjectStorageStats)>{
    loop{
        let dir=generation(root,id);
        match fs::create_dir(&dir){
            Ok(())=>{
                let storage=objects::save(root,&dir,base)?;
                let wal=MathematicalWal::create(dir.join(WAL),base.clone())?;
                sync_dir(&dir)?;sync_dir(root)?;
                return Ok((id,wal,storage));
            },
            Err(e) if e.kind()==std::io::ErrorKind::AlreadyExists=>{
                id=id.checked_add(1).ok_or(DependencyError::SizeLimit)?;
            },
            Err(e)=>return Err(io(e)),
        }
    }
}

#[derive(Clone,Debug)]
pub struct MathematicalReader{current:Arc<RwLock<Arc<DependencyGraph>>>}
impl MathematicalReader{
    /// Pin exactly one published graph. Holding this handle across
    /// writes or compaction preserves a consistent historical state.
    pub fn snapshot(&self)->Arc<DependencyGraph>{
        self.current.read().unwrap_or_else(|e|e.into_inner()).clone()
    }
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct CompactionReport{
    pub previous_generation:u64,
    pub generation:u64,
    pub checkpoint_version:u64,
    pub previous_log_bytes:usize,
    pub new_log_bytes:usize,
    pub object_storage:ObjectStorageStats,
}

#[derive(Debug)]
pub struct MathematicalStore{
    root:PathBuf,
    generation:u64,
    base:DependencyGraph,
    wal:MathematicalWal,
    reader:MathematicalReader,
    threshold:usize,
    poisoned:bool,
}
impl MathematicalStore{
    /// Create a store inside an existing dedicated directory. Exclusive
    /// access is a caller contract; this does not acquire an OS lock.
    pub fn create(root:impl AsRef<Path>,base:DependencyGraph,threshold:usize)->Result<Self>{
        check_threshold(threshold)?;
        let root=root.as_ref().to_path_buf();
        match fs::symlink_metadata(root.join(MANIFEST)){
            Ok(_)=>return Err(bad()),
            Err(e) if e.kind()==std::io::ErrorKind::NotFound=>{},
            Err(e)=>return Err(io(e)),
        }
        let (id,wal,_)=stage(&root,0,&base)?;
        publish(&root,id)?;
        Ok(Self::new(root,id,base,wal,threshold))
    }
    /// Trusts locally produced checkpoint/WAL values, not external input.
    /// Recovery resolves only the manifest-selected generation.
    pub fn open(root:impl AsRef<Path>,threshold:usize)->Result<(Self,WalRecovery)>{
        check_threshold(threshold)?;
        let root=root.as_ref().to_path_buf();let id=active(&root)?;
        let dir=generation(&root,id);
        let base=objects::load(&root,&dir)?;
        let (wal,report)=MathematicalWal::open(dir.join(WAL),&base)?;
        Ok((Self::new(root,id,base,wal,threshold),report))
    }
    fn new(root:PathBuf,generation:u64,base:DependencyGraph,wal:MathematicalWal,threshold:usize)->Self{
        let reader=MathematicalReader{current:Arc::new(RwLock::new(Arc::new(wal.graph().clone())))};
        Self{root,generation,base,wal,reader,threshold,poisoned:false}
    }
    fn ready(&self)->Result<()>{
        if self.poisoned||self.wal.needs_recovery(){return Err(DependencyError::WalNeedsRecovery);}
        Ok(())
    }
    pub fn reader(&self)->MathematicalReader{self.reader.clone()}
    pub fn snapshot(&self)->Arc<DependencyGraph>{self.reader.snapshot()}
    pub fn generation(&self)->u64{self.generation}
    pub fn checkpoint_version(&self)->u64{self.base.version()}
    pub fn log_bytes(&self)->usize{self.wal.log_bytes()}
    /// Execute against the persisted base checkpoint, not uncheckpointed WAL changes.
    /// Scalar natural JOIN contraction of two unary factors on the
    /// same variable in the persisted base checkpoint (not current WAL).
    pub fn checkpoint_join_contraction(&self,left:NodeId,right:NodeId)->Result<super::CheckpointJoinContraction>{
        self.ready()?;
        objects::join_contraction(&self.root,&generation(&self.root,self.generation),
            self.base.version(),left,right,self.base.value(left)?,self.base.value(right)?)
    }
    /// Scalar contraction of two to eight unary factors on one shared
    /// variable. Repeated node IDs retain their multiplicity.
    /// Reads the persisted base checkpoint, not uncheckpointed WAL.
    pub fn checkpoint_multiway_contraction(&self,inputs:&[NodeId])->Result<super::CheckpointMultiwayContraction>{
        self.ready()?;
        if !(2..=super::MAX_INPUTS).contains(&inputs.len()){return Err(DependencyError::SizeLimit);}
        let values=inputs.iter().map(|&id|self.base.value(id)).collect::<Result<Vec<_>>>()?;
        objects::multiway_contraction(&self.root,&generation(&self.root,self.generation),
            self.base.version(),inputs,&values)
    }
    /// Contract two rank-two factors over their sole common variable.
    /// Reads the persisted base checkpoint. max_work is a conservative
    /// arithmetic/row-access proxy, not a physical I/O or time limit.
    pub fn checkpoint_tensor_contraction(&self,left:NodeId,right:NodeId,var:crate::Var,max_work:usize)->Result<super::CheckpointTensorContraction>{
        self.ready()?;
        objects::tensor_contraction(&self.root,&generation(&self.root,self.generation),
            self.base.version(),left,right,self.base.value(left)?,self.base.value(right)?,var,max_work)
    }
    /// Adaptive rank-two contraction retaining an exact compact result
    /// when a common polynomial basis and safe arithmetic are certified.
    /// Uses the persisted base checkpoint, not uncheckpointed WAL.
    pub fn checkpoint_algebraic_tensor_contraction(&self,left:NodeId,right:NodeId,var:crate::Var,max_work:usize)->Result<super::CheckpointAlgebraicTensorContraction>{
        self.ready()?;
        objects::algebraic_tensor_contraction(&self.root,&generation(&self.root,self.generation),
            self.base.version(),left,right,self.base.value(left)?,self.base.value(right)?,var,max_work)
    }
    /// Persist an immutable named algebraic tensor. Names are unique
    /// inside this store; provenance is chosen by the caller.
    pub fn save_tensor(&mut self,name:&str,tensor:&super::AlgebraicTensor)->Result<super::TensorObjectStats>{
        self.ready()?;objects::tensor_objects::save(&self.root,name,tensor)
    }
    /// Fast structural restore of locally produced tensor objects.
    pub fn load_tensor_trusted(&self,name:&str)->Result<super::AlgebraicTensor>{
        self.ready()?;objects::tensor_objects::load(&self.root,name,None)
    }
    /// Independently verify natural-valued semantics under a work budget.
    pub fn load_tensor_verified(&self,name:&str,max_work:usize)->Result<super::AlgebraicTensor>{
        self.ready()?;objects::tensor_objects::load(&self.root,name,Some(max_work))
    }
    pub fn remove_tensor(&mut self,name:&str)->Result<()>{
        self.ready()?;objects::tensor_objects::remove(&self.root,name)
    }
    pub fn collect_tensor_objects(&mut self)->Result<super::ObjectGcReport>{
        self.ready()?;objects::tensor_objects::collect(&self.root)
    }
    /// Persist an immutable tensor graph snapshot and all its block roots.
    /// This is separate from the natural-factor WAL transaction domain.
    pub fn save_tensor_graph(&mut self,name:&str,graph:&super::TensorDependencyGraph)->Result<super::TensorObjectStats>{
        self.ready()?;objects::tensor_objects::dag::save(&self.root,name,graph)
    }
    pub fn load_tensor_graph_trusted(&self,name:&str)->Result<super::TensorDependencyGraph>{
        self.ready()?;objects::tensor_objects::dag::load(&self.root,name,None)
    }
    pub fn load_tensor_graph_verified(&self,name:&str,max_work:usize)->Result<super::TensorDependencyGraph>{
        self.ready()?;objects::tensor_objects::dag::load(&self.root,name,Some(max_work))
    }
    pub fn remove_tensor_graph(&mut self,name:&str)->Result<()>{
        self.ready()?;objects::tensor_objects::dag::remove(&self.root,name)
    }
    pub fn checkpoint_weight_moments(&self,id:NodeId)->Result<super::CheckpointWeightMoments>{
        self.ready()?;
        let value=self.base.value(id)?;
        objects::weight_moments(&self.root,&generation(&self.root,self.generation),self.base.version(),id,value)
    }
    /// Optimistic single-writer version check. Compaction runs before a
    /// new transaction, never after its durable commit. This avoids
    /// reporting a compaction error as a failed committed transaction.
    pub fn apply(&mut self,expected:u64,edits:Vec<(NodeId,Value)>,max_work:usize)->Result<DependencyUpdateStats>{
        self.ready()?;
        let actual=self.wal.graph().version();
        if expected!=actual{return Err(DependencyError::VersionConflict{expected,actual});}
        if self.wal.log_bytes()>=self.threshold{self.compact()?;}
        let stats=self.wal.apply(edits,max_work)?;
        if self.wal.graph().version()!=actual{
            *self.reader.current.write().unwrap_or_else(|e|e.into_inner())=Arc::new(self.wal.graph().clone());
        }
        Ok(stats)
    }
    /// Atomically compare-and-replace source factor rows at a pinned
    /// mathematical version. Retains the same single-writer WAL,
    /// reader publication and compaction boundaries as apply().
    pub fn apply_rows(&mut self,expected:u64,edits:Vec<super::FactorRowEdit>,max_work:usize)
        ->Result<DependencyUpdateStats>{
        self.ready()?;
        let actual=self.wal.graph().version();
        if expected!=actual{return Err(DependencyError::VersionConflict{expected,actual});}
        if self.wal.log_bytes()>=self.threshold{self.compact()?;}
        let stats=self.wal.apply_rows(edits,max_work)?;
        if self.wal.graph().version()!=actual{
            *self.reader.current.write().unwrap_or_else(|e|e.into_inner())=Arc::new(self.wal.graph().clone());
        }
        Ok(stats)
    }
    /// Retain the previous generation files until explicit pruning.
    /// If manifest publication fails, stop writing until reopen: after
    /// a rename followed by failed directory sync, the commit outcome
    /// of the generation switch is uncertain.
    pub fn compact(&mut self)->Result<CompactionReport>{
        self.ready()?;
        let old=self.generation;let old_bytes=self.wal.log_bytes();
        let base=self.wal.graph().clone();
        let start=old.checked_add(1).ok_or(DependencyError::SizeLimit)?;
        let (id,wal,storage)=stage(&self.root,start,&base)?;
        self.poisoned=true;
        publish(&self.root,id)?;
        self.generation=id;self.base=base;self.wal=wal;self.poisoned=false;
        Ok(CompactionReport{previous_generation:old,generation:id,
            checkpoint_version:self.base.version(),previous_log_bytes:old_bytes,new_log_bytes:self.wal.log_bytes(),object_storage:storage})
    }
    /// On-demand historical replay within the currently active WAL
    /// generation. Older versions require an already pinned snapshot
    /// or separately retained files. No implicit archival guarantee.
    pub fn historical(&self,version:u64)->Result<Arc<DependencyGraph>>{
        self.ready()?;
        if version<self.base.version()||version>self.wal.graph().version(){
            return Err(DependencyError::VersionUnavailable(version));
        }
        if version==self.wal.graph().version(){return Ok(self.snapshot());}
        let (graph,_)=MathematicalWal::recover_version(generation(&self.root,self.generation).join(WAL),&self.base,version)?;
        Ok(Arc::new(graph))
    }
    /// Explicitly reclaim files in the reserved generation namespace
    /// older than the active generation. Pinned readers own their
    /// values in memory and remain unaffected. Never recursively delete
    /// directories or remove a current/newer generation.
    pub fn prune_retired(&self)->Result<usize>{
        self.ready()?;
        if active(&self.root)?!=self.generation{return Err(bad());}
        let mut removed=0usize;
        for entry in fs::read_dir(&self.root).map_err(io)?{
            let entry=entry.map_err(io)?;
            if !entry.file_type().map_err(io)?.is_dir(){continue;}
            let name=entry.file_name();
            let Some(name)=name.to_str()else{continue;};
            let Some(suffix)=name.strip_prefix(PREFIX)else{continue;};
            if suffix.len()!=16{continue;}
            let Ok(id)=u64::from_str_radix(suffix,16)else{continue;};
            if id>=self.generation||name!=format!("{PREFIX}{id:016x}"){continue;}
            let dir=entry.path();
            // The namespace is dedicated to this store; unexpected
            // contents are not recursively removed.
            for name in [CHECKPOINT,WAL,objects::REFERENCES]{
                match fs::remove_file(dir.join(name)){
                    Ok(())=>{},
                    Err(e) if e.kind()==std::io::ErrorKind::NotFound=>{},
                    Err(e)=>return Err(io(e)),
                }
            }
            fs::remove_dir(&dir).map_err(io)?;removed+=1;
        }
        sync_dir(&self.root)?;
        Ok(removed)
    }
    /// Explicit mark-and-sweep over all retained generation manifests,
    /// including staged generations. Never delete on a failed mark pass.
    pub fn collect_objects(&self)->Result<ObjectGcReport>{
        self.ready()?;
        if active(&self.root)?!=self.generation{return Err(bad());}
        objects::collect(&self.root,self.generation)
    }

}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::DependencyBuilder;
    fn setup()->(PathBuf,DependencyGraph,NodeId,NodeId){
        let dir=std::env::temp_dir().join(format!("rd-mvcc-{}-{}",std::process::id(),TEMP_ID.fetch_add(1,Ordering::Relaxed)));
        fs::create_dir(&dir).unwrap();
        let mut b=DependencyBuilder::new(10000);
        let a=b.source(Value::scalar(2)).unwrap();let c=b.source(Value::scalar(3)).unwrap();
        let root=b.join(a,c).unwrap();(dir,b.finish(),a,root)
    }
    #[test]
    fn pinned_readers_survive_automatic_compaction_and_pruning(){
        let (dir,base,a,root)=setup();
        let mut store=MathematicalStore::create(&dir,base,25).unwrap();
        let reader=store.reader();let old=reader.snapshot();
        store.apply(0,vec![(a,Value::scalar(4))],10000).unwrap();
        let v1=reader.snapshot();assert_eq!(v1.version(),1);
        assert!(matches!(store.apply(0,vec![(a,Value::scalar(7))],10000),Err(DependencyError::VersionConflict{expected:0,actual:1})));
        store.apply(1,vec![(a,Value::scalar(5))],10000).unwrap();
        assert_eq!(store.checkpoint_version(),1);
        assert_eq!(store.historical(1).unwrap().value(root).unwrap(),&Value::scalar(12));
        assert!(matches!(store.historical(0),Err(DependencyError::VersionUnavailable(0))));
        assert_eq!(store.prune_retired().unwrap(),1);
        assert_eq!(old.value(root).unwrap(),&Value::scalar(6));
        assert_eq!(v1.value(root).unwrap(),&Value::scalar(12));
        assert_eq!(reader.snapshot().value(root).unwrap(),&Value::scalar(15));
        drop(store);
        let (store,report)=MathematicalStore::open(&dir,25).unwrap();
        assert_eq!(report.frames,1);assert_eq!(store.snapshot().version(),2);
        assert_eq!(store.snapshot().value(root).unwrap(),&Value::scalar(15));
        drop(store);fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn unreferenced_generation_never_becomes_active(){
        let (dir,base,a,root)=setup();
        let mut store=MathematicalStore::create(&dir,base,4096).unwrap();
        store.apply(0,vec![(a,Value::scalar(4))],10000).unwrap();
        let old=store.generation();
        let (orphan,wal,_)=stage(&dir,old+1,&store.snapshot()).unwrap();drop(wal);drop(store);
        let (mut store,_)=MathematicalStore::open(&dir,4096).unwrap();
        assert_eq!(store.generation(),old);
        assert_eq!(store.snapshot().value(root).unwrap(),&Value::scalar(12));
        let report=store.compact().unwrap();
        assert!(report.generation>orphan);
        assert_eq!(report.checkpoint_version,1);
        assert_eq!(store.prune_retired().unwrap(),2);
        drop(store);fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn sparse_factor_transactions_recover_and_preserve_pinned_readers(){
        let (dir,base,a,root)=setup();
        let mut store=MathematicalStore::create(&dir,base,4096).unwrap();
        let reader=store.reader();let old=reader.snapshot();
        let edit=|expected,replacement|super::super::FactorRowEdit{
            source:a,coordinate:Vec::new(),expected,replacement
        };
        let stats=store.apply_rows(0,vec![edit(2,7)],10000).unwrap();
        assert_eq!(stats.changed_sources,1);
        assert_eq!(reader.snapshot().value(root).unwrap(),&Value::scalar(21));
        assert!(matches!(store.apply_rows(0,vec![edit(7,8)],10000),
            Err(DependencyError::VersionConflict{expected:0,actual:1})));
        assert!(matches!(store.apply_rows(1,vec![edit(2,8)],10000),
            Err(DependencyError::RowWeightConflict{expected:2,actual:7,..})));
        let v1=reader.snapshot();
        let same=store.apply_rows(1,vec![edit(7,7)],10000).unwrap();
        assert_eq!(same.changed_sources,0);assert_eq!(reader.snapshot().version(),1);
        store.apply_rows(1,vec![edit(7,0)],10000).unwrap();
        assert_eq!(reader.snapshot().value(root).unwrap(),&Value::scalar(0));
        assert_eq!(old.value(root).unwrap(),&Value::scalar(6));
        assert_eq!(v1.value(root).unwrap(),&Value::scalar(21));
        drop(store);
        let (mut store,report)=MathematicalStore::open(&dir,4096).unwrap();
        assert_eq!(report.frames,2);assert_eq!(store.snapshot().version(),2);
        assert_eq!(store.historical(1).unwrap().value(root).unwrap(),&Value::scalar(21));
        store.apply_rows(2,vec![edit(0,5)],10000).unwrap();
        store.compact().unwrap();
        assert_eq!(store.snapshot().value(root).unwrap(),&Value::scalar(15));
        drop(store);
        let (store,_)=MathematicalStore::open(&dir,4096).unwrap();
        assert_eq!(store.snapshot().version(),3);
        assert_eq!(store.snapshot().value(root).unwrap(),&Value::scalar(15));
        drop(store);fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn manifest_rejects_truncation_and_corruption(){
        let b=manifest_bytes(42);assert_eq!(decode_manifest(&b).unwrap(),42);
        for n in 0..b.len(){assert!(decode_manifest(&b[..n]).is_err());}
        for i in 0..b.len(){let mut x=b;x[i]^=1;assert!(decode_manifest(&x).is_err());}
    }
}
