//! Content-addressed immutable factor objects shared by mathematical
//! checkpoint generations. Fingerprints select a bounded collision
//! bucket; exact canonical byte comparison authorizes deduplication.
//! The store's existing exclusive-writer contract applies to GC too.
use super::{DependencyError,DependencyGraph,Result,MAX_NODES};
use super::checkpoint::{self,checksum,encode_factor,encode_operator,put32,put64,Reader,write_atomic};
use std::collections::{BTreeMap,BTreeSet};
use std::fs::{self,File};
use std::io::Read;
use std::path::{Path,PathBuf};
use std::sync::Arc;

pub(super) const REFERENCES:&str="graph.rdrefs";
const LEGACY:&str="graph.rdmath";
const DIRECTORY:&str="objects";
const MAGIC:&[u8;8]=b"RDCAS001";
const MAX_MANIFEST:usize=1024*1024;
const MAX_SLOTS:u32=16;
const MAX_GC_ENTRIES:usize=65536;
const MAX_GENERATIONS:usize=4096;
fn bad()->DependencyError{DependencyError::InvalidObject}
fn io(e:std::io::Error)->DependencyError{DependencyError::Io(e.kind())}
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
struct ObjectId{hash:u64,slot:u32,len:u32}
impl ObjectId{
    fn name(self)->String{format!("{:016x}-{:08x}-{:02x}.rdf",self.hash,self.len,self.slot)}
    fn path(self,root:&Path)->PathBuf{root.join(DIRECTORY).join(self.name())}
    fn parse(name:&str)->Option<Self>{
        let name0=name.strip_suffix(".rdf")?;
        let mut p=name0.split('-');
        let id=Self{hash:u64::from_str_radix(p.next()?,16).ok()?,len:u32::from_str_radix(p.next()?,16).ok()?,
            slot:u32::from_str_radix(p.next()?,16).ok()?};
        if p.next().is_some()||id.slot>=MAX_SLOTS||id.len<8||id.len as usize>checkpoint::MAX_PAYLOAD||id.name()!=name{return None;}
        Some(id)
    }
}
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct ObjectStorageStats{
    pub created:usize,
    pub reused:usize,
    pub object_bytes_written:usize,
    pub reference_bytes:usize,
}
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct ObjectGcReport{
    pub reachable:usize,
    pub removed:usize,
    pub removed_bytes:u64,
}
fn sync_dir(path:&Path)->Result<()>{
    #[cfg(unix)]
    File::open(path).and_then(|d|d.sync_all()).map_err(io)?;
    #[cfg(not(unix))]
    let _=path;
    Ok(())
}
fn ensure_directory(root:&Path)->Result<()>{
    let dir=root.join(DIRECTORY);
    match fs::create_dir(&dir){
        Ok(())=>sync_dir(root),
        Err(e) if e.kind()==std::io::ErrorKind::AlreadyExists=>{
            if !fs::symlink_metadata(&dir).map_err(io)?.file_type().is_dir(){return Err(bad());}
            Ok(())
        },
        Err(e)=>Err(io(e)),
    }
}
fn read_bounded(path:&Path,limit:usize)->Result<Vec<u8>>{
    if !fs::symlink_metadata(path).map_err(io)?.file_type().is_file(){return Err(bad());}
    let mut bytes=Vec::new();
    File::open(path).map_err(io)?.take((limit+1) as u64).read_to_end(&mut bytes).map_err(io)?;
    if bytes.len()>limit{return Err(DependencyError::SizeLimit);}
    Ok(bytes)
}
fn read_object(root:&Path,id:ObjectId)->Result<Vec<u8>>{
    let bytes=read_bounded(&id.path(root),id.len as usize)?;
    if bytes.len()!=id.len as usize||checksum(&bytes)!=id.hash{return Err(bad());}
    Ok(bytes)
}
fn intern(root:&Path,bytes:&[u8],stats:&mut ObjectStorageStats)->Result<ObjectId>{
    let hash=checksum(bytes);
    let len=u32::try_from(bytes.len()).map_err(|_|DependencyError::SizeLimit)?;
    let mut free=None;
    // GC may leave gaps. Search the entire bucket before allocating a
    // slot, otherwise an equal object after a gap would be duplicated.
    for slot in 0..MAX_SLOTS{
        let id=ObjectId{hash,slot,len};
        match fs::symlink_metadata(id.path(root)){
            Ok(meta)=>{
                if !meta.file_type().is_file(){return Err(bad());}
                if read_object(root,id)?==bytes{
                    stats.reused+=1;return Ok(id);
                }
            },
            Err(e) if e.kind()==std::io::ErrorKind::NotFound=>{if free.is_none(){free=Some(id);}},
            Err(e)=>return Err(io(e)),
        }
    }
    let id=free.ok_or(DependencyError::SizeLimit)?;
    write_atomic(&id.path(root),bytes)?;
    stats.created+=1;stats.object_bytes_written+=bytes.len();
    Ok(id)
}
struct References{version:u64,entries:Vec<(Vec<u8>,ObjectId)>}
fn decode(bytes:&[u8])->Result<References>{
    if bytes.len()<24||bytes.len()>MAX_MANIFEST{return Err(bad());}
    let mut r=Reader{bytes,pos:0};
    if r.take(8)?!=MAGIC{return Err(bad());}
    let len=usize::try_from(r.u64()?).map_err(|_|bad())?;
    let hash=r.u64()?;
    if len!=bytes.len()-24{return Err(bad());}
    let payload=r.take(len)?;
    if checksum(payload)!=hash{return Err(bad());}
    let mut r=Reader{bytes:payload,pos:0};
    let version=r.u64()?;let n=r.count(MAX_NODES)?;
    let mut entries=Vec::with_capacity(n);
    for i in 0..n{
        let start=r.pos;r.operator(i)?;
        let op=payload[start..r.pos].to_vec();
        let hash=r.u64()?;
        let slot=r.count((MAX_SLOTS-1) as usize)? as u32;
        let len=r.count(checkpoint::MAX_PAYLOAD)? as u32;
        if len<8{return Err(bad());}
        entries.push((op,ObjectId{hash,slot,len}));
    }
    if r.pos!=payload.len(){return Err(bad());}
    Ok(References{version,entries})
}
fn refs(dir:&Path)->Result<Option<References>>{
    let path=dir.join(REFERENCES);
    match fs::symlink_metadata(&path){
        Ok(_)=>Ok(Some(decode(&read_bounded(&path,MAX_MANIFEST)?)?)),
        Err(e) if e.kind()==std::io::ErrorKind::NotFound=>Ok(None),
        Err(e)=>Err(io(e)),
    }
}
pub(super) fn save(root:&Path,dir:&Path,graph:&DependencyGraph)->Result<ObjectStorageStats>{
    ensure_directory(root)?;
    let mut stats=ObjectStorageStats::default();
    let mut payload=Vec::new();
    put64(&mut payload,graph.version());put32(&mut payload,graph.node_count())?;
    for (op,value) in graph.plan.operators.iter().zip(&graph.values){
        encode_operator(&mut payload,op)?;
        let mut factor=Vec::new();encode_factor(&mut factor,value)?;
        let id=intern(root,&factor,&mut stats)?;
        put64(&mut payload,id.hash);put32(&mut payload,id.slot as usize)?;put32(&mut payload,id.len as usize)?;
        if payload.len()+24>MAX_MANIFEST{return Err(DependencyError::SizeLimit);}
    }
    let mut bytes=Vec::new();bytes.extend_from_slice(MAGIC);
    put64(&mut bytes,payload.len() as u64);put64(&mut bytes,checksum(&payload));
    bytes.extend_from_slice(&payload);
    write_atomic(&dir.join(REFERENCES),&bytes)?;
    stats.reference_bytes=bytes.len();
    Ok(stats)
}
pub(super) fn load(root:&Path,dir:&Path)->Result<DependencyGraph>{
    let Some(refs)=refs(dir)?else{return DependencyGraph::load_checkpoint_trusted(dir.join(LEGACY));};
    if !fs::symlink_metadata(root.join(DIRECTORY)).map_err(io)?.file_type().is_dir(){return Err(bad());}
    // Reconstruct the existing canonical format and run its complete
    // structural validator. The WAL base fingerprint remains identical
    // to the legacy checkpoint representation.
    let mut payload=Vec::new();put64(&mut payload,refs.version);put32(&mut payload,refs.entries.len())?;
    let mut objects=BTreeMap::<ObjectId,Vec<u8>>::new();
    for (op,id) in &refs.entries{
        let size=payload.len().checked_add(op.len()).and_then(|n|n.checked_add(id.len as usize)).ok_or_else(bad)?;
        if size>checkpoint::MAX_PAYLOAD{return Err(DependencyError::SizeLimit);}
        if !objects.contains_key(id){objects.insert(*id,read_object(root,*id)?);}
        payload.extend_from_slice(op);payload.extend_from_slice(&objects[id]);
    }
    let mut bytes=Vec::new();bytes.extend_from_slice(checkpoint::MAGIC);
    put64(&mut bytes,payload.len() as u64);put64(&mut bytes,checksum(&payload));bytes.extend_from_slice(&payload);
    let mut graph=DependencyGraph::restore_trusted(&bytes)?;
    // Equal factor objects share immutable values without merging
    // source identities or operator nodes.
    let mut shared=BTreeMap::new();
    for (i,(_,id)) in refs.entries.iter().enumerate(){
        let value=shared.entry(*id).or_insert_with(||graph.values[i].clone()).clone();
        graph.values[i]=value;
    }
    Ok(graph)
}
pub(super) fn collect(root:&Path,active:u64)->Result<ObjectGcReport>{
    let dir=root.join(DIRECTORY);
    match fs::symlink_metadata(&dir){
        Ok(m) if m.file_type().is_dir()=>{},
        Ok(_)=>return Err(bad()),
        Err(e) if e.kind()==std::io::ErrorKind::NotFound=>return Ok(ObjectGcReport::default()),
        Err(e)=>return Err(io(e)),
    }
    let mut marked=BTreeSet::new();
    let mut generations=0usize;let mut seen_active=false;
    for entry in fs::read_dir(root).map_err(io)?{
        let entry=entry.map_err(io)?;
        let name=entry.file_name();let Some(name)=name.to_str()else{continue;};
        let Some(s)=name.strip_prefix("rdmath-gen-")else{continue;};
        if s.len()!=16{continue;}
        let Ok(id)=u64::from_str_radix(s,16)else{continue;};
        if name!=format!("rdmath-gen-{id:016x}"){continue;}
        if !entry.file_type().map_err(io)?.is_dir(){return Err(bad());}
        generations+=1;if generations>MAX_GENERATIONS{return Err(DependencyError::SizeLimit);}
        let r=refs(&entry.path())?;
        if id==active{
            seen_active=true;
            if r.is_none()&&!entry.path().join(LEGACY).is_file(){return Err(bad());}
        }
        // A staged generation with no published refs has no roots.
        if let Some(r)=r{
            for (_,id) in r.entries{
                marked.insert(id);
                if marked.len()>MAX_GC_ENTRIES{return Err(DependencyError::SizeLimit);}
            }
        }
    }
    if !seen_active{return Err(bad());}
    // Complete the mark phase before deleting anything. A missing
    // referenced object aborts rather than guessing recovery intent.
    for id in &marked{
        let m=fs::symlink_metadata(id.path(root)).map_err(io)?;
        if !m.file_type().is_file()||m.len()!=u64::from(id.len){return Err(bad());}
    }
    let mut sweep=Vec::new();let mut scanned=0usize;
    for entry in fs::read_dir(&dir).map_err(io)?{
        let entry=entry.map_err(io)?;scanned+=1;
        if scanned>MAX_GC_ENTRIES{return Err(DependencyError::SizeLimit);}
        let name=entry.file_name();
        let Some(id)=name.to_str().and_then(ObjectId::parse)else{continue;};
        if !entry.file_type().map_err(io)?.is_file(){return Err(bad());}
        if !marked.contains(&id){sweep.push((entry.path(),entry.metadata().map_err(io)?.len()));}
    }
    let mut report=ObjectGcReport{reachable:marked.len(),..ObjectGcReport::default()};
    for (path,len) in sweep{
        fs::remove_file(path).map_err(io)?;
        report.removed+=1;report.removed_bytes=report.removed_bytes.saturating_add(len);
    }
    sync_dir(&dir)?;Ok(report)
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::{DependencyBuilder,MathematicalStore,Value};
    #[test]
    fn generations_share_objects_and_gc_preserves_roots(){
        let root=std::env::temp_dir().join(format!("rd-objects-{}-{:?}",std::process::id(),std::thread::current().id()));
        fs::create_dir(&root).unwrap();
        let mut b=DependencyBuilder::new(1000);
        let a=b.source(Value::scalar(2)).unwrap();let c=b.source(Value::scalar(2)).unwrap();
        let j=b.join(a,c).unwrap();let g=b.finish();
        let mut store=MathematicalStore::create(&root,g,4096).unwrap();
        assert_eq!(fs::read_dir(root.join(DIRECTORY)).unwrap().count(),2);
        let pinned=store.snapshot();
        store.apply(0,vec![(a,Value::scalar(3))],1000).unwrap();
        let report=store.compact().unwrap();
        assert_eq!(report.object_storage.created,2);assert_eq!(report.object_storage.reused,1);
        assert_eq!(store.collect_objects().unwrap().removed,0);
        assert_eq!(store.prune_retired().unwrap(),1);
        assert_eq!(store.collect_objects().unwrap().removed,1);
        assert_eq!(pinned.value(j).unwrap(),&Value::scalar(4));
        drop(store);
        let (store,_)=MathematicalStore::open(&root,4096).unwrap();
        assert_eq!(store.snapshot().value(j).unwrap(),&Value::scalar(6));
        drop(store);fs::remove_dir_all(root).unwrap();
    }
    #[test]
    fn duplicate_factors_restore_shared_and_legacy_loads(){
        let root=std::env::temp_dir().join(format!("rd-objects-{}-{:?}",std::process::id(),std::thread::current().id()));
        fs::create_dir(&root).unwrap();
        let dir=root.join("generation");fs::create_dir(&dir).unwrap();
        let mut b=DependencyBuilder::new(1000);
        let a=b.source(Value::scalar(u128::MAX)).unwrap();let c=b.source(Value::scalar(u128::MAX)).unwrap();
        let g=b.finish();g.save_checkpoint(dir.join(LEGACY)).unwrap();
        assert_eq!(load(&root,&dir).unwrap().checkpoint_bytes().unwrap(),g.checkpoint_bytes().unwrap());
        let s=save(&root,&dir,&g).unwrap();assert_eq!((s.created,s.reused),(1,1));
        let r=load(&root,&dir).unwrap();
        assert_eq!(r.checkpoint_bytes().unwrap(),g.checkpoint_bytes().unwrap());
        assert!(Arc::ptr_eq(&r.shared_value(a).unwrap(),&r.shared_value(c).unwrap()));
        let id=refs(&dir).unwrap().unwrap().entries[0].1;
        let path=id.path(&root);let mut bytes=fs::read(&path).unwrap();bytes[0]^=1;fs::write(path,bytes).unwrap();
        assert!(load(&root,&dir).is_err());
        fs::remove_dir_all(root).unwrap();
    }
}
