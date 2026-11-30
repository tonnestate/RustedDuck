//! Content-addressed immutable factor objects shared by mathematical
//! checkpoint generations. Fingerprints select a bounded collision
//! bucket; exact canonical byte comparison authorizes deduplication.
//! The store's existing exclusive-writer contract applies to GC too.
use super::{DependencyError,DependencyGraph,Result,Value,MAX_NODES};
use super::checkpoint::{self,checksum,encode_factor,encode_operator,put32,put64,Reader,write_atomic};
use std::collections::{BTreeMap,BTreeSet};
use std::fs::{self,File};
use std::io::Read;
use std::path::{Path,PathBuf};
use std::sync::Arc;
mod algebraic;
mod moments;
pub use moments::CheckpointWeightMoments;
mod contraction;
pub use contraction::{CheckpointJoinContraction,CheckpointMultiwayContraction};
pub(super) use contraction::{join_contraction,multiway_contraction};
mod matrix;
pub(crate) use matrix::{try_count_profile_tensor,observation_gram};
pub(super) use matrix::persistence as tensor_objects;
pub use matrix::{CheckpointTensorContraction,AlgebraicTensor,AlgebraicTensorResult,CheckpointAlgebraicTensorContraction,AlgebraicTensorComposition,TensorObjectStats,TensorDependencyBuilder,TensorDependencyGraph,TensorNodeId,TensorDependencyStats};
pub(super) use matrix::{tensor_contraction,algebraic_tensor_contraction};

pub(super) const REFERENCES:&str="graph.rdrefs";
const LEGACY:&str="graph.rdmath";
const DIRECTORY:&str="objects";
const LEGACY_MAGIC:&[u8;8]=b"RDCAS001";
const SEGMENT_MAGIC:&[u8;8]=b"RDCAS002";
const MAGIC:&[u8;8]=b"RDCAS003";
const MAX_MANIFEST:usize=1024*1024;
const MAX_SLOTS:u32=16;
const MAX_GC_ENTRIES:usize=65536;
const MAX_GENERATIONS:usize=4096;
const LEAF:&[u8;8]=b"RDSEGL01";
const BRANCH:&[u8;8]=b"RDSEGB01";
const MIN_ROWS:usize=64;
const MAX_SEGMENT_ROWS:usize=256;
const FANOUT:usize=16;
const MAX_DEPTH:usize=4;
const MAX_MARK_BYTES:usize=512*1024*1024;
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
    pub segmented_factors:usize,
    pub leaf_references:usize,
    pub branch_references:usize,
    pub algebraic_leaves:usize,
    pub constant_lanes:usize,
    pub affine_lanes:usize,
    pub quadratic_lanes:usize,
    /// Per-reference logical leaf byte savings before object deduplication.
    pub algebraic_saved_bytes:usize,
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
fn put_id(out:&mut Vec<u8>,id:ObjectId)->Result<()>{
    put64(out,id.hash);put32(out,id.slot as usize)?;put32(out,id.len as usize)
}
fn read_id(r:&mut Reader<'_>)->Result<ObjectId>{
    let hash=r.u64()?;
    let slot=r.count((MAX_SLOTS-1) as usize)? as u32;
    let len=r.count(checkpoint::MAX_PAYLOAD)? as u32;
    if len<8{return Err(bad());}
    Ok(ObjectId{hash,slot,len})
}
#[derive(Clone,Copy)]
struct Segment{id:ObjectId,expanded:usize,depth:usize}
enum SegmentKind{Raw,Leaf,Algebraic(Vec<u8>),Branch{depth:usize,expanded:usize,children:Vec<Segment>}}
fn inspect(bytes:&[u8])->Result<SegmentKind>{
    if bytes.starts_with(algebraic::MAGIC){
        return Ok(SegmentKind::Algebraic(algebraic::decode(bytes).ok_or_else(bad)?));
    }
    if bytes.starts_with(LEAF){
        if bytes.len()<=8{return Err(bad());}
        return Ok(SegmentKind::Leaf);
    }
    if !bytes.starts_with(BRANCH){
        // Legacy factor encoding begins with arity <=32, so neither
        // typed segment magic can overlap a canonical legacy factor.
        return Ok(SegmentKind::Raw);
    }
    let mut r=Reader{bytes,pos:8};
    let depth=r.count(MAX_DEPTH)?;
    if depth==0{return Err(bad());}
    let expanded=r.count(checkpoint::MAX_PAYLOAD)?;
    let n=r.count(FANOUT)?;
    if n==0||expanded==0{return Err(bad());}
    let mut children=Vec::with_capacity(n);
    let mut sum=0usize;
    for _ in 0..n{
        let id=read_id(&mut r)?;
        let size=r.count(checkpoint::MAX_PAYLOAD)?;
        if size==0{return Err(bad());}
        sum=sum.checked_add(size).ok_or_else(bad)?;
        children.push(Segment{id,expanded:size,depth:depth-1});
    }
    if sum!=expanded||r.pos!=bytes.len(){return Err(bad());}
    Ok(SegmentKind::Branch{depth,expanded,children})
}
fn store_leaf(root:&Path,bytes:&[u8],arity:usize,header:usize,stats:&mut ObjectStorageStats)->Result<Segment>{
    let leaf=if let Some((encoded,counts))=algebraic::encode(bytes,arity,header){
        // Independently decode and compare every canonical byte before
        // admission. An encoder failure retains the old raw leaf.
        if algebraic::decode(&encoded).as_deref()==Some(bytes){
            stats.algebraic_leaves+=1;
            stats.constant_lanes+=counts[0];stats.affine_lanes+=counts[1];stats.quadratic_lanes+=counts[2];
            stats.algebraic_saved_bytes+=8+bytes.len()-encoded.len();
            encoded
        }else{raw_leaf(bytes)}
    }else{raw_leaf(bytes)};

    let id=intern(root,&leaf,stats)?;
    stats.leaf_references+=1;
    Ok(Segment{id,expanded:bytes.len(),depth:0})
}
fn raw_leaf(bytes:&[u8])->Vec<u8>{
    let mut leaf=Vec::with_capacity(8+bytes.len());
    leaf.extend_from_slice(LEAF);leaf.extend_from_slice(bytes);leaf
}
fn store_branch(root:&Path,children:&[Segment],stats:&mut ObjectStorageStats)->Result<Segment>{
    let depth=children.first().ok_or_else(bad)?.depth+1;
    if depth>MAX_DEPTH||children.len()>FANOUT||children.iter().any(|s|s.depth+1!=depth){return Err(bad());}
    let expanded=children.iter().try_fold(0usize,|n,s|n.checked_add(s.expanded)).ok_or_else(bad)?;
    if expanded>checkpoint::MAX_PAYLOAD{return Err(DependencyError::SizeLimit);}
    let mut bytes=Vec::new();bytes.extend_from_slice(BRANCH);
    put32(&mut bytes,depth)?;put32(&mut bytes,expanded)?;put32(&mut bytes,children.len())?;
    for child in children{put_id(&mut bytes,child.id)?;put32(&mut bytes,child.expanded)?;}
    let id=intern(root,&bytes,stats)?;
    stats.branch_references+=1;
    Ok(Segment{id,expanded,depth})
}
/// Row-aligned content-defined boundaries based on the canonical tuple
/// key, not weight. A weight-only edit cannot move boundaries. Insertions
/// and deletions can shift them until a subsequent anchor or forced cut.
/// A header belongs only to the first leaf. No dense tensor expansion.
fn store_factor(root:&Path,value:&Value,stats:&mut ObjectStorageStats)->Result<ObjectId>{
    let mut factor=Vec::new();encode_factor(&mut factor,value)?;
    if value.rows().len()<=MAX_SEGMENT_ROWS||factor.len()<=4096{return intern(root,&factor,stats);}
    let header=8+4*value.scope().len();
    let stride=16+8*value.scope().len();
    let mut start=0usize;let mut count=0usize;let mut level=Vec::new();
    for i in 0..value.rows().len(){
        let offset=header+i*stride;count+=1;
        let anchor=checksum(&factor[offset..offset+stride-16])&127==0;
        if count==MAX_SEGMENT_ROWS||(count>=MIN_ROWS&&anchor)||i+1==value.rows().len(){
            let end=offset+stride;
            level.push(store_leaf(root,&factor[start..end],value.scope().len(),if start==0{header}else{0},stats)?);
            start=end;count=0;
        }
    }
    while level.len()>1{
        level=level.chunks(FANOUT).map(|c|store_branch(root,c,stats)).collect::<Result<Vec<_>>>()?;
    }
    let result=level.first().ok_or_else(bad)?;
    if result.depth==0||result.expanded!=factor.len(){return Err(bad());}
    stats.segmented_factors+=1;
    Ok(result.id)
}
/// Read a typed tree under decreasing depth, explicit expansion bounds
/// and the existing checkpoint cap. Leaves are never treated as roots.
/// Repeated child references preserve multiplicity and order.
fn expand_segment(root:&Path,s:Segment,out:&mut Vec<u8>,limit:usize)->Result<()>{
    let start=out.len();
    if start.checked_add(s.expanded).ok_or_else(bad)?>limit{return Err(DependencyError::SizeLimit);}
    let bytes=read_object(root,s.id)?;
    match inspect(&bytes)?{
        SegmentKind::Leaf if s.depth==0=>{
            if bytes.len()-8!=s.expanded{return Err(bad());}
            out.extend_from_slice(&bytes[8..]);
        },
        SegmentKind::Algebraic(decoded) if s.depth==0&&decoded.len()==s.expanded=>out.extend_from_slice(&decoded),
        SegmentKind::Branch{depth,expanded,children} if depth==s.depth&&expanded==s.expanded=>{
            for child in children{expand_segment(root,child,out,limit)?;}
        },
        _=>return Err(bad()),
    }
    if out.len()-start!=s.expanded{return Err(bad());}
    Ok(())
}
fn expand_factor(root:&Path,id:ObjectId,limit:usize)->Result<Vec<u8>>{
    let bytes=read_object(root,id)?;
    match inspect(&bytes)?{
        SegmentKind::Raw=>{
            if bytes.len()>limit{return Err(DependencyError::SizeLimit);}
            Ok(bytes)
        },
        SegmentKind::Leaf|SegmentKind::Algebraic(_)=>Err(bad()),
        SegmentKind::Branch{expanded,children,..}=>{
            if expanded>limit{return Err(DependencyError::SizeLimit);}
            let mut out=Vec::with_capacity(expanded);
            for child in children{expand_segment(root,child,&mut out,expanded)?;}
            if out.len()!=expanded{return Err(bad());}
            Ok(out)
        },
    }
}
/// Validate the full transitive reference graph before sweeping.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
enum Mark{Raw,Typed{depth:usize,expanded:usize}}
fn mark(root:&Path,id:ObjectId,expected:Option<(usize,usize)>,marked:&mut BTreeMap<ObjectId,Mark>,remaining:&mut usize)->Result<()>{
    if let Some(&known)=marked.get(&id){
        return match (expected,known){
            (None,Mark::Raw)=>Ok(()),
            (None,Mark::Typed{depth,..}) if depth>0=>Ok(()),
            (Some((d,e)),Mark::Typed{depth,expanded}) if d==depth&&e==expanded=>Ok(()),
            _=>Err(bad()),
        };
    }
    if marked.len()>=MAX_GC_ENTRIES{return Err(DependencyError::SizeLimit);}
    *remaining=remaining.checked_sub(id.len as usize).ok_or(DependencyError::SizeLimit)?;
    let bytes=read_object(root,id)?;
    let (meta,children)=match inspect(&bytes)?{
        SegmentKind::Raw if expected.is_none()=>(Mark::Raw,Vec::new()),
        SegmentKind::Leaf if expected==Some((0,bytes.len()-8))=>(Mark::Typed{depth:0,expanded:bytes.len()-8},Vec::new()),
        SegmentKind::Algebraic(decoded) if expected==Some((0,decoded.len()))=>{
            *remaining=remaining.checked_sub(decoded.len()).ok_or(DependencyError::SizeLimit)?;
            (Mark::Typed{depth:0,expanded:decoded.len()},Vec::new())
        },
        SegmentKind::Branch{depth,expanded,children} if expected.is_none()||expected==Some((depth,expanded))=>
            (Mark::Typed{depth,expanded},children),
        _=>return Err(bad()),
    };
    marked.insert(id,meta);
    for child in children{mark(root,child.id,Some((child.depth,child.expanded)),marked,remaining)?;}
    Ok(())
}
struct References{version:u64,entries:Vec<(Vec<u8>,ObjectId)>}
fn decode(bytes:&[u8])->Result<References>{
    if bytes.len()<24||bytes.len()>MAX_MANIFEST{return Err(bad());}
    let mut r=Reader{bytes,pos:0};
    let magic=r.take(8)?;
    if magic!=MAGIC&&magic!=SEGMENT_MAGIC&&magic!=LEGACY_MAGIC{return Err(bad());}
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
        entries.push((op,read_id(&mut r)?));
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
        let id=store_factor(root,value,&mut stats)?;
        put_id(&mut payload,id)?;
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
        let limit=checkpoint::MAX_PAYLOAD.checked_sub(payload.len()).and_then(|n|n.checked_sub(op.len())).ok_or(DependencyError::SizeLimit)?;
        if !objects.contains_key(id){objects.insert(*id,expand_factor(root,*id,limit)?);}
        if objects[id].len()>limit{return Err(DependencyError::SizeLimit);}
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
pub(super) use moments::weight_moments;
pub(super) fn collect(root:&Path,active:u64)->Result<ObjectGcReport>{
    let dir=root.join(DIRECTORY);
    match fs::symlink_metadata(&dir){
        Ok(m) if m.file_type().is_dir()=>{},
        Ok(_)=>return Err(bad()),
        Err(e) if e.kind()==std::io::ErrorKind::NotFound=>return Ok(ObjectGcReport::default()),
        Err(e)=>return Err(io(e)),
    }
    let mut roots=BTreeSet::new();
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
                roots.insert(id);
                if roots.len()>MAX_GC_ENTRIES{return Err(DependencyError::SizeLimit);}
            }
        }
    }
    if !seen_active{return Err(bad());}
    // Complete the mark phase before deleting anything. A missing
    // referenced object aborts rather than guessing recovery intent.
    let mut marked=BTreeMap::new();let mut remaining=MAX_MARK_BYTES;
    for id in roots{mark(root,id,None,&mut marked,&mut remaining)?;}
    let mut sweep=Vec::new();let mut scanned=0usize;
    for entry in fs::read_dir(&dir).map_err(io)?{
        let entry=entry.map_err(io)?;scanned+=1;
        if scanned>MAX_GC_ENTRIES{return Err(DependencyError::SizeLimit);}
        let name=entry.file_name();
        let Some(id)=name.to_str().and_then(ObjectId::parse)else{continue;};
        if !entry.file_type().map_err(io)?.is_file(){return Err(bad());}
        if !marked.contains_key(&id){sweep.push((entry.path(),entry.metadata().map_err(io)?.len()));}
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
    fn hierarchical_segments_reuse_weight_edits_and_transitive_gc(){
        let root=std::env::temp_dir().join(format!("rd-segments-{}-{:?}",std::process::id(),std::thread::current().id()));
        fs::create_dir(&root).unwrap();
        let factor=|edit:bool|Value::new(vec![1],(0u64..8192).map(|i|
            (vec![i],if edit&&i==4096{u128::MAX}else{u128::from(i)+1}))).unwrap();
        let mut b=DependencyBuilder::new(1_000_000);
        let a=b.source(factor(false)).unwrap();
        let mut store=MathematicalStore::create(&root,b.finish(),4096).unwrap();
        let pinned=store.snapshot();
        store.apply(0,vec![(a,factor(true))],1_000_000).unwrap();
        let report=store.compact().unwrap().object_storage;
        assert_eq!(report.segmented_factors,1);
        assert!(report.algebraic_leaves>16);
        assert!(report.algebraic_saved_bytes>0);
        assert!(report.leaf_references>16);
        assert!(report.created<=3);
        assert!(report.reused>16);
        assert_eq!(store.collect_objects().unwrap().removed,0);
        store.prune_retired().unwrap();
        assert_eq!(store.collect_objects().unwrap().removed,report.created);
        assert_eq!(pinned.value(a).unwrap(),&factor(false));
        drop(store);
        let (store,_)=MathematicalStore::open(&root,4096).unwrap();
        assert_eq!(store.snapshot().value(a).unwrap(),&factor(true));
        // Damage a reachable descendant; even with unused files present GC
        // must fail during marking before it removes anything.
        let dir=root.join(format!("rdmath-gen-{:016x}",store.generation()));
        let id=refs(&dir).unwrap().unwrap().entries[0].1;
        let bytes=read_object(&root,id).unwrap();
        let SegmentKind::Branch{children,..}=inspect(&bytes).unwrap()else{panic!("expected branch");};
        let path=children[0].id.path(&root);
        let mut bytes=fs::read(&path).unwrap();bytes[0]^=1;fs::write(path,bytes).unwrap();
        let n=fs::read_dir(root.join(DIRECTORY)).unwrap().count();
        assert!(store.collect_objects().is_err());
        assert_eq!(fs::read_dir(root.join(DIRECTORY)).unwrap().count(),n);
        drop(store);assert!(MathematicalStore::open(&root,4096).is_err());
        fs::remove_dir_all(root).unwrap();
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
        // Old reference manifests with raw factor roots remain readable.
        let path=dir.join(REFERENCES);let mut legacy=fs::read(&path).unwrap();
        legacy[..8].copy_from_slice(LEGACY_MAGIC);fs::write(&path,legacy).unwrap();
        let r=load(&root,&dir).unwrap();
        assert_eq!(r.checkpoint_bytes().unwrap(),g.checkpoint_bytes().unwrap());
        assert!(Arc::ptr_eq(&r.shared_value(a).unwrap(),&r.shared_value(c).unwrap()));
        let id=refs(&dir).unwrap().unwrap().entries[0].1;
        let path=id.path(&root);let mut bytes=fs::read(&path).unwrap();bytes[0]^=1;fs::write(path,bytes).unwrap();
        assert!(load(&root,&dir).is_err());
        fs::remove_dir_all(root).unwrap();
    }
}
