//! Append-only mathematical WAL for a fixed dependency plan.
//! A durable base checkpoint is supplied by the caller. Frames record
//! exact changed row values (zero means delete), not signed arithmetic.
//! This API requires one exclusive writer and no external file mutation.
//! Checksums detect accidental corruption, not malicious tampering.
use super::{cells,DependencyError,DependencyGraph,DependencyUpdateStats,NodeId,Operator,Result,Value,MAX_CELLS,MAX_NODES,MAX_ROWS};
use super::checkpoint::checksum;
use std::fs::{File,OpenOptions};
use std::io::{Read,Seek,SeekFrom,Write};
use std::path::Path;
use std::sync::Arc;

const MAGIC:&[u8;8]=b"RDMWAL01";
const COMMIT:&[u8;8]=b"RDCOMMIT";
const HEADER:usize=24;
const FRAME_HEAD:usize=16;
const MAX_FRAME:usize=24*1024*1024;
const MAX_LOG:usize=64*1024*1024;
fn bad()->DependencyError{DependencyError::InvalidWal}
fn io(e:std::io::Error)->DependencyError{DependencyError::Io(e.kind())}
fn u32put(out:&mut Vec<u8>,n:usize)->Result<()>{
    out.extend_from_slice(&u32::try_from(n).map_err(|_|DependencyError::SizeLimit)?.to_le_bytes());Ok(())
}
fn u64put(out:&mut Vec<u8>,n:u64){out.extend_from_slice(&n.to_le_bytes());}
struct Reader<'a>{bytes:&'a [u8],pos:usize}
impl<'a> Reader<'a>{
    fn take(&mut self,n:usize)->Result<&'a [u8]>{
        let end=self.pos.checked_add(n).ok_or_else(bad)?;
        let b=self.bytes.get(self.pos..end).ok_or_else(bad)?;
        self.pos=end;Ok(b)
    }
    fn u32(&mut self)->Result<usize>{Ok(u32::from_le_bytes(self.take(4)?.try_into().map_err(|_|bad())?) as usize)}
    fn u64(&mut self)->Result<u64>{Ok(u64::from_le_bytes(self.take(8)?.try_into().map_err(|_|bad())?))}
    fn u128(&mut self)->Result<u128>{Ok(u128::from_le_bytes(self.take(16)?.try_into().map_err(|_|bad())?))}
}
fn header(base:&DependencyGraph)->Result<Vec<u8>>{
    let mut out=Vec::with_capacity(HEADER);
    out.extend_from_slice(MAGIC);u64put(&mut out,base.version());
    u64put(&mut out,checksum(&base.checkpoint_bytes()?));Ok(out)
}
fn frame(old:&DependencyGraph,new:&DependencyGraph,previous:u64)->Result<Vec<u8>>{
    if !Arc::ptr_eq(&old.plan,&new.plan)||old.version.checked_add(1)!=Some(new.version){return Err(bad());}
    let mut payload=Vec::new();
    u64put(&mut payload,old.version);u64put(&mut payload,new.version);u64put(&mut payload,previous);
    let count_at=payload.len();u32put(&mut payload,0)?;
    let mut changed=0usize;
    for (i,(a,b)) in old.values.iter().zip(&new.values).enumerate(){
        if Arc::ptr_eq(a,b)||a==b{continue;}
        if a.scope()!=b.scope(){return Err(bad());}
        changed+=1;u32put(&mut payload,i)?;
        let row_count_at=payload.len();u32put(&mut payload,0)?;
        let mut count=0usize;
        let mut x=a.rows().iter().peekable();let mut y=b.rows().iter().peekable();
        loop{
            let (key,value)=match (x.peek(),y.peek()){
                (Some((ak,_)),Some((bk,_)))=>match ak.cmp(bk){
                    std::cmp::Ordering::Less=>(x.next().ok_or_else(bad)?.0,0),
                    std::cmp::Ordering::Greater=>{let (k,v)=y.next().ok_or_else(bad)?;(k,*v)},
                    std::cmp::Ordering::Equal=>{
                        let (k,av)=x.next().ok_or_else(bad)?;
                        let (_,bv)=y.next().ok_or_else(bad)?;
                        if av==bv{continue;}(k,*bv)
                    }
                },
                (Some(_),None)=>(x.next().ok_or_else(bad)?.0,0),
                (None,Some(_))=>{let (k,v)=y.next().ok_or_else(bad)?;(k,*v)},
                (None,None)=>break,
            };
            for &k in key{u64put(&mut payload,k);}
            payload.extend_from_slice(&value.to_le_bytes());count+=1;
            if payload.len()>MAX_FRAME{return Err(DependencyError::SizeLimit);}
        }
        if count==0{return Err(bad());}
        payload[row_count_at..row_count_at+4].copy_from_slice(&(count as u32).to_le_bytes());
    }
    if changed==0{return Err(bad());}
    payload[count_at..count_at+4].copy_from_slice(&(changed as u32).to_le_bytes());
    if payload.len()>MAX_FRAME{return Err(DependencyError::SizeLimit);}
    let mut bytes=Vec::with_capacity(FRAME_HEAD+payload.len()+COMMIT.len());
    u64put(&mut bytes,payload.len() as u64);u64put(&mut bytes,checksum(&payload));
    bytes.extend_from_slice(&payload);bytes.extend_from_slice(COMMIT);Ok(bytes)
}
fn replay(old:&DependencyGraph,payload:&[u8],previous:u64)->Result<DependencyGraph>{
    let mut r=Reader{bytes:payload,pos:0};
    let from=r.u64()?;let to=r.u64()?;let link=r.u64()?;
    if from!=old.version||from.checked_add(1)!=Some(to)||link!=previous{return Err(bad());}
    let count=r.u32()?;
    if count==0||count>MAX_NODES||count>old.node_count(){return Err(bad());}
    let mut next=old.clone();let mut last=None;let mut has_source=false;
    for _ in 0..count{
        let i=r.u32()?;
        if i>=old.node_count()||last.is_some_and(|p|p>=i){return Err(bad());}
        last=Some(i);
        has_source|=matches!(old.plan.operators[i],Operator::Source);
        let before=&old.values[i];
        let n=r.u32()?;
        if n==0||n>2*MAX_ROWS{return Err(bad());}
        let mut value=before.as_ref().clone();
        let arity=value.scope().len();
        let mut previous_key=None;
        for _ in 0..n{
            let key=(0..arity).map(|_|r.u64()).collect::<Result<Vec<_>>>()?;
            if previous_key.as_ref().is_some_and(|p|p>=&key){return Err(bad());}
            previous_key=Some(key.clone());
            let weight=r.u128()?;
            if weight==0{
                if value.rows.remove(&key).is_none(){return Err(bad());}
            }else if value.rows.insert(key,weight)==Some(weight){return Err(bad());}
        }
        let size=cells(&value)?;
        next.resident_cells=next.resident_cells.checked_sub(cells(before)?)
            .and_then(|n|n.checked_add(size)).ok_or_else(bad)?;
        next.values[i]=Arc::new(value);
    }
    if !has_source||r.pos!=payload.len()||next.resident_cells>MAX_CELLS{return Err(bad());}
    next.version=to;Ok(next)
}
/// Recovery reports a torn final frame separately from corruption in
/// a complete frame. Only an incomplete suffix is eligible for truncation.
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct WalRecovery{
    pub frames:usize,
    pub valid_bytes:usize,
    pub ignored_tail_bytes:usize,
}
fn recover_bytes(base:&DependencyGraph,bytes:&[u8],target:Option<u64>)->Result<(DependencyGraph,WalRecovery,u64)>{
    if bytes.len()>MAX_LOG||bytes.len()<HEADER{return Err(bad());}
    let expected=header(base)?;
    if bytes[..HEADER]!=expected{return Err(bad());}
    let mut graph=base.clone();
    let mut selected=if target==Some(base.version){Some(base.clone())}else{None};
    let mut pos=HEADER;let mut previous=checksum(&expected);let mut frames=0usize;
    while pos<bytes.len(){
        if bytes.len()-pos<FRAME_HEAD{break;}
        let mut r=Reader{bytes:&bytes[pos..],pos:0};
        let n=usize::try_from(r.u64()?).map_err(|_|bad())?;
        let digest=r.u64()?;
        if n<28||n>MAX_FRAME{return Err(bad());}
        let end=pos.checked_add(FRAME_HEAD).and_then(|x|x.checked_add(n)).and_then(|x|x.checked_add(COMMIT.len())).ok_or_else(bad)?;
        if end>bytes.len(){break;}
        let payload=r.take(n)?;
        if r.take(COMMIT.len())?!=COMMIT||checksum(payload)!=digest{return Err(bad());}
        graph=replay(&graph,payload,previous)?;
        if target==Some(graph.version){selected=Some(graph.clone());}
        previous=digest;pos=end;frames+=1;
    }
    let report=WalRecovery{frames,valid_bytes:pos,ignored_tail_bytes:bytes.len()-pos};
    let result=if target.is_some(){selected.ok_or_else(bad)?}else{graph};
    Ok((result,report,previous))
}
fn read(file:&mut File)->Result<Vec<u8>>{
    file.seek(SeekFrom::Start(0)).map_err(io)?;
    let mut bytes=Vec::new();
    (&mut *file).take((MAX_LOG+1) as u64).read_to_end(&mut bytes).map_err(io)?;
    if bytes.len()>MAX_LOG{return Err(DependencyError::SizeLimit);}
    Ok(bytes)
}
/// One writer for a fixed-plan checkpoint lineage. The caller must
/// ensure exclusive file access (including across processes) and
/// durably save the base checkpoint before creating this log.
/// Failed writes poison the handle; reopen to resolve uncertain commit.
#[derive(Debug)]
pub struct MathematicalWal{
    file:File,
    graph:DependencyGraph,
    length:usize,
    previous:u64,
    poisoned:bool,
}
impl MathematicalWal{
    pub fn create(path:impl AsRef<Path>,base:DependencyGraph)->Result<Self>{
        let path=path.as_ref();let bytes=header(&base)?;
        let mut file=OpenOptions::new().read(true).write(true).create_new(true).open(path).map_err(io)?;
        file.write_all(&bytes).map_err(io)?;file.sync_all().map_err(io)?;
        #[cfg(unix)]
        {
            let parent=path.parent().filter(|p|!p.as_os_str().is_empty()).unwrap_or_else(||Path::new("."));
            File::open(parent).and_then(|d|d.sync_all()).map_err(io)?;
        }
        Ok(Self{file,graph:base,length:HEADER,previous:checksum(&bytes),poisoned:false})
    }
    /// Trusted replay of a log produced by this API. A partial final
    /// frame is truncated and synced before further append.
    pub fn open(path:impl AsRef<Path>,base:&DependencyGraph)->Result<(Self,WalRecovery)>{
        let mut file=OpenOptions::new().read(true).write(true).open(path).map_err(io)?;
        let bytes=read(&mut file)?;
        let (graph,report,previous)=recover_bytes(base,&bytes,None)?;
        if report.ignored_tail_bytes!=0{
            file.set_len(report.valid_bytes as u64).map_err(io)?;
            file.sync_all().map_err(io)?;
        }
        file.seek(SeekFrom::Start(report.valid_bytes as u64)).map_err(io)?;
        Ok((Self{file,graph,length:report.valid_bytes,previous,poisoned:false},report))
    }
    /// Read a historical version without modifying the log. Validates
    /// all complete frames, including those after the requested version.
    pub fn recover_version(path:impl AsRef<Path>,base:&DependencyGraph,version:u64)->Result<(DependencyGraph,WalRecovery)>{
        let mut file=File::open(path).map_err(io)?;
        let (graph,report,_)=recover_bytes(base,&read(&mut file)?,Some(version))?;
        Ok((graph,report))
    }
    pub fn graph(&self)->&DependencyGraph{&self.graph}
    pub fn log_bytes(&self)->usize{self.length}
    pub(super) fn needs_recovery(&self)->bool{self.poisoned}
    /// Compute first, then append and synchronize, then publish the
    /// new graph. On I/O error commit status can be uncertain; no
    /// further writes are allowed until recovery.
    pub fn apply(&mut self,edits:Vec<(NodeId,Value)>,max_work:usize)->Result<DependencyUpdateStats>{
        if self.poisoned{return Err(DependencyError::WalNeedsRecovery);}
        let (next,stats)=self.graph.apply(edits,max_work)?;
        self.publish_update(next,stats)
    }
    /// Row-level compare-and-replace uses the same durable source
    /// replacement frame. No second WAL format or recovery path.
    pub fn apply_rows(&mut self,edits:Vec<super::FactorRowEdit>,max_work:usize)->Result<DependencyUpdateStats>{
        if self.poisoned{return Err(DependencyError::WalNeedsRecovery);}
        let (next,stats)=self.graph.apply_rows(edits,max_work)?;
        self.publish_update(next,stats)
    }
    fn publish_update(&mut self,next:DependencyGraph,stats:DependencyUpdateStats)->Result<DependencyUpdateStats>{
        if next.version()==self.graph.version(){return Ok(stats);}
        let bytes=frame(&self.graph,&next,self.previous)?;
        let length=self.length.checked_add(bytes.len()).ok_or(DependencyError::SizeLimit)?;
        if length>MAX_LOG{return Err(DependencyError::SizeLimit);}
        self.poisoned=true;
        self.file.write_all(&bytes).map_err(io)?;
        self.file.sync_all().map_err(io)?;
        self.previous=u64::from_le_bytes(bytes[8..16].try_into().map_err(|_|bad())?);
        self.length=length;self.graph=next;self.poisoned=false;
        Ok(stats)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::DependencyBuilder;
    fn base()->(DependencyGraph,NodeId,NodeId){
        let mut b=DependencyBuilder::new(10000);
        let a=b.source(Value::scalar(2)).unwrap();
        let c=b.source(Value::scalar(3)).unwrap();
        let root=b.join(a,c).unwrap();(b.finish(),a,root)
    }
    #[test]
    fn frame_roundtrip_and_every_torn_suffix(){
        let (g,a,root)=base();
        let (n,_)=g.apply(vec![(a,Value::scalar(7))],10000).unwrap();
        let (m,_)=n.apply(vec![(a,Value::scalar(0))],10000).unwrap();
        let mut bytes=header(&g).unwrap();
        let first=frame(&g,&n,checksum(&bytes)).unwrap();
        let digest=u64::from_le_bytes(first[8..16].try_into().unwrap());
        bytes.extend_from_slice(&first);
        let second=frame(&n,&m,digest).unwrap();
        for cut in 0..second.len(){
            let mut torn=bytes.clone();torn.extend_from_slice(&second[..cut]);
            let (r,s,_)=recover_bytes(&g,&torn,None).unwrap();
            assert_eq!(r.version(),1);assert_eq!(s.ignored_tail_bytes,cut);
            assert_eq!(r.value(root).unwrap(),&Value::scalar(21));
        }
        bytes.extend_from_slice(&second);
        let (r,s,_)=recover_bytes(&g,&bytes,None).unwrap();
        assert_eq!(s.frames,2);assert_eq!(r.value(root).unwrap(),&Value::scalar(0));
        assert_eq!(r.checkpoint_bytes().unwrap(),m.checkpoint_bytes().unwrap());
        let (r,_,_)=recover_bytes(&g,&bytes,Some(1)).unwrap();assert_eq!(r.version(),1);
        let last=bytes.len()-COMMIT.len()-1;bytes[last]^=1;
        assert!(recover_bytes(&g,&bytes,None).is_err());
    }
    #[test]
    fn filesystem_recovery_and_append(){
        let (g,a,root)=base();
        let dir=std::env::temp_dir().join(format!("rd-wal-{}-{:?}",std::process::id(),std::thread::current().id()));
        std::fs::create_dir(&dir).unwrap();let path=dir.join("graph.wal");
        let mut w=MathematicalWal::create(&path,g.clone()).unwrap();
        w.apply(vec![(a,Value::scalar(4))],10000).unwrap();
        let len=w.log_bytes();drop(w);
        OpenOptions::new().append(true).open(&path).unwrap().write_all(&[1,2,3]).unwrap();
        let (mut w,s)=MathematicalWal::open(&path,&g).unwrap();
        assert_eq!(s.ignored_tail_bytes,3);assert_eq!(w.log_bytes(),len);
        w.apply(vec![(a,Value::scalar(5))],10000).unwrap();
        assert_eq!(w.graph().value(root).unwrap(),&Value::scalar(15));drop(w);
        let (r,_)=MathematicalWal::recover_version(&path,&g,1).unwrap();
        assert_eq!(r.value(root).unwrap(),&Value::scalar(12));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
