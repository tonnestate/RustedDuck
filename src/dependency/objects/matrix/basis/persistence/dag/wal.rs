//! Inline delta WAL for an immutable compressed tensor DAG lineage.
//! The caller retains the durable base manifest and ensures exclusive
//! access. WAL frames contain no external object references, and do
//! not participate in the ordinary factor WAL transaction domain.
use super::{TensorDependencyGraph,TensorDependencyStats,TensorNodeId,Op,MAX_NODES,cells,get};
use super::super::{AlgebraicTensor,valid};
use super::super::super::composition::TensorCore;
use crate::dependency::{DependencyError,Result,WalRecovery,MAX_ROWS,MAX_CELLS};
use crate::dependency::checkpoint::{checksum,put32,put64,Reader};
use crate::dependency::objects::{io,sync_dir};
use std::collections::{BTreeMap,BTreeSet};
use std::fs::{File,OpenOptions};
use std::io::{Read,Seek,SeekFrom,Write};
use std::path::Path;
use std::sync::Arc;

const MAGIC:&[u8;8]=b"RDTWAL01";
const COMMIT:&[u8;8]=b"RDTXEND1";
const HEADER:usize=32;
const FRAME_HEAD:usize=32;
const MAX_FRAME:usize=64*1024*1024;
const MAX_LOG:usize=128*1024*1024;
fn bad()->DependencyError{DependencyError::InvalidWal}
fn signed(r:&mut Reader<'_>)->Result<i128>{
    Ok(i128::from_le_bytes(r.take(16)?.try_into().map_err(|_|bad())?))
}
fn write_core(out:&mut Vec<u8>,core:Option<&TensorCore>)->Result<()>{
    if let Some(h)=core{
        out.push(1);let (a,b)=h.widths();put32(out,a)?;put32(out,b)?;
        for v in h.coefficients(){out.extend_from_slice(&v.to_le_bytes());}
    }else{out.push(0);}
    Ok(())
}
fn read_core(r:&mut Reader<'_>)->Result<Option<Arc<TensorCore>>>{
    match r.take(1)?[0]{
        0=>Ok(None),
        1=>{
            let a=r.count(3)?;let b=r.count(3)?;
            if a==0||b==0{return Err(bad());}
            let values=(0..a*b).map(|_|signed(r)).collect::<Result<Vec<_>>>()?;
            Ok(Some(Arc::new(TensorCore::from_coefficients(a,b,values)?)))
        },
        _=>Err(bad()),
    }
}
fn axes(t:&AlgebraicTensor)->[(&[u64],&[Vec<i128>]);2]{
    [(&t.keys[0],&t.left),(&t.keys[1],&t.right)]
}
fn write_row(out:&mut Vec<u8>,key:u64,row:&[i128]){
    put64(out,key);
    for v in row{out.extend_from_slice(&v.to_le_bytes());}
}
fn write_full(out:&mut Vec<u8>,t:&AlgebraicTensor)->Result<()>{
    put32(out,t.rank)?;
    for (keys,rows) in axes(t){
        put32(out,keys.len())?;
        for (&key,row) in keys.iter().zip(rows){write_row(out,key,row);}
    }
    Ok(())
}
fn read_full(r:&mut Reader<'_>,scope:[u32;2])->Result<AlgebraicTensor>{
    let rank=r.count(3)?;
    if rank==0{return Err(bad());}
    let mut keys=[Vec::new(),Vec::new()];let mut rows=[Vec::new(),Vec::new()];
    for a in 0..2{
        let n=r.count(MAX_ROWS)?;
        if n==0{return Err(bad());}
        keys[a].reserve(n);rows[a].reserve(n);
        for _ in 0..n{
            let key=r.u64()?;
            if keys[a].last().is_some_and(|&old|old>=key){return Err(bad());}
            keys[a].push(key);
            rows[a].push((0..rank).map(|_|signed(r)).collect::<Result<Vec<_>>>()?);
        }
    }
    let [left,right]=rows;
    let t=AlgebraicTensor{scope,keys,left,right,rank};
    valid(&t)?;Ok(t)
}
/// Canonical base identity includes plan, source and derived values,
/// and optional warm cores. The caller must reopen with the same
/// trusted base representation, not a differently warmed graph.
fn header(g:&TensorDependencyGraph)->Result<Vec<u8>>{
    let mut canonical=Vec::new();put64(&mut canonical,g.version);put32(&mut canonical,g.node_count())?;
    for (i,t) in g.values.iter().enumerate(){
        match g.plan.ops[i]{
            Op::Source=>canonical.push(0),
            Op::Compose(a,b,k)=>{canonical.push(1);put32(&mut canonical,a.0)?;put32(&mut canonical,b.0)?;canonical.extend_from_slice(&k.to_le_bytes());},
        }
        for var in t.scope{canonical.extend_from_slice(&var.to_le_bytes());}
        write_full(&mut canonical,t)?;
        write_core(&mut canonical,g.cores[i].as_deref())?;
        if canonical.len()>MAX_FRAME{return Err(DependencyError::SizeLimit);}
    }
    let mut out=MAGIC.to_vec();put64(&mut out,g.version);put64(&mut out,checksum(&canonical));
    let hash=checksum(&out);put64(&mut out,hash);Ok(out)
}
fn axis_delta(out:&mut Vec<u8>,old:(&[u64],&[Vec<i128>]),new:(&[u64],&[Vec<i128>]))->Result<usize>{
    let count_at=out.len();put32(out,0)?;
    let (mut i,mut j,mut count)=(0,0,0usize);
    while i<old.0.len()||j<new.0.len(){
        match (old.0.get(i),new.0.get(j)){
            (Some(a),Some(b)) if a==b=>{
                if old.1[i]!=new.1[j]{out.push(1);write_row(out,*b,&new.1[j]);count+=1;}
                i+=1;j+=1;
            },
            (Some(a),Some(b)) if a<b=>{out.push(0);put64(out,*a);i+=1;count+=1;},
            (Some(a),None)=>{out.push(0);put64(out,*a);i+=1;count+=1;},
            (_,Some(b))=>{out.push(1);write_row(out,*b,&new.1[j]);j+=1;count+=1;},
            (None,None)=>break,
        }
        if out.len()>MAX_FRAME{return Err(DependencyError::SizeLimit);}
    }
    out[count_at..count_at+4].copy_from_slice(&(count as u32).to_le_bytes());Ok(count)
}
fn patch_axis(r:&mut Reader<'_>,old:(&[u64],&[Vec<i128>]),rank:usize)->Result<(Vec<u64>,Vec<Vec<i128>>,usize)>{
    let n=r.count(2*MAX_ROWS)?;
    let mut rows=old.0.iter().copied().zip(old.1.iter().cloned()).collect::<BTreeMap<_,_>>();
    let mut last=None;
    for _ in 0..n{
        let tag=r.take(1)?[0];let key=r.u64()?;
        if last.is_some_and(|v|v>=key){return Err(bad());}
        last=Some(key);
        match tag{
            0=>{if rows.remove(&key).is_none(){return Err(bad());}},
            1=>{
                let row=(0..rank).map(|_|signed(r)).collect::<Result<Vec<_>>>()?;
                if rows.get(&key)==Some(&row){return Err(bad());}
                rows.insert(key,row);
            },
            _=>return Err(bad()),
        }
    }
    if rows.is_empty()||rows.len()>MAX_ROWS{return Err(bad());}
    let (keys,rows)=rows.into_iter().unzip();
    Ok((keys,rows,n))
}
fn payload(old:&TensorDependencyGraph,new:&TensorDependencyGraph,previous:u64)->Result<Vec<u8>>{
    if !Arc::ptr_eq(&old.plan,&new.plan)||old.version.checked_add(1)!=Some(new.version){return Err(bad());}
    let mut out=Vec::new();put64(&mut out,old.version);put64(&mut out,new.version);put64(&mut out,previous);
    let at=out.len();put32(&mut out,0)?;
    let mut count=0usize;let mut source=false;
    for (i,(a,b)) in old.values.iter().zip(&new.values).enumerate(){
        let changed=!(Arc::ptr_eq(a,b)||a==b);
        let core_changed=old.cores[i]!=new.cores[i];
        if !changed&&!core_changed{continue;}
        if a.scope!=b.scope{return Err(bad());}
        source|=changed&&old.plan.ops[i]==Op::Source;
        count+=1;put32(&mut out,i)?;
        if !changed{out.push(0);}
        else if a.rank!=b.rank{out.push(1);write_full(&mut out,b)?;}
        else{
            out.push(2);
            let x=axes(a);let y=axes(b);
            let n=axis_delta(&mut out,x[0],y[0])?+axis_delta(&mut out,x[1],y[1])?;
            if n==0{return Err(bad());}
        }
        if core_changed{out.push(1);write_core(&mut out,new.cores[i].as_deref())?;}
        else{out.push(0);}
        if out.len()>MAX_FRAME{return Err(DependencyError::SizeLimit);}
    }
    if !source||count==0{return Err(bad());}
    out[at..at+4].copy_from_slice(&(count as u32).to_le_bytes());Ok(out)
}
fn frame(old:&TensorDependencyGraph,new:&TensorDependencyGraph,previous:u64)->Result<Vec<u8>>{
    let payload=payload(old,new,previous)?;
    let n=payload.len() as u64;let mut out=Vec::new();
    put64(&mut out,n);put64(&mut out,!n);put64(&mut out,checksum(&payload));
    let hash=checksum(&out);put64(&mut out,hash);
    out.extend_from_slice(&payload);out.extend_from_slice(COMMIT);Ok(out)
}
/// Trusted replay, checking canonical edits, topology, shape, core
/// binding and resident limits. This is not independent recomputation
/// of the inner mathematical sums or source natural-value semantics.
fn replay(old:&TensorDependencyGraph,bytes:&[u8],previous:u64)->Result<TensorDependencyGraph>{
    let mut r=Reader{bytes,pos:0};
    let from=r.u64()?;let to=r.u64()?;
    if from!=old.version||from.checked_add(1)!=Some(to)||r.u64()?!=previous{return Err(bad());}
    let n=r.count(MAX_NODES)?;
    if n==0||n>old.node_count(){return Err(bad());}
    let mut next=old.clone();let mut last=None;let mut source=false;
    let mut affected=BTreeSet::new();let mut recorded=BTreeSet::new();
    for _ in 0..n{
        let i=r.count(MAX_NODES)?;
        if i>=old.node_count()||last.is_some_and(|p|p>=i){return Err(bad());}
        last=Some(i);
        let before=&old.values[i];
        let value=match r.take(1)?[0]{
            0=>None,
            1=>{
                let t=read_full(&mut r,before.scope)?;
                if t.rank==before.rank{return Err(bad());}
                Some(t)
            },
            2=>{
                let a=axes(before);
                let (x,left,cx)=patch_axis(&mut r,a[0],before.rank)?;
                let (y,right,cy)=patch_axis(&mut r,a[1],before.rank)?;
                if cx+cy==0{return Err(bad());}
                let t=AlgebraicTensor{scope:before.scope,keys:[x,y],left,right,rank:before.rank};
                valid(&t)?;Some(t)
            },
            _=>return Err(bad()),
        };
        let core_changed=match r.take(1)?[0]{
            0=>false,
            1=>{
                let h=read_core(&mut r)?;
                if h==old.cores[i]{return Err(bad());}
                next.cores[i]=h;true
            },
            _=>return Err(bad()),
        };
        if value.is_none()&&!core_changed{return Err(bad());}
        if old.plan.ops[i]==Op::Source{
            if value.is_none()||next.cores[i].is_some(){return Err(bad());}
            source=true;
        }else{recorded.insert(TensorNodeId(i));}
        if let Some(t)=value{
            next.resident=next.resident.checked_sub(cells(before)?)
                .and_then(|v|v.checked_add(cells(&t).ok()?)).ok_or_else(bad)?;
            next.values[i]=Arc::new(t);
            affected.extend(old.plan.dependents[i].iter().copied());
        }
    }
    if !source||r.pos!=bytes.len()||next.resident>MAX_CELLS{return Err(bad());}
    if !recorded.is_subset(&affected){return Err(bad());}
    // Check changed nodes and direct dependents of changed values,
    // including a node whose output and core stayed identical.
    for id in affected{
        let Op::Compose(a,b,k)=next.plan.ops[id.0]else{return Err(bad());};
        let h=next.cores[id.0].as_deref().ok_or_else(bad)?;
        if !h.matches_result(get(&next.values,a)?,get(&next.values,b)?,k,get(&next.values,id)?)?{
            return Err(bad());
        }
    }
    next.version=to;Ok(next)
}
fn recover(base:&TensorDependencyGraph,bytes:&[u8],target:Option<u64>)->Result<(TensorDependencyGraph,WalRecovery,u64)>{
    if bytes.len()<HEADER||bytes.len()>MAX_LOG{return Err(bad());}
    let expected=header(base)?;
    if bytes[..HEADER]!=expected{return Err(bad());}
    let mut graph=base.clone();let mut pos=HEADER;let mut link=checksum(&expected);let mut frames=0usize;
    let mut selected=if target==Some(base.version){Some(base.clone())}else{None};
    while pos<bytes.len(){
        if bytes.len()-pos<FRAME_HEAD{break;}
        let head=&bytes[pos..pos+FRAME_HEAD];
        let mut r=Reader{bytes:head,pos:0};
        let n=r.u64()?;let complement=r.u64()?;let digest=r.u64()?;let hash=r.u64()?;
        if complement!=!n||checksum(&head[..24])!=hash{return Err(bad());}
        let n=usize::try_from(n).map_err(|_|bad())?;
        if !(28..=MAX_FRAME).contains(&n){return Err(bad());}
        let end=pos.checked_add(FRAME_HEAD+n+COMMIT.len()).ok_or_else(bad)?;
        if end>bytes.len(){break;}
        let payload=&bytes[pos+FRAME_HEAD..end-COMMIT.len()];
        if &bytes[end-COMMIT.len()..end]!=COMMIT||checksum(payload)!=digest{return Err(bad());}
        graph=replay(&graph,payload,link)?;
        if target==Some(graph.version){selected=Some(graph.clone());}
        link=digest;pos=end;frames+=1;
    }
    let report=WalRecovery{frames,valid_bytes:pos,ignored_tail_bytes:bytes.len()-pos};
    let result=if target.is_some(){selected.ok_or_else(bad)?}else{graph};
    Ok((result,report,link))
}
fn read(file:&mut File)->Result<Vec<u8>>{
    file.seek(SeekFrom::Start(0)).map_err(io)?;
    let mut out=Vec::new();(&mut *file).take((MAX_LOG+1) as u64).read_to_end(&mut out).map_err(io)?;
    if out.len()>MAX_LOG{return Err(DependencyError::SizeLimit);}
    Ok(out)
}
/// Exclusive writer for a fixed compressed tensor graph. Retain the
/// durable base graph and reopen using its same trusted representation.
/// Do not externally modify or remove the base or WAL while in use.
#[derive(Debug)]
pub struct TensorWal{
    file:File,graph:TensorDependencyGraph,length:usize,link:u64,poisoned:bool,
}
impl TensorWal{
    pub fn create(path:impl AsRef<Path>,base:TensorDependencyGraph)->Result<Self>{
        let path=path.as_ref();let bytes=header(&base)?;
        let mut file=OpenOptions::new().read(true).write(true).create_new(true).open(path).map_err(io)?;
        file.write_all(&bytes).map_err(io)?;file.sync_all().map_err(io)?;
        sync_dir(path.parent().filter(|p|!p.as_os_str().is_empty()).unwrap_or_else(||Path::new(".")))?;
        Ok(Self{file,graph:base,length:HEADER,link:checksum(&bytes),poisoned:false})
    }
    pub fn open(path:impl AsRef<Path>,base:&TensorDependencyGraph)->Result<(Self,WalRecovery)>{
        let mut file=OpenOptions::new().read(true).write(true).open(path).map_err(io)?;
        let (graph,report,link)=recover(base,&read(&mut file)?,None)?;
        if report.ignored_tail_bytes!=0{file.set_len(report.valid_bytes as u64).map_err(io)?;file.sync_all().map_err(io)?;}
        file.seek(SeekFrom::Start(report.valid_bytes as u64)).map_err(io)?;
        Ok((Self{file,graph,length:report.valid_bytes,link,poisoned:false},report))
    }
    pub fn recover_version(path:impl AsRef<Path>,base:&TensorDependencyGraph,version:u64)->Result<(TensorDependencyGraph,WalRecovery)>{
        let mut file=File::open(path).map_err(io)?;
        let (g,r,_)=recover(base,&read(&mut file)?,Some(version))?;Ok((g,r))
    }
    pub fn graph(&self)->&TensorDependencyGraph{&self.graph}
    pub fn log_bytes(&self)->usize{self.length}
    pub fn needs_recovery(&self)->bool{self.poisoned}
    /// Compute first, then append and sync, then publish. max_work
    /// covers graph computation, not serialization or physical I/O.
    pub fn apply(&mut self,expected:u64,edits:Vec<(TensorNodeId,AlgebraicTensor)>,max_work:usize)->Result<TensorDependencyStats>{
        if self.poisoned{return Err(DependencyError::WalNeedsRecovery);}
        if expected!=self.graph.version{return Err(DependencyError::VersionConflict{expected,actual:self.graph.version});}
        let (next,stats)=self.graph.apply(edits,max_work)?;
        if next.version==self.graph.version{return Ok(stats);}
        let bytes=frame(&self.graph,&next,self.link)?;
        let length=self.length.checked_add(bytes.len()).ok_or(DependencyError::SizeLimit)?;
        if length>MAX_LOG{return Err(DependencyError::SizeLimit);}
        self.poisoned=true;
        self.file.write_all(&bytes).map_err(io)?;self.file.sync_all().map_err(io)?;
        self.link=u64::from_le_bytes(bytes[16..24].try_into().map_err(|_|bad())?);
        self.length=length;self.graph=next;self.poisoned=false;Ok(stats)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use super::super::TensorDependencyBuilder;
    fn t(x:u32,y:u32,w:i128)->AlgebraicTensor{
        let keys=(0..64u64).collect::<Vec<_>>();
        AlgebraicTensor{scope:[x,y],keys:[keys.clone(),keys],left:vec![vec![w];64],right:vec![vec![1];64],rank:1}
    }
    fn base()->(TensorDependencyGraph,TensorNodeId,TensorNodeId){
        let mut b=TensorDependencyBuilder::new(1_000_000);
        let x=b.source(t(1,2,2)).unwrap();let y=b.source(t(2,3,3)).unwrap();
        let z=b.compose(x,y,2).unwrap();(b.finish(),x,z)
    }
    #[test]
    fn exact_delta_replay_and_every_torn_suffix(){
        let (g,x,z)=base();let mut edit=t(1,2,2);edit.right[3][0]=2;
        let (h,_)=g.apply(vec![(x,edit.clone())],1_000_000).unwrap();
        let head=header(&g).unwrap();let f=frame(&g,&h,checksum(&head)).unwrap();
        let mut bytes=head.clone();bytes.extend_from_slice(&f);
        let (restored,r,_)=recover(&g,&bytes,None).unwrap();
        assert_eq!(r.frames,1);assert_eq!(restored.value(z).unwrap(),h.value(z).unwrap());
        assert_eq!(restored.cached_core_count(),1);
        for n in 0..f.len(){
            let (old,r,_)=recover(&g,&bytes[..HEADER+n],None).unwrap();
            assert_eq!(old.version(),0);assert_eq!(r.ignored_tail_bytes,n);
        }
        for offset in [0,8,16,24,FRAME_HEAD, f.len()-1]{
            let mut bad_bytes=bytes.clone();bad_bytes[HEADER+offset]^=1;
            assert!(recover(&g,&bad_bytes,None).is_err());
        }
        edit.right[4][0]=2;
        let (next,s)=restored.apply(vec![(x,edit)],1_000_000).unwrap();
        assert_eq!(s.incremental_cores,1);assert_eq!(next.value(z).unwrap().weight(0,0).unwrap(),396);
    }
    #[test]
    fn filesystem_restart_historical_and_stale_version(){
        let (g,x,z)=base();
        let root=std::env::temp_dir().join(format!("rd-twal-{}-{:?}",std::process::id(),std::thread::current().id()));
        std::fs::create_dir(&root).unwrap();let p=root.join("graph.wal");
        let mut wal=TensorWal::create(&p,g.clone()).unwrap();
        let mut edit=t(1,2,2);edit.right[3][0]=2;
        wal.apply(0,vec![(x,edit.clone())],1_000_000).unwrap();
        assert!(wal.apply(0,Vec::new(),1_000_000).is_err());
        edit.right[4][0]=2;wal.apply(1,vec![(x,edit)],1_000_000).unwrap();
        let length=wal.log_bytes();drop(wal);
        let mut file=OpenOptions::new().append(true).open(&p).unwrap();file.write_all(b"torn").unwrap();drop(file);
        let (wal,r)=TensorWal::open(&p,&g).unwrap();
        assert_eq!((r.frames,r.ignored_tail_bytes),(2,4));assert_eq!(wal.log_bytes(),length);
        assert_eq!(wal.graph().value(z).unwrap().weight(0,0).unwrap(),396);
        let (old,_)=TensorWal::recover_version(&p,&g,1).unwrap();
        assert_eq!(old.value(z).unwrap().weight(0,0).unwrap(),390);
        drop(wal);std::fs::remove_dir_all(root).unwrap();
    }
}
