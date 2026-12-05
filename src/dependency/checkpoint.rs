//! Bounded canonical checkpoint encoding. Full 128-bit weights and
//! stable topological ordinals survive restart. The checksum detects
//! accidental damage; it is NOT authentication or a proof of results.
use super::{cells,charge,execute,DependencyError,DependencyGraph,NodeId,Operator,Plan,Result,Value,
    MAX_ARITY,MAX_CELLS,MAX_INPUTS,MAX_NODES,MAX_ROWS};
use crate::{Factor,Var};
use std::collections::{BTreeMap,BTreeSet};
use std::fs::{self,File,OpenOptions};
use std::io::{Read,Write};
use std::path::Path;
use std::sync::{Arc,atomic::{AtomicU64,Ordering}};

pub(super) const MAGIC:&[u8;8]=b"RDMATH01";
pub(super) const HEADER:usize=24;
pub(super) const MAX_PAYLOAD:usize=24*1024*1024;
static TEMP_ID:AtomicU64=AtomicU64::new(0);

fn bad()->DependencyError{DependencyError::InvalidCheckpoint}
fn io(e:std::io::Error)->DependencyError{DependencyError::Io(e.kind())}
pub(super) fn checksum(bytes:&[u8])->u64{
    bytes.iter().fold(0xcbf29ce484222325u64,|h,&b|(h^u64::from(b)).wrapping_mul(0x100000001b3))
}
pub(super) fn put32(out:&mut Vec<u8>,n:usize)->Result<()>{
    out.extend_from_slice(&u32::try_from(n).map_err(|_|DependencyError::SizeLimit)?.to_le_bytes());Ok(())
}
pub(super) fn put64(out:&mut Vec<u8>,n:u64){out.extend_from_slice(&n.to_le_bytes());}
fn put_scope(out:&mut Vec<u8>,scope:&[Var])->Result<()>{
    put32(out,scope.len())?;
    for &v in scope{out.extend_from_slice(&v.to_le_bytes());}Ok(())
}
pub(super) struct Reader<'a>{pub(super) bytes:&'a [u8],pub(super) pos:usize}
impl<'a> Reader<'a>{
    pub(super) fn take(&mut self,n:usize)->Result<&'a [u8]>{
        let end=self.pos.checked_add(n).ok_or_else(bad)?;
        let value=self.bytes.get(self.pos..end).ok_or_else(bad)?;
        self.pos=end;Ok(value)
    }
    fn byte(&mut self)->Result<u8>{Ok(self.take(1)?[0])}
    fn u32(&mut self)->Result<u32>{Ok(u32::from_le_bytes(self.take(4)?.try_into().map_err(|_|bad())?))}
    pub(super) fn u64(&mut self)->Result<u64>{Ok(u64::from_le_bytes(self.take(8)?.try_into().map_err(|_|bad())?))}
    fn u128(&mut self)->Result<u128>{Ok(u128::from_le_bytes(self.take(16)?.try_into().map_err(|_|bad())?))}
    pub(super) fn count(&mut self,max:usize)->Result<usize>{
        let n=usize::try_from(self.u32()?).map_err(|_|bad())?;
        if n>max{return Err(DependencyError::SizeLimit);}Ok(n)
    }
    fn id(&mut self,ordinal:usize)->Result<NodeId>{
        let n=usize::try_from(self.u32()?).map_err(|_|bad())?;
        if n>=ordinal{return Err(bad());}Ok(NodeId(n))
    }
    fn scope(&mut self)->Result<Vec<Var>>{
        let n=self.count(MAX_ARITY)?;
        let scope=(0..n).map(|_|self.u32()).collect::<Result<Vec<_>>>()?;
        if scope.windows(2).any(|p|p[0]>=p[1]){return Err(bad());}
        Ok(scope)
    }
    pub(super) fn operator(&mut self,ordinal:usize)->Result<Operator>{
        match self.byte()?{
            0=>Ok(Operator::Source),
            1=>{
                let a=self.id(ordinal)?;let b=self.id(ordinal)?;
                if a>b{return Err(bad());}Ok(Operator::Join(a,b))
            },
            2=>Ok(Operator::Project(self.id(ordinal)?,self.scope()?)),
            3=>{
                let var=self.u32()?;
                let count=self.count(MAX_INPUTS)?;
                if count==0{return Err(bad());}
                let ids=(0..count).map(|_|self.id(ordinal)).collect::<Result<Vec<_>>>()?;
                if ids.windows(2).any(|p|p[0]>p[1]){return Err(bad());}
                Ok(Operator::Bucket(ids,var))
            },
            _=>Err(bad()),
        }
    }
    fn factor(&mut self,resident:&mut usize)->Result<Value>{
        let scope=self.scope()?;
        let n=self.count(MAX_ROWS)?;
        let size=n.checked_mul(scope.len()+2).and_then(|v|v.checked_add(scope.len()+1)).ok_or_else(bad)?;
        *resident=resident.checked_add(size).ok_or(DependencyError::SizeLimit)?;
        if *resident>MAX_CELLS{return Err(DependencyError::SizeLimit);}
        let bytes=n.checked_mul(scope.len()*8+16).ok_or_else(bad)?;
        if bytes>self.bytes.len()-self.pos{return Err(bad());}
        let mut rows=BTreeMap::new();
        for _ in 0..n{
            let key=(0..scope.len()).map(|_|self.u64()).collect::<Result<Vec<_>>>()?;
            let weight=self.u128()?;
            if weight==0||rows.last_key_value().is_some_and(|(k,_)|k>=&key){return Err(bad());}
            rows.insert(key,weight);
        }
        Ok(Factor{scope,rows})
    }
}
/// Validate the exact output schema without executing the operator.
fn expected_scope(op:&Operator,values:&[Arc<Value>])->Result<Option<Vec<Var>>>{
    let scope=|id:NodeId|->Result<&[Var]>{values.get(id.0).map(|v|v.scope()).ok_or_else(bad)};
    let result=match op{
        Operator::Source=>return Ok(None),
        Operator::Join(a,b)=>scope(*a)?.iter().chain(scope(*b)?).copied().collect::<BTreeSet<_>>().into_iter().collect(),
        Operator::Project(a,out)=>{
            let s=scope(*a)?;
            if out.iter().any(|v|s.binary_search(v).is_err()){return Err(bad());}
            out.clone()
        },
        Operator::Bucket(ids,var)=>{
            let mut out=BTreeSet::new();
            for id in ids{
                let s=scope(*id)?;
                if s.binary_search(var).is_err(){return Err(bad());}
                out.extend(s.iter().copied().filter(|v|v!=var));
            }
            out.into_iter().collect()
        }
    };
    Ok(Some(result))
}
fn read_file(path:&Path)->Result<Vec<u8>>{
    let file=File::open(path).map_err(io)?;
    let limit=(HEADER+MAX_PAYLOAD+1) as u64;
    let mut bytes=Vec::new();
    file.take(limit).read_to_end(&mut bytes).map_err(io)?;
    if bytes.len()>HEADER+MAX_PAYLOAD{return Err(DependencyError::SizeLimit);}
    Ok(bytes)
}
pub(super) fn encode_operator(out:&mut Vec<u8>,op:&Operator)->Result<()>{
            match op{
                Operator::Source=>out.push(0),
                Operator::Join(a,b)=>{out.push(1);put32(out,a.0)?;put32(out,b.0)?;},
                Operator::Project(a,scope)=>{out.push(2);put32(out,a.0)?;put_scope(out,scope)?;},
                Operator::Bucket(ids,var)=>{
                    out.push(3);out.extend_from_slice(&var.to_le_bytes());put32(out,ids.len())?;
                    for id in ids{put32(out,id.0)?;}
                },
            }
    Ok(())
}
pub(super) fn encode_factor(out:&mut Vec<u8>,value:&Value)->Result<()>{
            cells(value)?;
            put_scope(out,value.scope())?;
            put32(out,value.rows().len())?;
            for (row,w) in value.rows(){
                for &k in row{put64(out,k);}
                out.extend_from_slice(&w.to_le_bytes());
            }
    Ok(())
}
/// Canonical standalone factor payload using the same scope/weight codec
/// as the existing mathematical checkpoint. No independent storage engine.
pub fn encode_factor_payload(value:&Value)->Result<Vec<u8>>{
    let mut bytes=b"RDFACT01".to_vec();
    encode_factor(&mut bytes,value)?;
    if bytes.len()>MAX_PAYLOAD{return Err(DependencyError::SizeLimit);}
    Ok(bytes)
}
pub fn decode_factor_payload(bytes:&[u8])->Result<Value>{
    if bytes.len()>MAX_PAYLOAD||bytes.get(..8)!=Some(b"RDFACT01".as_slice()){return Err(bad());}
    let mut reader=Reader{bytes,pos:8};
    let mut resident=0usize;
    let value=reader.factor(&mut resident)?;
    if reader.pos!=bytes.len(){return Err(bad());}
    Ok(value)
}
impl DependencyGraph{
    /// Encode a single immutable version. Canonical little-endian data
    /// includes all node values, not the thread-local optimization caches.
    pub fn checkpoint_bytes(&self)->Result<Vec<u8>>{
        let mut payload=Vec::new();
        put64(&mut payload,self.version);put32(&mut payload,self.node_count())?;
        for (op,value) in self.plan.operators.iter().zip(&self.values){
            encode_operator(&mut payload,op)?;
            encode_factor(&mut payload,value)?;
            if payload.len()>MAX_PAYLOAD{return Err(DependencyError::SizeLimit);}
        }
        let mut bytes=Vec::with_capacity(HEADER+payload.len());
        bytes.extend_from_slice(MAGIC);put64(&mut bytes,payload.len() as u64);
        put64(&mut bytes,checksum(&payload));bytes.extend_from_slice(&payload);
        Ok(bytes)
    }
    /// Fast restore of a checkpoint from a trusted producer. Checks
    /// encoding, bounds, checksum, topological order, schemas and
    /// canonical weights. Does not prove numerical correctness of
    /// derived values. Never use as authentication for external input.
    pub fn restore_trusted(bytes:&[u8])->Result<Self>{
        if bytes.len()<HEADER||bytes.len()>HEADER+MAX_PAYLOAD{return Err(bad());}
        let mut r=Reader{bytes,pos:0};
        if r.take(8)?!=MAGIC{return Err(bad());}
        let len=usize::try_from(r.u64()?).map_err(|_|bad())?;
        let digest=r.u64()?;
        if len!=bytes.len()-HEADER{return Err(bad());}
        let payload=r.take(len)?;
        if checksum(payload)!=digest{return Err(bad());}
        let mut r=Reader{bytes:payload,pos:0};
        let version=r.u64()?;let n=r.count(MAX_NODES)?;
        let mut plan=Plan{operators:Vec::with_capacity(n),dependents:vec![Vec::new();n]};
        let mut values=Vec::<Arc<Value>>::with_capacity(n);
        let mut unique=BTreeSet::new();let mut resident=0usize;
        for i in 0..n{
            let op=r.operator(i)?;
            if !matches!(op,Operator::Source)&&!unique.insert(op.clone()){return Err(bad());}
            let value=r.factor(&mut resident)?;
            if let Some(scope)=expected_scope(&op,&values)?{
                if scope!=value.scope(){return Err(bad());}
            }
            for dep in op.dependencies().into_iter().collect::<BTreeSet<_>>(){
                plan.dependents[dep.0].push(NodeId(i));
            }
            plan.operators.push(op);values.push(Arc::new(value));
        }
        if r.pos!=payload.len(){return Err(bad());}
        Ok(Self{plan:Arc::new(plan),values,resident_cells:resident,version})
    }
    /// Restore and independently evaluate every derived node using
    /// the native exact operator kernel, under the supplied work proxy.
    /// This checks consistency with stored sources, not their origin.
    pub fn restore_verified(bytes:&[u8],max_work:usize)->Result<Self>{
        let graph=Self::restore_trusted(bytes)?;
        let mut left=max_work;
        charge(&mut left,graph.node_count())?;
        for (i,op) in graph.plan.operators.iter().enumerate(){
            charge(&mut left,cells(&graph.values[i])?)?;
            if matches!(op,Operator::Source){continue;}
            if execute(op,&graph.values[..i],&mut left)?!=*graph.values[i]{return Err(bad());}
        }
        Ok(graph)
    }
    /// Write a complete same-directory temporary file, synchronize its
    /// contents, then rename it into place. On Unix synchronize the
    /// directory too. A directory-sync failure after rename can mean
    /// the new checkpoint is visible but its crash durability is unknown.
    pub fn save_checkpoint(&self,path:impl AsRef<Path>)->Result<()>{
        write_atomic(path.as_ref(),&self.checkpoint_bytes()?)
    }
    pub fn load_checkpoint_trusted(path:impl AsRef<Path>)->Result<Self>{
        Self::restore_trusted(&read_file(path.as_ref())?)
    }
    pub fn load_checkpoint_verified(path:impl AsRef<Path>,max_work:usize)->Result<Self>{
        Self::restore_verified(&read_file(path.as_ref())?,max_work)
    }
}
/// Same-directory synchronized file replacement.
pub(super) fn write_atomic(path:&Path,bytes:&[u8])->Result<()>{
        let parent=path.parent().filter(|p|!p.as_os_str().is_empty()).unwrap_or_else(||Path::new("."));
        let name=path.file_name().ok_or_else(bad)?;
        let (temp,mut file)=loop{
            let id=TEMP_ID.fetch_add(1,Ordering::Relaxed);
            let mut temp_name=name.to_os_string();
            temp_name.push(format!(".rdtmp.{}.{}",std::process::id(),id));
            let temp=parent.join(temp_name);
            match OpenOptions::new().write(true).create_new(true).open(&temp){
                Ok(f)=>break (temp,f),
                Err(e) if e.kind()==std::io::ErrorKind::AlreadyExists=>continue,
                Err(e)=>return Err(io(e)),
            }
        };
        let result=(||->Result<()>{
            file.write_all(bytes).map_err(io)?;
            file.sync_all().map_err(io)?;
            drop(file);
            fs::rename(&temp,path).map_err(io)?;
            #[cfg(unix)]
            File::open(parent).and_then(|d|d.sync_all()).map_err(io)?;
            Ok(())
        })();
        if result.is_err(){let _=fs::remove_file(&temp);}
        result
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::DependencyBuilder;
    fn graph()->(DependencyGraph,NodeId,NodeId){
        let mut b=DependencyBuilder::new(1_000_000);
        let a=b.source(Factor::new(vec![1,2],[(vec![0,7],2u128),(vec![0,8],3)]).unwrap()).unwrap();
        let c=b.source(Factor::new(vec![2,3],[(vec![7,9],4u128),(vec![8,9],6)]).unwrap()).unwrap();
        let j=b.join(a,c).unwrap();
        let p=b.project(j,&[1,3]).unwrap();
        let root=b.contract(&[p,p],3).unwrap();
        let g=b.finish();
        let (g,_)=g.apply(vec![(a,Factor::new(vec![1,2],[(vec![0,7],5u128)]).unwrap())],1_000_000).unwrap();
        (g,a,root)
    }
    #[test]
    fn exact_roundtrip_restart_and_stable_ids(){
        let (g,a,root)=graph();
        let bytes=g.checkpoint_bytes().unwrap();
        let r=DependencyGraph::restore_verified(&bytes,1_000_000).unwrap();
        assert_eq!(r.checkpoint_bytes().unwrap(),bytes);
        assert_eq!(r.version(),1);
        assert_eq!(r.node_id(root.index()),Some(root));
        for i in 0..r.node_count(){
            let id=r.node_id(i).unwrap();
            assert_eq!(r.value(id).unwrap(),g.value(id).unwrap());
            assert_eq!(r.dependencies(id).unwrap(),g.dependencies(id).unwrap());
            assert_eq!(r.dependents(id).unwrap(),g.dependents(id).unwrap());
        }
        let change=Factor::new(vec![1,2],[(vec![0,8],7u128)]).unwrap();
        let (n,s)=r.apply(vec![(a,change.clone())],1_000_000).unwrap();
        let (expected,t)=g.apply(vec![(a,change)],1_000_000).unwrap();
        assert_eq!(n.value(root).unwrap(),expected.value(root).unwrap());
        assert_eq!(s,t);assert_eq!(n.version(),2);
    }
    #[test]
    fn corruption_truncation_and_forged_result_are_rejected(){
        let (g,_,_)=graph();
        let bytes=g.checkpoint_bytes().unwrap();
        for cut in 0..bytes.len(){assert!(DependencyGraph::restore_trusted(&bytes[..cut]).is_err());}
        let mut wrong=bytes.clone();let last=wrong.len()-1;wrong[last]^=1;
        assert!(DependencyGraph::restore_trusted(&wrong).is_err());
        let mut wrong=bytes.clone();let last=wrong.len()-16;wrong[last]^=1;
        let digest=checksum(&wrong[HEADER..]);
        wrong[16..24].copy_from_slice(&digest.to_le_bytes());
        assert!(DependencyGraph::restore_trusted(&wrong).is_ok());
        assert!(matches!(DependencyGraph::restore_verified(&wrong,1_000_000),Err(DependencyError::InvalidCheckpoint)));
        assert!(matches!(DependencyGraph::restore_verified(&bytes,0),Err(DependencyError::WorkLimit)));
    }
    #[test]
    fn filesystem_checkpoint_and_full_width_weights(){
        let mut b=DependencyBuilder::new(100);
        let a=b.source(Value::scalar(u128::MAX)).unwrap();let g=b.finish();
        let dir=std::env::temp_dir().join(format!("rd-checkpoint-{}-{}",std::process::id(),TEMP_ID.fetch_add(1,Ordering::Relaxed)));
        fs::create_dir(&dir).unwrap();
        let path=dir.join("graph.rdmath");
        g.save_checkpoint(&path).unwrap();
        let r=DependencyGraph::load_checkpoint_verified(&path,100).unwrap();
        assert_eq!(r.value(a).unwrap(),&Value::scalar(u128::MAX));
        let (r,_)=r.apply(vec![(a,Value::scalar(7))],100).unwrap();
        r.save_checkpoint(&path).unwrap();
        assert_eq!(DependencyGraph::load_checkpoint_trusted(&path).unwrap().value(a).unwrap(),&Value::scalar(7));
        fs::remove_dir_all(dir).unwrap();
    }
}
