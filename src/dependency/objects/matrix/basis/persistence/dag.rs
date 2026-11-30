//! Immutable, compressed-only tensor dependency snapshots.
//! Topological composition nodes share Arc values across revisions.
//! The complete plan and block references are published in one named
//! manifest. Separate from the natural factor WAL transaction domain.
use super::{AlgebraicTensor,Manifest,TensorObjectStats,valid,verify_budget,store_axis,restore,
    encode_manifest,decode_manifest,namespace,name_ok,MAX_MANIFEST};
use super::super::composition::{evolve_core,TensorCore,CoreEvolution};
use crate::dependency::{charge,DependencyError,Result,MAX_CELLS};
use crate::dependency::objects::{ObjectStorageStats,read_bounded,sync_dir,bad,io};
use crate::dependency::checkpoint::{checksum,put32,put64,Reader,write_atomic};
use crate::Var;
use std::collections::{BTreeMap,BTreeSet};
use std::sync::Arc;
use std::fs;
use std::path::{Path,PathBuf};
mod wal;
pub use wal::TensorWal;
mod store;
pub use store::{TensorStore,TensorReader,TensorCompactionReport};

const MAX_NODES:usize=256;
const MAX_DAG_BYTES:usize=4*1024*1024;
const LEGACY_MAGIC:&[u8;8]=b"RDTDAG01";
const MAGIC:&[u8;8]=b"RDTDAG02";
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
pub struct TensorNodeId(usize);
impl TensorNodeId{pub fn index(self)->usize{self.0}}
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
enum Op{Source,Compose(TensorNodeId,TensorNodeId,Var)}
#[derive(Clone,Debug)]
struct Plan{ops:Vec<Op>,dependents:Vec<Vec<TensorNodeId>>}
#[derive(Clone,Debug)]
pub struct TensorDependencyGraph{
    plan:Arc<Plan>,
    values:Vec<Arc<AlgebraicTensor>>,
    cores:Vec<Option<Arc<TensorCore>>>,
    version:u64,
    resident:usize,
}
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct TensorDependencyStats{
    pub changed_sources:usize,
    pub recomputed_nodes:usize,
    pub unchanged_results:usize,
    pub shared_values:usize,
    pub incremental_cores:usize,
    pub full_cores:usize,
    pub unchanged_core_keys:usize,
    pub changed_core_keys:usize,
    pub core_products:usize,
    pub work_units:usize,
}
pub struct TensorDependencyBuilder{
    plan:Plan,
    values:Vec<Arc<AlgebraicTensor>>,
    cores:Vec<Option<Arc<TensorCore>>>,
    intern:BTreeMap<Op,TensorNodeId>,
    remaining:usize,
    resident:usize,
}
fn cells(t:&AlgebraicTensor)->Result<usize>{
    t.coefficient_cells().checked_add(t.axes().iter().map(|a|a.len()).sum::<usize>())
        .ok_or(DependencyError::SizeLimit)
}
fn get(values:&[Arc<AlgebraicTensor>],id:TensorNodeId)->Result<&AlgebraicTensor>{
    values.get(id.0).map(Arc::as_ref).ok_or(DependencyError::UnknownTensorNode(id.0))
}
fn output_scope(a:&AlgebraicTensor,b:&AlgebraicTensor,k:Var)->Result<[Var;2]>{
    let i=a.scope().binary_search(&k).map_err(|_|DependencyError::InvalidScope)?;
    let j=b.scope().binary_search(&k).map_err(|_|DependencyError::InvalidScope)?;
    let x=a.scope()[1-i];let y=b.scope()[1-j];
    if x==y{return Err(DependencyError::InvalidScope);}
    Ok([x.min(y),x.max(y)])
}
fn evaluate(op:Op,values:&[Arc<AlgebraicTensor>],previous:Option<(&[Arc<AlgebraicTensor>],&TensorCore)>,left:&mut usize)
    ->Result<(AlgebraicTensor,TensorCore,CoreEvolution)>{
    let Op::Compose(a,b,k)=op else{return Err(bad());};
    let previous=match previous{
        Some((old,h))=>Some((get(old,a)?,get(old,b)?,h)),
        None=>None,
    };
    evolve_core(get(values,a)?,get(values,b)?,k,previous,left)
}
fn append(plan:&mut Plan,op:Op){
    let id=TensorNodeId(plan.ops.len());
    if let Op::Compose(a,b,_)=op{
        plan.dependents[a.0].push(id);
        if a!=b{plan.dependents[b.0].push(id);}
    }
    plan.ops.push(op);plan.dependents.push(Vec::new());
}
impl TensorDependencyBuilder{
    pub fn new(max_work:usize)->Self{
        Self{plan:Plan{ops:Vec::new(),dependents:Vec::new()},values:Vec::new(),cores:Vec::new(),
            intern:BTreeMap::new(),remaining:max_work,resident:0}
    }
    fn add(&mut self,op:Op,t:AlgebraicTensor,core:Option<TensorCore>)->Result<TensorNodeId>{
        if self.values.len()>=MAX_NODES{return Err(DependencyError::SizeLimit);}
        valid(&t)?;
        let n=cells(&t)?;charge(&mut self.remaining,n)?;
        let resident=self.resident.checked_add(n).ok_or(DependencyError::SizeLimit)?;
        if resident>MAX_CELLS{return Err(DependencyError::SizeLimit);}
        let id=TensorNodeId(self.values.len());
        append(&mut self.plan,op);self.values.push(Arc::new(t));self.cores.push(core.map(Arc::new));self.resident=resident;
        if op!=Op::Source{self.intern.insert(op,id);}
        Ok(id)
    }
    /// Input must originate from a certified tensor or trusted restore.
    pub fn source(&mut self,t:AlgebraicTensor)->Result<TensorNodeId>{self.add(Op::Source,t,None)}
    pub fn compose(&mut self,a:TensorNodeId,b:TensorNodeId,k:Var)->Result<TensorNodeId>{
        get(&self.values,a)?;get(&self.values,b)?;
        let op=Op::Compose(a.min(b),a.max(b),k);
        if let Some(&id)=self.intern.get(&op){return Ok(id);}
        let (t,h,_)=evaluate(op,&self.values,None,&mut self.remaining)?;
        self.add(op,t,Some(h))
    }
    pub fn finish(self)->TensorDependencyGraph{
        TensorDependencyGraph{plan:Arc::new(self.plan),values:self.values,cores:self.cores,version:0,resident:self.resident}
    }
}
impl TensorDependencyGraph{
    pub fn version(&self)->u64{self.version}
    pub fn node_count(&self)->usize{self.values.len()}
    /// Number of derived nodes with an available predecessor core.
    pub fn cached_core_count(&self)->usize{self.cores.iter().filter(|h|h.is_some()).count()}
    pub fn node_id(&self,i:usize)->Option<TensorNodeId>{(i<self.node_count()).then_some(TensorNodeId(i))}
    pub fn value(&self,id:TensorNodeId)->Result<&AlgebraicTensor>{get(&self.values,id)}
    pub fn shared_value(&self,id:TensorNodeId)->Result<Arc<AlgebraicTensor>>{
        self.values.get(id.0).cloned().ok_or(DependencyError::UnknownTensorNode(id.0))
    }
    pub fn dependencies(&self,id:TensorNodeId)->Result<Vec<TensorNodeId>>{
        match self.plan.ops.get(id.0).ok_or(DependencyError::UnknownTensorNode(id.0))?{
            Op::Source=>Ok(Vec::new()),Op::Compose(a,b,_)=>Ok(vec![*a,*b]),
        }
    }
    /// Exact representation equality cuts off propagation. Equality
    /// between different bases is not assumed. Failure returns no new
    /// revision; the original snapshot and its shared values survive.
    pub fn apply(&self,edits:Vec<(TensorNodeId,AlgebraicTensor)>,max_work:usize)->Result<(Self,TensorDependencyStats)>{
        if edits.len()>MAX_NODES{return Err(DependencyError::SizeLimit);}
        let mut left=max_work;charge(&mut left,self.node_count())?;
        let mut values=self.values.clone();let mut cores=self.cores.clone();let mut resident=self.resident;
        let mut seen=BTreeSet::new();let mut pending=BTreeSet::new();
        let mut stats=TensorDependencyStats::default();
        for (id,t) in edits{
            let old=get(&values,id)?;
            if self.plan.ops[id.0]!=Op::Source{return Err(DependencyError::NotTensorSource(id.0));}
            if !seen.insert(id){return Err(DependencyError::DuplicateTensorEdit(id.0));}
            if old.scope()!=t.scope(){return Err(DependencyError::InvalidScope);}
            valid(&t)?;
            let n=cells(&t)?;let old_n=cells(old)?;
            charge(&mut left,n.checked_add(old_n).ok_or(DependencyError::WorkLimit)?)?;
            if old==&t{continue;}
            resident=resident.checked_sub(old_n).and_then(|r|r.checked_add(n)).ok_or(DependencyError::SizeLimit)?;
            if resident>MAX_CELLS{return Err(DependencyError::SizeLimit);}
            values[id.0]=Arc::new(t);stats.changed_sources+=1;
            pending.extend(self.plan.dependents[id.0].iter().copied());
        }
        while let Some(id)=pending.pop_first(){
            let previous=self.cores[id.0].as_deref().map(|h|(self.values.as_slice(),h));
            let (t,h,evolution)=evaluate(self.plan.ops[id.0],&values,previous,&mut left)?;
            // Even when the result representation is unchanged, its
            // core must be rebound to the new input snapshot.
            cores[id.0]=Some(Arc::new(h));
            if evolution.incremental{stats.incremental_cores+=1;}else{stats.full_cores+=1;}
            stats.unchanged_core_keys+=evolution.unchanged_keys;
            stats.changed_core_keys+=evolution.changed_keys;
            stats.core_products+=evolution.products;
            let old=get(&values,id)?;
            let n=cells(&t)?;let old_n=cells(old)?;
            charge(&mut left,n.checked_add(old_n).ok_or(DependencyError::WorkLimit)?)?;
            stats.recomputed_nodes+=1;
            if old==&t{stats.unchanged_results+=1;continue;}
            resident=resident.checked_sub(old_n).and_then(|r|r.checked_add(n)).ok_or(DependencyError::SizeLimit)?;
            if resident>MAX_CELLS{return Err(DependencyError::SizeLimit);}
            values[id.0]=Arc::new(t);
            pending.extend(self.plan.dependents[id.0].iter().copied());
        }
        stats.shared_values=self.values.iter().zip(&values).filter(|(a,b)|Arc::ptr_eq(a,b)).count();
        stats.work_units=max_work-left;
        let version=if stats.changed_sources==0{self.version}else{self.version.checked_add(1).ok_or(DependencyError::SizeLimit)?};
        Ok((Self{plan:self.plan.clone(),values,cores,version,resident},stats))
    }
}
fn path(root:&Path,name:&str)->Result<PathBuf>{
    if !name_ok(name){return Err(DependencyError::InvalidTensorName);}
    Ok(root.join(format!("{name}.rdtdag")))
}
type Entry=(Op,Manifest,Option<TensorCore>);
fn decode(bytes:&[u8])->Result<(u64,Vec<Entry>)>{
    if bytes.len()<24||bytes.len()>MAX_DAG_BYTES{return Err(bad());}
    let mut r=Reader{bytes,pos:0};
    let magic=r.take(8)?;
    if magic!=MAGIC&&magic!=LEGACY_MAGIC{return Err(bad());}
    let with_cores=magic==MAGIC;
    let len=usize::try_from(r.u64()?).map_err(|_|bad())?;let hash=r.u64()?;
    if len!=bytes.len()-24{return Err(bad());}
    let payload=r.take(len)?;
    if checksum(payload)!=hash{return Err(bad());}
    let mut r=Reader{bytes:payload,pos:0};
    let version=r.u64()?;let n=r.count(MAX_NODES)?;
    let mut entries:Vec<Entry>=Vec::with_capacity(n);
    let mut unique=BTreeSet::new();let mut resident=0usize;
    for i in 0..n{
        let op=match r.take(1)?[0]{
            0=>Op::Source,
            1=>{
                let a=TensorNodeId(r.count(MAX_NODES)?);let b=TensorNodeId(r.count(MAX_NODES)?);
                if a.0>=i||b.0>=i||a>b{return Err(bad());}
                let k=u32::from_le_bytes(r.take(4)?.try_into().map_err(|_|bad())?);
                let op=Op::Compose(a,b,k);
                if !unique.insert(op){return Err(bad());}op
            },
            _=>return Err(bad()),
        };
        let len=r.count(MAX_MANIFEST)?;let m=decode_manifest(r.take(len)?)?;
        resident=resident.checked_add((m.axes[0].n+m.axes[1].n)*(m.rank+1)).ok_or(DependencyError::SizeLimit)?;
        if resident>MAX_CELLS{return Err(DependencyError::SizeLimit);}
        if let Op::Compose(a,b,k)=op{
            let x=entries[a.0].1.scope;let y=entries[b.0].1.scope;
            let ia=x.binary_search(&k).map_err(|_|bad())?;let ib=y.binary_search(&k).map_err(|_|bad())?;
            let u=x[1-ia];let v=y[1-ib];
            if u==v||m.scope!=[u.min(v),u.max(v)]{return Err(bad());}
        }
        let cached=if with_cores{
            match r.take(1)?[0]{
                0=>None,
                1=>{
                    let Op::Compose(a,b,_)=op else{return Err(bad());};
                    let ra=r.count(3)?;let rb=r.count(3)?;
                    if ra==0||rb==0||ra!=entries[a.0].1.rank||rb!=entries[b.0].1.rank||
                        m.rank!=ra.min(rb){return Err(bad());}
                    let mut values=Vec::with_capacity(ra*rb);
                    for _ in 0..ra*rb{
                        values.push(i128::from_le_bytes(r.take(16)?.try_into().map_err(|_|bad())?));
                    }
                    Some(TensorCore::from_coefficients(ra,rb,values)?)
                },
                _=>return Err(bad()),
            }
        }else{None};
        entries.push((op,m,cached));
    }
    if r.pos!=payload.len(){return Err(bad());}
    Ok((version,entries))
}
pub(super) fn manifest_roots(path:&Path)->Result<Vec<Manifest>>{
    Ok(decode(&read_bounded(path,MAX_DAG_BYTES)?)?.1.into_iter().map(|(_,m,_)|m).collect())
}
pub(in crate::dependency) fn save(root:&Path,name:&str,g:&TensorDependencyGraph)->Result<TensorObjectStats>{
    if !name_ok(name){return Err(DependencyError::InvalidTensorName);}
    let dir=namespace(root,true)?.ok_or_else(bad)?;
    let target=path(&dir,name)?;
    match fs::symlink_metadata(&target){
        Ok(_)=>return Err(DependencyError::TensorAlreadyExists),
        Err(e) if e.kind()==std::io::ErrorKind::NotFound=>{},
        Err(e)=>return Err(io(e)),
    }
    let mut payload=Vec::new();put64(&mut payload,g.version);put32(&mut payload,g.node_count())?;
    let mut stats=ObjectStorageStats::default();let mut logical=0usize;let mut coeff=0usize;
    for (i,(&op,t)) in g.plan.ops.iter().zip(&g.values).enumerate(){
        match op{
            Op::Source=>payload.push(0),
            Op::Compose(a,b,k)=>{payload.push(1);put32(&mut payload,a.0)?;put32(&mut payload,b.0)?;payload.extend_from_slice(&k.to_le_bytes());},
        }
        let axes=[store_axis(&dir,&t.keys[0],&t.left,t.rank,&mut stats)?,
                  store_axis(&dir,&t.keys[1],&t.right,t.rank,&mut stats)?];
        let bytes=encode_manifest(&Manifest{scope:t.scope,rank:t.rank,axes})?;
        put32(&mut payload,bytes.len())?;payload.extend_from_slice(&bytes);
        if let Some(h)=g.cores[i].as_deref(){
            let Op::Compose(a,b,k)=op else{return Err(bad());};
            if !h.matches_result(g.value(a)?,g.value(b)?,k,t)?{return Err(bad());}
            let (ra,rb)=h.widths();
            payload.push(1);put32(&mut payload,ra)?;put32(&mut payload,rb)?;
            for v in h.coefficients(){payload.extend_from_slice(&v.to_le_bytes());}
        }else{payload.push(0);}
        if payload.len()+24>MAX_DAG_BYTES{return Err(DependencyError::SizeLimit);}
        logical=logical.checked_add(t.logical_cells()).ok_or(DependencyError::SizeLimit)?;
        coeff=coeff.checked_add(t.coefficient_cells()).ok_or(DependencyError::SizeLimit)?;
    }
    let mut bytes=Vec::new();bytes.extend_from_slice(MAGIC);put64(&mut bytes,payload.len() as u64);
    put64(&mut bytes,checksum(&payload));bytes.extend_from_slice(&payload);
    // Make reused block directory entries durable before publishing
    // the new graph root (including retry after a prior sync failure).
    sync_dir(&dir.join(crate::dependency::objects::DIRECTORY))?;
    sync_dir(root)?;
    write_atomic(&target,&bytes)?;
    Ok(TensorObjectStats{created:stats.created,reused:stats.reused,object_bytes_written:stats.object_bytes_written,
        manifest_bytes:bytes.len(),logical_cells:logical,coefficient_cells:coeff})
}
pub(in crate::dependency) fn load(root:&Path,name:&str,work:Option<usize>)->Result<TensorDependencyGraph>{
    if !name_ok(name){return Err(DependencyError::InvalidTensorName);}
    let dir=namespace(root,false)?.ok_or(DependencyError::Io(std::io::ErrorKind::NotFound))?;
    let (version,entries)=decode(&read_bounded(&path(&dir,name)?,MAX_DAG_BYTES)?)?;
    let mut plan=Plan{ops:Vec::new(),dependents:Vec::new()};let mut values=Vec::new();let mut cores=Vec::new();let mut resident=0usize;
    let mut work=work;
    for (op,m,stored_core) in entries{
        let t=restore(&dir,&m)?;
        let n=cells(&t)?;
        resident=resident.checked_add(n).ok_or(DependencyError::SizeLimit)?;
        if resident>MAX_CELLS{return Err(DependencyError::SizeLimit);}
        if let Op::Compose(a,b,k)=op{
            let x=get(&values,a)?;let y=get(&values,b)?;
            if output_scope(x,y,k)?!=*t.scope(){return Err(bad());}
            if let Some(h)=stored_core.as_ref(){
                if let Some(left)=work.as_mut(){
                    // Charge the coefficient fold as well as independent
                    // recomputation below.
                    charge(left,(x.coefficient_cells()+y.coefficient_cells()+n)*8)?;
                }
                if !h.matches_result(x,y,k,&t)?{return Err(bad());}
            }
        }
        let cached=if let Some(left)=work.as_mut(){
            charge(left,n)?;
            if op==Op::Source{verify_budget(&t,left)?;None}
            else{
                let (computed,h,_)=evaluate(op,&values,None,left)?;
                if computed!=t||stored_core.as_ref().is_some_and(|s|s!=&h){return Err(bad());}
                Some(Arc::new(h))
            }
        }else{
            // Trusted local checkpoint: manifest integrity and the
            // structural fold are checked, not the inner sum itself.
            stored_core.map(Arc::new)
        };
        append(&mut plan,op);values.push(Arc::new(t));cores.push(cached);
    }
    Ok(TensorDependencyGraph{plan:Arc::new(plan),values,cores,version,resident})
}
pub(in crate::dependency) fn remove(root:&Path,name:&str)->Result<()>{
    let dir=namespace(root,false)?.ok_or(DependencyError::Io(std::io::ErrorKind::NotFound))?;
    let p=path(&dir,name)?;
    if !fs::symlink_metadata(&p).map_err(io)?.file_type().is_file(){return Err(bad());}
    fs::remove_file(p).map_err(io)?;sync_dir(&dir)
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::{DependencyBuilder,MathematicalStore,Value};
    fn t(x:Var,y:Var,scale:i128)->AlgebraicTensor{
        let keys=(0..16u64).collect::<Vec<_>>();
        AlgebraicTensor{scope:[x,y],keys:[keys.clone(),keys],
            left:vec![vec![scale];16],right:vec![vec![1];16],rank:1}
    }
    #[test]
    fn incremental_chain_immutable_snapshots_and_gc(){
        let mut b=TensorDependencyBuilder::new(1_000_000);
        let x=b.source(t(1,2,2)).unwrap();let y=b.source(t(2,3,3)).unwrap();
        let z=b.source(t(3,4,4)).unwrap();let unrelated=b.source(t(8,9,7)).unwrap();
        let xy=b.compose(x,y,2).unwrap();assert_eq!(b.compose(y,x,2).unwrap(),xy);
        let xyz=b.compose(xy,z,3).unwrap();let g=b.finish();
        let (h,s)=g.apply(vec![(x,t(1,2,5))],1_000_000).unwrap();
        assert_eq!(s.changed_sources,1);assert_eq!(s.recomputed_nodes,2);assert_eq!(s.shared_values,3);
        assert!(Arc::ptr_eq(&g.shared_value(unrelated).unwrap(),&h.shared_value(unrelated).unwrap()));
        assert_eq!(g.value(xyz).unwrap().weight(0,0).unwrap(),2*3*4*16*16);
        assert_eq!(h.value(xyz).unwrap().weight(0,0).unwrap(),5*3*4*16*16);
        assert_eq!(g.version(),0);assert_eq!(h.version(),1);
        assert!(g.apply(vec![(xy,t(1,3,8))],1_000_000).is_err());
        assert!(g.apply(vec![(x,t(1,2,9))],1).is_err());
        let root=std::env::temp_dir().join(format!("rd-tensor-dag-{}-{:?}",std::process::id(),std::thread::current().id()));
        fs::create_dir(&root).unwrap();
        let mut b=DependencyBuilder::new(1000);b.source(Value::scalar(1)).unwrap();
        let mut store=MathematicalStore::create(&root,b.finish(),4096).unwrap();
        let s0=store.save_tensor_graph("g0",&g).unwrap();assert!(s0.created>0);
        let s1=store.save_tensor_graph("g1",&h).unwrap();assert!(s1.reused>0);
        assert_eq!(store.collect_tensor_objects().unwrap().removed,0);
        store.remove_tensor_graph("g0").unwrap();store.collect_tensor_objects().unwrap();
        drop(store);
        let (store,_)=MathematicalStore::open(&root,4096).unwrap();
        let restored=store.load_tensor_graph_verified("g1",1_000_000).unwrap();
        assert_eq!(restored.version(),1);assert_eq!(restored.value(xyz).unwrap(),h.value(xyz).unwrap());
        drop(store);fs::remove_dir_all(root).unwrap();
    }
    #[test]
    fn local_core_delta_and_rebound_unchanged_result(){
        let mut b=TensorDependencyBuilder::new(1_000_000);
        let x=b.source(t(1,2,2)).unwrap();let y=b.source(t(2,3,3)).unwrap();
        let z=b.compose(x,y,2).unwrap();let g=b.finish();
        let mut edit=t(1,2,2);edit.right[3][0]=2;
        let (h,s)=g.apply(vec![(x,edit.clone())],1_000_000).unwrap();
        assert_eq!(s.incremental_cores,1);assert_eq!(s.core_products,2);
        assert_eq!(s.unchanged_core_keys,15);assert_eq!(s.changed_core_keys,1);
        assert_eq!(h.value(z).unwrap().weight(0,0).unwrap(),102);
        edit.right[3][0]=1;edit.right[4][0]=2;
        let (j,s)=h.apply(vec![(x,edit.clone())],1_000_000).unwrap();
        assert_eq!(s.unchanged_results,1);assert_eq!(s.core_products,4);
        edit.right[4][0]=3;
        let (k,s)=j.apply(vec![(x,edit)],1_000_000).unwrap();
        assert_eq!(s.incremental_cores,1);assert_eq!(k.value(z).unwrap().weight(0,0).unwrap(),108);
        assert_eq!(g.value(z).unwrap().weight(0,0).unwrap(),96);
    }
    #[test]
    fn persisted_core_restart_and_legacy_codec(){
        let mut b=TensorDependencyBuilder::new(1_000_000);
        let x=b.source(t(1,2,2)).unwrap();let y=b.source(t(2,3,3)).unwrap();
        let z=b.compose(x,y,2).unwrap();let g=b.finish();
        let root=std::env::temp_dir().join(format!("rd-tensor-core-{}-{:?}",std::process::id(),std::thread::current().id()));
        fs::create_dir(&root).unwrap();
        save(&root,"warm",&g).unwrap();
        let restored=load(&root,"warm",None).unwrap();
        assert_eq!(restored.cached_core_count(),1);
        let mut edit=t(1,2,2);edit.right[3][0]=2;
        let (next,s)=restored.apply(vec![(x,edit.clone())],1_000_000).unwrap();
        assert_eq!(s.incremental_cores,1);assert_eq!(s.core_products,2);
        assert_eq!(next.value(z).unwrap().weight(0,0).unwrap(),102);
        assert_eq!(load(&root,"warm",Some(1_000_000)).unwrap().cached_core_count(),1);
        // Produce an actual old-format manifest with no core fields.
        let dir=namespace(&root,false).unwrap().unwrap();
        let bytes=fs::read(path(&dir,"warm").unwrap()).unwrap();
        let (version,entries)=decode(&bytes).unwrap();
        let mut payload=Vec::new();put64(&mut payload,version).unwrap();put32(&mut payload,entries.len()).unwrap();
        for (op,m,_) in entries{
            match op{
                Op::Source=>payload.push(0),
                Op::Compose(a,b,k)=>{payload.push(1);put32(&mut payload,a.0).unwrap();put32(&mut payload,b.0).unwrap();payload.extend_from_slice(&k.to_le_bytes());},
            }
            let m=encode_manifest(&m).unwrap();put32(&mut payload,m.len()).unwrap();payload.extend_from_slice(&m);
        }
        let mut legacy=LEGACY_MAGIC.to_vec();put64(&mut legacy,payload.len() as u64);
        put64(&mut legacy,checksum(&payload));legacy.extend_from_slice(&payload);
        fs::write(path(&dir,"legacy").unwrap(),legacy).unwrap();
        assert_eq!(load(&root,"legacy",None).unwrap().cached_core_count(),0);
        assert_eq!(load(&root,"legacy",Some(1_000_000)).unwrap().cached_core_count(),1);
        // Rechecksummed core tampering must fail the structural fold.
        let mut forged=bytes;let last=forged.len()-16;forged[last]^=1;
        let hash=checksum(&forged[24..]);forged[16..24].copy_from_slice(&hash.to_le_bytes());
        fs::write(path(&dir,"forged").unwrap(),forged).unwrap();
        assert!(load(&root,"forged",None).is_err());
        assert!(load(&root,"forged",Some(1_000_000)).is_err());
        fs::remove_dir_all(root).unwrap();
    }
    #[test]
    fn zero_change_and_compression_failure_are_atomic(){
        let mut b=TensorDependencyBuilder::new(100000);
        let x=b.source(t(1,2,2)).unwrap();let y=b.source(t(2,3,3)).unwrap();
        let z=b.compose(x,y,2).unwrap();let g=b.finish();
        let (h,s)=g.apply(vec![(x,t(1,2,2))],100000).unwrap();
        assert_eq!(h.version(),0);assert_eq!(s.recomputed_nodes,0);assert_eq!(s.shared_values,3);
        let mut disjoint=t(1,2,2);disjoint.keys[1]=(100..116).collect();
        assert!(matches!(g.apply(vec![(x,disjoint)],100000),Err(DependencyError::TensorCompressionUnavailable)));
        assert_eq!(g.value(z).unwrap().weight(0,0).unwrap(),96);
    }
}
