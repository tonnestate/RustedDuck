//! Direct scalar equality JOIN on consecutive unary key runs.
//! Segment boundaries need not coincide. Intersections of up to eight
//! runs translate to local offsets and a length. Degree <=16 products
//! are contracted by exact Newton sums; unsupported cases use the
//! already validated base checkpoint, never a partial optimized result.
use super::{algebraic,inspect,read_object,refs,SegmentKind,ObjectId,Segment,bad};
use super::moments::{choose,term,valid_polynomial,check_header};
use crate::dependency::{DependencyError,NodeId,Result,Value,MAX_ROWS,MAX_INPUTS};
use std::path::Path;

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct CheckpointJoinContraction{
    pub version:u64,
    pub matched_keys:usize,
    /// None means the exact nonnegative contraction exceeds u128.
    pub sum:Option<u128>,
    pub polynomial_overlaps:usize,
    pub polynomial_keys:usize,
    pub scanned_pairs:usize,
    pub used_general_merge:bool,
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct CheckpointMultiwayContraction{
    pub version:u64,
    pub factors:usize,
    pub matched_keys:usize,
    /// None means the exact nonnegative contraction exceeds u128.
    pub sum:Option<u128>,
    pub polynomial_overlaps:usize,
    pub polynomial_keys:usize,
    /// Product samples used by successfully contracted intervals.
    /// Does not count failed attempts or coordinate validation.
    pub polynomial_samples:usize,
    pub scanned_keys:usize,
    pub used_general_merge:bool,
}
impl CheckpointMultiwayContraction{
    fn new(version:u64,factors:usize)->Self{
        Self{version,factors,matched_keys:0,sum:Some(0),polynomial_overlaps:0,polynomial_keys:0,
            polynomial_samples:0,scanned_keys:0,used_general_merge:false}
    }
    fn add(&mut self,n:usize,value:Option<u128>){
        self.matched_keys+=n;self.sum=self.sum.zip(value).and_then(|(a,b)|a.checked_add(b));
    }
    fn binary(self)->CheckpointJoinContraction{
        CheckpointJoinContraction{version:self.version,matched_keys:self.matched_keys,sum:self.sum,
            polynomial_overlaps:self.polynomial_overlaps,polynomial_keys:self.polynomial_keys,
            scanned_pairs:self.scanned_keys,used_general_merge:self.used_general_merge}
    }
}
pub(super) enum Weights{Raw(Vec<u128>),Polynomial(u128,i128,i128)}
impl Weights{
    fn at(&self,i:usize)->Option<u128>{
        match self{Self::Raw(v)=>v.get(i).copied(),Self::Polynomial(a,d,dd)=>term(*a,*d,*dd,i)}
    }
}
struct Run{first:u64,last:u64,n:usize,weights:Weights}
pub(super) struct Runs{runs:Vec<Run>,rows:usize,first:bool}
impl Runs{
    pub(super) fn row_count(&self)->usize{self.rows}
    pub(super) fn run_count(&self)->usize{self.runs.len()}
    /// Certify one global quadratic polynomial over a contiguous
    /// profile. Three points suffice per polynomial subrun, whereas
    /// raw subruns require every weight to be compared.
    pub(super) fn global_polynomial(&self,left:&mut usize)->Result<Option<(u64,u64,[i128;3])>>{
        let Some(first)=self.runs.first().map(|r|r.first)else{return Ok(None);};
        let last=self.runs.last().map(|r|r.last).ok_or_else(bad)?;
        if last.checked_sub(first).and_then(|n|n.checked_add(1))!=Some(self.rows as u64){return Ok(None);}
        let mut sample=[0i128;3];let mut filled=0;
        for r in &self.runs{
            for i in 0..r.n.min(3-filled){
                let Some(v)=r.weights.at(i).and_then(|v|i128::try_from(v).ok())else{return Ok(None);};
                sample[filled]=v;filled+=1;
            }
            if filled==3{break;}
        }
        let a=sample[0];
        let Some(d)=(if filled>=2{sample[1].checked_sub(a)}else{Some(0)})else{return Ok(None);};
        let Some(dd)=(if filled>=3{sample[2].checked_sub(sample[1]).and_then(|v|v.checked_sub(d))}else{Some(0)})else{return Ok(None);};
        for r in &self.runs{
            let n=match &r.weights{Weights::Raw(_)=>r.n,Weights::Polynomial(..)=>r.n.min(3)};
            crate::dependency::charge(left,8+8*n)?;
            let offset=usize::try_from(r.first-first).map_err(|_|bad())?;
            for i in 0..n{
                let Some(v)=term(a as u128,d,dd,offset+i)else{return Ok(None);};
                if r.weights.at(i)!=Some(v){return Ok(None);}
            }
        }
        Ok(Some((first,last,[a,d,dd])))
    }
    pub(super) fn new()->Self{Self{runs:Vec::new(),rows:0,first:true}}
    pub(super) fn push(&mut self,first:u64,n:usize,weights:Weights)->Result<()>{
        if n==0{return Err(bad());}
        let last=first.checked_add((n-1) as u64).ok_or_else(bad)?;
        if self.runs.last().is_some_and(|r|r.last>=first){return Err(bad());}
        self.rows=self.rows.checked_add(n).ok_or(DependencyError::SizeLimit)?;
        if self.rows>MAX_ROWS{return Err(DependencyError::SizeLimit);}
        self.runs.push(Run{first,last,n,weights});
        Ok(())
    }
}
fn raw(out:&mut Runs,bytes:&[u8],value:&Value)->Result<bool>{
    let header=if out.first{check_header(bytes,value)?}else{0};
    out.first=false;
    let bytes=&bytes[header..];
    if bytes.len()%24!=0{return Err(bad());}
    let mut first=None::<u64>;let mut weights=Vec::new();
    for row in bytes.chunks_exact(24){
        let key=u64::from_le_bytes(row[..8].try_into().map_err(|_|bad())?);
        let weight=u128::from_le_bytes(row[8..].try_into().map_err(|_|bad())?);
        if weight==0{return Err(bad());}
        let start=*first.get_or_insert(key);
        if start.checked_add(weights.len() as u64)!=Some(key){return Ok(false);}
        weights.push(weight);
    }
    if let Some(first)=first{out.push(first,weights.len(),Weights::Raw(weights))?;}
    Ok(true)
}
fn visit(root:&Path,id:ObjectId,expected:Option<(usize,usize)>,value:&Value,out:&mut Runs)->Result<bool>{
    let bytes=read_object(root,id)?;
    if bytes.starts_with(algebraic::MAGIC){
        let (first,n,size,header,lane)=algebraic::unary_run(&bytes).ok_or_else(bad)?;
        if expected!=Some((0,size)){return Err(bad());}
        if out.first{if check_header(header,value)?!=header.len(){return Err(bad());}}
        else if !header.is_empty(){return Err(bad());}
        out.first=false;
        let Some(first)=first else{return Ok(false);};
        let weights=match lane{
            algebraic::WeightLane::Raw(b)=>{
                let mut weights=Vec::with_capacity(n);
                for chunk in b.chunks_exact(16){
                    let w=u128::from_le_bytes(chunk.try_into().map_err(|_|bad())?);
                    if w==0{return Err(bad());}weights.push(w);
                }
                if weights.len()!=n{return Err(bad());}Weights::Raw(weights)
            },
            algebraic::WeightLane::Polynomial(a,d,dd)=>{
                // Conservative checked polynomial admission. If the
                // closed evaluation cannot establish validity, use
                // the fully validated resident base instead.
                if valid_polynomial(a,d,dd,n).is_none(){return Ok(false);}
                Weights::Polynomial(a,d,dd)
            },
        };
        out.push(first,n,weights)?;return Ok(true);
    }
    match inspect(&bytes)?{
        SegmentKind::Raw if expected.is_none()&&out.first=>raw(out,&bytes,value),
        SegmentKind::Leaf if expected==Some((0,bytes.len()-8))=>raw(out,&bytes[8..],value),
        SegmentKind::Branch{depth,expanded,children} if expected.is_none()||expected==Some((depth,expanded))=>{
            for Segment{id,depth,expanded} in children{
                if !visit(root,id,Some((depth,expanded)),value,out)?{return Ok(false);}
            }
            Ok(true)
        },
        _=>Err(bad()),
    }
}
fn load_runs(root:&Path,id:ObjectId,value:&Value)->Result<Option<Runs>>{
    let mut out=Runs::new();
    if !visit(root,id,None,value,&mut out)?{return Ok(None);}
    if out.first||out.rows!=value.rows().len(){return Err(bad());}
    Ok(Some(out))
}
/// Product of up to eight shifted polynomial lanes. Positivity is
/// established by load_runs before admission. A checked failure of
/// signed finite differences is not evidence of final u128 overflow.
fn polynomial_product(runs:&[&Run],offsets:&[usize],n:usize)->Option<(u128,usize)>{
    if runs.len()!=offsets.len()||runs.is_empty()||runs.len()>MAX_INPUTS||n==0{return None;}
    let mut degree=0usize;
    for run in runs{
        match &run.weights{
            Weights::Polynomial(_,d,dd)=>degree+=if *dd!=0{2}else if *d!=0{1}else{0},
            Weights::Raw(_)=>return None,
        }
    }
    let product=|k:usize|runs.iter().zip(offsets).try_fold(1u128,|p,(run,&offset)|{
        p.checked_mul(run.weights.at(offset.checked_add(k)?)?)
    });
    if degree==0{return Some((product(0)?.checked_mul(n as u128)?,1));}
    let count=n.min(degree+1);
    let mut values=[0i128;2*MAX_INPUTS+1];
    for k in 0..count{values[k]=i128::try_from(product(k)?).ok()?;}
    let mut total=0i128;
    for k in 0..count{
        total=total.checked_add(values[0].checked_mul(choose(n,k+1)?)?)?;
        for l in 0..count-k-1{values[l]=values[l+1].checked_sub(values[l])?;}
    }
    Some((u128::try_from(total).ok()?,count))
}
/// Synchronize all ordered run cursors. Every iteration advances at
/// least one cursor, including disjoint intervals. No key is counted
/// twice, because each side's runs are strictly disjoint.
pub(super) fn contract_multi(inputs:&[&Runs],version:u64)->Option<CheckpointMultiwayContraction>{
    if !(2..=MAX_INPUTS).contains(&inputs.len()){return None;}
    let mut out=CheckpointMultiwayContraction::new(version,inputs.len());
    let mut positions=[0usize;MAX_INPUTS];
    let mut active=Vec::with_capacity(inputs.len());
    let mut offsets=[0usize;MAX_INPUTS];
    loop{
        active.clear();
        for (i,input) in inputs.iter().enumerate(){
            let Some(run)=input.runs.get(positions[i])else{return Some(out);};
            active.push(run);
        }
        let first=active.iter().map(|r|r.first).max()?;
        let last=active.iter().map(|r|r.last).min()?;
        if first<=last{
            let n=usize::try_from(last-first).ok()?.checked_add(1)?;
            for (i,run) in active.iter().enumerate(){
                let offset=usize::try_from(first-run.first).ok()?;
                if offset.checked_add(n)?>run.n{return None;}
                offsets[i]=offset;
            }
            let offsets=&offsets[..active.len()];
            if let Some((sum,samples))=polynomial_product(&active,offsets,n){
                out.polynomial_overlaps+=1;out.polynomial_keys+=n;
                out.polynomial_samples+=samples;out.add(n,Some(sum));
            }else{
                let mut sum=Some(0u128);
                for k in 0..n{
                    let mut product=Some(1u128);
                    for (run,&offset) in active.iter().zip(offsets){
                        let weight=run.weights.at(offset+k)?;
                        if weight==0{return None;}
                        product=product.and_then(|p|p.checked_mul(weight));
                    }
                    sum=sum.zip(product).and_then(|(s,p)|s.checked_add(p));
                }
                out.scanned_keys+=n;out.add(n,sum);
            }
        }
        for (i,run) in active.iter().enumerate(){
            if run.last==last{positions[i]+=1;}
        }
    }
}
/// Exact fallback for arbitrary unary key supports. Iterate the smallest
/// relation and probe every other factor. Duplicate input IDs are not
/// removed from the product.
fn general_multi(inputs:&[&Value],version:u64)->CheckpointMultiwayContraction{
    let mut out=CheckpointMultiwayContraction::new(version,inputs.len());
    out.used_general_merge=true;
    let Some((smallest,source))=inputs.iter().enumerate().min_by_key(|(_,f)|f.rows().len())else{return out;};
    'keys:for (key,&w) in source.rows(){
        let mut product=Some(w);
        for (i,f) in inputs.iter().enumerate(){
            if i==smallest{continue;}
            let Some(&v)=f.rows().get(key)else{continue 'keys;};
            product=product.and_then(|p|p.checked_mul(v));
        }
        out.add(1,product);out.scanned_keys+=1;
    }
    out
}
pub(in crate::dependency) fn multiway_contraction(root:&Path,dir:&Path,version:u64,ids:&[NodeId],inputs:&[&Value])->Result<CheckpointMultiwayContraction>{
    if ids.len()!=inputs.len()||!(2..=MAX_INPUTS).contains(&ids.len()){return Err(DependencyError::SizeLimit);}
    if inputs[0].scope().len()!=1||inputs.iter().any(|f|f.scope()!=inputs[0].scope()){
        return Err(DependencyError::InvalidScope);
    }
    if let Some(r)=refs(dir)?{
        if r.version!=version{return Err(bad());}
        // Repeated node identities share parsed runs, but still appear
        // separately in the contraction. Distinct nodes are preserved.
        let mut parsed=std::collections::BTreeMap::<NodeId,Runs>::new();
        for (&id,&value) in ids.iter().zip(inputs){
            if parsed.contains_key(&id){continue;}
            let (_,object)=r.entries.get(id.index()).ok_or_else(bad)?;
            let Some(runs)=load_runs(root,*object,value)?else{return Ok(general_multi(inputs,version));};
            parsed.insert(id,runs);
        }
        let runs=ids.iter().map(|id|parsed.get(id).ok_or_else(bad)).collect::<Result<Vec<_>>>()?;
        if let Some(out)=contract_multi(&runs,version){return Ok(out);}
    }
    Ok(general_multi(inputs,version))
}
pub(in crate::dependency) fn join_contraction(root:&Path,dir:&Path,version:u64,left:NodeId,right:NodeId,a:&Value,b:&Value)->Result<CheckpointJoinContraction>{
    Ok(multiway_contraction(root,dir,version,&[left,right],&[a,b])?.binary())
}
#[cfg(test)]
fn contract(a:&Runs,b:&Runs,version:u64)->Option<CheckpointJoinContraction>{
    Some(contract_multi(&[a,b],version)?.binary())
}
#[cfg(test)]
fn general(a:&Value,b:&Value,version:u64)->CheckpointJoinContraction{
    general_multi(&[a,b],version).binary()
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::{DependencyBuilder,MathematicalStore};
    #[test]
    fn eight_factor_shifted_quadratic_contraction(){
        let mut runs=Vec::new();
        for i in 0..8u64{
            let mut r=Runs::new();
            r.push(i,48,Weights::Polynomial(1,0,2)).unwrap();
            r.push(i+48,48,Weights::Polynomial(1,0,2)).unwrap();
            runs.push(r);
        }
        let inputs=runs.iter().collect::<Vec<_>>();
        let out=contract_multi(&inputs,3).unwrap();
        let mut expected=0u128;
        for key in 7..96u64{
            let mut p=1u128;
            for r in &runs{
                let x=r.runs.iter().find(|x|x.first<=key&&key<=x.last).unwrap();
                p=p.checked_mul(x.weights.at((key-x.first) as usize).unwrap()).unwrap();
            }
            expected=expected.checked_add(p).unwrap();
        }
        assert_eq!(out.sum,Some(expected));assert_eq!(out.matched_keys,89);
        assert_eq!(out.polynomial_keys,89);assert_eq!(out.scanned_keys,0);
        assert!(out.polynomial_samples<89);
        let empty=Runs::new();
        assert_eq!(contract_multi(&[&runs[0],&empty],3).unwrap().sum,Some(0));
    }
    #[test]
    fn persisted_multiway_duplicate_ids_and_sparse_fallback(){
        let dir=std::env::temp_dir().join(format!("rd-multi-poly-{}-{:?}",std::process::id(),std::thread::current().id()));
        std::fs::create_dir(&dir).unwrap();
        let f=|start:u64|Value::new(vec![1],(start..start+2048).map(|k|(vec![k],1+u128::from(k-start)))).unwrap();
        let a=f(0);let b=f(101);let c=f(203);
        let mut builder=DependencyBuilder::new(1_000_000);
        let x=builder.source(a.clone()).unwrap();let y=builder.source(b.clone()).unwrap();let z=builder.source(c.clone()).unwrap();
        let mut store=MathematicalStore::create(&dir,builder.finish(),4096).unwrap();
        let before=store.checkpoint_multiway_contraction(&[x,y,z,x]).unwrap();
        assert_eq!(before.sum,general_multi(&[&a,&b,&c,&a],0).sum);
        assert_eq!(before.factors,4);assert_eq!(before.matched_keys,1845);
        assert_eq!(before.polynomial_keys,1845);assert!(!before.used_general_merge);
        assert_eq!(store.checkpoint_join_contraction(x,y).unwrap().sum,
            store.checkpoint_multiway_contraction(&[x,y]).unwrap().sum);
        let sparse=Value::new(vec![1],(0u64..2048).step_by(2).map(|k|(vec![k],2))).unwrap();
        store.apply(0,vec![(x,sparse.clone())],1_000_000).unwrap();
        assert_eq!(store.checkpoint_multiway_contraction(&[x,y,z,x]).unwrap(),before);
        store.compact().unwrap();
        let after=store.checkpoint_multiway_contraction(&[x,y,z,x]).unwrap();
        assert_eq!(after.sum,general_multi(&[&sparse,&b,&c,&sparse],1).sum);
        assert!(after.used_general_merge);
        drop(store);
        let (store,_)=MathematicalStore::open(&dir,4096).unwrap();
        assert_eq!(store.checkpoint_multiway_contraction(&[x,y,z,x]).unwrap(),after);
        drop(store);std::fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn shifted_polynomial_overlaps_and_overflow(){
        let mut a=Runs::new();let mut b=Runs::new();
        a.push(10,128,Weights::Polynomial(2,3,2)).unwrap();
        b.push(20,40,Weights::Polynomial(100,-1,0)).unwrap();
        b.push(60,128,Weights::Polynomial(7,2,4)).unwrap();
        let out=contract(&a,&b,9).unwrap();
        let expected=(20u64..138).map(|k|{
            let x=a.runs[0].weights.at((k-10) as usize).unwrap();
            let y=if k<60{b.runs[0].weights.at((k-20) as usize)}else{b.runs[1].weights.at((k-60) as usize)}.unwrap();
            x*y
        }).sum::<u128>();
        assert_eq!(out.sum,Some(expected));assert_eq!(out.matched_keys,118);
        assert_eq!(out.polynomial_keys,118);assert_eq!(out.scanned_pairs,0);
        let mut c=Runs::new();c.push(10,2,Weights::Polynomial(u128::MAX,0,0)).unwrap();
        assert_eq!(contract(&a,&c,0).unwrap().sum,None);
    }
    #[test]
    fn persisted_shifted_keys_checkpoint_and_general_fallback(){
        let dir=std::env::temp_dir().join(format!("rd-polyjoin-{}-{:?}",std::process::id(),std::thread::current().id()));
        std::fs::create_dir(&dir).unwrap();
        let a=Value::new(vec![1],(0u64..4096).map(|i|(vec![i],1+(i as u128).pow(2)))).unwrap();
        let b=Value::new(vec![1],(333u64..4333).map(|i|(vec![i],2+i as u128*3))).unwrap();
        let mut builder=DependencyBuilder::new(1_000_000);
        let x=builder.source(a.clone()).unwrap();let y=builder.source(b.clone()).unwrap();
        let mut store=MathematicalStore::create(&dir,builder.finish(),4096).unwrap();
        let before=store.checkpoint_join_contraction(x,y).unwrap();
        assert_eq!(before.sum,general(&a,&b,0).sum);
        assert_eq!(before.matched_keys,3763);assert_eq!(before.polynomial_keys,3763);
        assert!(!before.used_general_merge);
        let sparse=Value::new(vec![1],(0u64..4096).step_by(2).map(|i|(vec![i],1))).unwrap();
        store.apply(0,vec![(x,sparse.clone())],1_000_000).unwrap();
        assert_eq!(store.checkpoint_join_contraction(x,y).unwrap(),before);
        store.compact().unwrap();
        let after=store.checkpoint_join_contraction(x,y).unwrap();
        assert!(after.used_general_merge);assert_eq!(after.sum,general(&sparse,&b,1).sum);
        drop(store);
        let (store,_)=MathematicalStore::open(&dir,4096).unwrap();
        assert_eq!(store.checkpoint_join_contraction(x,y).unwrap(),after);
        drop(store);std::fs::remove_dir_all(dir).unwrap();
    }
}
