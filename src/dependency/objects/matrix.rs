//! Rank-two persistent factor contraction over one common variable.
//! Constant outer coordinates and consecutive inner keys can be
//! consumed as polynomial runs without reconstructing tuples. Mixed
//! leaves are split by outer coordinate and contiguous inner keys.
//! Output is an ordinary sparse natural factor, not a dense matrix.
use super::{algebraic,inspect,read_object,refs,SegmentKind,ObjectId,Segment,bad};
use super::algebraic::WeightLane;
use super::contraction::{Runs,Weights,contract_multi};
use super::moments::{term,valid_polynomial,check_header};
use crate::dependency::{charge,DependencyError,NodeId,Result,Value,MAX_ROWS};
use crate::{Error,Var};
use std::collections::BTreeMap;
use std::path::Path;
mod basis;
pub(crate) use basis::{try_count_profile_tensor,observation_gram};
pub(in crate::dependency) use basis::persistence;
pub use basis::{AlgebraicTensor,AlgebraicTensorResult,CheckpointAlgebraicTensorContraction,AlgebraicTensorComposition,TensorObjectStats,TensorDependencyBuilder,TensorDependencyGraph,TensorNodeId,TensorDependencyStats};
pub(in crate::dependency) use basis::algebraic_tensor_contraction;

#[derive(Clone,Debug,PartialEq,Eq)]
pub struct CheckpointTensorContraction{
    pub version:u64,
    pub result:Value,
    pub polynomial_keys:u64,
    pub polynomial_samples:u64,
    pub scanned_pairs:u64,
    pub profile_pairs:usize,
    pub parsed_runs:usize,
    pub used_resident_fallback:bool,
    pub work_units:usize,
}
#[derive(Default)]
struct Profiles{
    groups:BTreeMap<u64,Runs>,
    rows:usize,
    header_seen:bool,
}
impl Profiles{
    fn push(&mut self,outer:u64,start:u64,n:usize,weights:Weights)->Result<()>{
        self.rows=self.rows.checked_add(n).ok_or(DependencyError::SizeLimit)?;
        if self.rows>MAX_ROWS{return Err(DependencyError::SizeLimit);}
        self.groups.entry(outer).or_insert_with(Runs::new).push(start,n,weights)
    }
}
fn at(lane:WeightLane<'_>,width:usize,i:usize)->Option<u128>{
    match lane{
        WeightLane::Raw(b)=>{
            let start=i.checked_mul(width)?;
            let mut word=[0u8;16];word[..width].copy_from_slice(b.get(start..start.checked_add(width)?)?);
            Some(u128::from_le_bytes(word))
        },
        WeightLane::Polynomial(a,d,dd)=>term(a,d,dd,i),
    }
}
fn slice_weights(lane:WeightLane<'_>,offset:usize,n:usize)->Option<Weights>{
    if let WeightLane::Polynomial(a,d,dd)=lane{
        let first=term(a,d,dd,offset)?;
        let diff=if n==1{0}else{d.checked_add(dd.checked_mul(offset as i128)?)?};
        let second=if n<=2{0}else{dd};
        valid_polynomial(first,diff,second,n)?;
        return Some(Weights::Polynomial(first,diff,second));
    }
    let mut out=Vec::with_capacity(n);
    for i in offset..offset+n{
        let value=at(lane,16,i)?;
        if value==0{return None;}
        out.push(value);
    }
    Some(Weights::Raw(out))
}
fn key(lane:WeightLane<'_>,i:usize)->Option<u64>{u64::try_from(at(lane,8,i)?).ok()}
/// A leaf may cross multiple profiles. Preserve the polynomial weight
/// lane by shifting its initial value/difference for each contiguous
/// subrun. In transposed storage the same outer coordinate can occur
/// again later: append runs to that profile in ascending join order.
fn algebraic_leaf(out:&mut Profiles,bytes:&[u8],expected:Option<(usize,usize)>,value:&Value,k:usize,left:&mut usize)->Result<bool>{
    let (n,size,header,lanes)=algebraic::matrix_lanes(bytes).ok_or_else(bad)?;
    if expected!=Some((0,size)){return Err(bad());}
    if !out.header_seen{
        if check_header(header,value)?!=header.len(){return Err(bad());}
        out.header_seen=true;
    }else if !header.is_empty(){return Err(bad());}
    let outer=lanes[1-k];let inner=lanes[k];let weight=lanes[2];
    // Fast certificate for an aligned polynomial run. Validity of
    // coordinates comes from the already validated immutable base.
    if let (WeightLane::Polynomial(x,0,0),WeightLane::Polynomial(start,1,0))=(outer,inner){
        let Some(x)=u64::try_from(x).ok()else{return Ok(false);};
        let Some(start)=u64::try_from(start).ok()else{return Ok(false);};
        charge(left,16+if matches!(weight,WeightLane::Raw(_)){n}else{0})?;
        let Some(weights)=slice_weights(weight,0,n)else{return Ok(false);};
        out.push(x,start,n,weights)?;return Ok(true);
    }
    charge(left,n.checked_mul(8).ok_or(DependencyError::WorkLimit)?)?;
    let mut i=0;
    while i<n{
        let Some(x)=key(outer,i)else{return Ok(false);};
        let Some(start)=key(inner,i)else{return Ok(false);};
        let mut end=i+1;
        while end<n{
            let Some(y)=key(outer,end)else{return Ok(false);};
            let Some(next)=key(inner,end)else{return Ok(false);};
            if y!=x||start.checked_add((end-i) as u64)!=Some(next){break;}
            end+=1;
        }
        let Some(weights)=slice_weights(weight,i,end-i)else{return Ok(false);};
        out.push(x,start,end-i,weights)?;i=end;
    }
    Ok(true)
}
fn raw(out:&mut Profiles,bytes:&[u8],value:&Value,k:usize,left:&mut usize)->Result<()>{
    let header=if !out.header_seen{out.header_seen=true;check_header(bytes,value)?}else{0};
    let bytes=&bytes[header..];
    if bytes.len()%32!=0{return Err(bad());}
    charge(left,(bytes.len()/32).checked_mul(8).ok_or(DependencyError::WorkLimit)?)?;
    let mut current:Option<(u64,u64,Vec<u128>)>=None;
    for row in bytes.chunks_exact(32){
        let key=|i:usize|u64::from_le_bytes(row[i*8..i*8+8].try_into().expect("fixed row"));
        let x=key(1-k);let join=key(k);
        let w=u128::from_le_bytes(row[16..].try_into().map_err(|_|bad())?);
        if w==0{return Err(bad());}
        if let Some((old,start,weights))=current.as_mut(){
            if *old==x&&start.checked_add(weights.len() as u64)==Some(join){weights.push(w);continue;}
        }
        if let Some((x,start,weights))=current.take(){out.push(x,start,weights.len(),Weights::Raw(weights))?;}
        current=Some((x,join,vec![w]));
    }
    if let Some((x,start,weights))=current{out.push(x,start,weights.len(),Weights::Raw(weights))?;}
    Ok(())
}
fn visit(root:&Path,id:ObjectId,expected:Option<(usize,usize)>,value:&Value,k:usize,out:&mut Profiles,left:&mut usize)->Result<bool>{
    charge(left,1)?;
    let bytes=read_object(root,id)?;
    if bytes.starts_with(algebraic::MAGIC){return algebraic_leaf(out,&bytes,expected,value,k,left);}
    match inspect(&bytes)?{
        SegmentKind::Raw if expected.is_none()&&!out.header_seen=>raw(out,&bytes,value,k,left)?,
        SegmentKind::Leaf if expected==Some((0,bytes.len()-8))=>raw(out,&bytes[8..],value,k,left)?,
        SegmentKind::Branch{depth,expanded,children} if expected.is_none()||expected==Some((depth,expanded))=>{
            for Segment{id,depth,expanded} in children{
                if !visit(root,id,Some((depth,expanded)),value,k,out,left)?{return Ok(false);}
            }
        },
        _=>return Err(bad()),
    }
    Ok(true)
}
fn resident(value:&Value,k:usize,left:&mut usize)->Result<Profiles>{
    charge(left,value.rows().len().checked_mul(8).ok_or(DependencyError::WorkLimit)?)?;
    let mut out=Profiles::default();
    let mut current:Option<(u64,u64,Vec<u128>)>=None;
    for (row,&w) in value.rows(){
        let x=row[1-k];let join=row[k];
        if let Some((old,start,weights))=current.as_mut(){
            if *old==x&&start.checked_add(weights.len() as u64)==Some(join){weights.push(w);continue;}
        }
        if let Some((x,start,weights))=current.take(){out.push(x,start,weights.len(),Weights::Raw(weights))?;}
        current=Some((x,join,vec![w]));
    }
    if let Some((x,start,weights))=current{out.push(x,start,weights.len(),Weights::Raw(weights))?;}
    Ok(out)
}
fn load(root:&Path,id:Option<ObjectId>,value:&Value,k:usize,left:&mut usize)->Result<(Profiles,bool)>{
    if let Some(id)=id{
        let mut out=Profiles::default();
        if visit(root,id,None,value,k,&mut out,left)?{
            if !out.header_seen||out.rows!=value.rows().len(){return Err(bad());}
            return Ok((out,false));
        }
    }
    Ok((resident(value,k,left)?,true))
}
fn load_pair(root:&Path,dir:&Path,version:u64,left_id:NodeId,right_id:NodeId,a:&Value,b:&Value,var:Var,remaining:&mut usize)->Result<(Profiles,Profiles,Var,Var,bool)>{
    if a.scope().len()!=2||b.scope().len()!=2{return Err(DependencyError::InvalidScope);}
    let ka=a.scope().binary_search(&var).map_err(|_|DependencyError::InvalidScope)?;
    let kb=b.scope().binary_search(&var).map_err(|_|DependencyError::InvalidScope)?;
    let x=a.scope()[1-ka];let y=b.scope()[1-kb];
    if x==y{return Err(DependencyError::InvalidScope);}
    let (mut ia,mut ib)=(None,None);
    if let Some(r)=refs(dir)?{
        if r.version!=version{return Err(bad());}
        ia=Some(r.entries.get(left_id.index()).ok_or_else(bad)?.1);
        ib=Some(r.entries.get(right_id.index()).ok_or_else(bad)?.1);
    }
    let (a,fa)=load(root,ia,a,ka,remaining)?;
    let (b,fb)=load(root,ib,b,kb,remaining)?;
    Ok((a,b,x,y,fa||fb))
}
pub(in crate::dependency) fn tensor_contraction(root:&Path,dir:&Path,version:u64,left_id:NodeId,right_id:NodeId,a:&Value,b:&Value,var:Var,max_work:usize)->Result<CheckpointTensorContraction>{
    let mut remaining=max_work;
    let (a,b,x,y,fallback)=load_pair(root,dir,version,left_id,right_id,a,b,var,&mut remaining)?;
    contract_profiles(&a,&b,x,y,version,fallback,max_work,remaining)
}
fn contract_profiles(a:&Profiles,b:&Profiles,x:Var,y:Var,version:u64,fallback:bool,max_work:usize,mut remaining:usize)->Result<CheckpointTensorContraction>{
    let mut rows=Vec::new();
    let mut report=CheckpointTensorContraction{version,result:Value::scalar(0),
        polynomial_keys:0,polynomial_samples:0,scanned_pairs:0,profile_pairs:0,
        parsed_runs:a.groups.values().chain(b.groups.values()).map(Runs::run_count).sum(),
        used_resident_fallback:fallback,work_units:0};
    // Bound every attempted pair including disjoint supports. A
    // conservative work proxy covers cursor traversal and fallback
    // weight scans. It is not a measured runtime speedup.
    for (&u,p) in &a.groups{
        for (&v,q) in &b.groups{
            let estimate=p.row_count().checked_add(q.row_count())
                .and_then(|n|n.checked_mul(12))
                .and_then(|n|n.checked_add(32*(p.run_count()+q.run_count())+1))
                .ok_or(DependencyError::WorkLimit)?;
            charge(&mut remaining,estimate)?;
            let r=contract_multi(&[p,q],version).ok_or(DependencyError::Arithmetic(Error::Overflow))?;
            report.profile_pairs+=1;report.polynomial_keys+=r.polynomial_keys as u64;
            report.polynomial_samples+=r.polynomial_samples as u64;report.scanned_pairs+=r.scanned_keys as u64;
            let w=r.sum.ok_or(DependencyError::Arithmetic(Error::Overflow))?;
            if w!=0{
                if rows.len()>=MAX_ROWS{return Err(DependencyError::SizeLimit);}
                rows.push((if x<y{vec![u,v]}else{vec![v,u]},w));
            }
        }
    }
    report.result=Value::new(if x<y{vec![x,y]}else{vec![y,x]},rows)?;
    report.work_units=max_work-remaining;Ok(report)
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::{DependencyBuilder,MathematicalStore};
    #[test]
    fn persistent_rank_two_shifted_profiles_and_transpose(){
        let dir=std::env::temp_dir().join(format!("rd-matrix-{}-{:?}",std::process::id(),std::thread::current().id()));
        std::fs::create_dir(&dir).unwrap();
        let a=Value::new(vec![1,3],(0u64..4).flat_map(|x|(0u64..1024).map(move|k|(vec![x,k],1+u128::from(k)*u128::from(k)+u128::from(x))))).unwrap();
        let b=Value::new(vec![2,3],(0u64..3).flat_map(|y|(37u64..1061).map(move|k|(vec![y,k],1+3*u128::from(k)+u128::from(y))))).unwrap();
        let t=Value::new(vec![3,4],b.rows().iter().map(|(key,&w)|(vec![key[1],key[0]],w))).unwrap();
        let mut builder=DependencyBuilder::new(1_000_000);
        let x=builder.source(a.clone()).unwrap();let y=builder.source(b.clone()).unwrap();let z=builder.source(t.clone()).unwrap();
        let store=MathematicalStore::create(&dir,builder.finish(),4096).unwrap();
        let r=store.checkpoint_tensor_contraction(x,y,3,10_000_000).unwrap();
        assert_eq!(r.result,a.join_sum_out(&b,3).unwrap());
        assert_eq!(r.profile_pairs,12);assert!(r.polynomial_keys>0);assert!(!r.used_resident_fallback);
        let r=store.checkpoint_tensor_contraction(z,x,3,10_000_000).unwrap();
        assert_eq!(r.result,t.join_sum_out(&a,3).unwrap());
        assert!(matches!(store.checkpoint_tensor_contraction(x,y,3,0),Err(DependencyError::WorkLimit)));
        drop(store);std::fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn sparse_gaps_disjoint_and_unsigned_overflow(){
        let a=Value::new(vec![1,3],[(vec![0,0],u128::MAX),(vec![0,2],2)]).unwrap();
        let b=Value::new(vec![2,3],[(vec![0,1],3),(vec![0,2],4)]).unwrap();
        let mut left=1000;
        let p=resident(&a,1,&mut left).unwrap();let q=resident(&b,1,&mut left).unwrap();
        let r=contract_multi(&[&p.groups[&0],&q.groups[&0]],0).unwrap();
        assert_eq!(r.sum,Some(8));assert_eq!(r.matched_keys,1);
        let b=Value::new(vec![2,3],[(vec![0,0],2)]).unwrap();
        let q=resident(&b,1,&mut left).unwrap();
        assert_eq!(contract_multi(&[&p.groups[&0],&q.groups[&0]],0).unwrap().sum,None);
    }
}
