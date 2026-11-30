//! Direct scalar equality JOIN on consecutive unary key runs.
//! Segment boundaries need not coincide. The intersection of two runs
//! translates to two local offsets and a length. Degree <=4 products
//! are contracted by exact Newton sums; unsupported cases use the
//! already validated base checkpoint, never a partial optimized result.
use super::{algebraic,inspect,read_object,refs,SegmentKind,ObjectId,Segment,bad};
use super::moments::{choose,term,valid_polynomial,check_header};
use crate::dependency::{DependencyError,NodeId,Result,Value,MAX_ROWS};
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
impl CheckpointJoinContraction{
    fn new(version:u64)->Self{
        Self{version,matched_keys:0,sum:Some(0),polynomial_overlaps:0,polynomial_keys:0,scanned_pairs:0,used_general_merge:false}
    }
    fn add(&mut self,n:usize,value:Option<u128>){
        self.matched_keys+=n;self.sum=self.sum.zip(value).and_then(|(a,b)|a.checked_add(b));
    }
}
enum Weights{Raw(Vec<u128>),Polynomial(u128,i128,i128)}
impl Weights{
    fn at(&self,i:usize)->Option<u128>{
        match self{Self::Raw(v)=>v.get(i).copied(),Self::Polynomial(a,d,dd)=>term(*a,*d,*dd,i)}
    }
}
struct Run{first:u64,last:u64,n:usize,weights:Weights}
struct Runs{runs:Vec<Run>,rows:usize,first:bool}
impl Runs{
    fn new()->Self{Self{runs:Vec::new(),rows:0,first:true}}
    fn push(&mut self,first:u64,n:usize,weights:Weights)->Result<()>{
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
/// Exact sum of a product of two shifted degree <=2 polynomials.
/// At most five matched products are needed. Signed intermediate
/// overflow is not a proof of result overflow: return None to scan.
fn polynomial_product(a:&Weights,b:&Weights,i:usize,j:usize,n:usize)->Option<u128>{
    let (Weights::Polynomial(x,dx,ddx),Weights::Polynomial(y,dy,ddy))=(a,b)else{return None;};
    if *dx==0&&*ddx==0&&*dy==0&&*ddy==0{return x.checked_mul(*y)?.checked_mul(n as u128);}
    let degree=|d:i128,dd:i128|if dd!=0{2usize}else if d!=0{1}else{0};
    let count=n.min(degree(*dx,*ddx)+degree(*dy,*ddy)+1);
    let mut values=[0i128;5];
    for k in 0..count{values[k]=i128::try_from(a.at(i+k)?.checked_mul(b.at(j+k)?)?).ok()?;}
    let mut total=0i128;
    for k in 0..count{
        total=total.checked_add(values[0].checked_mul(choose(n,k+1)?)?)?;
        for l in 0..count-k-1{values[l]=values[l+1].checked_sub(values[l])?;}
    }
    u128::try_from(total).ok()
}
fn contract(a:&Runs,b:&Runs,version:u64)->Option<CheckpointJoinContraction>{
    let mut out=CheckpointJoinContraction::new(version);
    let mut i=0usize;let mut j=0usize;
    while i<a.runs.len()&&j<b.runs.len(){
        let x=&a.runs[i];let y=&b.runs[j];
        let first=x.first.max(y.first);let last=x.last.min(y.last);
        if first<=last{
            let l=usize::try_from(first-x.first).ok()?;
            let r=usize::try_from(first-y.first).ok()?;
            let n=usize::try_from(last-first).ok()?.checked_add(1)?;
            if l.checked_add(n)?>x.n||r.checked_add(n)?>y.n{return None;}
            if let Some(sum)=polynomial_product(&x.weights,&y.weights,l,r,n){
                out.polynomial_overlaps+=1;out.polynomial_keys+=n;out.add(n,Some(sum));
            }else{
                let mut sum=Some(0u128);
                for k in 0..n{
                    let a=x.weights.at(l+k)?;let b=y.weights.at(r+k)?;
                    sum=sum.and_then(|s|s.checked_add(a.checked_mul(b)?));
                }
                out.scanned_pairs+=n;out.add(n,sum);
            }
        }
        if x.last<=y.last{i+=1;}
        if y.last<=x.last{j+=1;}
    }
    Some(out)
}
fn general(a:&Value,b:&Value,version:u64)->CheckpointJoinContraction{
    let mut out=CheckpointJoinContraction::new(version);out.used_general_merge=true;
    let mut l=a.rows().iter().peekable();let mut r=b.rows().iter().peekable();
    while let (Some((ak,av)),Some((bk,bv)))=(l.peek(),r.peek()){
        match ak.cmp(bk){
            std::cmp::Ordering::Less=>{l.next();},
            std::cmp::Ordering::Greater=>{r.next();},
            std::cmp::Ordering::Equal=>{
                out.add(1,av.checked_mul(**bv));out.scanned_pairs+=1;l.next();r.next();
            },
        }
    }
    out
}
pub(in crate::dependency) fn join_contraction(root:&Path,dir:&Path,version:u64,left:NodeId,right:NodeId,a:&Value,b:&Value)->Result<CheckpointJoinContraction>{
    if a.scope().len()!=1||a.scope()!=b.scope(){return Err(DependencyError::InvalidScope);}
    if let Some(r)=refs(dir)?{
        if r.version!=version{return Err(bad());}
        let (_,x)=r.entries.get(left.index()).ok_or_else(bad)?;
        let (_,y)=r.entries.get(right.index()).ok_or_else(bad)?;
        if let (Some(a),Some(b))=(load_runs(root,*x,a)?,load_runs(root,*y,b)?){
            if let Some(out)=contract(&a,&b,version){return Ok(out);}
        }
    }
    // Legacy checkpoint, unsupported coordinate structure or checked
    // polynomial evaluation failure. The base is already validated.
    Ok(general(a,b,version))
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::{DependencyBuilder,MathematicalStore};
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
