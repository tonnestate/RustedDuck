//! Direct exact weight moments over a trusted active checkpoint.
//! Coordinate lanes are not materialized. Newton summation contracts
//! polynomial lanes; checked failure falls back to weight-only traversal.
use super::{algebraic,inspect,read_object,refs,SegmentKind,Segment,ObjectId,LEGACY,bad};
use crate::dependency::{DependencyGraph,DependencyError,NodeId,Result,Value,MAX_ROWS};
use std::path::Path;

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct CheckpointWeightMoments{
    pub version:u64,
    pub rows:usize,
    /// None means the exact sum exceeds u128.
    pub sum:Option<u128>,
    /// None means the exact sum of squares exceeds u128.
    pub sum_squares:Option<u128>,
    pub polynomial_segments:usize,
    pub scanned_weights:usize,
}
impl CheckpointWeightMoments{
    fn new(version:u64)->Self{
        Self{version,rows:0,sum:Some(0),sum_squares:Some(0),polynomial_segments:0,scanned_weights:0}
    }
    fn add(&mut self,n:usize,sum:Option<u128>,squares:Option<u128>)->Result<()>{
        self.rows=self.rows.checked_add(n).ok_or(DependencyError::SizeLimit)?;
        if self.rows>MAX_ROWS{return Err(DependencyError::SizeLimit);}
        self.sum=self.sum.zip(sum).and_then(|(a,b)|a.checked_add(b));
        self.sum_squares=self.sum_squares.zip(squares).and_then(|(a,b)|a.checked_add(b));
        Ok(())
    }
    fn scan(&mut self,values:impl IntoIterator<Item=u128>)->Result<()>{
        let mut n=0usize;let mut sum=Some(0u128);let mut squares=Some(0u128);
        for v in values{
            if v==0{return Err(bad());}
            n+=1;if n>MAX_ROWS{return Err(DependencyError::SizeLimit);}
            sum=sum.and_then(|s|s.checked_add(v));
            squares=squares.and_then(|s|s.checked_add(v.checked_mul(v)?));
        }
        self.scanned_weights+=n;self.add(n,sum,squares)
    }
}
pub(super) fn choose(n:usize,k:usize)->Option<i128>{
    if k>n{return Some(0);}
    let mut c=1i128;
    for i in 0..k{c=c.checked_mul((n-i) as i128)?.checked_div((i+1) as i128)?;}
    Some(c)
}
fn step(a:u128,d:i128)->Option<u128>{
    if d>=0{a.checked_add(d as u128)}else{a.checked_sub(d.unsigned_abs())}
}
pub(super) fn term(a:u128,d:i128,dd:i128,i:usize)->Option<u128>{
    let offset=d.checked_mul(i as i128)?.checked_add(dd.checked_mul(choose(i,2)?)?)?;
    step(a,offset)
}
/// The discrete derivative d+i*dd is monotonic. Its sign can change
/// only once. Validate endpoint and turning-point values in logarithmic
/// work; checked failure is handled by the sequential fallback.
pub(super) fn valid_polynomial(a:u128,d:i128,dd:i128,n:usize)->Option<()>{
    if n==0||a==0{return None;}
    if n==1{return Some(());}
    let last=d.checked_add(dd.checked_mul((n-2) as i128)?)?;
    let end=term(a,d,dd,n-1)?;
    if end==0{return None;}
    if (d<0&&last>=0)||(d>=0&&last<0){
        let mut l=0usize;let mut r=n-2;
        while l<r{
            let m=l+(r-l)/2;
            let x=d.checked_add(dd.checked_mul(m as i128)?)?;
            if (x>=0)==(last>=0){r=m;}else{l=m+1;}
        }
        if term(a,d,dd,l)?==0{return None;}
    }
    Some(())
}
/// Newton forward sum: sum P(i) = sum Delta^j P(0) C(n,j+1).
/// Degree 2 for weights and degree 4 for squared weights. Sampling
/// uses at most five terms; never evaluates beyond the segment.
fn newton_sum(a:u128,d:i128,dd:i128,n:usize,square:bool)->Option<u128>{
    if d==0&&dd==0{
        let v=if square{a.checked_mul(a)?}else{a};
        return v.checked_mul(n as u128);
    }
    let count=n.min(if square{5}else{3});
    let mut values=Vec::with_capacity(count);
    for i in 0..count{
        let v=term(a,d,dd,i)?;
        let v=if square{v.checked_mul(v)?}else{v};
        values.push(i128::try_from(v).ok()?);
    }
    let mut total=0i128;
    for j in 0..count{
        total=total.checked_add(values[0].checked_mul(choose(n,j+1)?)?)?;
        for i in 0..values.len()-1{values[i]=values[i+1].checked_sub(values[i])?;}
        values.pop();
    }
    u128::try_from(total).ok()
}
fn polynomial(out:&mut CheckpointWeightMoments,a:u128,d:i128,dd:i128,n:usize)->Result<()>{
    if valid_polynomial(a,d,dd,n).is_some(){
        if let (Some(s),Some(q))=(newton_sum(a,d,dd,n,false),newton_sum(a,d,dd,n,true)){
            out.polynomial_segments+=1;return out.add(n,Some(s),Some(q));
        }
        // A constant has no signed cancellation. Overflow of either
        // moment is definitive and does not require enumeration.
        if d==0&&dd==0{
            out.polynomial_segments+=1;
            return out.add(n,newton_sum(a,d,dd,n,false),newton_sum(a,d,dd,n,true));
        }
    }
    let mut v=a;let mut diff=d;
    let mut sum=Some(0u128);let mut sq=Some(0u128);
    for i in 0..n{
        if v==0{return Err(bad());}
        sum=sum.and_then(|s|s.checked_add(v));
        sq=sq.and_then(|s|s.checked_add(v.checked_mul(v)?));
        if i+1<n{v=step(v,diff).ok_or_else(bad)?;}
        if i+2<n{diff=diff.checked_add(dd).ok_or_else(bad)?;}
    }
    out.scanned_weights+=n;out.add(n,sum,sq)
}
pub(super) fn check_header(bytes:&[u8],value:&Value)->Result<usize>{
    let size=8+4*value.scope().len();
    if bytes.len()<size{return Err(bad());}
    let arity=u32::from_le_bytes(bytes[..4].try_into().map_err(|_|bad())?) as usize;
    if arity!=value.scope().len(){return Err(bad());}
    for (i,&v) in value.scope().iter().enumerate(){
        if bytes[4+i*4..8+i*4]!=v.to_le_bytes(){return Err(bad());}
    }
    let count=u32::from_le_bytes(bytes[size-4..size].try_into().map_err(|_|bad())?) as usize;
    if count!=value.rows().len(){return Err(bad());}
    Ok(size)
}
fn raw(out:&mut CheckpointWeightMoments,bytes:&[u8],value:&Value,first:bool)->Result<()>{
    let header=if first{check_header(bytes,value)?}else{0};
    let stride=8*value.scope().len()+16;
    let bytes=&bytes[header..];
    if bytes.len()%stride!=0{return Err(bad());}
    out.scan(bytes.chunks_exact(stride).map(|row|{
        let mut b=[0u8;16];b.copy_from_slice(&row[stride-16..]);u128::from_le_bytes(b)
    }))
}
fn visit(root:&Path,id:ObjectId,expected:Option<(usize,usize)>,value:&Value,first:&mut bool,out:&mut CheckpointWeightMoments)->Result<()>{
    let bytes=read_object(root,id)?;
    if bytes.starts_with(algebraic::MAGIC){
        let (arity,n,size,header,lane)=algebraic::weight_lane(&bytes).ok_or_else(bad)?;
        if expected!=Some((0,size))||arity!=value.scope().len(){return Err(bad());}
        if *first{if check_header(header,value)?!=header.len(){return Err(bad());}}
        else if !header.is_empty(){return Err(bad());}
        *first=false;
        return match lane{
            algebraic::WeightLane::Raw(b)=>out.scan(b.chunks_exact(16).map(|v|{
                let mut a=[0u8;16];a.copy_from_slice(v);u128::from_le_bytes(a)
            })),
            algebraic::WeightLane::Polynomial(a,d,dd)=>polynomial(out,a,d,dd,n),
        };
    }
    match inspect(&bytes)?{
        SegmentKind::Raw if expected.is_none()&&*first=>{
            raw(out,&bytes,value,true)?;*first=false;
        },
        SegmentKind::Leaf if expected==Some((0,bytes.len()-8))=>{
            raw(out,&bytes[8..],value,*first)?;*first=false;
        },
        SegmentKind::Branch{depth,expanded,children} if expected.is_none()||expected==Some((depth,expanded))=>{
            for Segment{id,depth,expanded} in children{
                visit(root,id,Some((depth,expanded)),value,first,out)?;
            }
        },
        _=>return Err(bad()),
    }
    Ok(())
}
pub(in crate::dependency) fn weight_moments(root:&Path,dir:&Path,version:u64,id:NodeId,value:&Value)->Result<CheckpointWeightMoments>{
    let mut out=CheckpointWeightMoments::new(version);
    if let Some(r)=refs(dir)?{
        if r.version!=version{return Err(bad());}
        let (_,object)=r.entries.get(id.index()).ok_or_else(bad)?;
        let mut first=true;
        visit(root,*object,None,value,&mut first,&mut out)?;
        if first||out.rows!=value.rows().len(){return Err(bad());}
    }else{
        // Legacy full checkpoint: conventional exact scan.
        let graph=DependencyGraph::load_checkpoint_trusted(dir.join(LEGACY))?;
        if graph.version()!=version||graph.value(id)?!=value{return Err(bad());}
        out.scan(value.rows().values().copied())?;
    }
    Ok(out)
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::{DependencyBuilder,MathematicalStore};
    #[test]
    fn exact_polynomial_and_overflow_fallback(){
        for (a,d,dd,n) in [(1,3,2,128),(1000,-3,0,128),(200, -15,2,30),(u128::MAX,0,0,1),(u128::MAX,0,0,2)]{
            let mut out=CheckpointWeightMoments::new(0);
            polynomial(&mut out,a,d,dd,n).unwrap();
            let vals=(0..n).map(|i|term(a,d,dd,i).unwrap()).collect::<Vec<_>>();
            let mut direct=CheckpointWeightMoments::new(0);direct.scan(vals).unwrap();
            assert_eq!((out.rows,out.sum,out.sum_squares),(direct.rows,direct.sum,direct.sum_squares));
        }
    }
    #[test]
    fn persisted_checkpoint_moments_and_wal_version_boundary(){
        let dir=std::env::temp_dir().join(format!("rd-moments-{}-{:?}",std::process::id(),std::thread::current().id()));
        std::fs::create_dir(&dir).unwrap();
        let f=|edit:bool|Value::new(vec![1],(0u64..4096).map(|i|{
            let x=u128::from(i)+1;
            (vec![i],x*x+u128::from(edit&&i==2048))
        })).unwrap();
        let mut b=DependencyBuilder::new(1_000_000);
        let id=b.source(f(false)).unwrap();
        let mut store=MathematicalStore::create(&dir,b.finish(),4096).unwrap();
        let before=store.checkpoint_weight_moments(id).unwrap();
        let mut direct=CheckpointWeightMoments::new(0);direct.scan(f(false).rows().values().copied()).unwrap();
        assert_eq!((before.sum,before.sum_squares),(direct.sum,direct.sum_squares));
        assert!(before.polynomial_segments>0);assert_eq!(before.scanned_weights,0);
        store.apply(0,vec![(id,f(true))],1_000_000).unwrap();
        assert_eq!(store.checkpoint_weight_moments(id).unwrap(),before);
        store.compact().unwrap();
        let after=store.checkpoint_weight_moments(id).unwrap();
        assert_eq!(after.version,1);assert_eq!(after.sum,before.sum.map(|s|s+1));
        assert!(after.scanned_weights>0);
        drop(store);
        let (store,_)=MathematicalStore::open(&dir,4096).unwrap();
        assert_eq!(store.checkpoint_weight_moments(id).unwrap(),after);
        drop(store);std::fs::remove_dir_all(dir).unwrap();
    }
}
