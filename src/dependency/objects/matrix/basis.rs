//! Exact common Newton-basis result for rank-two natural factors.
//! Each side's profiles must share one contiguous support and be
//! degree <=2 on that support. The result is a signed integer basis
//! product with a certified natural interpretation. No output cell
//! enumeration is required for admission.
use super::{load_pair,contract_profiles,Profiles,CheckpointTensorContraction};
use super::super::moments::choose;
use crate::dependency::{charge,DependencyError,NodeId,Result,Value};
use crate::{Error,Var};
use std::path::Path;
mod composition;
pub use composition::AlgebraicTensorComposition;
pub(in crate::dependency) mod persistence;
pub use persistence::{TensorObjectStats,TensorDependencyBuilder,TensorDependencyGraph,TensorNodeId,TensorDependencyStats};

#[derive(Clone,Debug,PartialEq,Eq)]
pub struct AlgebraicTensor{
    scope:[Var;2],
    keys:[Vec<u64>;2],
    left:Vec<Vec<i128>>,
    right:Vec<Vec<i128>>,
    rank:usize,
}
impl AlgebraicTensor{
    pub fn scope(&self)->&[Var;2]{&self.scope}
    pub fn axes(&self)->[&[u64];2]{[&self.keys[0],&self.keys[1]]}
    /// Basis width, not necessarily the minimal algebraic rank.
    pub fn basis_width(&self)->usize{self.rank}
    pub fn logical_cells(&self)->usize{self.keys[0].len()*self.keys[1].len()}
    pub fn coefficient_cells(&self)->usize{(self.keys[0].len()+self.keys[1].len())*self.rank}
    pub fn weight(&self,x:u64,y:u64)->Result<u128>{
        let Ok(i)=self.keys[0].binary_search(&x)else{return Ok(0);};
        let Ok(j)=self.keys[1].binary_search(&y)else{return Ok(0);};
        self.at(i,j)
    }
    fn at(&self,i:usize,j:usize)->Result<u128>{
        let sum=self.left[i].iter().zip(&self.right[j]).try_fold(0i128,|s,(&a,&b)|s.checked_add(a.checked_mul(b)?))
            .ok_or(DependencyError::Arithmetic(Error::Overflow))?;
        u128::try_from(sum).map_err(|_|DependencyError::Arithmetic(Error::Overflow))
    }
    /// Explicit bounded expansion; no hidden full materialization.
    pub fn materialize(&self,max_cells:usize)->Result<Value>{
        if self.logical_cells()>max_cells{return Err(DependencyError::SizeLimit);}
        let mut rows=Vec::new();
        for (i,&x) in self.keys[0].iter().enumerate(){
            for (j,&y) in self.keys[1].iter().enumerate(){
                let w=self.at(i,j)?;
                if w!=0{rows.push((vec![x,y],w));}
            }
        }
        Ok(Value::new(self.scope.to_vec(),rows)?)
    }
    /// Contract the two boundary axes without constructing cells.
    /// Conservative checked signed arithmetic can decline even when
    /// the mathematical total fits u128; this is an arithmetic error.
    pub fn total_weight(&self)->Result<u128>{
        let mut a=vec![0i128;self.rank];let mut b=vec![0i128;self.rank];
        for row in &self.left{for (s,&v) in a.iter_mut().zip(row){*s=s.checked_add(v).ok_or(DependencyError::Arithmetic(Error::Overflow))?;}}
        for row in &self.right{for (s,&v) in b.iter_mut().zip(row){*s=s.checked_add(v).ok_or(DependencyError::Arithmetic(Error::Overflow))?;}}
        let sum=a.iter().zip(b).try_fold(0i128,|s,(&a,b)|s.checked_add(a.checked_mul(b)?))
            .ok_or(DependencyError::Arithmetic(Error::Overflow))?;
        u128::try_from(sum).map_err(|_|DependencyError::Arithmetic(Error::Overflow))
    }
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum AlgebraicTensorResult{
    Compressed(AlgebraicTensor),
    Sparse(Value),
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct CheckpointAlgebraicTensorContraction{
    pub version:u64,
    pub result:AlgebraicTensorResult,
    pub basis_dimensions:Option<(usize,usize)>,
    pub core_cells:usize,
    pub work_units:usize,
    pub used_resident_fallback:bool,
}
struct Basis{
    keys:Vec<u64>,
    coeff:Vec<Vec<i128>>,
    first:u64,
    last:u64,
    width:usize,
}
fn certify(p:&Profiles,left:&mut usize)->Result<Option<Basis>>{
    if p.groups.is_empty(){return Ok(None);}
    let mut keys=Vec::new();let mut coeff=Vec::new();let mut domain=None;
    let mut width=1usize;
    for (&key,runs) in &p.groups{
        charge(left,8)?;
        let Some((first,last,c))=runs.global_polynomial(left)?else{return Ok(None);};
        if domain.is_some_and(|d|d!=(first,last)){return Ok(None);}
        domain=Some((first,last));
        width=width.max(if c[2]!=0{3}else if c[1]!=0{2}else{1});
        keys.push(key);coeff.push(c.to_vec());
    }
    for row in &mut coeff{row.truncate(width);}
    let (first,last)=domain.ok_or(DependencyError::InvalidScope)?;
    Ok(Some(Basis{keys,coeff,first,last,width}))
}
/// H[p,q] = sum_i binom(i+offset_a,p)*binom(i+offset_b,q).
/// Each entry is degree <=4 and uses <=5 exact product samples.
fn core_entry(n:usize,a:usize,b:usize,p:usize,q:usize)->Option<i128>{
    let count=n.min(p+q+1);
    let mut vals=[0i128;5];
    for i in 0..count{vals[i]=choose(a.checked_add(i)?,p)?.checked_mul(choose(b.checked_add(i)?,q)?)?;}
    let mut sum=0i128;
    for j in 0..count{
        sum=sum.checked_add(vals[0].checked_mul(choose(n,j+1)?)?)?;
        for k in 0..count-j-1{vals[k]=vals[k+1].checked_sub(vals[k])?;}
    }
    Some(sum)
}
/// Shared signed Newton Gram kernel for SQL observation channels.
/// Intervals are certified by the caller; zero observations are
/// allowed, unlike the natural-factor storage representation.
pub(crate) fn observation_gram(a:(u64,u64),b:(u64,u64))->Option<(usize,[[i128;3];3])>{
    if a.0>a.1||b.0>b.1{return None;}
    let first=a.0.max(b.0);let last=a.1.min(b.1);
    if first>last{return None;}
    let n=usize::try_from(last-first).ok()?.checked_add(1)?;
    let oa=usize::try_from(first-a.0).ok()?;
    let ob=usize::try_from(first-b.0).ok()?;
    let mut h=[[0i128;3];3];
    for p in 0..3{for q in 0..3{h[p][q]=core_entry(n,oa,ob,p,q)?;}}
    Some((n,h))
}
fn fold(rows:&[Vec<i128>],h:&[Vec<i128>],out:usize)->Option<Vec<Vec<i128>>>{
    rows.iter().map(|row|{
        (0..out).map(|j|{
            row.iter().zip(h).try_fold(0i128,|s,(&a,b)|s.checked_add(a.checked_mul(b[j])?))
        }).collect()
    }).collect()
}
/// Bound absolute partial sums for EVERY output entry by the sum of
/// lane-wise maxima products. This rules out signed overflow without
/// checking the Cartesian output. Nonnegativity follows from the
/// exact natural input identity, not from an approximate rank test.
fn safe(a:&[Vec<i128>],b:&[Vec<i128>],rank:usize)->Option<()>{
    let mut bound=0u128;
    for k in 0..rank{
        let x=a.iter().map(|r|r[k].unsigned_abs()).max()?;
        let y=b.iter().map(|r|r[k].unsigned_abs()).max()?;
        bound=bound.checked_add(x.checked_mul(y)?)?;
    }
    (bound<=i128::MAX as u128).then_some(())
}
fn build(a:Basis,b:Basis,x:Var,y:Var,left:&mut usize)->Result<Option<(AlgebraicTensor,(usize,usize),usize)>>{
    let first=a.first.max(b.first);let last=a.last.min(b.last);
    if first>last{return Ok(None);}
    let rank=a.width.min(b.width);
    let cells=a.keys.len().checked_mul(b.keys.len()).ok_or(DependencyError::SizeLimit)?;
    let stored=(a.keys.len()+b.keys.len()).checked_mul(rank).ok_or(DependencyError::SizeLimit)?;
    if stored>=cells{return Ok(None);}
    charge(left,512+(a.keys.len()+b.keys.len())*32)?;
    let Some(n)=usize::try_from(last-first).ok().and_then(|v|v.checked_add(1))else{return Ok(None);};
    let Some(oa)=usize::try_from(first-a.first).ok()else{return Ok(None);};
    let Some(ob)=usize::try_from(first-b.first).ok()else{return Ok(None);};
    let (ra,rb)=(a.width,b.width);
    let Some(h)=(0..ra).map(|p|(0..rb).map(|q|core_entry(n,oa,ob,p,q)).collect::<Option<Vec<_>>>()).collect::<Option<Vec<_>>>()else{return Ok(None);};
    let (u,v)=if ra<=rb{
        let ht=(0..rb).map(|j|(0..ra).map(|i|h[i][j]).collect::<Vec<_>>()).collect::<Vec<_>>();
        let Some(v)=fold(&b.coeff,&ht,ra)else{return Ok(None);};
        (a.coeff,v)
    }else{
        let Some(u)=fold(&a.coeff,&h,rb)else{return Ok(None);};
        (u,b.coeff)
    };
    if safe(&u,&v,rank).is_none(){return Ok(None);}
    let tensor=if x<y{
        AlgebraicTensor{scope:[x,y],keys:[a.keys,b.keys],left:u,right:v,rank}
    }else{
        AlgebraicTensor{scope:[y,x],keys:[b.keys,a.keys],left:v,right:u,rank}
    };
    Ok(Some((tensor,(ra,rb),ra*rb)))
}
/// SQL bridge: certify actual positive multiplicity profiles in
/// canonical key order. Shares the persistent Newton-basis core, but
/// never persists query-specific keys or uses a stale checkpoint.
/// Every raw input value is compared before accepting a polynomial.
pub(crate) fn try_count_profile_tensor(a:&[Vec<(u64,u128)>],b:&[Vec<(u64,u128)>],work:&mut usize)->Option<AlgebraicTensor>{
    fn side(profiles:&[Vec<(u64,u128)>],work:&mut usize)->Option<Basis>{
        use crate::dependency::MAX_ROWS;
        use super::super::moments::term;
        if profiles.is_empty()||profiles.len()>MAX_ROWS{return None;}
        let mut keys=Vec::with_capacity(profiles.len());
        let mut coeff=Vec::with_capacity(profiles.len());
        let mut domain=None;let mut width=1usize;
        for (i,p) in profiles.iter().enumerate(){
            if p.is_empty()||p.len()>MAX_ROWS{return None;}
            charge(work,p.len().checked_mul(6)?.checked_add(8)?).ok()?;
            let first=p.first()?.0;let last=p.last()?.0;
            if first.checked_add((p.len()-1) as u64)!=Some(last){return None;}
            if domain.is_some_and(|d|d!=(first,last)){return None;}
            domain=Some((first,last));
            let x=i128::try_from(p[0].1).ok()?;
            let d=if p.len()>=2{i128::try_from(p[1].1).ok()?.checked_sub(x)?}else{0};
            let dd=if p.len()>=3{i128::try_from(p[2].1).ok()?.checked_sub(i128::try_from(p[1].1).ok()?)?.checked_sub(d)?}else{0};
            for (j,&(key,w)) in p.iter().enumerate(){
                if first.checked_add(j as u64)!=Some(key)||w==0||term(x as u128,d,dd,j)!=Some(w){return None;}
            }
            width=width.max(if dd!=0{3}else if d!=0{2}else{1});
            keys.push(i as u64);coeff.push(vec![x,d,dd]);
        }
        for row in &mut coeff{row.truncate(width);}
        let (first,last)=domain?;
        Some(Basis{keys,coeff,first,last,width})
    }
    let a=side(a,work)?;let b=side(b,work)?;
    build(a,b,0,1,work).ok().flatten().map(|(tensor,_,_)|tensor)
}
pub(in crate::dependency) fn algebraic_tensor_contraction(root:&Path,dir:&Path,version:u64,left_id:NodeId,right_id:NodeId,a:&Value,b:&Value,var:Var,max_work:usize)->Result<CheckpointAlgebraicTensorContraction>{
    let mut remaining=max_work;
    let (a,b,x,y,fallback)=load_pair(root,dir,version,left_id,right_id,a,b,var,&mut remaining)?;
    // Reserve most of the remaining budget for the exact sparse path.
    // Failed certification is charged, never silently refunded.
    let budget=remaining/3;let mut discovery=budget;
    let attempt=(||->Result<Option<(AlgebraicTensor,(usize,usize),usize)>>{
        let Some(a)=certify(&a,&mut discovery)?else{return Ok(None);};
        let Some(b)=certify(&b,&mut discovery)?else{return Ok(None);};
        build(a,b,x,y,&mut discovery)
    })();
    remaining-=budget-discovery;
    match attempt{
        Ok(Some((tensor,dims,core_cells)))=>return Ok(CheckpointAlgebraicTensorContraction{
            version,result:AlgebraicTensorResult::Compressed(tensor),basis_dimensions:Some(dims),core_cells,
            work_units:max_work-remaining,used_resident_fallback:fallback}),
        Ok(None)|Err(DependencyError::WorkLimit)=>{},
        Err(e)=>return Err(e),
    }
    let CheckpointTensorContraction{result,work_units,..}=contract_profiles(&a,&b,x,y,version,fallback,max_work,remaining)?;
    Ok(CheckpointAlgebraicTensorContraction{version,result:AlgebraicTensorResult::Sparse(result),
        basis_dimensions:None,core_cells:0,work_units,used_resident_fallback:fallback})
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::dependency::{DependencyBuilder,MathematicalStore};
    #[test]
    fn exact_compact_result_with_shifted_support_and_swapped_axes(){
        let dir=std::env::temp_dir().join(format!("rd-tensor-basis-{}-{:?}",std::process::id(),std::thread::current().id()));
        std::fs::create_dir(&dir).unwrap();
        let a=Value::new(vec![3,4],(0u64..128).flat_map(|k|(0u64..16).map(move|x|(vec![k,x],1+u128::from(x)+u128::from(k).pow(2))))).unwrap();
        let b=Value::new(vec![1,3],(0u64..20).flat_map(|y|(11u64..139).map(move|k|(vec![y,k],1+u128::from(y)*u128::from(k))))).unwrap();
        let mut builder=DependencyBuilder::new(1_000_000);
        let x=builder.source(a.clone()).unwrap();let y=builder.source(b.clone()).unwrap();
        let mut store=MathematicalStore::create(&dir,builder.finish(),4096).unwrap();
        let r=store.checkpoint_algebraic_tensor_contraction(x,y,3,20_000_000).unwrap();
        assert_eq!(r.basis_dimensions,Some((3,2)));assert_eq!(r.core_cells,6);
        let AlgebraicTensorResult::Compressed(t)=r.result else{panic!("expected basis");};
        assert_eq!(t.scope(),&[1,4]);assert_eq!(t.basis_width(),2);
        assert!(t.coefficient_cells()<t.logical_cells());
        let expected=a.join_sum_out(&b,3).unwrap();
        assert_eq!(t.materialize(320).unwrap(),expected);
        assert_eq!(t.total_weight().unwrap(),expected.rows().values().sum());
        assert_eq!(t.weight(99,0).unwrap(),0);
        assert!(t.materialize(319).is_err());
        let changed=Value::new(vec![3,4],a.rows().iter().map(|(key,&w)|(key.clone(),w+u128::from(key==&vec![42,1])))).unwrap();
        store.apply(0,vec![(x,changed.clone())],1_000_000).unwrap();
        assert_eq!(store.checkpoint_algebraic_tensor_contraction(x,y,3,20_000_000).unwrap().version,0);
        store.compact().unwrap();
        let r=store.checkpoint_algebraic_tensor_contraction(x,y,3,20_000_000).unwrap();
        assert_eq!(r.result,AlgebraicTensorResult::Sparse(changed.join_sum_out(&b,3).unwrap()));
        drop(store);std::fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn signed_core_and_conservative_overflow_admission(){
        for n in 1..128{
            for p in 0..3{for q in 0..3{
                let expected=(0..n).map(|i|choose(i+3,p).unwrap()*choose(i+7,q).unwrap()).sum::<i128>();
                assert_eq!(core_entry(n,3,7,p,q),Some(expected));
            }}
        }
        assert!(safe(&[vec![i128::MAX]],&[vec![2]],1).is_none());
        assert!(safe(&[vec![-3,5]],&[vec![2,4]],2).is_some());
    }
}
