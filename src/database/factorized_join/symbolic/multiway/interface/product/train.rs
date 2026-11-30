//! Optional query-local tensor train compression of already certified
//! coefficient lanes. Reuse existing integer rank decomposition. Only
//! a complete lane across all groups is admitted; otherwise keep its
//! existing dense/sparse coefficient execution.
use super::{Certified,Gram};
use crate::tensor::TensorTrain;
use std::collections::BTreeMap;
use std::sync::Arc;

pub(super) struct LanePlan{
    pub left:Vec<Arc<TensorTrain>>,
    pub right:Vec<Arc<TensorTrain>>,
}
type Cache=BTreeMap<Vec<i128>,Option<Arc<TensorTrain>>>;
const MAX_CACHE:usize=128;
fn get(cache:&mut Cache,shape:&[usize],v:&[i128],work:&mut usize)->Option<Arc<TensorTrain>>{
    *work=work.checked_sub(v.len().checked_mul(9)?)?;
    if let Some(p)=cache.get(v){return p.clone();}
    if cache.len()>=MAX_CACHE{return None;}
    let p=TensorTrain::try_compress_metered(shape,v,work).map(Arc::new);
    cache.insert(v.to_vec(),p.clone());p
}
fn candidate(a:&Certified,b:&Certified,h:&[Gram],lane:usize,work:&mut usize)->Option<(LanePlan,usize)>{
    let shape=vec![3;h.len()];
    let mut cache=Cache::new();
    let mut transformed=BTreeMap::<Vec<i128>,Arc<TensorTrain>>::new();
    let mut left=Vec::new();let mut right=Vec::new();
    // Exact coefficient identity, not a sampled rank estimate or hash.
    for g in a.groups.values(){
        let v=&g.coeff[lane];
        let t=get(&mut cache,&shape,v,work)?;
        *work=work.checked_sub(v.len()*9)?;
        let t=if let Some(p)=transformed.get(v.as_slice()){p.clone()}else{
            let p=Arc::new(t.transform_gram(h,work)?);
            transformed.insert(v.clone(),p.clone());p
        };
        left.push(t);
    }
    for g in b.groups.values(){right.push(get(&mut cache,&shape,&g.coeff[lane],work)?);}
    // Aggregate by exact bond shapes. Cost calculation does not scan
    // every output pair. Charge all group visits and shape pairs.
    let mut l=BTreeMap::<Vec<usize>,(usize,&TensorTrain)>::new();
    let mut r=BTreeMap::<Vec<usize>,(usize,&TensorTrain)>::new();
    for t in &left{*work=work.checked_sub(16)?;l.entry(t.ranks()).or_insert((0,t)).0+=1;}
    for t in &right{*work=work.checked_sub(16)?;r.entry(t.ranks()).or_insert((0,t)).0+=1;}
    let mut cost=0usize;
    for &(n,x) in l.values(){for &(m,y) in r.values(){
        *work=work.checked_sub(16)?;
        cost=cost.checked_add(n.checked_mul(m)?.checked_mul(x.inner_work(y)?.checked_add(2)?)?)?;
    }}
    Some((LanePlan{left,right},cost))
}
pub(super) fn prepare(a:&Certified,b:&Certified,h:&[Gram],slots:usize,cost:&mut usize,work:&mut usize)->Option<Vec<Option<LanePlan>>>{
    let width=a.natural.len();
    let mut plans=(0..width).map(|_|None).collect::<Vec<_>>();
    if width==0||h.len()<2{return Some(plans);}
    let cells=a.groups.len().checked_mul(b.groups.len())?;
    // Use actual sparse right-hand coefficients for the profitability
    // comparison, rather than pretending every dense lane costs S.
    // The global cost retains the previous conservative baseline.
    let dense_lane=cells.checked_mul(2*slots+2)?.checked_add(a.groups.len().checked_mul(6*h.len()*slots)?)?;
    let mut remaining=(*work/4).min(131_072);
    for lane in 0..width{
        let sparse_terms=b.groups.values().try_fold(0usize,|n,g|n.checked_add(g.sparse[lane].len()))?;
        let actual=a.groups.len().checked_mul(sparse_terms.checked_mul(2)?.checked_add(b.groups.len()*2)?)?
            .checked_add(a.groups.len().checked_mul(6*h.len()*slots)?)?;
        // Reserve discovery separately and count failed attempts.
        let budget=remaining.min(actual/4);
        if budget<256{continue;}
        let mut trial=budget;
        let attempt=candidate(a,b,h,lane,&mut trial);
        let used=budget-trial;
        *work=work.checked_sub(used)?;remaining-=used;
        if let Some((plan,pair_cost))=attempt{
            if used.checked_add(pair_cost)?<actual&&pair_cost<dense_lane{
                *cost=cost.checked_sub(dense_lane)?.checked_add(pair_cost)?;
                plans[lane]=Some(plan);
            }
        }
    }
    Some(plans)
}
#[cfg(test)]
mod tests{
    use super::*;
    use super::super::{Group,fold};
    fn side(n:usize,scale:i128)->Certified{
        let mut groups=BTreeMap::new();
        // Repeated dense rank-one coefficients admit exact reuse.
        let c=(0..27).map(|i|scale*(1+i as i128/9)*(1+i as i128/3%3)*(1+i as i128%3)).collect::<Vec<_>>();
        for i in 0..n{
            groups.insert(vec![i as u64],Group{coeff:vec![c.clone()],sparse:vec![c.iter().enumerate().map(|(j,&v)|(j,v)).collect()]});
        }
        Certified{domain:vec![(0,15);3],groups,natural:vec![false],max:vec![1]}
    }
    #[test]
    fn candidate_admission_and_direct_train_matches_dense(){
        let a=side(64,1);let b=side(64,-2);
        let h=vec![[[1,2,3],[4,5,6],[7,8,9]];3];
        let mut work=1_000_000;
        let mut cost=64*64*56+64*486+10_000;
        let old=cost;
        let plans=prepare(&a,&b,&h,27,&mut cost,&mut work).unwrap();
        let plan=plans[0].as_ref().expect("profitable rank one lane");
        assert!(cost<old);
        let x=fold(a.groups.values().next().unwrap().coeff[0].clone(),&h).unwrap();
        let expected=x.iter().zip(&b.groups.values().next().unwrap().coeff[0]).map(|(x,y)|x*y).sum::<i128>();
        assert_eq!(plan.left[0].inner_product(&plan.right[63]),Some(expected));
        assert!(Arc::ptr_eq(&plan.left[0],&plan.left[63]));
        let plans=prepare(&a,&b,&h,27,&mut old.clone(),&mut 0).unwrap();
        assert!(plans[0].is_none());
    }
}
