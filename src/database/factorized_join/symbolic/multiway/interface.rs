//! Fused exact elimination of one common hidden coordinate in a
//! weighted support graph. Reuse the SQL Newton observation kernel
//! after upstream observation rank quotient / symbolic planning.
//! The complete boundary support is certified, independently of
//! numeric values, including all-zero and Boolean-only channels.
use super::{Support,WeightRows,Weight,ChannelValue,WeightPool,graph_charge};
use crate::database::factorized_join::observation_tensor::{Lane,fold,dot};
use crate::{Key,Var};
use std::collections::BTreeMap;
pub(super) mod product;

const MAX_CHANNELS:usize=64;
const MAX_GROUPS:usize=32768;
type Coeff=[i128;3];
struct Group{
    first:Key,last:Key,n:usize,lanes:Vec<Lane>,
}
struct Side{
    groups:BTreeMap<Vec<Key>,Group>,
    domain:(Key,Key),
    natural:Vec<bool>,
    max:Vec<u128>,
}
fn charge(work:&mut usize,n:usize)->Option<()>{graph_charge(work,n).ok()}
fn collect(s:&Support,inner:usize,width:usize,work:&mut usize)->Option<Side>{
    let mut groups=BTreeMap::<Vec<Key>,Group>::new();
    let mut natural=None::<Vec<bool>>;
    let mut max=vec![0u128;width];
    for (key,value) in &s.rows{
        if key.len()!=s.scope.len()||value.len()!=width{return None;}
        charge(work,4usize.checked_add(key.len())?.checked_add(width.checked_mul(6)?)?)?;
        let k=key[inner];
        let boundary=key.iter().enumerate().filter_map(|(i,&v)|(i!=inner).then_some(v)).collect::<Vec<_>>();
        let g=groups.entry(boundary).or_insert_with(||Group{first:k,last:k,n:0,lanes:vec![Lane::default();width]});
        if g.n!=0&&g.last.checked_add(1)!=Some(k){return None;}
        if g.n>=32768{return None;}
        let first=natural.is_none();
        if first{natural=Some(Vec::with_capacity(width));}
        let types=natural.as_mut()?;
        for (i,(lane,v)) in g.lanes.iter_mut().zip(value.iter()).enumerate(){
            let (is_natural,v)=match v{
                ChannelValue::Natural(v)=>(true,i128::try_from(v).ok()?),
                ChannelValue::Signed(v)=>(false,v),
            };
            if first{types.push(is_natural);}
            else if types.get(i).copied()!=Some(is_natural){return None;}
            lane.push(g.n,v)?;
            max[i]=max[i].max(lane.max);
        }
        g.n+=1;g.last=k;
    }
    if groups.len()>MAX_GROUPS{return None;}
    let g=groups.values().next()?;
    let domain=(g.first,g.last);
    if groups.values().any(|g|(g.first,g.last)!=domain){return None;}
    Some(Side{groups,domain,natural:natural?,max})
}
/// Exact dense-interval identity. Nonuniform support, inconsistent
/// types, arithmetic risk, nonpolynomial values or poor estimated
/// cost decline to the ordinary sparse join. No SQL row is inspected
/// outside the already filtered canonical support factors.
pub(super) fn contract(a:&Support,b:&Support,shared:(usize,usize),scope:&[Var],
    projection:&[(bool,usize)],omit:Var,work:&mut usize)->Option<WeightRows>{
    let before=*work;
    let (ka,kb)=shared;
    if a.scope.get(ka)!=Some(&omit)||b.scope.get(kb)!=Some(&omit)||
        a.scope.iter().filter(|v|b.scope.binary_search(v).is_ok()).count()!=1{return None;}
    if a.rows.is_empty()||b.rows.is_empty(){return None;}
    let width=a.rows.values().next()?.len();
    if width>MAX_CHANNELS||b.rows.values().next()?.len()!=width{return None;}
    // Validate the boundary mapping. Every retained coordinate
    // remains distinct; no quotient of observable keys is allowed.
    if projection.len()!=scope.len()||scope.len()!=a.scope.len().checked_add(b.scope.len())?.checked_sub(2)?{return None;}
    let residual=projection.iter().map(|&(left,i)|{
        let (s,k)=if left{(&a.scope,ka)}else{(&b.scope,kb)};
        if i>=s.len()||i==k{return None;}
        Some((left,i-usize::from(i>k)))
    }).collect::<Option<Vec<_>>>()?;
    let a=collect(a,ka,width,work)?;
    let b=collect(b,kb,width,work)?;
    if a.natural!=b.natural{return None;}
    let first=a.domain.0.max(b.domain.0);let last=a.domain.1.min(b.domain.1);
    if first>last{return None;}
    let n=usize::try_from(last-first).ok()?.checked_add(1)?;
    if n<8{return None;}
    // Original logical per-key products and any partial sum are
    // bounded before reassociation. Natural channels may use the
    // wider u128 domain on the original path; we conservatively
    // decline those outside the signed coefficient kernel's range.
    for (&x,&y) in a.max.iter().zip(&b.max){
        if x.checked_mul(y)?.checked_mul(n as u128)?>i128::MAX as u128{return None;}
    }
    let cells=a.groups.len().checked_mul(b.groups.len())?;
    let ordinary=cells.checked_mul(n)?.checked_mul(scope.len().checked_add(1)?.checked_add(width)?)?;
    let output=cells.checked_mul(scope.len().checked_add(8)?.checked_add(width.checked_mul(10)?)?)?;
    let folding=a.groups.len().checked_mul(width)?.checked_mul(18)?;
    let cost=output.checked_add(folding)?.checked_add(512)?;
    if (before-*work).checked_add(cost)? >= ordinary-ordinary/4{return None;}
    charge(work,cost)?;
    let (_,h)=crate::dependency::observation_gram(a.domain,b.domain)?;
    let mut rows=WeightRows::new();
    for (x,g) in &a.groups{
        let folded=g.lanes.iter().map(|l|fold(l.c,&h)).collect::<Option<Vec<Coeff>>>()?;
        for (y,r) in &b.groups{
            let values=folded.iter().zip(&r.lanes).zip(&a.natural).map(|((&c,l),&natural)|{
                let v=dot(c,l.c)?;
                if natural{Some(ChannelValue::Natural(u128::try_from(v).ok()?))}
                else{Some(ChannelValue::Signed(v))}
            }).collect::<Option<Vec<_>>>()?;
            let key=residual.iter().map(|&(left,i)|if left{x[i]}else{y[i]}).collect::<Vec<_>>();
            // Support is present even when all weights are zero, or
            // when no numerical channels were requested at all.
            if rows.insert(key,Weight::from(values)).is_some(){return None;}
        }
    }
    // Existing bounded dictionary preserves exact typed equality and
    // may share convergent output vectors. No required budget depends
    // on optional dictionary admission.
    let mut pool=WeightPool::default();
    for v in rows.values_mut(){
        if *work==0{break;}
        *work-=1;*v=pool.intern(v.clone(),work);
    }
    Some(rows)
}

#[cfg(test)]
mod tests{
    use super::*;
    use ChannelValue::{Natural,Signed};
    fn factors()->(Support,Support){
        let a=Support{scope:vec![0,2],rows:(0..24u64).flat_map(|x|
            (10..138u64).map(move |k|{
                let i=(k-10) as i128;
                (vec![x,k],Weight::from(vec![Natural(1+i as u128),Signed(x as i128-i),Signed(0)]))
            })).collect()};
        let b=Support{scope:vec![1,2],rows:(0..24u64).flat_map(|y|
            (22..150u64).map(move |k|{
                let i=(k-22) as i128;
                (vec![y,k],Weight::from(vec![Natural(2+i as u128),Signed(y as i128+i*i),Signed(0)]))
            })).collect()};
        (a,b)
    }
    #[test]
    fn shifted_polynomial_interface_equals_original_sparse_join(){
        let (a,b)=factors();let mut work=8_388_608;
        let got=contract(&a,&b,(1,1),&[0,1],&[(true,0),(false,0)],2,&mut work).unwrap();
        assert_eq!(got.len(),24*24);
        for x in 0..24u64{for y in 0..24u64{
            let mut count=0u128;let mut sum=0i128;
            for k in 22..138{
                let i=k-10;let j=k-22;
                count+=(1+i as u128)*(2+j as u128);
                sum+=(x as i128-i as i128)*(y as i128+(j as i128).pow(2));
            }
            assert_eq!(got[&vec![x,y]].to_vec(),vec![Natural(count),Signed(sum),Signed(0)]);
        }}
        let actual=a.join(b,&[2],&mut work).unwrap();
        assert_eq!(actual.rows,got);
    }
    #[test]
    fn support_only_zero_and_irregular_inputs(){
        let (mut a,mut b)=factors();
        for w in a.rows.values_mut().chain(b.rows.values_mut()){*w=Weight::from(Vec::new());}
        let mut work=8_388_608;
        let got=contract(&a,&b,(1,1),&[0,1],&[(true,0),(false,0)],2,&mut work).unwrap();
        assert_eq!(got.len(),576);assert!(got.values().all(|w|w.len()==0));
        a.rows.remove(&vec![1,30]);
        assert!(contract(&a,&b,(1,1),&[0,1],&[(true,0),(false,0)],2,&mut work).is_none());
        let (mut a,b)=factors();
        a.rows.insert(vec![0,50],Weight::from(vec![Natural(4),Signed(7),Signed(0)]));
        assert!(contract(&a,&b,(1,1),&[0,1],&[(true,0),(false,0)],2,&mut work).is_none());
        let (mut a,b)=factors();
        for w in a.rows.values_mut(){*w=Weight::from(vec![Natural(u128::MAX),Signed(0),Signed(0)]);}
        assert!(contract(&a,&b,(1,1),&[0,1],&[(true,0),(false,0)],2,&mut work).is_none());
    }
}
