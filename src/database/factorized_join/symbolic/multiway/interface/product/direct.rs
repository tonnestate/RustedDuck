//! Direct rank-one tensor-train construction from actual support
//! values. No 3^d sample grid or coefficient array is allocated.
//! Three samples on each axis through a nonzero pivot give a
//! candidate primitive integer polynomial; all original values are
//! then independently checked. The dense Newton path remains the
//! fallback for nonseparable or arithmetically unsafe inputs.
use super::{Support,WeightRows,Weight,ChannelValue,Domain,Gram,charge,
    boundary,full_key,integer,binomial,dims,volume,MAX_DOMAIN,MAX_GROUPS};
use crate::Key;
use crate::database::factorized_join::observation_tensor::{fold,dot};
use std::collections::BTreeMap;
pub(super) mod mixed;

type RankOne=Vec<[i128;3]>;
struct Discovery{
    n:usize,
    // At most one pivot per channel, not one per grid point.
    pivots:Vec<Option<(Vec<Key>,i128)>>,
}
struct Certified{
    domain:Domain,
    groups:BTreeMap<Vec<Key>,Vec<RankOne>>,
    natural:Vec<bool>,
    max:Vec<u128>,
}
fn primitive(samples:[i128;3],work:&mut usize)->Option<[i128;3]>{
    let mut gcd=0u128;
    for x in samples{
        let mut y=x.unsigned_abs();
        while y!=0{charge(work,1)?;let r=gcd%y;gcd=y;y=r;}
    }
    let gcd=i128::try_from(gcd).ok()?;
    if gcd==0{return None;}
    let a=samples[0].checked_div(gcd)?;
    let b=samples[1].checked_div(gcd)?;
    let c=samples[2].checked_div(gcd)?;
    let d=b.checked_sub(a)?;
    Some([a,d,c.checked_sub(b)?.checked_sub(d)?])
}
fn eval(c:&RankOne,phi:&[[i128;3]])->Option<i128>{
    if c.len()!=phi.len(){return None;}
    c.iter().zip(phi).try_fold(1i128,|s,(&c,&p)|s.checked_mul(dot(c,p)?))
}
fn phi_at(key:&[Key],domain:&Domain)->Option<Vec<[i128;3]>>{
    if key.len()!=domain.len(){return None;}
    key.iter().zip(domain).map(|(&k,&(lo,hi))|{
        if k<lo||k>hi{return None;}
        binomial(usize::try_from(k-lo).ok()?)
    }).collect()
}
/// For integer separable values on the entire sample grid, each
/// primitive sample vector has gcd 1. Their product therefore also
/// has gcd 1, so the common scale is an integer. A candidate whose
/// pivot does not divide exactly is simply not admitted.
fn construct(s:&Support,inner:&[usize],outer:&[Key],domain:&Domain,lane:usize,
    natural:bool,pivot:Option<&(Vec<Key>,i128)>,work:&mut usize)->Option<RankOne>{
    let d=domain.len();
    charge(work,4*d)?;
    let Some((point,value))=pivot else{
        let mut c=vec![[1,0,0];d];c[0]=[0;3];return Some(c);
    };
    let mut c=Vec::with_capacity(d);
    let mut coords=point.clone();
    for axis in 0..d{
        let mut samples=[0i128;3];
        for (i,v) in samples.iter_mut().enumerate(){
            charge(work,5+s.scope.len()+s.rows.values().next()?.len())?;
            coords[axis]=domain[axis].0.checked_add(i as u64)?;
            let key=full_key(outer,inner,&coords)?;
            let (t,z)=integer(s.rows.get(&key)?.iter().nth(lane)?)?;
            if t!=natural{return None;}
            *v=z;
        }
        coords[axis]=point[axis];
        c.push(primitive(samples,work)?);
    }
    charge(work,10*d)?;
    let denominator=eval(&c,&phi_at(point,domain)?)?;
    if denominator==0||value.checked_rem(denominator)?!=0{return None;}
    let scale=value.checked_div(denominator)?;
    for v in &mut c[0]{*v=v.checked_mul(scale)?;}
    Some(c)
}
/// Necessary rank-one condition: all first-axis sample columns of a
/// separable tensor are proportional. Reject a witnessed nonzero
/// minor before scanning the complete support. This is only a filter:
/// passing it does not certify rank one; collect still checks every row.
/// Missing samples or checked arithmetic failure decline this optional path.
fn rank_one_preflight(s:&Support,inner:&[usize],work:&mut usize)->Option<()>{
    if inner.len()!=3{return None;}
    let (key,_)=s.rows.iter().next()?;
    let outer=boundary(key,inner);
    let first=[*key.get(inner[0])?,*key.get(inner[1])?,*key.get(inner[2])?];
    let mut anchor:Option<[i128;3]>=None;
    for y in 0..3u64{for z in 0..3u64{
        let mut column=[0i128;3];
        for (i,v) in column.iter_mut().enumerate(){
            charge(work,5+s.scope.len()+1)?;
            let coords=[first[0].checked_add(i as u64)?,first[1].checked_add(y)?,first[2].checked_add(z)?];
            let sample=full_key(&outer,inner,&coords)?;
            *v=integer(s.rows.get(&sample)?.iter().next()?)?.1;
        }
        if let Some(a)=anchor{
            let p=a.iter().position(|&x|x!=0)?;
            for i in 0..3{
                charge(work,3)?;
                if a[p].checked_mul(column[i])?!=a[i].checked_mul(column[p])?{return None;}
            }
        }else if column!=[0;3]{anchor=Some(column);}
    }}
    Some(())
}
fn collect(s:&Support,inner:&[usize],width:usize,work:&mut usize)->Option<Certified>{
    let d=inner.len();let mut domain=vec![(Key::MAX,0);d];
    let mut discovery=BTreeMap::<Vec<Key>,Discovery>::new();
    let mut natural=None::<Vec<bool>>;let mut max=vec![0u128;width];
    // One scan proves support cardinalities and locates nonzero
    // pivots, including polynomials vanishing at the grid origin.
    for (key,w) in &s.rows{
        if key.len()!=s.scope.len()||w.len()!=width{return None;}
        charge(work,4+key.len()+2*d+3*width)?;
        let point=inner.iter().map(|&i|key.get(i).copied()).collect::<Option<Vec<_>>>()?;
        for (r,&k) in domain.iter_mut().zip(&point){r.0=r.0.min(k);r.1=r.1.max(k);}
        let g=discovery.entry(boundary(key,inner)).or_insert_with(||Discovery{n:0,pivots:vec![None;width]});
        g.n=g.n.checked_add(1)?;
        if g.n>MAX_DOMAIN{return None;}
        let first=natural.is_none();
        let types=natural.get_or_insert_with(||Vec::with_capacity(width));
        for (i,v) in w.iter().enumerate(){
            let (t,z)=integer(v)?;
            if first{types.push(t);}else if types.get(i)!=Some(&t){return None;}
            max[i]=max[i].max(z.unsigned_abs());
            if z!=0&&g.pivots[i].is_none(){
                charge(work,d+1)?;
                g.pivots[i]=Some((point.clone(),z));
            }
        }
        if discovery.len()>MAX_GROUPS{return None;}
    }
    let natural=natural?;
    let shape=dims(&domain)?;
    if shape.iter().any(|&n|n<3){return None;}
    let size=volume(&shape)?;
    if size>MAX_DOMAIN||discovery.values().any(|g|g.n!=size){return None;}
    let mut groups=BTreeMap::new();
    for (outer,g) in discovery{
        charge(work,width.checked_mul(d*3+1)?)?;
        let lanes=g.pivots.iter().enumerate().map(|(i,p)|
            construct(s,inner,&outer,&domain,i,natural[i],p.as_ref(),work)).collect::<Option<Vec<_>>>()?;
        groups.insert(outer,lanes);
    }
    // Every logical value must match the candidate. Bounding box
    // plus unique-key cardinality proves absence of support holes.
    // The rank-one representation stores only 3*d coefficients.
    for (key,w) in &s.rows{
        charge(work,4+key.len()+d*4+width*d*8)?;
        let g=groups.get(&boundary(key,inner))?;
        let point=inner.iter().map(|&i|key[i]).collect::<Vec<_>>();
        let phi=phi_at(&point,&domain)?;
        for (i,v) in w.iter().enumerate(){
            let (_,z)=integer(v)?;
            if eval(&g[i],&phi)?!=z{return None;}
        }
    }
    Some(Certified{domain,groups,natural,max})
}
fn transform(c:&RankOne,h:&[Gram])->Option<RankOne>{
    if c.len()!=h.len(){return None;}
    c.iter().zip(h).map(|(&c,h)|fold(c,h)).collect()
}
fn inner(a:&RankOne,b:&RankOne)->Option<i128>{
    if a.len()!=b.len(){return None;}
    a.iter().zip(b).try_fold(1i128,|s,(&a,&b)|s.checked_mul(dot(a,b)?))
}
/// Exact rank-one bilinear contraction using one local Gram per
/// eliminated axis. No dense coefficient tensor or Kronecker
/// matrix is constructed, including in the discovery phase.
pub(super) fn contract(a:&Support,b:&Support,ia:&[usize],ib:&[usize],
    residual:&[(bool,usize)],scope_width:usize,width:usize,work:&mut usize)->Option<WeightRows>{
    let before=*work;
    let d=ia.len();
    if d!=3||ib.len()!=d||width==0{return None;}
    rank_one_preflight(a,ia,work)?;rank_one_preflight(b,ib,work)?;
    let a=collect(a,ia,width,work)?;let b=collect(b,ib,width,work)?;
    if a.natural!=b.natural{return None;}
    let mut n=1usize;let mut h=Vec::with_capacity(d);
    for (&x,&y) in a.domain.iter().zip(&b.domain){
        charge(work,512)?;
        let (len,g)=crate::dependency::observation_gram(x,y)?;
        n=n.checked_mul(len)?;h.push(g);
    }
    if n<9{return None;}
    // The original per-key products and running sums must fit.
    for (&x,&y) in a.max.iter().zip(&b.max){
        if x.checked_mul(y)?.checked_mul(n as u128)?>i128::MAX as u128{return None;}
    }
    let cells=a.groups.len().checked_mul(b.groups.len())?;
    let ordinary=cells.checked_mul(n)?.checked_mul(scope_width.checked_add(1+width)?)?;
    let output=cells.checked_mul(scope_width.checked_add(8+width*(8*d+2))?)?;
    let folding=a.groups.len().checked_mul(width)?.checked_mul(18*d)?;
    let cost=output.checked_add(folding)?;
    if (before-*work).checked_add(cost)? >=ordinary-ordinary/4{return None;}
    charge(work,cost)?;
    let mut out=WeightRows::new();
    for (x,g) in &a.groups{
        let folded=g.iter().map(|c|transform(c,&h)).collect::<Option<Vec<_>>>()?;
        for (y,r) in &b.groups{
            let values=folded.iter().zip(r).zip(&a.natural).map(|((l,r),&t)|{
                let z=inner(l,r)?;
                if t{Some(ChannelValue::Natural(u128::try_from(z).ok()?))}
                else{Some(ChannelValue::Signed(z))}
            }).collect::<Option<Vec<_>>>()?;
            let key=residual.iter().map(|&(l,i)|if l{x[i]}else{y[i]}).collect();
            // The complete overlapping support is independent of
            // the numerical result, including an all-zero lane.
            if out.insert(key,Weight::from(values)).is_some(){return None;}
        }
    }
    Some(out)
}
#[cfg(test)]
mod tests{
    use super::*;
    use ChannelValue::{Natural,Signed};
    fn factor(var:u32,shift:u64,n:usize)->Support{
        let mut rows=WeightRows::new();
        for x in 0..n as u64{
            for i in 0..8u64{for j in 0..8u64{for k in 0..8u64{
                let z=(i as i128)*(2-j as i128)*(k as i128-1);
                rows.insert(vec![x,i+shift,j+shift,k+shift],Weight::from(vec![
                    Natural((x as u128+1)*(i as u128+1)*(j as u128+1)*(k as u128+1)),
                    Signed((x as i128-4)*z),Signed(0)]));
            }}}
        }
        Support{scope:vec![var,2,3,4],rows}
    }
    #[test]
    fn direct_rank_one_certifies_zero_origin_and_zero_lane(){
        let a=factor(0,0,3);let mut work=8_388_608;
        let c=collect(&a,&[1,2,3],3,&mut work).unwrap();
        assert_eq!(c.groups.len(),3);
        for (key,lanes) in &c.groups{
            for i in 0..8u64{for j in 0..8u64{for k in 0..8u64{
                let p=phi_at(&[i,j,k],&c.domain).unwrap();
                let actual=a.rows[&vec![key[0],i,j,k]].to_vec();
                for (lane,v) in lanes.iter().zip(actual){
                    assert_eq!(eval(lane,&p),Some(integer(v).unwrap().1));
                    assert_eq!(lane.len()*3,9);
                }
            }}}
        }
    }
    #[test]
    fn rejects_nonseparable_or_missing_support(){
        let mut a=factor(0,0,2);let mut work=8_388_608;
        a.rows.insert(vec![0,7,7,7],Weight::from(vec![Natural(1),Signed(1),Signed(0)]));
        assert!(collect(&a,&[1,2,3],3,&mut work).is_none());
        let mut a=factor(0,0,2);a.rows.remove(&vec![1,7,7,7]);
        assert!(collect(&a,&[1,2,3],3,&mut work).is_none());
    }
    #[test]
    fn shifted_rank_one_grams(){
        let a=vec![[1,2,-1],[0,1,0],[3,-1,0]];
        let b=vec![[2,1,0],[1,1,1],[0,1,0]];
        let mut h=Vec::new();
        for _ in 0..3{h.push(crate::dependency::observation_gram((0,7),(1,8)).unwrap().1);}
        let mut expected=0i128;
        for i in 1..8usize{for j in 1..8usize{for k in 1..8usize{
            let x=[binomial(i).unwrap(),binomial(j).unwrap(),binomial(k).unwrap()];
            let y=[binomial(i-1).unwrap(),binomial(j-1).unwrap(),binomial(k-1).unwrap()];
            expected+=eval(&a,&x).unwrap()*eval(&b,&y).unwrap();
        }}}
        assert_eq!(inner(&transform(&a,&h).unwrap(),&b),Some(expected));
    }
    #[test]
    fn bounded_direct_path_admits_small_separable_profiles(){
        fn small(var:u32)->Support{
            let mut rows=WeightRows::new();
            for x in 0..64u64{for i in 0..4u64{for j in 0..4u64{for k in 0..4u64{
                rows.insert(vec![x,i,j,k],Weight::from(vec![Natural((x+1) as u128*(i+1) as u128*(j+1) as u128*(k+1) as u128)]));
            }}}}
            Support{scope:vec![var,2,3,4],rows}
        }
        let (a,b)=(small(0),small(1));
        let got=contract(&a,&b,&[1,2,3],&[1,2,3],&[(true,0),(false,0)],2,1,&mut 1_000_000).unwrap();
        assert_eq!(got.len(),4096);
        assert_eq!(got[&vec![1,2]].to_vec(),vec![Natural(6*30u128.pow(3))]);
    }
    #[test]
    fn mixed_rank_dispatch_preserves_budget_and_all_coordinates(){
        fn mixed_factor(var:u32)->Support{
            let mut rows=WeightRows::new();
            for x in 0..64u64{for i in 0..5u64{for j in 0..5u64{for k in 0..5u64{
                let (a,b,c)=(i as i128,j as i128,k as i128);
                let v=(a+1)*(b+1)*c+(1+a*a)*b*(c-1).pow(2);
                rows.insert(vec![x,i,j,k],Weight::from(vec![Natural((v*(1+x as i128)) as u128)]));
            }}}}
            Support{scope:vec![var,2,3,4],rows}
        }
        let (a,b)=(mixed_factor(0),mixed_factor(1));
        let mut probe=4096;
        assert!(rank_one_preflight(&a,&[1,2,3],&mut probe).is_none());
        assert!(probe>3000);
        let mut work=1_600_000;
        let got=super::super::contract(&a,&b,&[(1,1),(2,2),(3,3)],
            &[0,1],&[(true,0),(false,0)],&[2,3,4],&mut work).unwrap();
        let base=a.rows.iter().filter(|(k,_)|k[0]==0).map(|(_,w)|{
            let Natural(v)=w.to_vec()[0]else{panic!("natural");};v*v
        }).sum::<u128>();
        assert_eq!(got.len(),4096);
        for x in 0..64u64{for y in 0..64u64{
            assert_eq!(got[&vec![x,y]].to_vec(),vec![Natural(base*(x+1) as u128*(y+1) as u128)]);
        }}
        assert!(work>0);
    }
    #[test]
    fn rank_one_preflight_is_not_a_certificate(){
        let mut a=factor(0,0,2);
        let mut work=8_388_608;
        assert!(rank_one_preflight(&a,&[1,2,3],&mut work).is_some());
        a.rows.insert(vec![1,7,7,7],Weight::from(vec![Natural(1),Signed(1),Signed(0)]));
        assert!(rank_one_preflight(&a,&[1,2,3],&mut work).is_some());
        assert!(collect(&a,&[1,2,3],3,&mut work).is_none());
    }
    #[test]
    fn direct_bilinear_contraction_matches_enumeration(){
        let a=factor(0,0,64);let b=factor(1,0,64);
        let mut work=16_777_216;
        let got=contract(&a,&b,&[1,2,3],&[1,2,3],&[(true,0),(false,0)],2,3,&mut work).unwrap();
        assert_eq!(got.len(),64*64);
        for x in [0,4,63]{for y in [0,4,63]{
            let mut n=0u128;let mut z=0i128;
            for i in 0..8u64{for j in 0..8u64{for k in 0..8u64{
                let a=a.rows[&vec![x,i,j,k]].to_vec();
                let b=b.rows[&vec![y,i,j,k]].to_vec();
                if let (Natural(l),Natural(r))=(a[0],b[0]){n+=l*r;}else{panic!("natural");}
                if let (Signed(l),Signed(r))=(a[1],b[1]){z+=l*r;}else{panic!("signed");}
            }}}
            assert_eq!(got[&vec![x,y]].to_vec(),vec![Natural(n),Signed(z),Signed(0)]);
        }}
    }
}
