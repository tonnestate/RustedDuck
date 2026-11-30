//! Tensor-product Newton contraction on two or three hidden axes.
//! Degree <=2 on each axis (mixed terms allowed). The entire input
//! rectangle and every original observation are certified. The
//! Kronecker Gram matrix is never constructed: apply one 3x3 mode at
//! a time. No claim of rank-one separability is needed.
use super::{Support,WeightRows,Weight,ChannelValue,WeightPool,charge,MAX_CHANNELS,MAX_GROUPS};
use crate::{Key,Var};
use std::collections::BTreeMap;
mod train;
mod direct;

const MAX_DOMAIN:usize=32768;
type Domain=Vec<(Key,Key)>;
type Gram=[[i128;3];3];
struct Group{coeff:Vec<Vec<i128>>,sparse:Vec<Vec<(usize,i128)>>}
struct Certified{domain:Domain,groups:BTreeMap<Vec<Key>,Group>,natural:Vec<bool>,max:Vec<u128>}
fn dims(d:&Domain)->Option<Vec<usize>>{
    d.iter().map(|&(a,b)|usize::try_from(b.checked_sub(a)?).ok()?.checked_add(1)).collect()
}
fn volume(d:&[usize])->Option<usize>{d.iter().try_fold(1usize,|s,&n|s.checked_mul(n))}
fn stride(d:usize,axis:usize)->usize{3usize.pow((d-axis-1) as u32)}
fn digits(mut i:usize,d:usize)->Vec<usize>{
    let mut v=vec![0;d];
    for x in v.iter_mut().rev(){*x=i%3;i/=3;}
    v
}
fn boundary(key:&[Key],inner:&[usize])->Vec<Key>{
    key.iter().enumerate().filter_map(|(i,&v)|inner.binary_search(&i).is_err().then_some(v)).collect()
}
fn full_key(outer:&[Key],inner:&[usize],coords:&[Key])->Option<Vec<Key>>{
    let mut o=outer.iter();let mut k=Vec::with_capacity(outer.len()+inner.len());
    for i in 0..outer.len()+inner.len(){
        k.push(match inner.binary_search(&i){Ok(j)=>*coords.get(j)?,Err(_)=>*o.next()?});
    }
    Some(k)
}
fn integer(v:ChannelValue)->Option<(bool,i128)>{
    match v{ChannelValue::Natural(v)=>Some((true,i128::try_from(v).ok()?)),ChannelValue::Signed(v)=>Some((false,v))}
}
fn binomial(i:usize)->Option<[i128;3]>{
    let i=i128::try_from(i).ok()?;
    Some([1,i,i.checked_mul(i.checked_sub(1)?)?.checked_div(2)?])
}
/// Exact conversion from a 3^d grid of samples to Newton
/// coefficients, by independent finite differences along each axis.
fn differences(v:&mut [i128],d:usize)->Option<()>{
    if v.len()!=3usize.pow(d as u32){return None;}
    for axis in 0..d{
        let step=stride(d,axis);
        for block in (0..v.len()).step_by(3*step){
            for j in block..block+step{
                let b=v[j+step].checked_sub(v[j])?;
                let c=v[j+2*step].checked_sub(v[j+step])?.checked_sub(b)?;
                v[j+step]=b;v[j+2*step]=c;
            }
        }
    }
    Some(())
}
fn collect(s:&Support,inner:&[usize],width:usize,work:&mut usize)->Option<Certified>{
    let d=inner.len();let slots=3usize.pow(d as u32);
    let mut domain=vec![(Key::MAX,0);d];
    let mut counts=BTreeMap::<Vec<Key>,usize>::new();
    // Global bounding box plus exact unique-key cardinality proves
    // every boundary group has the same COMPLETE rectangular support.
    for (key,w) in &s.rows{
        if key.len()!=s.scope.len()||w.len()!=width{return None;}
        charge(work,4+key.len()+2*d)?;
        for (j,&i) in inner.iter().enumerate(){
            let v=*key.get(i)?;domain[j].0=domain[j].0.min(v);domain[j].1=domain[j].1.max(v);
        }
        let count=counts.entry(boundary(key,inner)).or_default();
        *count=count.checked_add(1)?;
        if *count>MAX_DOMAIN||counts.len()>MAX_GROUPS{return None;}
    }
    if counts.is_empty(){return None;}
    let shape=dims(&domain)?;
    if shape.iter().any(|&n|n<3){return None;}
    let n=volume(&shape)?;
    if n>MAX_DOMAIN||counts.values().any(|&c|c!=n){return None;}
    let mut natural=Vec::new();let mut max=vec![0u128;width];
    let mut groups=BTreeMap::new();
    // Bound all coefficient allocations before sample discovery.
    charge(work,counts.len().checked_mul(slots)?.checked_mul(1+width.checked_mul(2)?)?)?;
    for (outer,_) in counts{
        let mut coeff=vec![vec![0i128;slots];width];
        if width>0{
            charge(work,slots.checked_mul(4+s.scope.len()+width*2+d)?
                .checked_add(slots.checked_mul(width)?.checked_mul(2*d)?)?)?;
            for j in 0..slots{
                let coords=digits(j,d).iter().zip(&domain).map(|(&i,&(lo,_))|lo.checked_add(i as u64)).collect::<Option<Vec<_>>>()?;
                let key=full_key(&outer,inner,&coords)?;
                let w=s.rows.get(&key)?;
                let first=natural.is_empty();
                for (i,v) in w.iter().enumerate(){
                    let (t,v)=integer(v)?;
                    if first{natural.push(t);}else if natural.get(i)!=Some(&t){return None;}
                    coeff[i][j]=v;
                }
            }
        }
        for row in &mut coeff{differences(row,d)?;}
        let sparse=coeff.iter().map(|c|c.iter().enumerate().filter_map(|(i,&v)|(v!=0).then_some((i,v))).collect()).collect();
        groups.insert(outer,Group{coeff,sparse});
    }
    // Check ALL original values, not just interpolation samples.
    // The full box was proven above. Zero numeric lanes still carry
    // Boolean support. Typed validation uses actual scaled weights.
    for (key,w) in &s.rows{
        let g=groups.get(&boundary(key,inner))?;
        let terms=g.sparse.iter().map(Vec::len).sum::<usize>();
        charge(work,4+key.len()+width+if width==0{0}else{d*slots+terms*2})?;
        if width==0{continue;}
        let phi=inner.iter().enumerate().map(|(j,&i)|binomial(usize::try_from(key[i].checked_sub(domain[j].0)?).ok()?)).collect::<Option<Vec<_>>>()?;
        let mut basis=vec![1i128;slots];
        for (j,v) in basis.iter_mut().enumerate(){
            for axis in 0..d{*v=v.checked_mul(phi[axis][(j/stride(d,axis))%3])?;}
        }
        for (i,v) in w.iter().enumerate(){
            let (t,v)=integer(v)?;
            if natural.get(i)!=Some(&t){return None;}
            let expected=g.sparse[i].iter().try_fold(0i128,|s,&(j,c)|s.checked_add(c.checked_mul(basis[j])?))?;
            if v!=expected{return None;}
            max[i]=max[i].max(v.unsigned_abs());
        }
    }
    Some(Certified{domain,groups,natural,max})
}
/// Apply H_1 tensor ... tensor H_d by mode contractions. For S=3^d
/// this uses d*S*3 products rather than S^2 products.
fn fold(mut v:Vec<i128>,h:&[Gram])->Option<Vec<i128>>{
    let d=h.len();
    if v.len()!=3usize.pow(d as u32){return None;}
    for (axis,gram) in h.iter().enumerate(){
        let step=stride(d,axis);
        for block in (0..v.len()).step_by(3*step){
            for j in block..block+step{
                let a=[v[j],v[j+step],v[j+2*step]];
                let c=crate::database::factorized_join::observation_tensor::fold(a,gram)?;
                for k in 0..3{v[j+k*step]=c[k];}
            }
        }
    }
    Some(v)
}
pub(in crate::database::factorized_join::symbolic::multiway) fn contract(a:&Support,b:&Support,shared:&[(usize,usize)],scope:&[Var],
    projection:&[(bool,usize)],omit:&[Var],work:&mut usize)->Option<WeightRows>{
    let before=*work;let d=shared.len();
    if !(2..=3).contains(&d)||omit.len()!=d||a.rows.is_empty()||b.rows.is_empty(){return None;}
    let (ia,ib):(Vec<_>,Vec<_>)=shared.iter().copied().unzip();
    if ia.windows(2).any(|p|p[0]>=p[1])||ib.windows(2).any(|p|p[0]>=p[1]){return None;}
    for (j,&(x,y)) in shared.iter().enumerate(){
        if a.scope.get(x)!=omit.get(j)||b.scope.get(y)!=omit.get(j){return None;}
    }
    if a.scope.iter().filter(|v|b.scope.binary_search(v).is_ok()).count()!=d{return None;}
    if projection.len()!=scope.len()||scope.len()!=a.scope.len().checked_add(b.scope.len())?.checked_sub(2*d)?{return None;}
    let residual=projection.iter().map(|&(left,i)|{
        let (s,k)=if left{(&a.scope,&ia)}else{(&b.scope,&ib)};
        if i>=s.len(){return None;}
        match k.binary_search(&i){Ok(_)=>None,Err(j)=>Some((left,i-j))}
    }).collect::<Option<Vec<_>>>()?;
    let width=a.rows.values().next()?.len();
    if width>MAX_CHANNELS||b.rows.values().next()?.len()!=width{return None;}
    // Try direct rank-one construction before allocating any dense
    // coefficient tensor. Discovery and execution share a bounded
    // trial; a declined candidate leaves the old representation path.
    if width>0&&d==3{
        let mut trial=*work/2;let budget=trial;
        let result=direct::contract(a,b,&ia,&ib,&residual,scope.len(),width,&mut trial);
        *work-=budget-trial;
        if let Some(rows)=result{return Some(rows);}
        // Rank-two slice-basis construction is optional and charged
        // separately. It never allocates a dense coefficient tensor.
        // The enclosing composite attempt already reserves half of
        // graph work for sparse fallback. Keep a smaller reserve here
        // for the original dense Newton candidate.
        let mut trial=*work-*work/8;let budget=trial;
        let result=direct::mixed::contract(a,b,&ia,&ib,&residual,scope.len(),width,&mut trial);
        *work-=budget-trial;
        if let Some(rows)=result{return Some(rows);}
    }
    let a=collect(a,&ia,width,work)?;let b=collect(b,&ib,width,work)?;
    if a.natural!=b.natural{return None;}
    let mut n=1usize;let mut h=Vec::new();
    for (&x,&y) in a.domain.iter().zip(&b.domain){
        let first=x.0.max(y.0);let last=x.1.min(y.1);
        let len=usize::try_from(last.checked_sub(first)?).ok()?.checked_add(1)?;
        n=n.checked_mul(len)?;
        if width!=0{let (_,g)=crate::dependency::observation_gram(x,y)?;h.push(g);}
    }
    if n<9{return None;}
    for (&x,&y) in a.max.iter().zip(&b.max){
        if x.checked_mul(y)?.checked_mul(n as u128)?>i128::MAX as u128{return None;}
    }
    let slots=3usize.pow(d as u32);
    let cells=a.groups.len().checked_mul(b.groups.len())?;
    let ordinary=cells.checked_mul(n)?.checked_mul(scope.len().checked_add(1)?.checked_add(width)?)?;
    let output=cells.checked_mul(scope.len().checked_add(8)?.checked_add(width.checked_mul(2*slots+2)?)?)?;
    let folding=a.groups.len().checked_mul(width)?.checked_mul(6*d*slots)?;
    let mut cost=output.checked_add(folding)?.checked_add(512*d)?;
    let plans=train::prepare(&a,&b,&h,slots,&mut cost,work)?;
    if (before-*work).checked_add(cost)? >=ordinary-ordinary/4{return None;}
    charge(work,cost)?;
    let mut rows=WeightRows::new();
    for (xi,(x,g)) in a.groups.iter().enumerate(){
        let folded=g.coeff.iter().zip(&plans).map(|(v,p)|{
            if p.is_some(){Some(None)}else{fold(v.clone(),&h).map(Some)}
        }).collect::<Option<Vec<_>>>()?;
        for (yi,(y,r)) in b.groups.iter().enumerate(){
            let values=folded.iter().zip(&r.sparse).zip(&a.natural).zip(&plans).map(|(((v,r),&t),p)|{
                let z=if let Some(p)=p{p.left[xi].inner_product(&p.right[yi])?}else{
                    let v=v.as_ref()?;
                    r.iter().try_fold(0i128,|s,&(j,c)|s.checked_add(v[j].checked_mul(c)?))?
                };
                if t{Some(ChannelValue::Natural(u128::try_from(z).ok()?))}else{Some(ChannelValue::Signed(z))}
            }).collect::<Option<Vec<_>>>()?;
            let key=residual.iter().map(|&(left,i)|if left{x[i]}else{y[i]}).collect();
            if rows.insert(key,Weight::from(values)).is_some(){return None;}
        }
    }
    let mut pool=WeightPool::default();
    for v in rows.values_mut(){if *work==0{break;}*work-=1;*v=pool.intern(v.clone(),work);}
    Some(rows)
}

#[cfg(test)]
mod tests{
    use super::*;
    use ChannelValue::{Natural,Signed};
    #[test]
    fn three_axis_mode_contraction_equals_explicit_kronecker(){
        let h=[[[1,2,3],[4,5,6],[7,8,9]],[[2,0,1],[1,3,2],[4,1,1]],[[1,0,2],[3,1,2],[0,2,4]]];
        let a=(0..27).map(|i|i as i128-13).collect::<Vec<_>>();
        let got=fold(a.clone(),&h).unwrap();
        for (j,&v) in got.iter().enumerate(){
            let y=digits(j,3);
            let expected=a.iter().enumerate().map(|(i,&c)|{
                let x=digits(i,3);c*(0..3).map(|k|h[k][x[k]][y[k]]).product::<i128>()
            }).sum::<i128>();
            assert_eq!(v,expected);
        }
    }
    fn factors()->(Support,Support){
        let a=Support{scope:vec![0,2,3],rows:(0..64u64).flat_map(|x|(0..16u64).flat_map(move|i|(0..16u64).map(move|j|
            (vec![x,i,j],Weight::from(vec![Natural(1+i as u128*j as u128),Signed(x as i128-i as i128*j as i128)]))))).collect()};
        let b=Support{scope:vec![1,2,3],rows:(0..64u64).flat_map(|y|(2..18u64).flat_map(move|i|(1..17u64).map(move|j|
            (vec![y,i,j],Weight::from(vec![Natural(1+(i-2) as u128),Signed(y as i128+(j-1) as i128*(i-2) as i128)]))))).collect()};
        (a,b)
    }
    #[test]
    fn composite_mixed_polynomials_preserve_all_output_coordinates(){
        let (a,b)=factors();let mut work=8_388_608;
        let got=contract(&a,&b,&[(1,1),(2,2)],&[0,1],&[(true,0),(false,0)],&[2,3],&mut work).unwrap();
        assert_eq!(got.len(),4096);
        for x in 0..64u64{for y in 0..64u64{
            let mut n=0u128;let mut z=0i128;
            for i in 2..16u64{for j in 1..16u64{
                n+=(1+i as u128*j as u128)*(1+(i-2) as u128);
                z+=(x as i128-i as i128*j as i128)*(y as i128+(j-1) as i128*(i-2) as i128);
            }}
            assert_eq!(got[&vec![x,y]].to_vec(),vec![Natural(n),Signed(z)]);
        }}
        let mut work=8_388_608;
        let actual=a.join(b,&[2,3],&mut work).unwrap();
        assert_eq!(actual.rows,got);
    }
    #[test]
    fn rejects_missing_grid_point_or_nonpolynomial_and_accepts_boolean(){
        let (mut a,mut b)=factors();let mut work=8_388_608;
        for v in a.rows.values_mut().chain(b.rows.values_mut()){*v=Weight::from(Vec::new());}
        assert_eq!(contract(&a,&b,&[(1,1),(2,2)],&[0,1],&[(true,0),(false,0)],&[2,3],&mut work).unwrap().len(),4096);
        a.rows.remove(&vec![4,7,9]);
        assert!(collect(&a,&[1,2],0,&mut work).is_none());
        let (mut a,_)=factors();
        a.rows.insert(vec![4,7,9],Weight::from(vec![Natural(1),Signed(0)]));
        assert!(collect(&a,&[1,2],2,&mut work).is_none());
    }
}
