//! Direct bounded sum of separable Newton tensors on three axes.
//! Choose up to two primitive independent first-axis sample columns.
//! Recover integer suffix coordinates by checked Cramer's rule, then
//! construct separable suffix polynomials from axial samples. Full
//! support and every logical value are independently certified.
//! A general rank-two tensor need not admit this particular integer
//! basis; rejection is not a rank lower bound.
use super::{RankOne,primitive,transform,inner};
use super::super::{Support,WeightRows,Weight,ChannelValue,Domain,charge,
    boundary,full_key,integer,binomial,dims,volume,MAX_DOMAIN,MAX_GROUPS};
use crate::Key;
use crate::database::factorized_join::observation_tensor::dot;
use std::collections::BTreeMap;

const D:usize=3;
const MAX_TERMS:usize=2;
type Mixed=Vec<RankOne>;
type Column=[i128;3];
struct Certified{
    domain:Domain,
    groups:BTreeMap<Vec<Key>,Vec<Mixed>>,
    natural:Vec<bool>,
    max:Vec<u128>,
}
fn normalize(v:Column,work:&mut usize)->Option<Column>{
    let mut gcd=0u128;
    for x in v{
        let mut y=x.unsigned_abs();
        while y!=0{charge(work,1)?;let r=gcd%y;gcd=y;y=r;}
    }
    if gcd==0{return Some([0;3]);}
    let divisor=i128::try_from(gcd).ok()?;
    Some([v[0].checked_div(divisor)?,v[1].checked_div(divisor)?,v[2].checked_div(divisor)?])
}
fn determinant(a:Column,b:Column,i:usize,j:usize)->Option<i128>{
    a[i].checked_mul(b[j])?.checked_sub(a[j].checked_mul(b[i])?)
}
fn independent(a:Column,b:Column)->Option<Option<(usize,usize,i128)>>{
    for i in 0..3{for j in i+1..3{
        let d=determinant(a,b,i,j)?;
        if d!=0{return Some(Some((i,j,d)));}
    }}
    Some(None)
}
fn div_exact(a:i128,b:i128)->Option<i128>{
    if b==0||a.checked_rem(b)?!=0{return None;}
    a.checked_div(b)
}
fn newton(v:Column)->Option<Column>{
    let d=v[1].checked_sub(v[0])?;
    Some([v[0],d,v[2].checked_sub(v[1])?.checked_sub(d)?])
}
struct Basis{columns:Vec<Column>,pivot:Option<(usize,usize,i128)>}
impl Basis{
    fn new()->Self{Self{columns:Vec::new(),pivot:None}}
    fn add(&mut self,v:Column,work:&mut usize)->Option<()>{
        if v==[0;3]{return Some(());}
        let v=normalize(v,work)?;
        if let Some(&a)=self.columns.first(){
            charge(work,12)?;
            if let Some(p)=independent(a,v)?{
                self.columns.push(v);self.pivot=Some(p);
            }
        }else{self.columns.push(v);}
        Some(())
    }
    fn coordinates(&self,v:Column,work:&mut usize)->Option<[i128;2]>{
        charge(work,24)?;
        let c=match self.columns.as_slice(){
            []=>[0,0],
            [a]=>{
                let i=a.iter().position(|&x|x!=0)?;
                [div_exact(v[i],a[i])?,0]
            },
            [a,b]=>{
                let (i,j,d)=self.pivot?;
                [div_exact(determinant(v,*b,i,j)?,d)?,
                 div_exact(determinant(*a,v,i,j)?,d)?]
            },
            _=>return None,
        };
        // Verify all three entries, not only the two pivot rows.
        for (i,&expected) in v.iter().enumerate(){
            let z=self.columns.iter().zip(c).try_fold(0i128,|s,(a,b)|s.checked_add(a[i].checked_mul(b)?))?;
            if z!=expected{return None;}
        }
        Some(c)
    }
}
struct Samples<'a>{
    s:&'a Support,inner:&'a [usize],outer:&'a [Key],domain:&'a Domain,lane:usize,natural:bool,
}
impl Samples<'_>{
    fn column(&self,y:Key,z:Key,work:&mut usize)->Option<Column>{
        let mut v=[0;3];
        let width=self.s.rows.values().next()?.len();
        for (i,value) in v.iter_mut().enumerate(){
            charge(work,5+self.s.scope.len()+width)?;
            let coords=[self.domain[0].0.checked_add(i as u64)?,y,z];
            let key=full_key(self.outer,self.inner,&coords)?;
            let (t,z)=integer(self.s.rows.get(&key)?.iter().nth(self.lane)?)?;
            if t!=self.natural{return None;}
            *value=z;
        }
        Some(v)
    }
    fn suffix(&self,basis:&Basis,y:Key,z:Key,work:&mut usize)->Option<[i128;2]>{
        basis.coordinates(self.column(y,z,work)?,work)
    }
}
fn construct(s:&Samples<'_>,work:&mut usize)->Option<Mixed>{
    let mut basis=Basis::new();
    let y0=s.domain[1].0;let z0=s.domain[2].0;
    'discover:for y in 0..3u64{for z in 0..3u64{
        let col=s.column(y0.checked_add(y)?,z0.checked_add(z)?,work)?;
        basis.add(col,work)?;
        if basis.columns.len()==MAX_TERMS{break 'discover;}
    }}
    if basis.columns.is_empty(){return Some(Vec::new());}
    // Find a nonzero suffix pivot independently for each basis column.
    // No sample grid or coefficient tensor is retained.
    let mut pivots=[None;MAX_TERMS];
    'pivots:for y in 0..3u64{for z in 0..3u64{
        let y=y0.checked_add(y)?;let z=z0.checked_add(z)?;
        let c=s.suffix(&basis,y,z,work)?;
        for j in 0..basis.columns.len(){
            if c[j]!=0&&pivots[j].is_none(){pivots[j]=Some((y,z,c[j]));}
        }
        if pivots[..basis.columns.len()].iter().all(Option::is_some){break 'pivots;}
    }}
    let mut out=Vec::new();
    for (j,&col) in basis.columns.iter().enumerate(){
        let (y,z,value)=pivots[j]?;
        let mut ys=[0;3];let mut zs=[0;3];
        for i in 0..3{
            ys[i]=s.suffix(&basis,y0.checked_add(i as u64)?,z,work)?[j];
            zs[i]=s.suffix(&basis,y,z0.checked_add(i as u64)?,work)?[j];
        }
        let a=primitive(ys,work)?;let b=primitive(zs,work)?;
        charge(work,30)?;
        let pa=dot(a,binomial(usize::try_from(y-y0).ok()?)?)?;
        let pb=dot(b,binomial(usize::try_from(z-z0).ok()?)?)?;
        let scale=div_exact(value,pa.checked_mul(pb)?)?;
        let mut first=newton(col)?;
        for v in &mut first{*v=v.checked_mul(scale)?;}
        out.push(vec![first,a,b]);
    }
    Some(out)
}
fn collect(s:&Support,inner:&[usize],width:usize,work:&mut usize)->Option<Certified>{
    if inner.len()!=D||width==0{return None;}
    let mut domain=vec![(Key::MAX,0);D];
    let mut counts=BTreeMap::<Vec<Key>,usize>::new();
    let mut natural=None::<Vec<bool>>;let mut max=vec![0u128;width];
    for (key,w) in &s.rows{
        if key.len()!=s.scope.len()||w.len()!=width{return None;}
        charge(work,4+key.len()+2*D+3*width)?;
        for (j,&i) in inner.iter().enumerate(){
            let k=*key.get(i)?;domain[j].0=domain[j].0.min(k);domain[j].1=domain[j].1.max(k);
        }
        let count=counts.entry(boundary(key,inner)).or_default();
        *count=count.checked_add(1)?;
        if *count>MAX_DOMAIN||counts.len()>MAX_GROUPS{return None;}
        let first=natural.is_none();let types=natural.get_or_insert_with(||Vec::with_capacity(width));
        for (i,v) in w.iter().enumerate(){
            let (t,z)=integer(v)?;
            if first{types.push(t);}else if types.get(i)!=Some(&t){return None;}
            max[i]=max[i].max(z.unsigned_abs());
        }
    }
    let natural=natural?;
    let shape=dims(&domain)?;
    if shape.iter().any(|&n|n<3){return None;}
    let size=volume(&shape)?;
    if size>MAX_DOMAIN||counts.values().any(|&n|n!=size){return None;}
    charge(work,counts.len().checked_mul(width)?.checked_mul(3*D*MAX_TERMS+4)?)?;
    let mut groups=BTreeMap::new();
    for (outer,_) in counts{
        let mut lanes=Vec::with_capacity(width);
        for (lane,&t) in natural.iter().enumerate(){
            lanes.push(construct(&Samples{s,inner,outer:&outer,domain:&domain,lane,natural:t},work)?);
        }
        groups.insert(outer,lanes);
    }
    // Cache only univariate polynomial evaluations for certification.
    // The total length per term is the SUM of axis lengths, not
    // their Cartesian product. This avoids repeating Newton dot
    // products at every full-grid coordinate.
    type AxisValues=Vec<Vec<i128>>;
    let axis_cells=shape.iter().sum::<usize>();
    let mut tables=BTreeMap::<Vec<Key>,Vec<Vec<AxisValues>>>::new();
    for (key,g) in &groups{
        let terms=g.iter().map(Vec::len).sum::<usize>();
        charge(work,terms.checked_mul(axis_cells)?.checked_mul(10)?.checked_add(width+key.len())?)?;
        let t=g.iter().map(|lane|{
            lane.iter().map(|term|{
                term.iter().zip(&shape).map(|(&c,&n)|{
                    (0..n).map(|i|dot(c,binomial(i)?)).collect::<Option<Vec<_>>>()
                }).collect::<Option<AxisValues>>()
            }).collect::<Option<Vec<_>>>()
        }).collect::<Option<Vec<_>>>()?;
        tables.insert(key.clone(),t);
    }
    // Complete rectangle and independent full-value certificate.
    // A candidate agreeing only with discovery samples is rejected.
    for (key,w) in &s.rows{
        let g=tables.get(&boundary(key,inner))?;
        let terms=g.iter().map(Vec::len).sum::<usize>();
        charge(work,4+key.len()+D+width+terms*6)?;
        let i=usize::try_from(key[inner[0]]-domain[0].0).ok()?;
        let j=usize::try_from(key[inner[1]]-domain[1].0).ok()?;
        let k=usize::try_from(key[inner[2]]-domain[2].0).ok()?;
        for (c,v) in g.iter().zip(w.iter()){
            let (_,z)=integer(v)?;
            let expected=c.iter().try_fold(0i128,|s,t|{
                s.checked_add(t[0][i].checked_mul(t[1][j])?.checked_mul(t[2][k])?)
            })?;
            if expected!=z{return None;}
        }
    }
    drop(tables);
    Some(Certified{domain,groups,natural,max})
}
fn mixed_inner(a:&Mixed,b:&Mixed)->Option<i128>{
    let mut sum=0i128;
    for x in a{for y in b{sum=sum.checked_add(inner(x,y)?)?;}}
    Some(sum)
}
pub(in crate::database::factorized_join::symbolic::multiway::interface::product) fn contract(
    a:&Support,b:&Support,ia:&[usize],ib:&[usize],residual:&[(bool,usize)],scope_width:usize,width:usize,work:&mut usize
)->Option<WeightRows>{
    let before=*work;
    let a=collect(a,ia,width,work)?;let b=collect(b,ib,width,work)?;
    if a.natural!=b.natural{return None;}
    let mut n=1usize;let mut h=Vec::new();
    for (&x,&y) in a.domain.iter().zip(&b.domain){
        charge(work,512)?;
        let (len,g)=crate::dependency::observation_gram(x,y)?;
        n=n.checked_mul(len)?;h.push(g);
    }
    if n<9{return None;}
    for (&x,&y) in a.max.iter().zip(&b.max){
        if x.checked_mul(y)?.checked_mul(n as u128)?>i128::MAX as u128{return None;}
    }
    let cells=a.groups.len().checked_mul(b.groups.len())?;
    let ordinary=cells.checked_mul(n)?.checked_mul(scope_width.checked_add(1+width)?)?;
    // Exact term counts across both sides, without visiting pairs.
    charge(work,(a.groups.len()+b.groups.len()).checked_mul(width)?)?;
    let mut left_terms=vec![0usize;width];let mut right_terms=vec![0usize;width];
    for g in a.groups.values(){for (n,lane) in left_terms.iter_mut().zip(g){*n=n.checked_add(lane.len())?;}}
    for g in b.groups.values(){for (n,lane) in right_terms.iter_mut().zip(g){*n=n.checked_add(lane.len())?;}}
    let pairs=left_terms.iter().zip(&right_terms).try_fold(0usize,|s,(&a,&b)|s.checked_add(a.checked_mul(b)?))?;
    let output=cells.checked_mul(scope_width.checked_add(8+2*width)?)?;
    let fold_cost=left_terms.iter().sum::<usize>().checked_mul(18*D)?;
    let cost=output.checked_add(fold_cost)?.checked_add(pairs.checked_mul(8*D+2)?)?;
    if (before-*work).checked_add(cost)? >=ordinary-ordinary/4{return None;}
    charge(work,cost)?;
    let mut out=WeightRows::new();
    for (x,g) in &a.groups{
        let folded=g.iter().map(|lane|lane.iter().map(|c|transform(c,&h)).collect::<Option<Mixed>>()).collect::<Option<Vec<_>>>()?;
        for (y,r) in &b.groups{
            let values=folded.iter().zip(r).zip(&a.natural).map(|((l,r),&t)|{
                let z=mixed_inner(l,r)?;
                if t{Some(ChannelValue::Natural(u128::try_from(z).ok()?))}
                else{Some(ChannelValue::Signed(z))}
            }).collect::<Option<Vec<_>>>()?;
            let key=residual.iter().map(|&(l,i)|if l{x[i]}else{y[i]}).collect();
            if out.insert(key,Weight::from(values)).is_some(){return None;}
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests{
    use super::*;
    use ChannelValue::{Natural,Signed};
    fn factor(var:u32,shift:u64,groups:u64,size:u64)->Support{
        let mut rows=WeightRows::new();
        for x in 0..groups{for i in 0..size{for j in 0..size{for k in 0..size{
            let (a,b,c)=(i as i128,j as i128,k as i128);
            let z=(a+1)*(b+1)*c+(1+a*a)*b*(c-1).pow(2);
            rows.insert(vec![x,i+shift,j+shift,k+shift],Weight::from(vec![
                Natural((z*(1+x as i128)) as u128),Signed(0)]));
        }}}}
        Support{scope:vec![var,2,3,4],rows}
    }
    #[test]
    fn exact_rank_two_and_full_verification(){
        let mut a=factor(0,0,4,5);let mut work=2_000_000;
        let t=collect(&a,&[1,2,3],2,&mut work).unwrap();
        for lanes in t.groups.values(){
            assert_eq!(lanes[0].len(),2);
            assert!(lanes[1].is_empty());
            assert_eq!(lanes[0].iter().map(|x|x.len()*3).sum::<usize>(),18);
        }
        // Outside the discovery sample cube.
        a.rows.insert(vec![0,4,4,4],Weight::from(vec![Natural(1),Signed(0)]));
        assert!(collect(&a,&[1,2,3],2,&mut work).is_none());
        let mut a=factor(0,0,4,5);a.rows.remove(&vec![1,4,4,4]);
        assert!(collect(&a,&[1,2,3],2,&mut work).is_none());
        assert!(collect(&a,&[1,2,3],2,&mut 0).is_none());
    }
    #[test]
    fn mixed_shifted_contraction_matches_enumeration(){
        let a=factor(0,0,64,8);let b=factor(1,1,64,8);
        let got=contract(&a,&b,&[1,2,3],&[1,2,3],&[(true,0),(false,0)],2,2,&mut 16_777_216).unwrap();
        assert_eq!(got.len(),4096);
        for x in [0,3,63]{for y in [0,7,63]{
            let mut n=0u128;
            for i in 1..8{for j in 1..8{for k in 1..8{
                let x=a.rows[&vec![x,i,j,k]].to_vec()[0];
                let y=b.rows[&vec![y,i,j,k]].to_vec()[0];
                if let (Natural(x),Natural(y))=(x,y){n+=x*y;}else{panic!("natural");}
            }}}
            assert_eq!(got[&vec![x,y]].to_vec(),vec![Natural(n),Signed(0)]);
        }}
    }
    #[test]
    fn bounded_profitable_mixed_rank_candidate(){
        let (mut a,mut b)=(factor(0,0,64,5),factor(1,0,64,5));
        for w in a.rows.values_mut().chain(b.rows.values_mut()){
            *w=Weight::from(vec![w.to_vec()[0]]);
        }
        let mut work=1_600_000;
        let got=contract(&a,&b,&[1,2,3],&[1,2,3],&[(true,0),(false,0)],2,1,&mut work).unwrap();
        assert_eq!(got.len(),4096);
        let expected=a.rows.iter().filter(|(k,_)|k[0]==0).map(|(_,w)|{
            let Natural(x)=w.to_vec()[0]else{panic!("natural");};x*x
        }).sum::<u128>();
        assert_eq!(got[&vec![0,0]].to_vec(),vec![Natural(expected)]);
    }
    #[test]
    fn basis_rejects_fractional_and_third_independent_column(){
        let mut b=Basis::new();let mut w=10000;
        b.add([1,1,0],&mut w).unwrap();b.add([1,-1,0],&mut w).unwrap();
        assert_eq!(b.coordinates([2,0,0],&mut w),Some([1,1]));
        assert!(b.coordinates([1,0,0],&mut w).is_none());
        assert!(b.coordinates([0,0,1],&mut w).is_none());
    }
}
