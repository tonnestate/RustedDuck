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
// Query-local shared primitive basis. The coefficient scale remains
// attached to the original group/lane; support is never deduplicated.
const MAX_SHARED_BASIS:usize=64;
type TermRef=(usize,i128);
type IndexedGroups=Vec<Vec<Vec<TermRef>>>;
struct SharedBasis{
    shapes:Vec<RankOne>,
    groups:IndexedGroups,
}
impl SharedBasis{
    fn build(c:&Certified,work:&mut usize)->Option<Self>{
        let mut ids=BTreeMap::<RankOne,usize>::new();
        let mut shapes=Vec::new();
        let mut groups=Vec::new();
        for g in c.groups.values(){
            charge(work,1+g.len())?;
            let mut lanes=Vec::with_capacity(g.len());
            for lane in g{
                let mut terms=Vec::with_capacity(lane.len());
                for term in lane{
                    charge(work,18)?;
                    let first=*term.first()?;
                    let p=normalize(first,work)?;
                    let i=p.iter().position(|&x|x!=0)?;
                    let scale=div_exact(first[i],p[i])?;
                    let mut shape=term.clone();
                    shape[0]=p;
                    // Full structural key, not an unchecked hash.
                    let id=if let Some(&id)=ids.get(&shape){id}else{
                        if shapes.len()>=MAX_SHARED_BASIS{return None;}
                        let id=shapes.len();
                        ids.insert(shape.clone(),id);
                        shapes.push(shape);
                        id
                    };
                    terms.push((id,scale));
                }
                lanes.push(terms);
            }
            groups.push(lanes);
        }
        Some(Self{shapes,groups})
    }
}
// Exact local quotient: if all other axes agree, a dependence of
// the remaining three Newton coefficients is a tensor identity.
// No dense coefficient tensor or rational approximation is needed.
fn local_coordinates(v:Column,a:Column,b:Column)->Option<[i128;2]>{
    let (i,j,d)=independent(a,b)??;
    let x=div_exact(determinant(v,b,i,j)?,d)?;
    let y=div_exact(determinant(a,v,i,j)?,d)?;
    for k in 0..3{
        if a[k].checked_mul(x)?.checked_add(b[k].checked_mul(y)?)?!=v[k]{return None;}
    }
    Some([x,y])
}
// Euclidean inner product of the implicit Newton coefficient tensors.
// Positive definiteness permits an exact zero-residual certificate,
// while separability avoids constructing any 3^D coefficient array.
const MAX_SUBSPACE_RANK:usize=8;
fn coefficient_gram(a:&RankOne,b:&RankOne,work:&mut usize)->Option<i128>{
    if a.len()!=D||b.len()!=D{return None;}
    charge(work,8*D+2)?;
    inner(a,b)
}
enum SubspaceRelation{
    Independent,
    NonIntegral,
    Exact(Vec<i128>),
}
// Fraction-free elimination of the augmented Gram matrix. Its upper
// left block is positive definite by the independent-pivot invariant.
// A zero final Schur numerator is equivalent to zero tensor residual.
fn subspace_relation(mut g:Vec<Vec<i128>>,work:&mut usize)->Option<SubspaceRelation>{
    let n=g.len().checked_sub(1)?;
    if g.iter().any(|r|r.len()!=n+1){return None;}
    let mut previous=1i128;
    for k in 0..n{
        let pivot=g[k][k];
        if pivot<=0{return None;}
        for i in k+1..=n{
            for j in k+1..=n{
                charge(work,6)?;
                let v=g[i][j].checked_mul(pivot)?.checked_sub(g[i][k].checked_mul(g[k][j])?)?;
                g[i][j]=div_exact(v,previous)?;
            }
            g[i][k]=0;
        }
        previous=pivot;
    }
    if g[n][n]>0{return Some(SubspaceRelation::Independent);}
    if g[n][n]!=0{return None;}
    let mut x=vec![0i128;n];
    for i in (0..n).rev(){
        let mut v=g[i][n];
        for j in i+1..n{
            charge(work,3)?;
            v=v.checked_sub(g[i][j].checked_mul(x[j])?)?;
        }
        charge(work,2)?;
        let Some(z)=div_exact(v,g[i][i])else{return Some(SubspaceRelation::NonIntegral);};
        x[i]=z;
    }
    Some(SubspaceRelation::Exact(x))
}
impl SharedBasis{
    fn quotient(&self,axis:usize,work:&mut usize)->Option<Self>{
        if axis>=D{return None;}
        let mut shapes:Vec<RankOne>=Vec::new();
        let mut mapping:Vec<Vec<TermRef>>=Vec::new();
        for v in &self.shapes{
            charge(work,1+3*D)?;
            let mut candidates=Vec::new();
            for (i,u) in shapes.iter().enumerate(){
                charge(work,3*D)?;
                if (0..D).all(|k|k==axis||u[k]==v[k]){candidates.push(i);}
            }
            let mut relation=None;
            'search:for (p,&i) in candidates.iter().enumerate(){
                for &j in &candidates[p+1..]{
                    charge(work,40)?;
                    if let Some([a,b])=local_coordinates(v[axis],shapes[i][axis],shapes[j][axis]){
                        relation=Some(vec![(i,a),(j,b)]);break 'search;
                    }
                }
            }
            if let Some(relation)=relation{mapping.push(relation);}
            else{
                mapping.push(vec![(shapes.len(),1)]);
                shapes.push(v.clone());
            }
        }
        self.remap(shapes,&mapping,work)
    }
    fn remap(&self,shapes:Vec<RankOne>,mapping:&[Vec<TermRef>],work:&mut usize)->Option<Self>{
        if shapes.len()>=self.shapes.len(){return None;}
        let mut groups=Vec::with_capacity(self.groups.len());
        for g in &self.groups{
            charge(work,1+g.len())?;
            let mut lanes=Vec::with_capacity(g.len());
            for lane in g{
                let mut terms=BTreeMap::<usize,i128>::new();
                for &(id,scale) in lane{
                    for &(j,factor) in mapping.get(id)?{
                        charge(work,8)?;
                        let v=terms.entry(j).or_default();
                        *v=v.checked_add(scale.checked_mul(factor)?)?;
                    }
                }
                lanes.push(terms.into_iter().filter(|&(_,v)|v!=0).collect());
            }
            groups.push(lanes);
        }
        Some(Self{shapes,groups})
    }
    fn subspace_quotient(&self,work:&mut usize)->Option<Self>{
        let mut shapes:Vec<RankOne>=Vec::new();
        let mut mapping:Vec<Vec<TermRef>>=Vec::new();
        let mut pivots:Vec<usize>=Vec::new();
        let mut gram:Vec<Vec<i128>>=Vec::new();
        for v in &self.shapes{
            let n=pivots.len();
            charge(work,(n+1).checked_mul(n+1)?)?;
            let mut augmented=gram.clone();
            let cross=pivots.iter().map(|&i|coefficient_gram(&shapes[i],v,work))
                .collect::<Option<Vec<_>>>()?;
            let norm=coefficient_gram(v,v,work)?;
            for (row,&z) in augmented.iter_mut().zip(&cross){row.push(z);}
            let mut last=cross;last.push(norm);augmented.push(last);
            match subspace_relation(augmented.clone(),work)?{
                SubspaceRelation::Exact(x)=>{
                    mapping.push(pivots.iter().copied().zip(x).filter(|&(_,v)|v!=0).collect());
                },
                kind=>{
                    let id=shapes.len();
                    mapping.push(vec![(id,1)]);
                    shapes.push(v.clone());
                    // Rationally dependent but non-integral shapes are
                    // retained, not used as independent Gram pivots.
                    if matches!(kind,SubspaceRelation::Independent)&&n<MAX_SUBSPACE_RANK{
                        pivots.push(id);
                        gram=augmented;
                    }
                }
            }
        }
        self.remap(shapes,&mapping,work)
    }
    fn reduce_subspaces(&self,work:&mut usize)->Option<Self>{
        let mut local_budget=*work/2;
        let allowance=local_budget;
        let local=self.reduce_axes(&mut local_budget);
        *work-=allowance-local_budget;
        let source=local.as_ref().unwrap_or(self);
        source.subspace_quotient(work).or(local)
    }
    fn reduce_axes(&self,work:&mut usize)->Option<Self>{
        let mut result=None;
        for axis in 0..D{
            let source=result.as_ref().unwrap_or(self);
            if let Some(next)=source.quotient(axis,work){result=Some(next);}
        }
        result
    }
    fn counts(&self,width:usize,work:&mut usize)->Option<Vec<usize>>{
        let mut counts=vec![0usize;width];
        for g in &self.groups{
            if g.len()!=width{return None;}
            charge(work,1+width)?;
            for (n,lane) in counts.iter_mut().zip(g){*n=n.checked_add(lane.len())?;}
        }
        Some(counts)
    }
}
fn shared_cost(a:&SharedBasis,b:&SharedBasis,pairs:usize)->Option<(usize,usize)>{
    let kernels=a.shapes.len().checked_mul(b.shapes.len())?;
    let prep=a.shapes.len().checked_mul(18*D)?
        .checked_add(kernels.checked_mul(8*D+2)?)?;
    Some((prep,pairs.checked_mul(6)?))
}
fn shared_pairs(a:&SharedBasis,b:&SharedBasis,width:usize,work:&mut usize)->Option<usize>{
    let x=a.counts(width,work)?;let y=b.counts(width,work)?;
    x.iter().zip(y).try_fold(0usize,|s,(&a,b)|s.checked_add(a.checked_mul(b)?))
}
struct SharedPlan{
    left:SharedBasis,
    right:SharedBasis,
    kernel:Vec<Vec<i128>>,
    execution:usize,
}
impl SharedPlan{
    fn prepare(a:&Certified,b:&Certified,h:&[super::super::Gram],pairs:usize,
        baseline:usize,work:&mut usize)->Option<Self>{
        let before=*work;
        let mut left=SharedBasis::build(a,work)?;
        let mut right=SharedBasis::build(b,work)?;
        let (mut prep,mut execute)=shared_cost(&left,&right,pairs)?;
        // Compare both complete plans, including any extra references
        // introduced by elimination and all discovery work. Retain the
        // old basis if the quotient is not cheaper.
        let mut trial=(*work/4).min(prep.checked_add(execute)?/4);
        let allowance=trial;
        let mut left_trial=trial/2;
        let left_allowance=left_trial;
        let l=left.reduce_subspaces(&mut left_trial);
        trial-=left_allowance-left_trial;
        let r=right.reduce_subspaces(&mut trial);
        let candidate=if l.is_some()||r.is_some(){
            let x=l.as_ref().unwrap_or(&left);
            let y=r.as_ref().unwrap_or(&right);
            shared_pairs(x,y,a.natural.len(),&mut trial).and_then(|p|shared_cost(x,y,p))
        }else{None};
        let spent=allowance-trial;
        *work-=spent;
        if let Some((p,e))=candidate{
            if spent.checked_add(p)?.checked_add(e)?<prep.checked_add(execute)?{
                if let Some(l)=l{left=l;}
                if let Some(r)=r{right=r;}
                prep=p;execute=e;
            }
        }
        if (before-*work).checked_add(prep)?.checked_add(execute)? >=baseline{return None;}
        charge(work,prep)?;
        let folded=left.shapes.iter().map(|t|transform(t,h)).collect::<Option<Vec<_>>>()?;
        let kernel=folded.iter().map(|t|{
            right.shapes.iter().map(|u|inner(t,u)).collect::<Option<Vec<_>>>()
        }).collect::<Option<Vec<_>>>()?;
        Some(Self{left,right,kernel,execution:execute})
    }
    fn value(&self,x:usize,y:usize,lane:usize)->Option<i128>{
        let mut z=0i128;
        for &(i,a) in self.left.groups.get(x)?.get(lane)?{
            for &(j,b) in self.right.groups.get(y)?.get(lane)?{
                let v=self.kernel.get(i)?.get(j)?.checked_mul(a)?.checked_mul(b)?;
                z=z.checked_add(v)?;
            }
        }
        Some(z)
    }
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
    let baseline=fold_cost.checked_add(pairs.checked_mul(8*D+2)?)?;
    // A failed bounded shared-basis trial leaves the certified ordinary
    // mixed-rank path available. All trial work remains charged.
    let mut trial=(*work/8).min(baseline/4);
    let allowance=trial;
    let shared=if allowance>0{
        SharedPlan::prepare(&a,&b,&h,pairs,baseline,&mut trial)
    }else{None};
    *work-=allowance-trial;
    let execution=shared.as_ref().map_or(baseline,|plan|plan.execution);
    let cost=output.checked_add(execution)?;
    if (before-*work).checked_add(cost)? >=ordinary-ordinary/4{return None;}
    charge(work,cost)?;
    let mut out=WeightRows::new();
    for (xi,(x,g)) in a.groups.iter().enumerate(){
        let folded=if shared.is_none(){
            Some(g.iter().map(|lane|lane.iter().map(|c|transform(c,&h)).collect::<Option<Mixed>>()).collect::<Option<Vec<_>>>()?)
        }else{None};
        for (yi,(y,r)) in b.groups.iter().enumerate(){
            let values=a.natural.iter().enumerate().map(|(lane,&t)|{
                let z=if let Some(plan)=&shared{
                    plan.value(xi,yi,lane)?
                }else{mixed_inner(folded.as_ref()?.get(lane)?,r.get(lane)?)?};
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
    fn shared_primitive_basis_preserves_shifted_signed_contractions(){
        let (mut a,mut b)=(factor(0,0,64,5),factor(1,1,64,5));
        for w in a.rows.values_mut().chain(b.rows.values_mut()){
            let Natural(v)=w.to_vec()[0]else{panic!("natural");};
            *w=Weight::from(vec![Natural(v),Signed(-(v as i128))]);
        }
        let mut work=8_388_608;
        let a=collect(&a,&[1,2,3],2,&mut work).unwrap();
        let b=collect(&b,&[1,2,3],2,&mut work).unwrap();
        let h=a.domain.iter().zip(&b.domain).map(|(&x,&y)|
            crate::dependency::observation_gram(x,y).unwrap().1).collect::<Vec<_>>();
        let mut trial=200_000;
        let p=SharedPlan::prepare(&a,&b,&h,32768,900_000,&mut trial).unwrap();
        assert!(p.left.shapes.len()<=4);
        assert!(p.right.shapes.len()<=4);
        for (xi,g) in a.groups.values().enumerate(){
            for (yi,r) in b.groups.values().enumerate(){
                for lane in 0..2{
                    let folded=g[lane].iter().map(|t|transform(t,&h)).collect::<Option<Mixed>>().unwrap();
                    assert_eq!(p.value(xi,yi,lane),mixed_inner(&folded,&r[lane]));
                }
            }
        }
        assert!(SharedPlan::prepare(&a,&b,&h,32768,1,&mut trial).is_none());
    }
    #[test]
    fn exact_local_quotient_preserves_tensor_and_cancels_references(){
        let a=vec![[1,0,0],[1,1,0],[1,0,1]];
        let b=vec![[0,1,0],[1,1,0],[1,0,1]];
        let c=vec![[1,1,0],[1,1,0],[1,0,1]];
        let basis=SharedBasis{shapes:vec![a,b,c],groups:vec![
            vec![vec![(0,2),(2,-2)]],
            vec![vec![(1,3),(2,5)]],
        ]};
        let q=basis.quotient(0,&mut 100_000).unwrap();
        assert_eq!(q.shapes.len(),2);
        assert_eq!(q.groups,vec![vec![vec![(1,-2)]],vec![vec![(0,5),(1,8)]]]);
        let h=vec![[[1,2,3],[2,4,5],[3,5,8]];3];
        for (x,g) in basis.groups.iter().enumerate(){
            for (y,r) in basis.groups.iter().enumerate(){
                let sum=|s:&SharedBasis,l:&[(usize,i128)],r:&[(usize,i128)]|{
                    l.iter().flat_map(|&(i,a)|r.iter().map(move|&(j,b)|(i,a,j,b)))
                        .map(|(i,a,j,b)|inner(&transform(&s.shapes[i],&h).unwrap(),&s.shapes[j]).unwrap()*a*b)
                        .sum::<i128>()
                };
                assert_eq!(sum(&basis,&g[0],&r[0]),sum(&q,&q.groups[x][0],&q.groups[y][0]));
            }
        }
        assert!(basis.quotient(0,&mut 0).is_none());
        assert!(local_coordinates([1,0,0],[1,1,0],[1,-1,0]).is_none());
        assert!(local_coordinates([0,0,1],[1,0,0],[0,1,0]).is_none());
    }
    #[test]
    fn subspace_quotient_detects_nonlocal_tensor_identity(){
        let e=[1,0,0];let f=[0,1,0];let p=[1,1,0];
        let basis=SharedBasis{
            shapes:vec![vec![e,e,e],vec![e,f,e],vec![f,e,e],vec![f,f,e],vec![p,p,e]],
            groups:vec![vec![vec![(0,1),(1,1),(2,1),(3,1),(4,-1)]],
                        vec![vec![(4,2)]]],
        };
        assert!(basis.reduce_axes(&mut 100_000).is_none());
        let q=basis.subspace_quotient(&mut 100_000).unwrap();
        assert_eq!(q.shapes.len(),4);
        assert!(q.groups[0][0].is_empty());
        assert_eq!(q.groups[1][0],vec![(0,2),(1,2),(2,2),(3,2)]);
        let h=vec![[[1,2,3],[2,4,5],[3,5,8]];3];
        let value=|s:&SharedBasis,x:usize,y:usize|{
            let mut z=0i128;
            for &(i,a) in &s.groups[x][0]{
                for &(j,b) in &s.groups[y][0]{
                    z+=a*b*inner(&transform(&s.shapes[i],&h).unwrap(),&s.shapes[j]).unwrap();
                }
            }
            z
        };
        for x in 0..2{for y in 0..2{assert_eq!(value(&basis,x,y),value(&q,x,y));}}
        assert!(basis.subspace_quotient(&mut 0).is_none());
    }
    #[test]
    fn subspace_gram_rejects_fractional_coordinates_and_overflow(){
        let mut work=1000;
        // v=(1,0), a=(1,1), b=(1,-1): rational but not integer.
        assert!(matches!(subspace_relation(vec![vec![2,0,1],vec![0,2,1],vec![1,1,1]],&mut work),
            Some(SubspaceRelation::NonIntegral)));
        assert!(matches!(subspace_relation(vec![vec![1,0],vec![0,1]],&mut work),
            Some(SubspaceRelation::Independent)));
        assert!(subspace_relation(vec![vec![i128::MAX,0],vec![0,2]],&mut work).is_none());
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
