//! Exact observation quotient on certified Newton coefficients.
//! The existing multiway row-elimination kernel is reused over all
//! groups and all three coefficients, not over expanded key values.
//! Only signed SUM lanes enter the quotient. Count and validity lanes
//! retain direct identities. Every admitted stage reduces estimated
//! execution cost including reconstruction of requested expressions.
use super::{Certified,Channel,Plan,Request,Pair,GroupKey,ResultGroup,Value,Agg,charge,fold,dot};
use crate::database::factorized_join::symbolic::multiway::observation_basis;
use std::collections::{BTreeMap,BTreeSet};

type Coeff=[i128;3];
type Map=Vec<Vec<(usize,i128)>>;
const MAX_TERMS:usize=256;
struct Axis{
    channels:Vec<Channel>,
    rows:Vec<Vec<Coeff>>,
}
impl Axis{
    fn original(c:&Certified,channels:&[Channel])->Self{
        Self{channels:channels.to_vec(),rows:c.groups.iter().map(|g|g.lanes.iter().map(|l|l.c).collect()).collect()}
    }
}
/// Select a subset of signed channels. A group-ordered flattened
/// coefficient row is an exact certificate for the whole domain,
/// because the same Newton coordinates were certified on every group.
fn reduce(axis:&Axis,work:&mut usize)->Option<(Axis,Map)>{
    let signed=axis.channels.iter().enumerate().filter_map(|(i,c)|matches!(c,Channel::Sum(_)).then_some(i)).collect::<Vec<_>>();
    if signed.len()<2||signed.len()>crate::tensor::MAX_DIM{return None;}
    let n=axis.rows.len().checked_mul(3)?;
    charge(work,signed.len().checked_mul(n)?)?;
    let matrix=signed.iter().map(|&i|axis.rows.iter().flat_map(|r|r[i]).collect::<Vec<_>>()).collect::<Vec<_>>();
    let (u,v)=observation_basis(matrix,work).ok()??;
    if v.len()>=signed.len(){return None;}
    let direct=axis.channels.len()-signed.len();
    charge(work,axis.rows.len().checked_mul(direct.checked_add(v.len())?)?.checked_mul(4)?
        .checked_add(axis.channels.len().checked_mul(v.len()+1)?)?)?;
    let mut channels=Vec::new();let mut map=vec![Vec::new();axis.channels.len()];
    let mut rows=vec![Vec::new();axis.rows.len()];
    for (i,&channel) in axis.channels.iter().enumerate(){
        if matches!(channel,Channel::Sum(_)){continue;}
        map[i].push((channels.len(),1));channels.push(channel);
        for (dst,src) in rows.iter_mut().zip(&axis.rows){dst.push(src[i]);}
    }
    for (k,v) in v.iter().enumerate(){
        if v.len()!=n{return None;}
        // SUM here is only a typed marker for a signed basis lane;
        // it is never passed back to the original profile reader.
        channels.push(Channel::Sum(k));
        for (dst,c) in rows.iter_mut().zip(v.chunks_exact(3)){dst.push([c[0],c[1],c[2]]);}
    }
    for (&i,row) in signed.iter().zip(u){
        for (j,c) in row.into_iter().enumerate(){
            if c!=0{map[i].push((direct+j,c));}
        }
    }
    Some((Axis{channels,rows},map))
}
fn rewrite(requests:&[Request],axis:usize,map:&Map,work:&mut usize)->Option<Vec<Request>>{
    let mut out=Vec::with_capacity(requests.len());
    let direct=|p:Pair|->Option<Pair>{
        let i=if axis==0{p.0}else{p.1};
        match map.get(i)?.as_slice(){
            [(j,1)]=>Some(if axis==0{(*j,p.1)}else{(p.0,*j)}),
            _=>None,
        }
    };
    for r in requests{
        let valid=match r.valid{Some(p)=>Some(direct(p)?),None=>None};
        let mut terms=BTreeMap::<Pair,i128>::new();
        for &(p,c) in &r.terms{
            let i=if axis==0{p.0}else{p.1};
            let mapped=map.get(i)?;
            charge(work,mapped.len().checked_add(1)?)?;
            // Counts are deliberately never rewritten into a signed
            // combination, even if a numeric equality happens to hold.
            if r.kind==Agg::Count{direct(p)?;}
            for &(j,v) in mapped{
                let p=if axis==0{(j,p.1)}else{(p.0,j)};
                let c=terms.get(&p).copied().unwrap_or(0).checked_add(c.checked_mul(v)?)?;
                if c==0{terms.remove(&p);}else{terms.insert(p,c);}
                if terms.len()>MAX_TERMS{return None;}
            }
        }
        out.push(Request{kind:r.kind,terms:terms.into_iter().collect(),valid});
    }
    Some(out)
}
fn pairs(requests:&[Request])->BTreeSet<Pair>{
    let mut out=BTreeSet::from([(0,0)]);
    for r in requests{out.extend(r.terms.iter().map(|(p,_)|*p).chain(r.valid));}
    out
}
fn cost(requests:&[Request],left:usize,right:usize,lanes:usize,width:usize)->Option<usize>{
    let cells=left.checked_mul(right)?;
    let terms=requests.iter().try_fold(0usize,|s,r|s.checked_add(r.terms.len()))?;
    let per=8usize.checked_add(width)?.checked_add(pairs(requests).len().checked_mul(6)?)?
        .checked_add(requests.len().checked_mul(2)?)?.checked_add(terms.checked_mul(2)?)?;
    cells.checked_mul(per)?.checked_add(left.checked_mul(lanes)?.checked_mul(18)?)
}
fn execute(a:&Certified,b:&Certified,axes:&[Axis;2],requests:&[Request],h:&[[i128;3];3])->Option<BTreeMap<GroupKey,ResultGroup>>{
    let pairs=pairs(requests).into_iter().collect::<Vec<_>>();
    let index=pairs.iter().enumerate().map(|(i,&p)|(p,i)).collect::<BTreeMap<_,_>>();
    let mut result=BTreeMap::new();
    for (x,coeff) in a.groups.iter().zip(&axes[0].rows){
        let folded=coeff.iter().map(|&c|fold(c,h)).collect::<Option<Vec<_>>>()?;
        for (y,rhs) in b.groups.iter().zip(&axes[1].rows){
            let values=pairs.iter().map(|&(i,j)|dot(folded[i],rhs[j])).collect::<Option<Vec<_>>>()?;
            if values[*index.get(&(0,0))?]<=0{return None;}
            let mut stats=Vec::with_capacity(requests.len());
            for r in requests{
                if let Some(p)=r.valid{
                    let valid=values[*index.get(&p)?];
                    if valid<0{return None;}
                    if valid==0{stats.push(Value::Null);continue;}
                }
                let v=r.terms.iter().try_fold(0i128,|sum,(p,c)|sum.checked_add(values[*index.get(p)?].checked_mul(*c)?))?;
                stats.push(if r.kind==Agg::Count{Value::Count(u128::try_from(v).ok()?)}else{Value::Integer(v)});
            }
            let mut key=x.key.clone();key.extend_from_slice(&y.key);
            let mut keys=x.values.clone();keys.extend_from_slice(&y.values);
            if result.insert(key,ResultGroup{keys,stats,pairs:Vec::new()}).is_some(){return None;}
        }
    }
    Some(result)
}
pub(super) fn try_contract(a:&Certified,b:&Certified,plan:&Plan,h:&[[i128;3];3],work:&mut usize)->Option<BTreeMap<GroupKey,ResultGroup>>{
    if !plan.channels.iter().any(|c|c.iter().filter(|v|matches!(v,Channel::Sum(_))).count()>=2){return None;}
    let (l,r)=(a.groups.len(),b.groups.len());
    let width=a.groups.first()?.key.len()+b.groups.first()?.key.len()+a.groups.first()?.values.len()+b.groups.first()?.values.len();
    let baseline=cost(&plan.requests,l,r,plan.channels[0].len(),width)?;
    // Reserve the original polynomial execution if it fits. Bound
    // discovery even when only a reduced execution would fit.
    let available=*work;
    let budget=(available/4).min(baseline/4).min(131_072);
    let budget=if available>=baseline{budget.min(available-baseline)}else{budget};
    let mut trial=budget;
    let candidate=(||{
        charge(&mut trial,l.checked_mul(plan.channels[0].len())?.checked_add(r.checked_mul(plan.channels[1].len())?)?.checked_mul(4)?)?;
        let mut axes=[Axis::original(a,&plan.channels[0]),Axis::original(b,&plan.channels[1])];
        let mut requests=plan.requests.clone();
        let mut current=baseline;let mut stages=0;
        // Each stage independently rewrites and scores the complete
        // request set. A later unsuccessful stage keeps the earlier.
        for axis in 0..2{
            let Some((next,map))=reduce(&axes[axis],&mut trial)else{continue;};
            let Some(rewritten)=rewrite(&requests,axis,&map,&mut trial)else{continue;};
            let left=if axis==0{next.channels.len()}else{axes[0].channels.len()};
            let Some(score)=cost(&rewritten,l,r,left,width)else{continue;};
            if score>=current{continue;}
            axes[axis]=next;requests=rewritten;current=score;stages+=1;
        }
        if stages==0||baseline.checked_sub(current)?<=budget-trial{return None;}
        Some((axes,requests,current))
    })();
    charge(work,budget-trial)?;
    let (axes,requests,cost)=candidate?;
    charge(work,cost)?;
    execute(a,b,&axes,&requests,h)
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_rank_quotient_preserves_count_and_validity_and_zero_sum(){
        let axis=Axis{channels:vec![Channel::Rows,Channel::Valid(0),Channel::Sum(0),Channel::Sum(1),Channel::Sum(2),Channel::Sum(3)],
            rows:(0..12i128).map(|g|vec![[1,0,0],[1,0,0],[g,-2,3],[2*g,-4,6],[-g,2,-3],[0,0,0]]).collect()};
        let mut work=100_000;
        let (reduced,map)=reduce(&axis,&mut work).unwrap();
        assert_eq!(reduced.channels.len(),3);
        assert_eq!(map[0],vec![(0,1)]);assert_eq!(map[1],vec![(1,1)]);assert!(map[5].is_empty());
        for (old,new) in axis.rows.iter().zip(&reduced.rows){
            for (i,c) in old.iter().enumerate(){
                for k in 0..3{
                    assert_eq!(c[k],map[i].iter().map(|&(j,v)|new[j][k]*v).sum::<i128>());
                }
            }
        }
        let req=vec![Request{kind:Agg::Sum,terms:vec![((3,0),1),((2,0),-2)],valid:Some((1,0))},
            Request{kind:Agg::Count,terms:vec![((0,0),1)],valid:None}];
        let r=rewrite(&req,0,&map,&mut work).unwrap();
        assert!(r[0].terms.is_empty());assert_eq!(r[0].valid,Some((1,0)));
        assert_eq!(r[1].terms,vec![((0,0),1)]);
    }
    #[test]
    fn full_rank_and_exhausted_budget_decline(){
        let axis=Axis{channels:vec![Channel::Rows,Channel::Sum(0),Channel::Sum(1)],
            rows:vec![vec![[1,0,0],[1,0,0],[0,1,0]]]};
        assert!(reduce(&axis,&mut 100_000).is_none());
        assert!(reduce(&axis,&mut 0).is_none());
    }
}
