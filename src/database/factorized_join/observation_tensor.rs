//! Certified shared Newton observation channels for grouped inner
//! equality joins. Strict SQL validity is separate from signed sums.
//! Only the exact existing local and simple binary aggregate subset
//! is admitted. No approximation or stale persistent query state.
use super::{Side,Profile,GroupKey,ResultGroup,Value,Agg,LocalOp,CrossOp,Operand,Arithmetic,arithmetic};
use std::collections::BTreeMap;
mod rank;

const MAX_CHANNELS:usize=64;
const MAX_DISCOVERY:usize=2_000_000;
type Pair=(usize,usize);
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
enum Channel{Rows,Count(usize),Sum(usize),Valid(usize)}
impl Channel{
    fn read(self,p:&Profile)->Option<i128>{
        match self{
            Self::Rows=>i128::try_from(p.n).ok(),
            Self::Count(i)=>match p.stats.get(i)?{Value::Count(n)=>i128::try_from(*n).ok(),_=>None},
            Self::Sum(i)=>match p.stats.get(i)?{Value::Integer(v)=>Some(*v),Value::Null=>Some(0),_=>None},
            Self::Valid(i)=>match p.stats.get(i)?{Value::Integer(_)=>Some(1),Value::Null=>Some(0),_=>None},
        }
    }
}
#[derive(Clone)]
struct Request{
    kind:Agg,
    terms:Vec<(Pair,i128)>,
    valid:Option<Pair>,
}
struct Plan{channels:[Vec<Channel>;2],requests:Vec<Request>}
fn intern(channels:&mut Vec<Channel>,c:Channel)->Option<usize>{
    if let Some(i)=channels.iter().position(|v|*v==c){return Some(i);}
    if channels.len()>=MAX_CHANNELS{return None;}
    let i=channels.len();channels.push(c);Some(i)
}
fn put(requests:&mut [Option<Request>],i:usize,r:Request)->Option<()>{
    let slot=requests.get_mut(i)?;
    if slot.is_some(){return None;}*slot=Some(r);Some(())
}
fn one(pair:Pair,kind:Agg,valid:Option<Pair>)->Request{
    Request{kind,terms:vec![(pair,1)],valid}
}
fn oriented(side:usize,x:usize,y:usize)->Pair{if side==0{(x,y)}else{(y,x)}}
fn plan(kinds:&[Agg],count_star:&[usize],ops:[&[LocalOp];2],cross:&[CrossOp])->Option<Plan>{
    let mut channels=[vec![Channel::Rows],vec![Channel::Rows]];
    let mut requests=vec![None;kinds.len()];
    for &i in count_star{put(&mut requests,i,one((0,0),Agg::Count,None))?;}
    for s in 0..2{
        for (i,op) in ops[s].iter().enumerate(){
            let Some(output)=op.output else{continue;};
            let request=match op.kind{
                Agg::Count=>{
                    let c=intern(&mut channels[s],Channel::Count(i))?;
                    one(oriented(s,c,0),Agg::Count,None)
                },
                Agg::Sum=>{
                    let v=intern(&mut channels[s],Channel::Sum(i))?;
                    let valid=intern(&mut channels[s],Channel::Valid(i))?;
                    one(oriented(s,v,0),Agg::Sum,Some(oriented(s,valid,0)))
                },
                _=>return None,
            };
            put(&mut requests,output,request)?;
        }
    }
    for op in cross{
        let l=op.lhs;let r=op.rhs;
        if l.side==r.side{return None;}
        let lc=intern(&mut channels[l.side],Channel::Count(l.count))?;
        let rc=intern(&mut channels[r.side],Channel::Count(r.count))?;
        let validity=oriented(l.side,lc,rc);
        let request=match op.kind{
            Agg::Count=>one(validity,Agg::Count,None),
            Agg::Sum=>{
                let ls=intern(&mut channels[l.side],Channel::Sum(l.sum?))?;
                let rs=intern(&mut channels[r.side],Channel::Sum(r.sum?))?;
                let terms=match op.arithmetic{
                    Arithmetic::Multiply=>vec![(oriented(l.side,ls,rs),1)],
                    Arithmetic::Add=>vec![(oriented(l.side,ls,rc),1),(oriented(l.side,lc,rs),1)],
                    Arithmetic::Subtract=>vec![(oriented(l.side,ls,rc),1),(oriented(l.side,lc,rs),-1)],
                };
                Request{kind:Agg::Sum,terms,valid:Some(validity)}
            },
            _=>return None,
        };
        put(&mut requests,op.output,request)?;
    }
    let requests=requests.into_iter().collect::<Option<Vec<_>>>()?;
    if requests.iter().zip(kinds).any(|(r,k)|r.kind!=*k){return None;}
    Some(Plan{channels,requests})
}
fn charge(work:&mut usize,n:usize)->Option<()>{*work=work.checked_sub(n)?;Some(())}
/// Verify each original scalar operation before reordering any SUM.
/// Global extrema are conservative across different key buckets:
/// rejection just returns to the original per-profile range checks.
fn bounds(side:&Side,op:Operand,work:&mut usize)->Option<Option<(i128,i128)>>{
    let mut out:Option<(i128,i128)>=None;
    for (key,bucket) in &side.profiles{
        if key.is_none(){continue;}
        for p in bucket.values(){
            charge(work,4)?;
            if op.count(p).ok()?==0{continue;}
            let lo=op.integer(p,op.min).ok()?;let hi=op.integer(p,op.max).ok()?;
            if lo>hi{return None;}
            out=Some(out.map_or((lo,hi),|(a,b)|(a.min(lo),b.max(hi))));
        }
    }
    Some(out)
}
fn guard(sides:[&Side;2],cross:&[CrossOp],work:&mut usize)->Option<()>{
    for op in cross{
        let a=bounds(sides[op.lhs.side],op.lhs,work)?;
        let b=bounds(sides[op.rhs.side],op.rhs,work)?;
        let (Some((a0,a1)),Some((b0,b1)))=(a,b)else{continue;};
        let (lo,hi)=op.target.logical_bounds()?;
        for x in [a0,a1]{for y in [b0,b1]{
            let z=arithmetic(op.arithmetic,x,y).ok()?;
            if z<lo||z>hi{return None;}
        }}
    }
    Some(())
}
/// Streaming exact degree <=2 certificate, including negative values
/// and zeros. No series of raw observation values is retained.
#[derive(Clone,Debug,Default)]
pub(in crate::database::factorized_join) struct Lane{pub(in crate::database::factorized_join) c:[i128;3],prev:i128,diff:i128,pub(in crate::database::factorized_join) max:u128}
impl Lane{
    pub(in crate::database::factorized_join) fn push(&mut self,n:usize,v:i128)->Option<()>{
        self.max=self.max.max(v.unsigned_abs());
        match n{
            0=>self.c[0]=v,
            1=>{self.diff=v.checked_sub(self.prev)?;self.c[1]=self.diff;},
            2=>{
                let d=v.checked_sub(self.prev)?;
                self.c[2]=d.checked_sub(self.diff)?;self.diff=d;
            },
            _=>{
                self.diff=self.diff.checked_add(self.c[2])?;
                if self.prev.checked_add(self.diff)?!=v{return None;}
            },
        }
        self.prev=v;Some(())
    }
}
struct Group{key:GroupKey,values:Vec<Value>,first:u64,last:u64,n:usize,lanes:Vec<Lane>}
struct Certified{groups:Vec<Group>,domain:(u64,u64),max:Vec<u128>}
fn collect(side:&Side,channels:&[Channel],work:&mut usize)->Option<Certified>{
    let mut groups=BTreeMap::<GroupKey,Group>::new();
    for (key,bucket) in &side.profiles{
        let Some(key)=key else{continue;};
        let [k]=key.as_slice()else{return None;};
        let key=(*k as u64)^(1u64<<63);
        for (g,p) in bucket{
            charge(work,4+g.len()+p.groups.len()+channels.len()*4)?;
            if p.n==0{return None;}
            let group=groups.entry(g.clone()).or_insert_with(||Group{
                key:g.clone(),values:p.groups.clone(),first:key,last:key,n:0,lanes:vec![Lane::default();channels.len()]});
            if group.values!=p.groups||(group.n!=0&&group.last.checked_add(1)!=Some(key)){return None;}
            if group.n>=32768{return None;}
            for (lane,&c) in group.lanes.iter_mut().zip(channels){lane.push(group.n,c.read(p)?)?;}
            group.n+=1;group.last=key;
        }
    }
    let groups=groups.into_values().collect::<Vec<_>>();
    let g=groups.first()?;let domain=(g.first,g.last);
    let mut max=vec![0u128;channels.len()];
    for g in &groups{
        if (g.first,g.last)!=domain{return None;}
        for (m,lane) in max.iter_mut().zip(&g.lanes){*m=(*m).max(lane.max);}
    }
    Some(Certified{groups,domain,max})
}
fn bound(a:&Certified,b:&Certified,p:Pair,n:usize)->Option<u128>{
    a.max[p.0].checked_mul(b.max[p.1])?.checked_mul(n as u128)
}
/// Bound absolute contributions over the whole join key interval.
/// This preserves checked per-key arithmetic and all running sums
/// of the original executor, including canceled signed results.
fn safe(a:&Certified,b:&Certified,plan:&Plan,n:usize)->Option<()>{
    let cap=i128::MAX as u128;
    if bound(a,b,(0,0),n)?>cap{return None;}
    for r in &plan.requests{
        let mut total=0u128;
        for &(p,_) in &r.terms{total=total.checked_add(bound(a,b,p,n)?)?;}
        if total>cap{return None;}
        if let Some(p)=r.valid{if bound(a,b,p,n)?>cap{return None;}}
    }
    Some(())
}
pub(in crate::database::factorized_join) fn fold(c:[i128;3],h:&[[i128;3];3])->Option<[i128;3]>{
    let mut out=[0i128;3];
    for j in 0..3{for i in 0..3{out[j]=out[j].checked_add(c[i].checked_mul(h[i][j])?)?;}}
    Some(out)
}
pub(in crate::database::factorized_join) fn dot(a:[i128;3],b:[i128;3])->Option<i128>{
    a.into_iter().zip(b).try_fold(0i128,|s,(a,b)|s.checked_add(a.checked_mul(b)?))
}
pub(super) fn try_contract(a:&Side,b:&Side,kinds:&[Agg],count_star:&[usize],ops:[&[LocalOp];2],cross:&[CrossOp],max_groups:usize,limit:usize)
    ->Option<BTreeMap<GroupKey,ResultGroup>>{
    if kinds.is_empty()||kinds.len()>MAX_CHANNELS{return None;}
    let plan=plan(kinds,count_star,ops,cross)?;
    let mut baseline=0usize;
    for (key,ga) in &a.profiles{
        if key.is_some(){if let Some(gb)=b.profiles.get(key){
            baseline=baseline.checked_add(ga.len().checked_mul(gb.len())?)?;
        }}
    }
    if baseline<1024{return None;}
    // Work proxy includes profile discovery, scalar checks, common
    // core, left coefficient folds and materialized output channels.
    let mut work=(baseline-baseline/4).min(limit).min(MAX_DISCOVERY);
    guard([a,b],cross,&mut work)?;
    let a=collect(a,&plan.channels[0],&mut work)?;
    let b=collect(b,&plan.channels[1],&mut work)?;
    let cells=a.groups.len().checked_mul(b.groups.len())?;
    if cells==0||cells>max_groups{return None;}
    let (n,h)=crate::dependency::observation_gram(a.domain,b.domain)?;
    charge(&mut work,512)?;
    safe(&a,&b,&plan,n)?;
    // Optional coefficient quotient. All original scalar and running
    // sum guards have already passed. The original plan stays intact.
    if let Some(result)=rank::try_contract(&a,&b,&plan,&h,&mut work){return Some(result);}
    // Reuse every distinct requested channel pair across outputs.
    let mut pairs=vec![(0,0)];
    let mut index=BTreeMap::new();index.insert((0,0),0usize);
    for r in &plan.requests{
        for p in r.terms.iter().map(|(p,_)|*p).chain(r.valid){
            if !index.contains_key(&p){let i=pairs.len();pairs.push(p);index.insert(p,i);}
        }
    }
    let width=a.groups[0].key.len()+b.groups[0].key.len()+a.groups[0].values.len()+b.groups[0].values.len();
    let per=8usize.checked_add(width)?.checked_add(pairs.len().checked_mul(6)?)?.checked_add(kinds.len().checked_mul(4)?)?;
    charge(&mut work,cells.checked_mul(per)?)?;
    charge(&mut work,a.groups.len().checked_mul(plan.channels[0].len())?.checked_mul(18)?)?;
    let mut result=BTreeMap::new();
    for x in &a.groups{
        let folded=x.lanes.iter().map(|l|fold(l.c,&h)).collect::<Option<Vec<_>>>()?;
        for y in &b.groups{
            let values=pairs.iter().map(|&(i,j)|dot(folded[i],y.lanes[j].c)).collect::<Option<Vec<_>>>()?;
            if values[0]<=0{return None;}
            let mut stats=Vec::with_capacity(kinds.len());
            for r in &plan.requests{
                if let Some(p)=r.valid{
                    let valid=values[*index.get(&p)?];
                    if valid<0{return None;}
                    if valid==0{stats.push(Value::Null);continue;}
                }
                let v=r.terms.iter().try_fold(0i128,|sum,(p,c)|{
                    sum.checked_add(values[*index.get(p)?].checked_mul(*c)?)
                })?;
                stats.push(if r.kind==Agg::Count{Value::Count(u128::try_from(v).ok()?)}else{Value::Integer(v)});
            }
            let mut key=x.key.clone();key.extend_from_slice(&y.key);
            let mut keys=x.values.clone();keys.extend_from_slice(&y.values);
            if result.insert(key,ResultGroup{keys,stats,pairs:Vec::new()}).is_some(){return None;}
        }
    }
    Some(result)
}
#[cfg(test)]
mod tests{
    use super::*;
    use super::super::{Profiles,Contraction};
    #[test]
    fn exact_streaming_certificate_and_signed_kernel(){
        let mut l=Lane::default();
        for i in 0..256{l.push(i,4-7*i as i128+3*(i as i128)*(i as i128-1)/2).unwrap();}
        assert_eq!(l.c,[4,-7,3]);assert!(l.push(256,0).is_none());
        let (_,h)=crate::dependency::observation_gram((10,50),(20,60)).unwrap();
        let a=[4,-7,3];let b=[-5,2,-1];
        let expected=(20i128..=50).map(|k|{
            let x=k-10;let y=k-20;(4-7*x+3*x*(x-1)/2)*(-5+2*y-y*(y-1)/2)
        }).sum::<i128>();
        assert_eq!(dot(fold(a,&h).unwrap(),b),Some(expected));
    }
    fn side(start:i64,groups:usize,right:bool)->Side{
        let mut profiles=Profiles::new();
        for k in start..start+256{
            let mut bucket=BTreeMap::new();
            for g in 0..groups{
                let i=(k-start) as i128;
                let group=if g==0{None}else{Some(g as i64)};
                let n=if right{2+i as u128}else{2};
                let valid=if g==0{0}else{1};
                let sum=if valid==0{Value::Null}else{Value::Integer(g as i128-i)};
                bucket.insert(vec![group],Profile{n,groups:vec![group.map_or(Value::Null,|x|Value::Integer(x as i128))],
                    stats:if right{Vec::new()}else{vec![sum,Value::Count(valid)]},moments:Vec::new(),pairs:Vec::new()});
            }
            profiles.insert(Some(vec![k]),bucket);
        }
        Side{profiles,original:None}
    }
    #[test]
    fn grouped_sum_count_average_channels_equal_original(){
        let a=side(-17,64,false);let b=side(-3,64,true);
        let kinds=[Agg::Count,Agg::Sum,Agg::Count];
        let ops=[LocalOp{output:Some(1),kind:Agg::Sum,column:1},LocalOp{output:Some(2),kind:Agg::Count,column:1}];
        let got=try_contract(&a,&b,&kinds,&[0],[&ops,&[]],&[],4096,2_000_000).unwrap();
        let mut original=Contraction{groups:[&[1],&[1]],group_lanes:[1,1],ops:[&ops,&[]],kinds:&kinds,
            count_star:&[0],cross:&[],symbolic:&[],pair_ops:&[],result:BTreeMap::new(),max_groups:4096,remaining:2_000_000};
        for (k,ga) in &a.profiles{if let Some(gb)=b.profiles.get(k){
            for l in ga{for r in gb{original.emit(Some(l),Some(r)).unwrap();}}
        }}
        assert_eq!(got.len(),original.result.len());
        for (k,g) in got{assert_eq!(g.stats,original.result[&k].stats);}
        assert!(try_contract(&a,&b,&kinds,&[0],[&ops,&[]],&[],4095,2_000_000).is_none());
    }
    #[test]
    fn cross_plan_keeps_operand_order_and_validity(){
        // Hidden operands are the same slots as the original CrossOp.
        let lhs=Operand{side:1,count:0,min:1,max:2,sum:Some(3)};
        let rhs=Operand{side:0,count:0,min:1,max:2,sum:Some(3)};
        let cross=[CrossOp{output:0,kind:Agg::Sum,arithmetic:Arithmetic::Subtract,
            target:super::super::LogicalType::BigInt,lhs,rhs}];
        let p=plan(&[Agg::Sum],&[],[&[],&[]],&cross).unwrap();
        assert_eq!(p.requests[0].terms,vec![((1,2),1),((2,1),-1)]);
        assert_eq!(p.requests[0].valid,Some((1,1)));
    }
}
