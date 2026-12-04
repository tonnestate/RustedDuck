//! Dynamic rank-separator contraction with reusable affine interface geometry.
//! Unlike the fixed u128 path, neither the ambient nor active rank has a
//! hard 128-coordinate cap. All scalar arithmetic remains checked u128.
use super::{Gf2Error,scale,state_count};
use super::dynamic::{self,BitVector,DynamicBasis,DynamicWeight};
use super::ir::LocalFactor;
use super::recursive::{RecursiveBudget,RecursiveOptions,RecursiveContraction,
    RecursiveTelemetry,PlannedContraction};
use std::collections::BTreeMap;

type Key=(usize,Vec<LocalFactor>);

struct Work{
    budget:RecursiveBudget,
    options:RecursiveOptions,
    nodes:usize,
    states:usize,
    max_rank:usize,
    telemetry:RecursiveTelemetry,
    memo:BTreeMap<Key,u128>,
}
impl Work{
    fn node(&mut self)->Result<(),Gf2Error>{
        if self.nodes>=self.budget.nodes{return Err(Gf2Error::StateBudget);}
        self.nodes+=1;Ok(())
    }
    fn interface(&mut self,rank:usize)->Result<usize,Gf2Error>{
        let n=state_count(rank,self.budget.interfaces-self.states)?;
        self.states+=n;self.max_rank=self.max_rank.max(rank);Ok(n)
    }
    fn extra(&mut self)->bool{
        if self.telemetry.extra_checks>=self.options.extra_cut_checks{return false;}
        self.telemetry.extra_checks+=1;true
    }
    fn memo_key(&self,rank:usize,factors:&[LocalFactor])->Option<(Key,usize)>{
        if self.options.memo_entries==0||self.options.memo_words==0{return None;}
        let words=factors.iter().try_fold(1usize,|s,f|{
            let rows=f.forms().iter().try_fold(0usize,|n,v|n.checked_add(v.words().len()+1))?;
            s.checked_add(rows)?.checked_add(f.weights().len().checked_mul(2)?)?.checked_add(2)
        })?;
        if words>self.options.memo_words{return None;}
        let mut canonical=factors.to_vec();canonical.sort();
        Some(((rank,canonical),words))
    }
    fn remember(&mut self,key:Key,words:usize,value:u128){
        if self.memo.len()>=self.options.memo_entries||self.memo.contains_key(&key){return;}
        let Some(total)=self.telemetry.memo_words.checked_add(words) else{return;};
        if total>self.options.memo_words{return;}
        self.memo.insert(key,value);
        self.telemetry.memo_words=total;self.telemetry.memo_entries=self.memo.len();
    }
}

fn basis_for(width:usize,factors:&[LocalFactor],ids:&[usize])->Result<DynamicBasis,Gf2Error>{
    let mut basis=DynamicBasis::new(width);
    for &i in ids{for f in factors[i].forms(){basis.insert(f.clone())?;}}
    Ok(basis)
}

fn quotient(width:usize,factors:&[LocalFactor])->Result<(usize,Vec<LocalFactor>),Gf2Error>{
    let ids:Vec<_>=(0..factors.len()).collect();
    let basis=basis_for(width,factors,&ids)?;
    let rank=basis.rank();
    let out=factors.iter().map(|f|{
        let forms=f.forms().iter().map(|row|
            basis.coordinates(row.clone())?.ok_or(Gf2Error::NonIntegral))
            .collect::<Result<Vec<_>,_>>()?;
        LocalFactor::new(rank,&forms,f.weights())
    }).collect::<Result<Vec<_>,_>>()?;
    Ok((rank,out))
}

struct Cut{
    left:Vec<usize>,right:Vec<usize>,
    l:DynamicBasis,r:DynamicBasis,shared:Vec<BitVector>,
    score:(usize,usize,usize),extra:bool,
}
fn cut(width:usize,factors:&[LocalFactor],order:&[usize],at:usize,extra:bool,
    work:&mut Work)->Result<Cut,Gf2Error>
{
    work.telemetry.candidate_cuts=work.telemetry.candidate_cuts.saturating_add(1);
    let left=order[..at].to_vec();let right=order[at..].to_vec();
    let l=basis_for(width,factors,&left)?;let r=basis_for(width,factors,&right)?;
    let lv:Vec<_>=l.vectors().cloned().collect();let rv:Vec<_>=r.vectors().cloned().collect();
    let shared:Vec<_>=dynamic::intersection_basis(width,&lv,&rv)?.vectors().cloned().collect();
    let s=shared.len();
    let score=(s,(l.rank()-s).max(r.rank()-s),left.len().max(right.len()));
    Ok(Cut{left,right,l,r,shared,score,extra})
}
fn consider(width:usize,factors:&[LocalFactor],order:&[usize],at:usize,best:&mut Cut,
    work:&mut Work)->Result<(),Gf2Error>
{
    if work.extra(){
        let next=cut(width,factors,order,at,true,work)?;
        if next.score<best.score{*best=next;}
    }
    Ok(())
}
fn choose(width:usize,factors:&[LocalFactor],work:&mut Work)->Result<Cut,Gf2Error>{
    let n=factors.len();let order:Vec<_>=(0..n).collect();
    let mut best=cut(width,factors,&order,n/2,false,work)?;
    for at in [(n/4).max(1),(n-n/4).min(n-1)]{
        if at==n/2{continue;}
        let next=cut(width,factors,&order,at,false,work)?;
        if next.score<best.score{best=next;}
    }
    let mut ordered=order.clone();
    ordered.sort_by_key(|&i|factors[i].forms().iter().filter_map(BitVector::highest).max());
    if ordered!=order{
        for at in [(n/4).max(1),n/2,(n-n/4).min(n-1)]{
            consider(width,factors,&ordered,at,&mut best,work)?;
        }
    }
    let at=best.left.len();let mut trial=best.left.clone();trial.extend_from_slice(&best.right);
    for a in 0..at.min(8){for b in at..(at+8).min(n){
        if work.telemetry.extra_checks>=work.options.extra_cut_checks{break;}
        trial.swap(a,b);consider(width,factors,&trial,at,&mut best,work)?;trial.swap(a,b);
    }}
    if best.extra{work.telemetry.improved_cuts=work.telemetry.improved_cuts.saturating_add(1);}
    Ok(best)
}

/// One interface substitution certificate. Each original port equals
/// a free linear form XOR the parity of the indicated interface bits.
/// Construct once per side, then condition only the small weight tables.
struct PortTable{
    free:Vec<BitVector>,
    offsets:Vec<usize>,
    weights:Vec<u128>,
}
struct Side{
    width:usize,
    tables:Vec<PortTable>,
}
impl Side{
    fn prepare(factors:&[LocalFactor],ids:&[usize],basis:&DynamicBasis,
        shared:&[BitVector])->Result<Self,Gf2Error>
    {
        if shared.len()>=usize::BITS as usize{return Err(Gf2Error::StateBudget);}
        let mut pivots=BTreeMap::<usize,(BitVector,usize)>::new();
        for (i,f) in shared.iter().enumerate(){
            let mut row=basis.coordinates(f.clone())?.ok_or(Gf2Error::NonIntegral)?;
            let mut rhs=1usize<<i;
            loop{
                let p=row.highest().ok_or(Gf2Error::NonIntegral)?;
                if let Some((old,r))=pivots.get(&p){row.xor_assign(old)?;rhs^=*r;}
                else{pivots.insert(p,(row,rhs));break;}
            }
        }
        let free:Vec<_>=(0..basis.rank()).filter(|p|!pivots.contains_key(p)).collect();
        let width=free.len();
        let mut tables=Vec::new();
        for &i in ids{
            let f=&factors[i];let mut forms=Vec::new();let mut offsets=Vec::new();
            for row in f.forms(){
                let mut row=basis.coordinates(row.clone())?.ok_or(Gf2Error::NonIntegral)?;
                let mut rhs=0usize;
                for (&p,(old,r)) in pivots.iter().rev(){
                    if row.get(p)==Some(true){row.xor_assign(old)?;rhs^=*r;}
                }
                let indices:Vec<_>=free.iter().enumerate().filter_map(|(j,&p)|
                    (row.get(p)==Some(true)).then_some(j)).collect();
                forms.push(BitVector::from_indices(width,&indices)?);offsets.push(rhs);
            }
            tables.push(PortTable{free:forms,offsets,weights:f.weights().to_vec()});
        }
        Ok(Self{width,tables})
    }

    fn condition(&self,assignment:usize)->Result<Vec<LocalFactor>,Gf2Error>{
        self.tables.iter().map(|t|{
            let shift=t.offsets.iter().enumerate().fold(0usize,|s,(i,&r)|
                s|((((r&assignment).count_ones()&1) as usize)<<i));
            let weights:Vec<_>=(0..t.weights.len()).map(|i|t.weights[i^shift]).collect();
            LocalFactor::new(self.width,&t.free,&weights)
        }).collect()
    }
}

fn active(width:usize,factors:&[LocalFactor],work:&mut Work,depth:usize)->Result<u128,Gf2Error>{
    if factors.is_empty(){return scale(1,width);}
    if factors.len()==1{
        let f=&factors[0];
        let value=f.weights().iter().try_fold(0u128,|a,&b|a.checked_add(b).ok_or(Gf2Error::Overflow))?;
        return scale(value,width-f.forms().len());
    }
    let blocks:Vec<_>=factors.iter().map(|f|DynamicWeight{forms:f.forms(),weights:f.weights()}).collect();
    let groups=dynamic::independent_blocks(width,&blocks)?;
    if groups.len()>1{
        work.telemetry.independent_splits=work.telemetry.independent_splits.saturating_add(1);
        work.interface(0)?;
        let mut values=Vec::new();let mut rank=0usize;
        for g in groups{
            rank=rank.checked_add(g.rank).ok_or(Gf2Error::Overflow)?;
            let local:Vec<_>=g.factors.iter().map(|&i|factors[i].clone()).collect();
            let (r,local)=quotient(width,&local)?;
            if r!=g.rank{return Err(Gf2Error::NonIntegral);}
            let value=eval(r,local,work,depth+1)?;
            if value==0{return Ok(0);}
            values.push(value);
        }
        if rank!=width{return Err(Gf2Error::NonIntegral);}
        return values.into_iter().try_fold(1u128,|a,b|a.checked_mul(b).ok_or(Gf2Error::Overflow));
    }
    let cut=choose(width,factors,work)?;
    if cut.l.rank()+cut.r.rank()-cut.shared.len()!=width{return Err(Gf2Error::NonIntegral);}
    let states=work.interface(cut.shared.len())?;
    let left=Side::prepare(factors,&cut.left,&cut.l,&cut.shared)?;
    let right=Side::prepare(factors,&cut.right,&cut.r,&cut.shared)?;
    let mut value=0u128;
    for z in 0..states{
        let a=eval(left.width,left.condition(z)?,work,depth+1)?;
        if a==0{continue;}
        let b=eval(right.width,right.condition(z)?,work,depth+1)?;
        value=value.checked_add(a.checked_mul(b).ok_or(Gf2Error::Overflow)?).ok_or(Gf2Error::Overflow)?;
    }
    Ok(value)
}

fn eval(width:usize,factors:Vec<LocalFactor>,work:&mut Work,depth:usize)->Result<u128,Gf2Error>{
    // Bound stack use as well as total recursive visits.
    if depth>256{return Err(Gf2Error::StateBudget);}
    work.node()?;
    if factors.iter().any(|f|f.weights().iter().all(|&x|x==0)){return Ok(0);}
    let mut constant=1u128;let mut nonconstant=Vec::new();
    for f in factors{
        if f.forms().is_empty(){constant=constant.checked_mul(f.weights()[0]).ok_or(Gf2Error::Overflow)?;}
        else{nonconstant.push(f);}
    }
    let (rank,factors)=quotient(width,&nonconstant)?;
    let key=work.memo_key(rank,&factors);
    let hit=key.as_ref().and_then(|(k,_)|work.memo.get(k).copied());
    let value=if let Some(value)=hit{
        work.telemetry.memo_hits=work.telemetry.memo_hits.saturating_add(1);value
    }else{
        let value=active(rank,&factors,work,depth)?;
        if let Some((k,words))=key{work.remember(k,words,value);}
        value
    };
    scale(value.checked_mul(constant).ok_or(Gf2Error::Overflow)?,width-rank)
}

/// Exact dynamic separator contraction. Limits bound recursive visits,
/// interface states, extra cut checks and retained cache words; elimination
/// work and temporary allocations remain separate polynomial overhead.
pub fn contract_planned(width:usize,blocks:&[DynamicWeight<'_>],budget:RecursiveBudget,
    options:RecursiveOptions)->Result<PlannedContraction,Gf2Error>
{
    let factors=blocks.iter().map(|b|LocalFactor::new(width,b.forms,b.weights))
        .collect::<Result<Vec<_>,_>>()?;
    let mut work=Work{budget,options,nodes:0,states:0,max_rank:0,
        telemetry:RecursiveTelemetry::default(),memo:BTreeMap::new()};
    let value=eval(width,factors,&mut work,0)?;
    Ok(PlannedContraction{result:RecursiveContraction{value,nodes:work.nodes,
        interface_states:work.states,maximum_interface_rank:work.max_rank},telemetry:work.telemetry})
}

pub fn contract(width:usize,blocks:&[DynamicWeight<'_>],budget:RecursiveBudget)
    ->Result<RecursiveContraction,Gf2Error>
{
    let options=RecursiveOptions{extra_cut_checks:budget.nodes.saturating_mul(16).min(65536),
        memo_entries:budget.nodes.min(1024),memo_words:65536};
    Ok(contract_planned(width,blocks,budget,options)?.result)
}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(w:usize,i:&[usize])->BitVector{BitVector::from_indices(w,i).unwrap()}
    fn budget()->RecursiveBudget{RecursiveBudget{nodes:20000,interfaces:20000}}
    #[test]
    fn dynamic_affine_interface_matches_all_small_weighted_maps(){
        for a in 0..8u64{for b in 0..8u64{for c in 0..8u64{
            let f=[BitVector::from_words(3,vec![a]).unwrap(),BitVector::from_words(3,vec![b]).unwrap()];
            let g=[f[1].clone(),BitVector::from_words(3,vec![c]).unwrap()];
            let blocks=[DynamicWeight{forms:&f,weights:&[1,2,3,5]},DynamicWeight{forms:&g,weights:&[2,0,1,4]}];
            assert_eq!(contract(3,&blocks,budget()).unwrap().value,dynamic::contract(3,&blocks,32).unwrap().value);
        }}}
    }
    #[test]
    fn independent_dynamic_dimensions_do_not_require_global_enumeration(){
        let forms:Vec<_>=(0..192).map(|i|[v(192,&[i])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,0]}).collect();
        let result=contract_planned(192,&blocks,budget(),
            RecursiveOptions{extra_cut_checks:0,memo_entries:32,memo_words:1024}).unwrap();
        assert_eq!(result.result.value,1);
        assert_eq!(result.telemetry.memo_hits,191);
        assert_eq!(result.result.maximum_interface_rank,0);
    }
    #[test]
    fn connected_chain_above_128_active_dimensions(){
        let n=130usize;
        let forms:Vec<_>=(0..n-1).map(|i|[v(n,&[i]),v(n,&[i+1])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,1,1,0]}).collect();
        let expected=(0..n).fold((1u128,1u128),|(a,b)|(a+b,a)).0;
        let result=contract(n,&blocks,budget()).unwrap();
        assert_eq!(result.value,expected);
        assert!(result.maximum_interface_rank<=1);
    }
    #[test]
    fn dynamic_separator_budget_is_not_a_false_zero(){
        let f=[v(3,&[0]),v(3,&[1])];let g=[v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&f,weights:&[1,1,1,0]},DynamicWeight{forms:&g,weights:&[1,1,1,0]}];
        assert_eq!(contract(3,&blocks,RecursiveBudget{nodes:1,interfaces:2}),Err(Gf2Error::StateBudget));
    }
}
