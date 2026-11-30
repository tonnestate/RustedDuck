//! Bounded exact delta contraction for natural-number weighted factors.
//! Each shared key contributes an independent outer product. Replacing
//! the contributions of changed keys is equivalent to the bilinear
//! delta identity, without signed or temporarily overflowing sums.
//! Input snapshots, not SQL mutation logs, establish the exact delta.
use crate::{Factor,Key,Var,Semiring};
use crate::planner::{Pair,Slices};
use crate::execution_cache::{ExecutionCache,ExecutionCacheStats};
use std::collections::{BTreeMap,BTreeSet};
use std::cell::Cell;

const MAX_ROWS:usize=8192;
const MAX_OUTPUT:usize=8192;
const MAX_WORDS:usize=32768;
const MAX_CHANGED_KEYS:usize=32;
const MAX_DELTA_PRODUCTS:usize=262144;
const CAP:usize=4;
const WEIGHT:usize=4*1024*1024;
type Profile=Vec<(Vec<Key>,u128)>;
type Profiles=BTreeMap<Key,Profile>;
type Output=BTreeMap<Vec<Key>,u128>;
#[derive(Clone,Debug,PartialEq,Eq)]
struct Side{scope:Vec<Var>,profiles:Profiles}
#[derive(Clone,Debug,PartialEq,Eq)]
struct Input{var:Var,left:Side,right:Side}
#[derive(Clone,Debug)]
struct Artifact{scope:Vec<Var>,rows:Output}
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct JoinDeltaStats{
    pub exact_reuses:u64,
    pub delta_reuses:u64,
    pub changed_keys:u64,
    pub removed_products:u64,
    pub added_products:u64,
}
std::thread_local!{
    static CACHE:ExecutionCache<Input,Artifact,CAP,WEIGHT>=ExecutionCache::default();
    static DELTA:Cell<JoinDeltaStats>=Cell::new(JoinDeltaStats::default());
}
pub fn join_contraction_cache_stats()->ExecutionCacheStats{CACHE.try_with(|c|c.stats()).unwrap_or_default()}
pub fn join_contraction_delta_stats()->JoinDeltaStats{DELTA.try_with(Cell::get).unwrap_or_default()}
fn record(hit:bool,keys:usize,removed:usize,added:usize){
    let _=DELTA.try_with(|c|{
        let mut s=c.get();
        if hit{s.exact_reuses=s.exact_reuses.saturating_add(1);}
        else{s.delta_reuses=s.delta_reuses.saturating_add(1);}
        s.changed_keys=s.changed_keys.saturating_add(keys as u64);
        s.removed_products=s.removed_products.saturating_add(removed as u64);
        s.added_products=s.added_products.saturating_add(added as u64);
        c.set(s);
    });
}
fn side<S:Semiring>(f:&Factor<S>,pos:usize,slices:&Slices<'_,S>)->Option<Side>{
    let mut scope=f.scope().to_vec();scope.remove(pos);
    let mut profiles=Profiles::new();
    for (&key,rows) in slices{
        let mut p=Vec::with_capacity(rows.len());
        for &(row,w) in rows{
            let weight=w.quotient_natural()?;
            if weight==0{continue;}
            let coordinate=row[..pos].iter().chain(&row[pos+1..]).copied().collect();
            p.push((coordinate,weight));
        }
        if !p.is_empty(){profiles.insert(key,p);}
    }
    Some(Side{scope,profiles})
}
pub(super) struct Probe{input:Input,baseline:u128,scan:usize}
pub(super) fn prepare<S:Semiring>(pair:&Pair<'_,S>,var:Var)->Option<Probe>{
    S::quotient_from_natural(1)?;
    if pair.input>MAX_ROWS as u128||pair.baseline<=pair.input.saturating_mul(8){return None;}
    let words=|f:&Factor<S>|f.rows().len().checked_mul(f.scope().len().checked_add(2)?);
    let scan=words(pair.left)?.checked_add(words(pair.right)?)?;
    if scan>MAX_WORDS||(scan as u128)*((CAP+1) as u128)>=pair.baseline{return None;}
    let mut left=side(pair.left,pair.lp,&pair.ls)?;
    let mut right=side(pair.right,pair.rp,&pair.rs)?;
    // Canonical orientation by remaining scopes; independent of the
    // planner's size-based choice, which can flip after an edit.
    if left.scope>right.scope{std::mem::swap(&mut left,&mut right);}
    Some(Probe{input:Input{var,left,right},baseline:pair.baseline,scan})
}
impl Input{
    fn compatible(&self,other:&Self)->bool{
        self.var==other.var&&self.left.scope==other.left.scope&&self.right.scope==other.right.scope
    }
    fn scope(&self)->Vec<Var>{
        let mut scope=self.left.scope.iter().chain(&self.right.scope).copied().collect::<Vec<_>>();
        scope.sort_unstable();scope
    }
    fn positions(&self,scope:&[Var])->Option<Vec<(bool,usize)>>{
        scope.iter().map(|v|match self.left.scope.binary_search(v){
            Ok(p)=>Some((true,p)),
            Err(_)=>Some((false,self.right.scope.binary_search(v).ok()?)),
        }).collect()
    }
    // Serialized coordinate/weight scan proxy; unlike resident
    // storage this does not charge allocation headers as comparisons.
    fn scan_words(&self)->usize{
        [&self.left,&self.right].iter().map(|s|{
            s.profiles.values().map(|p|p.len().saturating_mul(s.scope.len()+3)).sum::<usize>()
        }).sum()
    }
    fn weight(&self)->usize{
        let mut w=256+8*(self.left.scope.len()+self.right.scope.len());
        for s in [&self.left,&self.right]{
            for p in s.profiles.values(){
                w=w.saturating_add(128);
                for (row,_) in p{w=w.saturating_add(64+8*row.len());}
            }
        }
        w
    }
}
impl Artifact{
    fn from_factor<S:Semiring>(factor:&Factor<S>)->Option<Self>{
        if factor.rows().len()>MAX_OUTPUT{return None;}
        let mut rows=Output::new();
        for (row,w) in factor.rows(){
            let w=w.quotient_natural()?;
            if w!=0{rows.insert(row.clone(),w);}
        }
        Some(Self{scope:factor.scope().to_vec(),rows})
    }
    fn to_factor<S:Semiring>(&self)->Option<Factor<S>>{
        let mut rows=BTreeMap::new();
        for (row,&w) in &self.rows{
            let value=S::quotient_from_natural(w)?;
            if value!=S::zero(){rows.insert(row.clone(),value);}
        }
        Some(Factor{scope:self.scope.clone(),rows})
    }
    fn weight(&self)->usize{
        self.rows.keys().fold(128+8*self.scope.len(),|w,k|w.saturating_add(128+8*k.len()))
    }
}
fn changed(old:&Input,new:&Input)->Option<BTreeSet<Key>>{
    if !old.compatible(new){return None;}
    let mut out=BTreeSet::new();
    for (a,b) in [(&old.left.profiles,&new.left.profiles),(&old.right.profiles,&new.right.profiles)]{
        for (k,v) in a{if b.get(k)!=Some(v){out.insert(*k);if out.len()>MAX_CHANGED_KEYS{return None;}}}
        for k in b.keys(){if !a.contains_key(k){out.insert(*k);if out.len()>MAX_CHANGED_KEYS{return None;}}}
    }
    Some(out)
}
fn products(input:&Input,keys:&BTreeSet<Key>)->Option<usize>{
    keys.iter().try_fold(0usize,|n,k|{
        let a=input.left.profiles.get(k).map_or(0,Vec::len);
        let b=input.right.profiles.get(k).map_or(0,Vec::len);
        n.checked_add(a.checked_mul(b)?)
    })
}
fn apply_products(input:&Input,keys:&BTreeSet<Key>,positions:&[(bool,usize)],out:&mut Output,subtract:bool)->Option<()>{
    for key in keys{
        let (Some(a),Some(b))=(input.left.profiles.get(key),input.right.profiles.get(key))else{continue;};
        for (x,l) in a{for (y,r) in b{
            let value=l.checked_mul(*r)?;
            let coordinate=positions.iter().map(|&(left,p)|if left{x[p]}else{y[p]}).collect::<Vec<_>>();
            if subtract{
                let next=out.get(&coordinate)?.checked_sub(value)?;
                if next==0{out.remove(&coordinate);}else{out.insert(coordinate,next);}
            }else{
                let next=out.get(&coordinate).copied().unwrap_or(0).checked_add(value)?;
                if !out.contains_key(&coordinate)&&out.len()>=MAX_OUTPUT{return None;}
                out.insert(coordinate,next);
            }
        }}
    }
    Some(())
}
impl Probe{
    fn store(&self,artifact:Artifact){
        let weight=self.input.weight().saturating_add(artifact.weight());
        let _=CACHE.try_with(|c|c.insert(self.input.clone(),artifact,weight));
    }
    pub(super) fn remember<S:Semiring>(self,out:&Factor<S>){
        if let Some(a)=Artifact::from_factor(out){self.store(a);}
    }
    pub(super) fn reuse<S:Semiring>(&self,_pair:&Pair<'_,S>)->Option<Factor<S>>{
        if let Some(hit)=CACHE.try_with(|c|c.get(&self.input)).ok().flatten(){
            if (self.scan as u128)*(CAP as u128+1)+hit.rows.len() as u128>=self.baseline{return None;}
            let result=hit.to_factor()?;
            record(true,0,0,0);return Some(result);
        }
        let candidates=CACHE.try_with(|c|c.candidates()).ok()?;
        // Bound comparisons to one compatible predecessor. No inference
        // about table identity or transaction lineage is required.
        let (old,artifact)=candidates.into_iter().rev().find(|(k,_)|self.input.compatible(k))?;
        let keys=changed(&old,&self.input)?;
        let removed=products(&old,&keys)?;
        let added=products(&self.input,&keys)?;
        let total=removed.checked_add(added)?;
        if total>MAX_DELTA_PRODUCTS{return None;}
        // Conservative proxy includes old/new scans, cloning and
        // reconstructing output. No wall-clock speed claim.
        let work=(self.scan as u128)*(CAP as u128+2)
            +old.scan_words() as u128
            +3*artifact.rows.len() as u128
            +2*total as u128;
        if work>=self.baseline{return None;}
        let scope=self.input.scope();
        if artifact.scope!=scope{return None;}
        let positions=self.input.positions(&scope)?;
        let mut rows=artifact.rows.clone();
        // Subtract ALL old affected contributions before adding any
        // new ones. Intermediate values are bounded by old/new results.
        apply_products(&old,&keys,&positions,&mut rows,true)?;
        apply_products(&self.input,&keys,&positions,&mut rows,false)?;
        let artifact=Artifact{scope,rows};
        let result=artifact.to_factor()?;
        self.store(artifact);
        record(false,keys.len(),removed,added);
        Some(result)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn factor(left:bool,change:bool)->Factor<u128>{
        let scope=if left{vec![1,2]}else{vec![2,3]};
        let rows=(0u64..46).flat_map(|k|(0u64..88).filter_map(move|x|{
            if change&&left&&k==0{return None;}
            if change&&!left&&k==1&&x==0{return None;}
            let row=if left{vec![x,k]}else{vec![k,x]};
            let weight=1+(x+k)%5+u64::from(change&&k==2&&x==1);
            Some((row,weight as u128))
        }));
        Factor::new(scope,rows).unwrap()
    }
    #[test]
    fn both_sides_change_and_deleted_support_matches_direct(){
        let a=factor(true,false);let b=factor(false,false);
        let initial=a.join_sum_out(&b,2).unwrap();
        assert_eq!(initial,a.contract(&b,Some(2)).unwrap());
        let before=join_contraction_delta_stats();
        let a=factor(true,true);let b=factor(false,true);
        let actual=b.join_sum_out(&a,2).unwrap();
        assert_eq!(actual,a.contract(&b,Some(2)).unwrap());
        let after=join_contraction_delta_stats();
        assert_eq!(after.delta_reuses,before.delta_reuses+1);
        assert_eq!(after.changed_keys,before.changed_keys+3);
        assert_eq!(a.join_sum_out(&b,2).unwrap(),actual);
        assert_eq!(join_contraction_delta_stats().exact_reuses,after.exact_reuses+1);
    }
    #[test]
    fn removal_before_addition_preserves_u128_boundary(){
        let old=Input{var:2,left:Side{scope:vec![1],profiles:BTreeMap::from([(1,vec![(vec![0],u128::MAX)])])},
            right:Side{scope:vec![3],profiles:BTreeMap::from([(1,vec![(vec![0],1)])])}};
        let new=Input{var:2,left:Side{scope:vec![1],profiles:BTreeMap::from([(2,vec![(vec![0],u128::MAX)])])},
            right:Side{scope:vec![3],profiles:BTreeMap::from([(2,vec![(vec![0],1)])])}};
        let keys=changed(&old,&new).unwrap();
        let pos=old.positions(&[1,3]).unwrap();
        let mut rows=BTreeMap::from([(vec![0,0],u128::MAX)]);
        apply_products(&old,&keys,&pos,&mut rows,true).unwrap();
        assert!(rows.is_empty());
        apply_products(&new,&keys,&pos,&mut rows,false).unwrap();
        assert_eq!(rows[&vec![0,0]],u128::MAX);
    }
}
