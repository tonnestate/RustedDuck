//! Exact, bounded reuse of multiway variable-elimination buckets.
//! Complete input profiles, scopes and natural weights authorize hits.
//! The existing planner may return several reduced factors; all can be
//! cached for exact reuse. Delta replacement requires a single output.
//! A bucket is a local dependency node, not a persisted SQL view.
use crate::{Factor,Key,Semiring,Var};
use crate::execution_cache::{ExecutionCache,ExecutionCacheStats};
use std::cell::Cell;
use std::collections::{BTreeMap,BTreeSet};

const CAP:usize=4;
const WEIGHT:usize=4*1024*1024;
const MAX_FACTORS:usize=8;
const MAX_ARITY:usize=32;
const MAX_INPUT_ROWS:usize=8192;
const MAX_WORDS:usize=32768;
const MAX_OUTPUT_ROWS:usize=8192;
const MAX_CHANGED_KEYS:usize=32;
const MAX_DELTA_PRODUCTS:usize=262144;

type Rows=BTreeMap<Vec<Key>,u128>;
#[derive(Clone,Debug,PartialEq,Eq,PartialOrd,Ord)]
struct InputFactor{
    boundary:Vec<Var>,
    profiles:BTreeMap<Key,Rows>,
}
#[derive(Clone,Debug,PartialEq,Eq)]
struct BucketKey{var:Var,factors:Vec<InputFactor>}
#[derive(Clone,Debug)]
struct Artifact{outputs:Vec<Factor<u128>>}

#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct MultiwayDeltaStats{
    pub exact_reuses:u64,
    pub delta_reuses:u64,
    pub changed_keys:u64,
    /// Upper bound on compatible combinations, not actual arithmetic
    /// operations: extra shared boundary coordinates can reduce it.
    pub old_product_upper:u64,
    pub new_product_upper:u64,
}
std::thread_local!{
    static CACHE:ExecutionCache<BucketKey,Artifact,CAP,WEIGHT>=ExecutionCache::default();
    static STATS:Cell<MultiwayDeltaStats>=Cell::new(MultiwayDeltaStats::default());
}
pub fn multiway_cache_stats()->ExecutionCacheStats{CACHE.try_with(|c|c.stats()).unwrap_or_default()}
pub fn multiway_delta_stats()->MultiwayDeltaStats{STATS.try_with(Cell::get).unwrap_or_default()}
fn record(hit:bool,keys:usize,old:usize,new:usize){
    let _=STATS.try_with(|c|{
        let mut s=c.get();
        if hit{s.exact_reuses=s.exact_reuses.saturating_add(1);}
        else{s.delta_reuses=s.delta_reuses.saturating_add(1);}
        s.changed_keys=s.changed_keys.saturating_add(keys as u64);
        s.old_product_upper=s.old_product_upper.saturating_add(old as u64);
        s.new_product_upper=s.new_product_upper.saturating_add(new as u64);
        c.set(s);
    });
}
impl BucketKey{
    fn compatible(&self,other:&Self)->bool{
        self.var==other.var&&self.factors.len()==other.factors.len()&&
            self.factors.iter().zip(&other.factors).all(|(a,b)|a.boundary==b.boundary)
    }
    fn scope(&self)->Vec<Var>{
        self.factors.iter().flat_map(|f|f.boundary.iter().copied()).collect::<BTreeSet<_>>().into_iter().collect()
    }
    fn scan_words(&self)->usize{
        self.factors.iter().map(|f|f.profiles.values().map(|p|p.len()*(f.boundary.len()+3)).sum::<usize>()).sum()
    }
    fn weight(&self)->usize{
        let mut w=256usize;
        for f in &self.factors{
            w=w.saturating_add(128+8*f.boundary.len());
            for p in f.profiles.values(){
                w=w.saturating_add(128);
                for k in p.keys(){w=w.saturating_add(128+8*k.len());}
            }
        }
        w
    }
    fn products_at(&self,key:Key)->u128{
        // A missing profile contributes exactly zero, even if the
        // product of other profile sizes would exceed an integer limit.
        let mut product=1u128;
        for f in &self.factors{
            let Some(p)=f.profiles.get(&key)else{return 0;};
            product=product.saturating_mul(p.len() as u128);
        }
        product
    }
    fn baseline(&self)->u128{
        self.factors.first().map_or(0,|f|f.profiles.keys().fold(0u128,|n,&k|n.saturating_add(self.products_at(k))))
    }
    fn changed(&self,other:&Self)->Option<BTreeSet<Key>>{
        if !self.compatible(other){return None;}
        let mut out=BTreeSet::new();
        // Canonical factor order preserves multiplicity. If two factors
        // have equal scopes and reorder after an edit, marking more
        // keys as changed is safe; no unchanged contribution is lost.
        for (a,b) in self.factors.iter().zip(&other.factors){
            for (k,v) in &a.profiles{
                if b.profiles.get(k)!=Some(v){out.insert(*k);}
                if out.len()>MAX_CHANGED_KEYS{return None;}
            }
            for k in b.profiles.keys(){
                if !a.profiles.contains_key(k){out.insert(*k);}
                if out.len()>MAX_CHANGED_KEYS{return None;}
            }
        }
        Some(out)
    }
    fn products(&self,keys:&BTreeSet<Key>)->Option<usize>{
        keys.iter().try_fold(0usize,|n,&k|n.checked_add(usize::try_from(self.products_at(k)).ok()?))
    }
    /// Contract a single eliminated-key slice without expanding any
    /// other slice. Ordinary natural joins enforce equality on every
    /// remaining shared coordinate, including cyclic bucket scopes.
    fn contract_key(&self,key:Key)->Option<Option<Factor<u128>>>{
        if self.products_at(key)==0{return Some(None);}
        let mut factors=self.factors.iter().map(|f|{
            let rows=f.profiles.get(&key)?;
            Some(Factor{scope:f.boundary.clone(),rows:rows.clone()})
        }).collect::<Option<Vec<_>>>()?;
        factors.sort_by_key(|f|f.rows.len());
        let mut it=factors.into_iter();
        let mut out=it.next()?;
        for f in it{out=out.join(&f).ok()?;}
        Some(Some(out))
    }
    fn replace(&self,keys:&BTreeSet<Key>,scope:&[Var],rows:&mut Rows,subtract:bool)->Option<()>{
        for &key in keys{
            let Some(f)=self.contract_key(key)? else{continue;};
            if f.scope()!=scope{return None;}
            for (coordinate,weight) in f.rows{
                if subtract{
                    let n=rows.get(&coordinate)?.checked_sub(weight)?;
                    if n==0{rows.remove(&coordinate);}else{rows.insert(coordinate,n);}
                }else{
                    let n=rows.get(&coordinate).copied().unwrap_or(0).checked_add(weight)?;
                    if !rows.contains_key(&coordinate)&&rows.len()>=MAX_OUTPUT_ROWS{return None;}
                    rows.insert(coordinate,n);
                }
            }
        }
        Some(())
    }
}
impl Artifact{
    fn from_factors<S:Semiring>(factors:&[Factor<S>])->Option<Self>{
        if factors.is_empty()||factors.len()>MAX_FACTORS{return None;}
        let mut n=0usize;let mut words=0usize;
        let mut outputs=Vec::new();
        for f in factors{
            n=n.checked_add(f.rows().len())?;
            words=words.checked_add(f.rows().len().checked_mul(f.scope().len().checked_add(2)?)?)?;
            if n>MAX_OUTPUT_ROWS||words>MAX_WORDS||f.scope().len()>MAX_ARITY{return None;}
            let mut rows=Rows::new();
            for (k,w) in f.rows(){
                let w=w.quotient_natural()?;
                if w!=0{rows.insert(k.clone(),w);}
            }
            outputs.push(Factor{scope:f.scope().to_vec(),rows});
        }
        Some(Self{outputs})
    }
    fn materialize<S:Semiring>(&self)->Option<Vec<Factor<S>>>{
        self.outputs.iter().map(|f|{
            let mut rows=BTreeMap::new();
            for (key,&w) in f.rows(){
                let w=S::quotient_from_natural(w)?;
                if w!=S::zero(){rows.insert(key.clone(),w);}
            }
            Some(Factor{scope:f.scope().to_vec(),rows})
        }).collect()
    }
    fn row_count(&self)->usize{self.outputs.iter().map(|f|f.rows().len()).sum()}
    fn weight(&self)->usize{
        self.outputs.iter().fold(128usize,|w,f|{
            f.rows().keys().fold(w.saturating_add(128+8*f.scope().len()),|w,k|w.saturating_add(128+8*k.len()))
        })
    }
}
pub(super) struct Probe{input:BucketKey,baseline:u128,scan:usize}
pub(super) fn prepare<S:Semiring>(bucket:&[&Factor<S>],var:Var)->Option<Probe>{
    if !(3..=MAX_FACTORS).contains(&bucket.len())||
        bucket.iter().all(|f|f.scope().len()==1){return None;}
    S::quotient_from_natural(1)?;
    let mut count=0usize;let mut scan=0usize;
    for f in bucket{
        if f.scope().len()>MAX_ARITY{return None;}
        count=count.checked_add(f.rows().len())?;
        scan=scan.checked_add(f.rows().len().checked_mul(f.scope().len()+2)?)?;
        if count>MAX_INPUT_ROWS||scan>MAX_WORDS{return None;}
    }
    let mut factors=Vec::new();
    for f in bucket{
        let p=f.scope().binary_search(&var).ok()?;
        let mut boundary=f.scope().to_vec();boundary.remove(p);
        let mut profiles=BTreeMap::<Key,Rows>::new();
        for (row,w) in f.rows(){
            let w=w.quotient_natural()?;
            if w==0{continue;}
            let coordinate=row[..p].iter().chain(&row[p+1..]).copied().collect();
            profiles.entry(row[p]).or_default().insert(coordinate,w);
        }
        factors.push(InputFactor{boundary,profiles});
    }
    factors.sort_unstable();
    let input=BucketKey{var,factors};
    if input.scope().len()>MAX_ARITY{return None;}
    let baseline=input.baseline();
    // An upper-bound work proxy, not a latency or speedup guarantee.
    if baseline<=(scan as u128)*(CAP as u128+2){return None;}
    Some(Probe{input,baseline,scan})
}
impl Probe{
    fn store(&self,artifact:Artifact){
        let weight=self.input.weight().saturating_add(artifact.weight());
        let _=CACHE.try_with(|c|c.insert(self.input.clone(),artifact,weight));
    }
    pub(super) fn remember<S:Semiring>(self,out:&[Factor<S>]){
        if let Some(a)=Artifact::from_factors(out){self.store(a);}
    }
    pub(super) fn reuse<S:Semiring>(&self)->Option<Vec<Factor<S>>>{
        if let Some(a)=CACHE.try_with(|c|c.get(&self.input)).ok().flatten(){
            if (self.scan as u128)*(CAP as u128+1)+a.row_count() as u128>=self.baseline{return None;}
            let out=a.materialize()?;
            record(true,0,0,0);return Some(out);
        }
        let candidates=CACHE.try_with(|c|c.candidates()).ok()?;
        let (old,a)=candidates.into_iter().rev().find(|(k,a)|self.input.compatible(k)&&a.outputs.len()==1)?;
        let keys=old.changed(&self.input)?;
        if keys.is_empty(){return None;}
        let removed=old.products(&keys)?;let added=self.input.products(&keys)?;
        let total=removed.checked_add(added)?;
        if total>MAX_DELTA_PRODUCTS{return None;}
        let work=(self.scan as u128)*(CAP as u128+2)+old.scan_words() as u128+
            3*a.row_count() as u128+(total as u128)*(self.input.factors.len() as u128);
        if work>=self.baseline{return None;}
        let scope=self.input.scope();
        let previous=&a.outputs[0];
        if previous.scope()!=scope.as_slice(){return None;}
        let mut rows=previous.rows().clone();
        old.replace(&keys,&scope,&mut rows,true)?;
        self.input.replace(&keys,&scope,&mut rows,false)?;
        if rows.len().checked_mul(scope.len()+2)?>MAX_WORDS{return None;}
        let artifact=Artifact{outputs:vec![Factor{scope,rows}]};
        let result=artifact.materialize()?;
        self.store(artifact);
        record(false,keys.len(),removed,added);
        Some(result)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn factor(var:Var,edit:bool)->Factor<u128>{
        let scope=vec![0,var];
        Factor::new(scope,(0u64..48).flat_map(|k|(0u64..12).filter_map(move|x|{
            if edit&&var==1&&k==0{return None;}
            let weight=1+(x+k)%5+u64::from(edit&&var==2&&k==1&&x==0);
            Some((vec![k,x],weight as u128))
        }))).unwrap()
    }
    #[test]
    fn delta_three_way_bucket_and_exact_reuse(){
        let a=factor(1,false);let b=factor(2,false);let c=factor(3,false);
        let base=crate::evaluate(vec![a.clone(),b.clone(),c.clone()],&[0]).unwrap();
        let direct=a.join(&b).unwrap().contract(&c,Some(0)).unwrap();
        assert_eq!(base,direct);
        let before=multiway_delta_stats();
        let a=factor(1,true);let b=factor(2,true);
        let actual=crate::evaluate(vec![c.clone(),b.clone(),a.clone()],&[0]).unwrap();
        assert_eq!(actual,a.join(&b).unwrap().contract(&c,Some(0)).unwrap());
        let after=multiway_delta_stats();
        assert_eq!(after.delta_reuses,before.delta_reuses+1);
        assert_eq!(after.changed_keys,before.changed_keys+2);
        let again=crate::evaluate(vec![a,b,c],&[0]).unwrap();
        assert_eq!(again,actual);
        assert_eq!(multiway_delta_stats().exact_reuses,after.exact_reuses+1);
    }
    #[test]
    fn cyclic_boundary_compatibility_and_full_width_weights(){
        let f=|boundary:Vec<Var>,p:Rows|InputFactor{boundary,profiles:BTreeMap::from([(7,p)])};
        let a=f(vec![1,2],Rows::from([(vec![0,0],u128::MAX),(vec![1,1],2)]));
        let b=f(vec![2,3],Rows::from([(vec![0,0],1),(vec![1,0],1)]));
        let c=f(vec![1,3],Rows::from([(vec![0,0],1),(vec![1,1],1)]));
        let old=BucketKey{var:0,factors:vec![a,b,c]};
        let scope=old.scope();
        let contribution=old.contract_key(7).unwrap().unwrap();
        assert_eq!(contribution.rows(),&Rows::from([(vec![0,0,0],u128::MAX)]));
        let mut rows=contribution.rows().clone();
        let keys=BTreeSet::from([7]);
        old.replace(&keys,&scope,&mut rows,true).unwrap();
        assert!(rows.is_empty());
        old.replace(&keys,&scope,&mut rows,false).unwrap();
        assert_eq!(rows,contribution.rows);
    }
}
