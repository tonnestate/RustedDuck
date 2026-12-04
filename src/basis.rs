//! Bounded exact sparse rank factorization for natural-number contractions.
//! Internal rational arithmetic permits signed coefficients, but only
//! verified nonnegative integral results are exported to the semiring.
//! Every unsupported case, work limit, or arithmetic failure declines.
use crate::{Factor, Key, Semiring, Var};
use crate::planner::{Pair, Row, MAX_BASIS_ROWS};
use std::collections::{BTreeMap,BTreeSet};
use std::cell::Cell;
use crate::execution_cache::{ExecutionCache,ExecutionCacheStats};
use std::sync::Arc;

const MAX_RANK: usize = 8;
const MAX_WORK: u128 = 2_000_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Rational {
    n: i128,
    d: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Rational {
    pub(crate) const ONE: Self = Self { n: 1, d: 1 };
    pub(crate) const ZERO: Self = Self { n: 0, d: 1 };

    pub(crate) fn new(mut n: i128, mut d: i128) -> Option<Self> {
        if d == 0 { return None; }
        if n == 0 { return Some(Self { n: 0, d: 1 }); }
        if d < 0 {
            n = n.checked_neg()?;
            d = d.checked_neg()?;
        }
        let g = gcd(n.checked_abs()?, d);
        Some(Self { n: n / g, d: d / g })
    }

    pub(crate) fn from_natural(n: u128) -> Option<Self> {
        Self::new(i128::try_from(n).ok()?, 1)
    }

    pub(crate) fn is_zero(self) -> bool { self.n == 0 }

    /// Convert a finite nonnegative binary64 exactly, or decline when
    /// its dyadic numerator/denominator cannot fit checked i128.
    pub(crate) fn from_probability(v:f64)->Option<Self>{
        if !v.is_finite()||v<0.0||v>1.0{return None;}
        if v==0.0{return Some(Self::ZERO);}
        let bits=v.to_bits();
        let exp=((bits>>52)&0x7ff) as i32;
        let mut mantissa=(bits&((1u64<<52)-1))|if exp==0{0}else{1u64<<52};
        let mut power=if exp==0{-1074}else{exp-1023-52};
        let zeros=mantissa.trailing_zeros();
        mantissa>>=zeros;power+=zeros as i32;
        if power>=0{
            if power>126{return None;}
            Self::new(i128::from(mantissa).checked_mul(1i128<<power)?,1)
        }else{
            if power < -126{return None;}
            Self::new(i128::from(mantissa),1i128<<(-power))
        }
    }
    pub(crate) fn as_f64(self)->f64{self.n as f64/self.d as f64}

    pub(crate) fn neg(self) -> Option<Self> {
        Self::new(self.n.checked_neg()?, self.d)
    }

    pub(crate) fn add(self, rhs: Self) -> Option<Self> {
        let g = gcd(self.d, rhs.d);
        let a = rhs.d / g;
        let b = self.d / g;
        let n = self.n.checked_mul(a)?.checked_add(rhs.n.checked_mul(b)?)?;
        Self::new(n, self.d.checked_mul(a)?)
    }

    pub(crate) fn mul(self, rhs: Self) -> Option<Self> {
        if self.is_zero() || rhs.is_zero() { return Self::new(0, 1); }
        let g = gcd(self.n.checked_abs()?, rhs.d);
        let h = gcd(rhs.n.checked_abs()?, self.d);
        Self::new(
            (self.n / g).checked_mul(rhs.n / h)?,
            (self.d / h).checked_mul(rhs.d / g)?,
        )
    }

    pub(crate) fn div(self, rhs: Self) -> Option<Self> {
        self.mul(Self::new(rhs.d, rhs.n)?)
    }

    pub(crate) fn natural(self) -> Option<u128> {
        if self.d != 1 || self.n < 0 { return None; }
        u128::try_from(self.n).ok()
    }
}

type Sparse = BTreeMap<Vec<Key>, Rational>;
fn boundary(row: &[Key], pos: usize) -> Vec<Key> {
    row[..pos].iter().chain(&row[pos + 1..]).copied().collect()
}

fn sparse_profile<S: Semiring>(rows: &[Row<'_, S>], pos: usize) -> Option<Sparse> {
    let mut result = Sparse::new();
    for &(row, weight) in rows {
        let value = Rational::from_natural(weight.quotient_natural()?)?;
        if !value.is_zero() { result.insert(boundary(row, pos), value); }
    }
    Some(result)
}

fn accumulate(out: &mut Sparse, key: Vec<Key>, value: Rational) -> Option<()> {
    if value.is_zero() { return Some(()); }
    let next = match out.get(&key) {
        Some(old) => old.add(value)?,
        None => value,
    };
    if next.is_zero() { out.remove(&key); }
    else { out.insert(key, next); }
    Some(())
}

fn add_scaled(out: &mut Sparse, vector: &Sparse, coefficient: Rational) -> Option<()> {
    for (key, &value) in vector {
        accumulate(out, key.clone(), value.mul(coefficient)?)?;
    }
    Some(())
}

struct Work {
    remaining: u128,
}

impl Work {
    fn charge(&mut self, n: u128) -> Option<()> {
        self.remaining = self.remaining.checked_sub(n)?;
        Some(())
    }
}

struct BasisVector {
    pivot: Vec<Key>,
    vector: Sparse,
    opposite: Sparse,
}

// The complete left factor, including the eliminated coordinate, is
// the certificate key. No partner keys or values are cached. A change
// in any left weight, scope or tuple cannot hit an old certificate.
// A related key may instead authorize a checked local basis evolution.
const CACHE_ENTRIES:usize=4;
const CACHE_WEIGHT:usize=1024*1024;
const MAX_KEY_WORDS:usize=8192;
const MAX_CHANGED_TUPLES:usize=128;
const MAX_CHANGED_PROFILES:usize=32;
type Vectors=Vec<(Vec<Key>,Sparse)>;
#[derive(Clone,Debug)]
struct LeftBasis{
    vectors:Arc<Vectors>,
    // Short coefficient vectors are implicitly zero-extended when
    // independent directions are appended in a later version.
    coefficients:BTreeMap<Key,Arc<Vec<Rational>>>,
}
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct JoinBasisEvolutionStats{
    pub evolved_certificates:u64,
    pub reused_profiles:u64,
    pub recertified_profiles:u64,
    pub removed_profiles:u64,
    pub appended_directions:u64,
}

std::thread_local!{
    static LEFT_BASES:ExecutionCache<Vec<u64>,LeftBasis,CACHE_ENTRIES,CACHE_WEIGHT>=ExecutionCache::default();
    static EVOLUTION:Cell<JoinBasisEvolutionStats>=Cell::new(JoinBasisEvolutionStats::default());
}
/// Cache statistics for sparse rational JOIN basis certificates on the
/// current worker thread. These are storage proxies, not process RSS.
pub fn join_basis_cache_stats()->ExecutionCacheStats{
    LEFT_BASES.try_with(|c|c.stats()).unwrap_or_default()
}
/// Successful local certificate evolutions on the current worker.
pub fn join_basis_evolution_stats()->JoinBasisEvolutionStats{
    EVOLUTION.try_with(Cell::get).unwrap_or_default()
}
fn record_evolution(delta:JoinBasisEvolutionStats){
    let _=EVOLUTION.try_with(|c|{
        let mut s=c.get();
        s.evolved_certificates=s.evolved_certificates.saturating_add(delta.evolved_certificates);
        s.reused_profiles=s.reused_profiles.saturating_add(delta.reused_profiles);
        s.recertified_profiles=s.recertified_profiles.saturating_add(delta.recertified_profiles);
        s.removed_profiles=s.removed_profiles.saturating_add(delta.removed_profiles);
        s.appended_directions=s.appended_directions.saturating_add(delta.appended_directions);
        c.set(s);
    });
}
fn left_key<S:Semiring>(left:&Factor<S>,lp:usize,work:&mut Work)->Option<Vec<u64>>{
    let arity=left.scope.len();
    let words=3usize.checked_add(arity)?.checked_add(left.rows.len().checked_mul(arity.checked_add(2)?)?)?;
    if words>MAX_KEY_WORDS{return None;}
    // Bounded exact comparisons, including construction of the key.
    work.charge((words as u128).checked_mul((CACHE_ENTRIES+1) as u128)?)?;
    let mut key=Vec::with_capacity(words);
    key.extend([arity as u64,lp as u64,left.rows.len() as u64]);
    key.extend(left.scope.iter().map(|&v|u64::from(v)));
    for (row,w) in &left.rows{
        key.extend_from_slice(row);
        let w=w.quotient_natural()?;
        key.extend([w as u64,(w>>64) as u64]);
    }
    Some(key)
}
/// Compare the complete canonical input keys, including both words of
/// every weight. Ordered row keys permit a merge without hash equality.
/// Scope and eliminated coordinate must match. A deleted/inserted
/// tuple or changed weight invalidates its whole join-key profile.
fn changed_profiles(old:&[u64],new:&[u64],work:&mut Work)->Option<BTreeSet<Key>>{
    let arity=usize::try_from(*new.first()?).ok()?;
    let lp=usize::try_from(*new.get(1)?).ok()?;
    let head=3usize.checked_add(arity)?;
    let stride=arity.checked_add(2)?;
    if arity==0||lp>=arity||old.len()<head||new.len()<head||
        old[..2]!=new[..2]||old[3..head]!=new[3..head]{return None;}
    if old.len()-head!=usize::try_from(old[2]).ok()?.checked_mul(stride)?||
        new.len()-head!=usize::try_from(new[2]).ok()?.checked_mul(stride)?{return None;}
    work.charge((old.len() as u128).checked_add(new.len() as u128)?.checked_mul(2)?)?;
    let mut a=old[head..].chunks_exact(stride).peekable();
    let mut b=new[head..].chunks_exact(stride).peekable();
    let mut touched=BTreeSet::new();
    let mut changes=0usize;
    loop{
        let key=match (a.peek(),b.peek()){
            (Some(x),Some(y))=>match x[..arity].cmp(&y[..arity]){
                std::cmp::Ordering::Less=>a.next()?[lp],
                std::cmp::Ordering::Greater=>b.next()?[lp],
                std::cmp::Ordering::Equal=>{
                    let x=a.next()?;let y=b.next()?;
                    if x==y{continue;}
                    x[lp]
                }
            },
            (Some(_),None)=>a.next()?[lp],
            (None,Some(_))=>b.next()?[lp],
            (None,None)=>break,
        };
        changes+=1;touched.insert(key);
        if changes>MAX_CHANGED_TUPLES||touched.len()>MAX_CHANGED_PROFILES{return None;}
    }
    Some(touched)
}
/// Reduce one exact profile and independently reconstruct it. Appending
/// a direction preserves every previous coefficient vector (zero tail).
fn certify_profile(vectors:&mut Arc<Vectors>,original:&Sparse,work:&mut Work)->Option<Vec<Rational>>{
    let mut residual=original.clone();
    let mut c=Vec::new();
    for (pivot,v) in vectors.iter(){
        work.charge(1)?;
        let a=residual.get(pivot).copied().unwrap_or(Rational::ZERO);
        c.push(a);
        if !a.is_zero(){
            work.charge(v.len() as u128)?;
            add_scaled(&mut residual,v,a.neg()?)?;
        }
    }
    if let Some((pivot,&a))=residual.first_key_value(){
        if vectors.len()>=MAX_RANK{return None;}
        let pivot=pivot.clone();
        let copy=vectors.iter().try_fold(0u128,|n,(_,v)|n.checked_add(v.len() as u128))?;
        work.charge(copy.checked_add(residual.len() as u128)?)?;
        let inverse=Rational::ONE.div(a)?;
        for x in residual.values_mut(){*x=x.mul(inverse)?;}
        c.push(a);Arc::make_mut(vectors).push((pivot,residual));
    }
    let mut check=Sparse::new();
    for ((_,v),&a) in vectors.iter().zip(&c){
        if a.is_zero(){continue;}
        work.charge(v.len() as u128)?;
        add_scaled(&mut check,v,a)?;
    }
    work.charge(original.len() as u128)?;
    if &check!=original{return None;}
    Some(c)
}
impl LeftBasis{
    /// Exact elimination over every left join key.
    fn build<S:Semiring>(pair:&Pair<'_,S>,work:&mut Work)->Option<Self>{
        let mut vectors=Arc::new(Vectors::new());
        let mut coefficients=BTreeMap::new();
        for (&key,rows) in &pair.ls{
            work.charge(rows.len() as u128)?;
            let original=sparse_profile(rows,pair.lp)?;
            let c=certify_profile(&mut vectors,&original,work)?;
            coefficients.insert(key,Arc::new(c));
        }
        if vectors.len()>=pair.ls.len(){return None;}
        Some(Self{vectors,coefficients})
    }
    /// Preserve all untouched profile certificates by sharing their
    /// immutable coefficient vectors. Deleted profiles are removed.
    /// Rank can be nonminimal after deletions; decline if it ceases to
    /// be useful. Never replace the old certificate in place.
    fn evolve<S:Semiring>(&self,pair:&Pair<'_,S>,touched:&BTreeSet<Key>,work:&mut Work)
        ->Option<(Self,JoinBasisEvolutionStats)>{
        work.charge(self.coefficients.len() as u128)?;
        let mut next=self.clone();
        let mut delta=JoinBasisEvolutionStats{evolved_certificates:1,..JoinBasisEvolutionStats::default()};
        for &key in touched{
            work.charge(1)?;
            if let Some(rows)=pair.ls.get(&key){
                work.charge(rows.len() as u128)?;
                let original=sparse_profile(rows,pair.lp)?;
                let c=certify_profile(&mut next.vectors,&original,work)?;
                next.coefficients.insert(key,Arc::new(c));
                delta.recertified_profiles+=1;
            }else{
                next.coefficients.remove(&key)?;
                delta.removed_profiles+=1;
            }
        }
        if next.coefficients.len()!=pair.ls.len()||next.vectors.len()>=pair.ls.len(){return None;}
        delta.reused_profiles=u64::try_from(next.coefficients.len()).ok()?.checked_sub(delta.recertified_profiles)?;
        delta.appended_directions=u64::try_from(next.vectors.len()-self.vectors.len()).ok()?;
        Some((next,delta))
    }
    fn weight(&self,key_words:usize)->usize{
        let mut bytes=256usize.saturating_add(8usize.saturating_mul(key_words));
        for (pivot,row) in self.vectors.iter(){
            bytes=bytes.saturating_add(128+8*pivot.len());
            for coordinate in row.keys(){
                bytes=bytes.saturating_add(128+8*coordinate.len());
            }
        }
        for c in self.coefficients.values(){
            bytes=bytes.saturating_add(128+32*c.len());
        }
        bytes
    }
    /// Contract the saved left coefficients against the *current* right
    /// relation. Nonmatching left keys contribute zero.
    fn bind<S:Semiring>(&self,pair:&Pair<'_,S>,work:&mut Work)->Option<Vec<BasisVector>>{
        if self.vectors.len()>=pair.matched{return None;}
        let mut basis=Vec::with_capacity(self.vectors.len());
        for (pivot,v) in self.vectors.iter(){
            work.charge(v.len() as u128)?;
            basis.push(BasisVector{pivot:pivot.clone(),vector:v.clone(),opposite:Sparse::new()});
        }
        for (&key,c) in &self.coefficients{
            work.charge(1)?;
            let Some(rows)=pair.rs.get(&key)else{continue;};
            work.charge(rows.len() as u128)?;
            let opposite=sparse_profile(rows,pair.rp)?;
            for (entry,&a) in basis.iter_mut().zip(c.iter()){
                if a.is_zero(){continue;}
                work.charge(opposite.len() as u128)?;
                add_scaled(&mut entry.opposite,&opposite,a)?;
            }
        }
        Some(basis)
    }
}
fn cached_certificate<S:Semiring>(pair:&Pair<'_,S>,work:&mut Work)->Option<Arc<LeftBasis>>{
    let key=left_key(pair.left,pair.lp,work)?;
    let hit=LEFT_BASES.try_with(|c|c.get(&key)).ok().flatten();
    let certificate=if let Some(c)=hit{c}else{
        // Consider one recent compatible predecessor under a separate
        // bounded allowance. Scope equality alone is never sufficient:
        // the complete tuple merge establishes the unaffected profiles.
        let cap=work.remaining/2;
        let mut attempt=Work{remaining:cap};
        let evolved=(||{
            let candidates=LEFT_BASES.try_with(|cache|cache.candidates()).ok()?;
            let arity=pair.left.scope.len();
            let head=3usize.checked_add(arity)?;
            let (old,c)=candidates.into_iter().rev().find(|(old,_)|{
                old.len()>=head&&old[..2]==key[..2]&&old[3..head]==key[3..head]
            })?;
            let touched=changed_profiles(&old,&key,&mut attempt)?;
            if touched.is_empty(){return None;}
            c.evolve(pair,&touched,&mut attempt)
        })();
        work.charge(cap-attempt.remaining)?;
        let c=if let Some((c,delta))=evolved{
            record_evolution(delta);c
        }else{LeftBasis::build(pair,work)?};
        let weight=c.weight(key.len());
        // Cache insertion is optional; the proven factorization can
        // still be used when the resident budget rejects it.
        let _=LEFT_BASES.try_with(|cache|cache.insert(key,c.clone(),weight));
        Arc::new(c)
    };
    Some(certificate)
}

/// Original matched-key-only streaming path, retained for inputs where
/// full left certification is not affordable or has too high a rank.
fn online_basis<S:Semiring>(pair:&Pair<'_,S>,work:&mut Work)->Option<Vec<BasisVector>>{
    let (lp,rp)=(pair.lp,pair.rp);
    let (ls,rs)=(&pair.ls,&pair.rs);
    let mut basis: Vec<BasisVector> = Vec::new();

    for (k, lrows) in ls {
        let Some(rrows) = rs.get(k) else { continue; };
        work.charge((lrows.len() as u128).saturating_add(rrows.len() as u128))?;
        let mut residual = sparse_profile(lrows, lp)?;
        let opposite = sparse_profile(rrows, rp)?;
        for entry in &mut basis {
            work.charge(1)?;
            let Some(coefficient) = residual.get(&entry.pivot).copied() else { continue; };
            work.charge((entry.vector.len() as u128).saturating_add(opposite.len() as u128))?;
            add_scaled(&mut residual, &entry.vector, coefficient.neg()?)?;
            add_scaled(&mut entry.opposite, &opposite, coefficient)?;
        }
        if let Some((pivot, &coefficient)) = residual.first_key_value() {
            if basis.len() >= MAX_RANK { return None; }
            let pivot = pivot.clone();
            work.charge((residual.len() as u128).saturating_add(opposite.len() as u128))?;
            let inverse = Rational::ONE.div(coefficient)?;
            for value in residual.values_mut() { *value = value.mul(inverse)?; }
            let mut scaled = Sparse::new();
            add_scaled(&mut scaled, &opposite, coefficient)?;
            basis.push(BasisVector { pivot, vector: residual, opposite: scaled });
        }
    }
    Some(basis)
}

/// Construct A=UV by exact rational elimination. Reuse an independently
/// reconstructed complete left certificate when affordable, otherwise
/// use matched-key streaming. Both attempts share one work allowance.
pub(super) fn try_contract<S: Semiring>(
    pair: &Pair<'_, S>,
) -> Option<Factor<S>> {
    S::quotient_from_natural(1)?;
    let (left, right, lp, rp) = (pair.left, pair.right, pair.lp, pair.rp);
    let (input, baseline, matched) = (pair.input, pair.baseline, pair.matched);
    if input > MAX_BASIS_ROWS || matched < 3 || baseline <= input.saturating_mul(8) {
        return None;
    }
    // Count sparse-coordinate work, not wall time. Rational operations can
    // cost more than native integer products; leave a conservative margin.
    let mut work = Work { remaining: (baseline / 2).min(MAX_WORK) };
    work.charge(input)?;
    // Limit certificate lookup and discovery, not execution of an
    // admitted certificate. Binding and output share the remaining
    // allowance. On checked failure, ordinary planner fallback remains
    // authoritative; no partially computed factor is returned.
    let cap=work.remaining/2;
    let mut attempt=Work{remaining:cap};
    let cached=cached_certificate(pair,&mut attempt);
    work.charge(cap-attempt.remaining)?;
    let basis=if let Some(c)=cached{
        match c.bind(pair,&mut work){
            Some(b)=>b,
            None=>online_basis(pair,&mut work)?,
        }
    }else{online_basis(pair,&mut work)?};
    if basis.len() >= matched { return None; }

    let mut left_scope = left.scope.clone();
    left_scope.remove(lp);
    let mut right_scope = right.scope.clone();
    right_scope.remove(rp);
    let mut scope: Vec<Var> = left_scope.iter().chain(&right_scope).copied().collect();
    scope.sort_unstable();
    let positions: Vec<(bool, usize)> = scope.iter().map(|v| {
        match left_scope.binary_search(v) {
            Ok(p) => (true, p),
            Err(_) => (false, right_scope.binary_search(v).expect("right boundary")),
        }
    }).collect();
    // Reject the whole optimization before generating any output products
    // if their count exceeds the remaining work allowance.
    for entry in &basis {
        work.charge((entry.vector.len() as u128)
            .saturating_mul(entry.opposite.len() as u128))?;
    }
    let mut exact = Sparse::new();
    for entry in &basis {
        for (lrow, &lw) in &entry.vector {
            for (rrow, &rw) in &entry.opposite {
                let key = positions.iter().map(|&(is_left, p)| {
                    if is_left { lrow[p] } else { rrow[p] }
                }).collect();
                accumulate(&mut exact, key, lw.mul(rw)?)?;
            }
        }
    }
    work.charge(exact.len() as u128)?;
    let mut out = Factor { scope, rows: BTreeMap::new() };
    for (key, value) in exact {
        let weight = S::quotient_from_natural(value.natural()?)?;
        if weight != S::zero() { out.rows.insert(key, weight); }
    }
    Some(out)
}

#[cfg(test)]
mod certificate_tests{
    use super::*;
    use crate::planner::Slices;
    fn slices(f:&Factor<u128>,pos:usize)->Slices<'_,u128>{
        let mut out=Slices::new();
        for (row,w) in f.rows(){out.entry(row[pos]).or_default().push((row.as_slice(),w));}
        out
    }
    fn pair<'a>(left:&'a Factor<u128>,right:&'a Factor<u128>)->Pair<'a,u128>{
        let ls=slices(left,1);let rs=slices(right,0);
        let mut baseline=0u128;let mut matched=0;
        for (k,a) in &ls{if let Some(b)=rs.get(k){matched+=1;baseline+=a.len() as u128*b.len() as u128;}}
        Pair{left,right,lp:1,rp:0,input:(left.rows.len()+right.rows.len()) as u128,ls,rs,baseline,matched}
    }
    #[test]
    fn exact_left_basis_reused_with_different_right_support_and_weights(){
        // Rank two, with nonproportional left profiles and actual
        // join-key subsets changing between successive requests.
        let left=Factor::new(vec![1,2],(0u64..24).flat_map(|k|
            (0u64..48).map(move|x|(vec![x,k],(1+x+k*(1+x%3)) as u128)))).unwrap();
        let right=|first:u64,last:u64,mul:u128|Factor::new(vec![2,3],(first..last).flat_map(|k|
            (0u64..256).map(move|y|(vec![k,y],mul*(1+(k+y)%7) as u128)))).unwrap();
        let a=right(0,24,1);let b=right(6,24,3);
        let before=join_basis_cache_stats();
        let p=pair(&left,&a);
        let actual=try_contract(&p).unwrap();
        assert_eq!(actual,left.contract(&a,Some(2)).unwrap());
        let first=join_basis_cache_stats();
        assert_eq!(first.inserts,before.inserts+1);
        let q=pair(&left,&b);
        let actual=try_contract(&q).unwrap();
        assert_eq!(actual,left.contract(&b,Some(2)).unwrap());
        assert_eq!(join_basis_cache_stats().hits,first.hits+1);
        // Same scope/support but one changed weight must miss.
        let changed=Factor::new(vec![1,2],left.rows().iter().map(|(row,&w)|
            (row.clone(),w+u128::from(row.as_slice()==[0,0])))).unwrap();
        let actual=try_contract(&pair(&changed,&a)).unwrap();
        assert_eq!(actual,changed.contract(&a,Some(2)).unwrap());
        assert_eq!(join_basis_cache_stats().misses,first.misses+1);
    }
    #[test]
    fn exact_delta_detects_insert_delete_and_high_weight_bits(){
        let a=Factor::new(vec![1,2],[(vec![0,10],1u128),(vec![0,20],2),(vec![1,30],3)]).unwrap();
        let b=Factor::new(vec![1,2],[(vec![0,10],1u128+(1u128<<64)),(vec![1,30],3),(vec![2,40],4)]).unwrap();
        let mut work=Work{remaining:MAX_WORK};
        let ka=left_key(&a,1,&mut work).unwrap();let kb=left_key(&b,1,&mut work).unwrap();
        assert_eq!(changed_profiles(&ka,&kb,&mut work).unwrap(),BTreeSet::from([10,20,40]));
        let other=left_key(&b,0,&mut work).unwrap();
        assert!(changed_profiles(&ka,&other,&mut work).is_none());
    }
    #[test]
    fn evolve_shares_unchanged_coefficients_and_appends_exact_direction(){
        let left=Factor::new(vec![1,2],(0u64..24).flat_map(|k|
            (0u64..48).map(move|x|(vec![x,k],(1+x+k*(1+x%3)) as u128)))).unwrap();
        let right=Factor::new(vec![2,3],(0u64..25).flat_map(|k|
            (0u64..256).map(move|y|(vec![k,y],(1+(k+y)%7) as u128)))).unwrap();
        let mut work=Work{remaining:MAX_WORK};
        let old=LeftBasis::build(&pair(&left,&right),&mut work).unwrap();
        assert_eq!(old.vectors.len(),2);
        // Insert an independent profile, remove a complete key, and
        // change one weight in a surviving profile.
        let changed=Factor::new(vec![1,2],left.rows().iter().filter(|(row,_)|row[1]!=0)
            .map(|(row,&w)|(row.clone(),w+u128::from(row.as_slice()==[0,1])))
            .chain(std::iter::once((vec![0,24],7u128)))).unwrap();
        let ka=left_key(&left,1,&mut work).unwrap();let kb=left_key(&changed,1,&mut work).unwrap();
        let touched=changed_profiles(&ka,&kb,&mut work).unwrap();
        assert_eq!(touched,BTreeSet::from([0,1,24]));
        let (next,delta)=old.evolve(&pair(&changed,&right),&touched,&mut work).unwrap();
        assert_eq!(delta.reused_profiles,22);assert_eq!(delta.recertified_profiles,2);
        assert_eq!(delta.removed_profiles,1);assert_eq!(delta.appended_directions,1);
        assert!(Arc::ptr_eq(&old.coefficients[&2],&next.coefficients[&2]));
        assert_eq!(old.vectors.len(),2);assert_eq!(next.vectors.len(),3);
        // Populate cache via the public contraction path, then evolve
        // a single changed tuple, within its bounded delta allowance.
        let a=try_contract(&pair(&left,&right)).unwrap();
        assert_eq!(a,left.contract(&right,Some(2)).unwrap());
        let stats=join_basis_evolution_stats();
        let b=try_contract(&pair(&changed,&right)).unwrap();
        assert_eq!(b,changed.contract(&right,Some(2)).unwrap());
        let after=join_basis_evolution_stats();
        assert_eq!(after.evolved_certificates,stats.evolved_certificates+1);
        assert_eq!(after.reused_profiles,stats.reused_profiles+22);
    }
    #[test]
    fn full_rank_outside_matched_support_does_not_change_results(){
        let left=Factor::new(vec![1,2],(0u64..48).flat_map(|k|(0u64..48).filter_map(move|x|{
            let w=if k<24{1+x+k*(1+x%3)}else{u64::from(x==k-24)};
            (w>0).then_some((vec![x,k],w as u128))
        }))).unwrap();
        let right=Factor::new(vec![2,3],(0u64..24).flat_map(|k|
            (0u64..256).map(move|y|(vec![k,y],(1+(k+y)%5) as u128)))).unwrap();
        let p=pair(&left,&right);
        let before=join_basis_cache_stats();
        let actual=try_contract(&p).unwrap();
        assert_eq!(actual,left.contract(&right,Some(2)).unwrap());
        assert_eq!(join_basis_cache_stats().inserts,before.inserts);
    }
}
