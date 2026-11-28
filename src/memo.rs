//! Query-local reuse of exact scalar weighted factor computations.
//! A deterministic restricted normal form renames variables and their
//! ordered observed domains, then sorts the encoded factor multiset.
//! Equal complete signatures prove a weight-preserving bijection.
//! This is not a general graph-isomorphism or equivalence solver.
use crate::{Factor,Key,Var};
use std::collections::{BTreeMap,BTreeSet,HashMap};

const MAX_ENTRIES:usize=64;
const MAX_RESIDENT_WORDS:usize=16_384;
const MAX_KEY_WORDS:usize=4096;
const MAX_ANALYSIS_WORK:usize=65_536;
const MAX_FACTORS:usize=64;
const MAX_VARIABLES:usize=64;

pub(crate) struct Memo {
    remaining:usize,
    resident_words:usize,
    entries:HashMap<Vec<u64>,u128>,
}
impl Memo {
    pub(crate) fn new()->Self {
        Self{remaining:MAX_ANALYSIS_WORK,resident_words:0,entries:HashMap::new()}
    }
    pub(crate) fn is_empty(&self)->bool {self.entries.is_empty()}

    /// Opaque factor keys are equality labels. Renaming each variable's
    /// entire observed domain consistently is sound for scalar counts,
    /// even if the labels originally represented signed integers.
    /// No numeric predicate or unprocessed affine equation is evaluated
    /// after this point. Only complete signatures authorize reuse.
    pub(crate) fn signature(&mut self,factors:&[&Factor<u128>])->Option<Vec<u64>> {
        if factors.is_empty() || factors.len()>MAX_FACTORS {return None;}
        let mut words=1usize;
        for f in factors {
            words=words.saturating_add(2).saturating_add(f.scope().len())
                .saturating_add(f.rows().len().saturating_mul(f.scope().len().saturating_add(2)));
            if words>MAX_KEY_WORDS {return None;}
        }
        // Charge construction before allocating any tuple map. Sorting,
        // lookup and allocation costs are not fully represented by this
        // word-work proxy; the signature size and entry count also cap
        // individual operations and stored payload.
        let work=words.saturating_mul(4);
        self.remaining=self.remaining.checked_sub(work)?;
        let mut domains=BTreeMap::<Var,BTreeSet<Key>>::new();
        for f in factors {
            for &v in f.scope() {domains.entry(v).or_default();}
            for row in f.rows().keys() {
                for (&v,&key) in f.scope().iter().zip(row) {
                    domains.get_mut(&v).expect("bound variable").insert(key);
                }
            }
        }
        if domains.len()>MAX_VARIABLES {return None;}
        // One consistent, injective relabelling for each domain.
        let mut labels=BTreeMap::<Var,(u64,BTreeMap<Key,u64>)>::new();
        for (i,(v,domain)) in domains.into_iter().enumerate() {
            labels.insert(v,(i as u64,domain.into_iter().enumerate()
                .map(|(j,k)|(k,j as u64)).collect()));
        }
        let mut encoded=Vec::<Vec<u64>>::with_capacity(factors.len());
        for f in factors {
            let mut part=Vec::with_capacity(2+f.scope().len()+f.rows().len()*(f.scope().len()+2));
            part.push(f.scope().len() as u64);
            part.push(f.rows().len() as u64);
            let columns:Vec<_>=f.scope().iter().map(|v|&labels[v]).collect();
            for c in &columns {part.push(c.0);}
            // Domain ranks preserve row order for the same scope.
            // Two words preserve all 128 bits of each weight.
            for (row,&weight) in f.rows() {
                for (column,&key) in columns.iter().zip(row) {
                    part.push(column.1[&key]);
                }
                part.push(weight as u64);
                part.push((weight>>64) as u64);
            }
            encoded.push(part);
        }
        // Factor order is immaterial in a commutative product. Keep
        // duplicate factors: multiplicity of factors affects the count.
        encoded.sort_unstable();
        let mut signature=Vec::with_capacity(words);
        signature.push(factors.len() as u64);
        for part in encoded {signature.extend(part);}
        Some(signature)
    }

    pub(crate) fn lookup(&self,key:&[u64])->Option<u128> {
        // HashMap verifies the complete vector on collisions.
        self.entries.get(key).copied()
    }

    /// Cache successful exact scalar results only. Zero is also a valid
    /// result. No errors or failed admission certificates are stored.
    pub(crate) fn remember(&mut self,key:Option<Vec<u64>>,value:u128) {
        let Some(key)=key else {return;};
        if self.entries.contains_key(key.as_slice()) {return;}
        if self.entries.len()>=MAX_ENTRIES ||
            key.len()>MAX_RESIDENT_WORDS.saturating_sub(self.resident_words) {return;}
        self.resident_words+=key.len();
        self.entries.insert(key,value);
    }
}
