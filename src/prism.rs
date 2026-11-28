//! Prism-inspired exact functional block substitution.
//! A weighted selector H(D,A) defines auxiliary coordinates A from D.
//! Every affected factor either observes D or can reconstruct D uniquely
//! from its own intersection with the selector's observed support.
//! Opaque keys are not interpreted as field elements or SQL integers.
use crate::{Factor,Key,Var};
use std::collections::{BTreeMap,BTreeSet,HashMap};
use std::cmp::Reverse;

const MAX_SCOPE:usize=4;
const MAX_INCIDENCES:usize=8192;
const MAX_SELECTORS:usize=32;
const MAX_LAYOUT_WORK:usize=32768;
const MAX_TRIALS:usize=4;

#[derive(Clone)]
struct Layout {
    index:usize,
    scope:Vec<Var>,
    // Pairs of selector and original factor positions, ordered by selector.
    overlap:Vec<(usize,usize)>,
    // Each output column is either a determinant position or an old row position.
    output:Vec<Source>,
}
#[derive(Clone,Copy)]
enum Source { Determinant(usize), Original(usize) }

struct Plan {
    selector:usize,
    determinant:Vec<usize>,
    layouts:Vec<Layout>,
    work:usize,
    saved:usize,
}

/// Plan a width-nonincreasing rewrite from scope structure alone.
/// Distinct-state tests below must still independently certify it.
fn candidate(factors:&[Factor<u128>],occurrences:&BTreeMap<Var,Vec<usize>>,
    selector:usize,mask:usize,structural:&mut usize)->Option<Plan>
{
    let h=&factors[selector];
    let determinant:Vec<usize>=(0..h.scope.len()).filter(|&p|mask&(1usize<<p)!=0).collect();
    let d:Vec<Var>=determinant.iter().map(|&p|h.scope[p]).collect();
    let a:Vec<Var>=h.scope.iter().copied().filter(|v|d.binary_search(v).is_err()).collect();
    let mut affected=BTreeSet::<usize>::new();
    for v in &a {
        let list=&occurrences[v];
        if list.len()>*structural {*structural=0;return None;}
        *structural-=list.len();
        affected.extend(list.iter().copied());
    }
    // Private coordinates already have a direct marginalization route.
    if affected.len()<2 {return None;}
    let mut layouts=Vec::with_capacity(affected.len());
    let mut signatures=BTreeSet::<Vec<usize>>::new();
    let mut work=h.rows.len().saturating_mul(h.scope.len());
    let mut saved=0usize;
    for i in affected {
        let f=&factors[i];
        let width=f.scope.len().saturating_add(h.scope.len());
        if width>*structural {*structural=0;return None;}
        *structural-=width;
        let mut scope:Vec<Var>=f.scope.iter().copied().filter(|v|a.binary_search(v).is_err()).collect();
        scope.extend(d.iter().copied().filter(|v|f.scope.binary_search(v).is_err()));
        scope.sort_unstable();
        // Reject expansions even when a wider rewrite would be correct.
        if scope.len()>f.scope.len() {return None;}
        let overlap:Vec<(usize,usize)>=h.scope.iter().enumerate().filter_map(|(p,v)|
            f.scope.binary_search(v).ok().map(|q|(p,q))).collect();
        signatures.insert(overlap.iter().map(|&(p,_)|p).collect());
        let output=scope.iter().map(|v|match d.binary_search(v) {
            Ok(j)=>Source::Determinant(j),
            Err(_)=>Source::Original(f.scope.binary_search(v).expect("retained coordinate")),
        }).collect();
        saved=saved.saturating_add(f.rows.len().saturating_mul(f.scope.len()-scope.len()));
        // Read input, construct output and perform overlap lookup.
        work=work.saturating_add(f.rows.len().saturating_mul(width.saturating_add(scope.len())));
        layouts.push(Layout{index:i,scope,overlap,output});
    }
    // Every distinct overlap map scans the selector once. Charge this
    // even if certification later declines a non-functional candidate.
    for sig in signatures {
        work=work.saturating_add(h.rows.len().saturating_mul(sig.len().saturating_add(d.len())));
    }
    if saved==0 {return None;}
    Some(Plan{selector,determinant,layouts,work,saved})
}

/// Certify the dependency D -> A, then for each distinct observed
/// overlap O certify O -> D on H. Keeping the selector's projected
/// weight once ensures exact bag/semiring semantics.
fn apply(factors:&[Factor<u128>],plan:&Plan)->Option<Vec<(usize,Factor<u128>)>> {
    let h=&factors[plan.selector];
    let mut determinants=BTreeSet::<Vec<Key>>::new();
    for row in h.rows.keys() {
        let d:Vec<Key>=plan.determinant.iter().map(|&p|row[p]).collect();
        if !determinants.insert(d) {return None;}
    }
    drop(determinants);

    type Lookup=HashMap<Vec<Key>,Vec<Key>>;
    let mut maps=BTreeMap::<Vec<usize>,Lookup>::new();
    for layout in &plan.layouts {
        let sig:Vec<usize>=layout.overlap.iter().map(|&(p,_)|p).collect();
        if maps.contains_key(&sig) {continue;}
        let mut map=Lookup::new();
        for row in h.rows.keys() {
            let key:Vec<Key>=sig.iter().map(|&p|row[p]).collect();
            let d:Vec<Key>=plan.determinant.iter().map(|&p|row[p]).collect();
            match map.entry(key) {
                std::collections::hash_map::Entry::Vacant(e)=>{e.insert(d);}
                std::collections::hash_map::Entry::Occupied(e)=>{
                    if e.get()!=&d {return None;}
                }
            }
        }
        maps.insert(sig,map);
    }
    let mut result=Vec::with_capacity(plan.layouts.len());
    for layout in &plan.layouts {
        let f=&factors[layout.index];
        let sig:Vec<usize>=layout.overlap.iter().map(|&(p,_)|p).collect();
        let map=&maps[&sig];
        let mut probe=Vec::with_capacity(sig.len());
        let mut rows=BTreeMap::new();
        for (row,&weight) in &f.rows {
            probe.clear();
            probe.extend(layout.overlap.iter().map(|&(_,q)|row[q]));
            let Some(d)=map.get(probe.as_slice()) else {continue;};
            let key:Vec<Key>=layout.output.iter().map(|source|match *source {
                Source::Determinant(j)=>d[j],
                Source::Original(q)=>row[q],
            }).collect();
            // The retained D determines every removed A coordinate;
            // other coordinates are unchanged. No two surviving input
            // rows may collide. Do not silently merge unexpected aliases.
            if rows.insert(key,weight).is_some() {return None;}
        }
        result.push((layout.index,Factor{scope:layout.scope.clone(),rows}));
    }
    Some(result)
}

/// Bounded automatic candidate selection. No mutation on rejection.
/// Charges the shared work allowance before each actual support scan.
/// The caller reanalyzes connectivity after a successful substitution.
pub(crate) fn rewrite(factors:&mut [Factor<u128>],remaining:&mut usize)->bool {
    if *remaining==0 {return false;}
    let mut occurrences=BTreeMap::<Var,Vec<usize>>::new();
    let mut incidences=0usize;
    for (i,f) in factors.iter().enumerate() {
        incidences=incidences.saturating_add(f.scope.len());
        if incidences>MAX_INCIDENCES {return false;}
        for &v in &f.scope {occurrences.entry(v).or_default().push(i);}
    }
    let mut selectors:Vec<usize>=(0..factors.len()).filter(|&i|
        (2..=MAX_SCOPE).contains(&factors[i].scope.len())).collect();
    selectors.sort_by_key(|&i|(factors[i].rows.len(),factors[i].scope.len(),i));
    let mut structural=MAX_LAYOUT_WORK;
    let mut plans=Vec::<Plan>::new();
    for i in selectors.into_iter().take(MAX_SELECTORS) {
        let full=(1usize<<factors[i].scope.len())-1;
        for mask in 1..full {
            if structural==0 {break;}
            if let Some(plan)=candidate(factors,&occurrences,i,mask,&mut structural) {
                if plan.work<=*remaining {
                    plans.push(plan);
                    // Keep only a fixed number of candidates; all
                    // layouts have already been charged structural work.
                    plans.sort_by_key(|p|(Reverse(p.saved),p.work,p.selector,p.determinant.clone()));
                    plans.truncate(MAX_TRIALS);
                }
            }
        }
        if structural==0 {break;}
    }
    for plan in plans {
        if plan.work>*remaining {continue;}
        *remaining-=plan.work;
        if let Some(reduced)=apply(factors,&plan) {
            for (index,f) in reduced {factors[index]=f;}
            return true;
        }
    }
    false
}
