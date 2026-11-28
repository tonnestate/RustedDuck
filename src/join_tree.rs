//! Weighted GYO ear elimination. A leaf's entire live interface must
//! be contained in one surviving factor. No joined tuples are generated.
//! The same certificate peels acyclic appendages from a cyclic core.
use crate::{Error,Factor,Key,Var};
use std::collections::{BTreeMap,HashMap};

const MAX_FACTORS:usize=128;
const MAX_INCIDENCES:usize=8192;
pub(crate) const STRUCTURAL_WORK:usize=131_072;

#[derive(Clone,Copy)]
struct Ear { leaf:usize, parent:usize }

fn charge(work:&mut usize,n:usize)->bool {
    match work.checked_sub(n) {
        Some(next)=>{*work=next;true}
        None=>{*work=0;false}
    }
}

/// Construct an exact elimination certificate from scopes alone.
/// A complete certificate proves a join tree (running intersection).
/// A prefix is still an independently valid local reduction, even if
/// the remaining hypergraph is cyclic or the structural budget runs out.
fn plan(factors:&[Factor<u128>],work:&mut usize)->Vec<Ear> {
    let n=factors.len();
    if n<2 || n>MAX_FACTORS || *work==0 {return Vec::new();}
    let mut incidences=0usize;
    let mut members=BTreeMap::<Var,Vec<usize>>::new();
    for (i,f) in factors.iter().enumerate() {
        incidences=incidences.saturating_add(f.scope().len());
        if incidences>MAX_INCIDENCES || !charge(work,f.scope().len()+1) {
            return Vec::new();
        }
        for &v in f.scope() {members.entry(v).or_default().push(i);}
    }
    let mut counts:BTreeMap<Var,usize>=members.iter().map(|(&v,m)|(v,m.len())).collect();
    let mut active=vec![true;n];
    let mut order:Vec<usize>=(0..n).collect();
    order.sort_by_key(|&i|(factors[i].rows().len(),i));
    let mut result=Vec::new();
    'round: while result.len()+1<n {
        let mut chosen=None;
        for &leaf in &order {
            if !charge(work,1) {break 'round;}
            if !active[leaf] {continue;}
            let scope=factors[leaf].scope();
            if !charge(work,scope.len()) {break 'round;}
            let boundary:Vec<Var>=scope.iter().copied().filter(|v|counts[v]>1).collect();
            // The caller handles disconnected components separately.
            let Some(anchor)=boundary.iter().min_by_key(|v|counts[*v]) else {continue;};
            let mut best=None;
            for &parent in &members[anchor] {
                if !charge(work,1) {break 'round;}
                if parent==leaf || !active[parent] {continue;}
                let target=factors[parent].scope();
                if !charge(work,boundary.len().saturating_mul(target.len().max(1))) {
                    break 'round;
                }
                if boundary.iter().all(|v|target.binary_search(v).is_ok()) {
                    let score=(factors[parent].rows().len(),parent);
                    if best.map_or(true,|old|score<old) {best=Some(score);}
                }
            }
            if let Some((_,parent))=best {chosen=Some(Ear{leaf,parent});break;}
        }
        let Some(ear)=chosen else {break;};
        if !charge(work,factors[ear.leaf].scope().len()) {break;}
        active[ear.leaf]=false;
        for v in factors[ear.leaf].scope() {
            *counts.get_mut(v).expect("live coordinate")-=1;
        }
        result.push(ear);
    }
    result
}

/// Absorb a leaf into its parent by a weighted boundary message.
/// The common scope is exactly the live interface: any shared variable
/// is in the parent and any variable not in the parent occurs only here.
/// Seed messages from the parent's observed support so unmatchable
/// leaf rows need not be summed. The parent scope never changes.
fn absorb(leaf:&Factor<u128>,parent:&mut Factor<u128>)->Result<(),Error> {
    let shared:Vec<(usize,usize)>=leaf.scope().iter().enumerate()
        .filter_map(|(i,v)|parent.scope().binary_search(v).ok().map(|j|(i,j))).collect();
    let mut message=HashMap::<Vec<Key>,u128>::new();
    let mut key=Vec::with_capacity(shared.len());
    for row in parent.rows().keys() {
        key.clear();
        key.extend(shared.iter().map(|&(_,j)|row[j]));
        if !message.contains_key(key.as_slice()) {message.insert(key.clone(),0);}
    }
    for (row,&weight) in leaf.rows() {
        key.clear();
        key.extend(shared.iter().map(|&(i,_)|row[i]));
        if let Some(total)=message.get_mut(key.as_slice()) {
            *total=total.checked_add(weight).ok_or(Error::Overflow)?;
        }
    }
    // Move the existing rows, retaining only compatible parent tuples.
    // No weight from a leaf is multiplied into more than its matching
    // parent row once. A missing or zero message annihilates that row.
    let old=std::mem::take(&mut parent.rows);
    for (row,weight) in old {
        key.clear();
        key.extend(shared.iter().map(|&(_,j)|row[j]));
        let m=message[key.as_slice()];
        if m!=0 {
            parent.rows.insert(row,weight.checked_mul(m).ok_or(Error::Overflow)?);
        }
    }
    Ok(())
}

pub(crate) fn rewrite(factors:&mut Vec<Factor<u128>>,structural:&mut usize,
    local_work:&mut usize)->Result<bool,Error>
{
    let steps=plan(factors,structural);
    if steps.is_empty() {return Ok(false);}
    let complete=steps.len()+1==factors.len();
    // Complete join-tree execution is a specialized execution path,
    // not speculative optimization. It does not expand support.
    // For a cyclic residual, charge only a bounded prefix as optional
    // local work. Initial row counts upper-bound later row counts.
    let mut admitted=0;
    for ear in &steps {
        let a=&factors[ear.leaf];
        let b=&factors[ear.parent];
        let cost=a.rows().len().saturating_add(b.rows().len().saturating_mul(2))
            .saturating_mul(a.scope().len().saturating_add(b.scope().len()).max(1));
        if !complete {
            if cost>*local_work {break;}
            *local_work-=cost;
        }
        admitted+=1;
    }
    if admitted==0 {return Ok(false);}
    let mut slots:Vec<_>=std::mem::take(factors).into_iter().map(Some).collect();
    for ear in steps.into_iter().take(admitted) {
        let leaf=slots[ear.leaf].take().expect("certified leaf");
        let parent=slots[ear.parent].as_mut().expect("certified parent");
        absorb(&leaf,parent)?;
        if parent.rows().is_empty() {
            *factors=vec![Factor::scalar(0)];
            return Ok(true);
        }
    }
    *factors=slots.into_iter().flatten().collect();
    Ok(true)
}
