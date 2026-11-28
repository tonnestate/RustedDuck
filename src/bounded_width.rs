//! Bounded-width exact bucket dynamic programming for weighted COUNT.
//! A small elimination bag is a sufficient certificate, independent of
//! whether the whole primal graph has small treewidth. No joined relation
//! is materialized: evaluate a bag and sum directly into its boundary.
use crate::{Error,Factor,Key,Var};
use std::collections::{BTreeMap,BTreeSet};

pub(crate) const WORK:usize=262_144;
const MAX_FACTORS:usize=128;
const MAX_VARIABLES:usize=64;
const MAX_BAG:usize=4;
const MAX_ASSIGNMENTS:usize=16_384;

fn charge(work:&mut usize,n:usize)->Option<()> {
    match work.checked_sub(n) {
        Some(next)=>{*work=next;Some(())}
        None=>{*work=0;None}
    }
}

// Necessary domains for a contributing assignment: intersect the
// observed unary projections of EVERY original incident factor.
// These are equality labels, never interpreted as numeric coordinates.
fn domains(factors:&[Factor<u128>],work:&mut usize)
    ->Option<BTreeMap<Var,Vec<Key>>>
{
    let mut all=BTreeMap::<Var,BTreeSet<Key>>::new();
    for f in factors {
        charge(work,f.scope().len().saturating_add(1)
            .saturating_add(f.rows().len().saturating_mul(f.scope().len())))?;
        for (pos,&v) in f.scope().iter().enumerate() {
            if let Some(old)=all.get_mut(&v) {
                let present:BTreeSet<Key>=f.rows().keys().filter_map(|row|
                    old.contains(&row[pos]).then_some(row[pos])).collect();
                *old=present;
            } else {
                if all.len()>=MAX_VARIABLES {return None;}
                all.insert(v,f.rows().keys().map(|row|row[pos]).collect());
            }
        }
        if all.values().any(|d|d.is_empty()) {
            return Some(all.into_iter().map(|(v,d)|(v,d.into_iter().collect())).collect());
        }
    }
    Some(all.into_iter().map(|(v,d)|(v,d.into_iter().collect())).collect())
}

struct Step {
    variable:Var,
    bag:Vec<Var>,
    inputs:Vec<usize>,
    output:Vec<Var>,
}

fn volume(scope:&[Var],domains:&BTreeMap<Var,Vec<Key>>)->usize {
    scope.iter().fold(1usize,|n,v|n.saturating_mul(domains[v].len()))
}

/// Simulate scope elimination only, including fill edges. Stable slot
/// IDs let the executor consume exactly the factors in each certificate.
/// Keep any affordable prefix if complete small-width elimination fails.
fn plan(factors:&[Factor<u128>],domains:&BTreeMap<Var,Vec<Key>>,
    work:&mut usize)->Vec<Step>
{
    let mut scopes:Vec<Option<Vec<Var>>>=factors.iter()
        .map(|f|Some(f.scope().to_vec())).collect();
    let mut result=Vec::new();
    // Reserve execution work before accepting each step. Structural
    // analysis and actual bag enumeration share one bounded allowance.
    'round: while !scopes.is_empty() && *work>0 {
        let mut incident=BTreeMap::<Var,Vec<usize>>::new();
        for (i,s) in scopes.iter().enumerate() {
            if charge(work,1).is_none() {break 'round;}
            let Some(s)=s else {continue;};
            if charge(work,s.len()).is_none() {break 'round;}
            for &v in s {incident.entry(v).or_default().push(i);}
        }
        let mut best:Option<((usize,usize,Var),Step)>=None;
        for (&v,ids) in &incident {
            let mut bag=BTreeSet::<Var>::new();
            let mut columns=0usize;
            for &i in ids {
                let s=scopes[i].as_ref().expect("live scope");
                if charge(work,s.len().saturating_add(1)).is_none() {break 'round;}
                columns=columns.saturating_add(s.len());
                bag.extend(s.iter().copied());
                if bag.len()>MAX_BAG {break;}
            }
            if bag.len()>MAX_BAG {continue;}
            let bag:Vec<_>=bag.into_iter().collect();
            let assignments=volume(&bag,domains);
            if assignments>MAX_ASSIGNMENTS {continue;}
            let output:Vec<_>=bag.iter().copied().filter(|&x|x!=v).collect();
            let boundary=volume(&output,domains);
            // Logical work proxy: tuple projection, lookup, product,
            // odometer and accumulation. Not a byte or latency bound.
            let cost=assignments.saturating_mul(columns.saturating_add(ids.len())
                .saturating_add(bag.len()).saturating_add(output.len()).saturating_add(2))
                .saturating_add(columns).saturating_add(ids.len());
            if cost>*work {continue;}
            let score=(cost,boundary,v);
            if best.as_ref().map_or(true,|(old,_)|score<*old) {
                best=Some((score,Step{variable:v,bag,inputs:ids.clone(),output}));
            }
        }
        let Some(((cost,_,_),step))=best else {break;};
        if charge(work,cost).is_none() {break;}
        for &i in &step.inputs {scopes[i]=None;}
        scopes.push(Some(step.output.clone()));
        result.push(step);
    }
    result
}

fn evaluate(step:&Step,slots:&[Option<Factor<u128>>],
    domains:&BTreeMap<Var,Vec<Key>>)->Result<Factor<u128>,Error>
{
    let bag=&step.bag;
    let factors:Vec<&Factor<u128>>=step.inputs.iter()
        .map(|&i|slots[i].as_ref().expect("certified live factor")).collect();
    let projections:Vec<Vec<usize>>=factors.iter().map(|f|
        f.scope().iter().map(|v|bag.binary_search(v).expect("bag contains scope")).collect()).collect();
    let output_positions:Vec<usize>=bag.iter().enumerate()
        .filter_map(|(i,&v)|(v!=step.variable).then_some(i)).collect();
    let values:Vec<&[Key]>=bag.iter().map(|v|domains[v].as_slice()).collect();
    let mut out=BTreeMap::<Vec<Key>,u128>::new();
    if values.iter().any(|d|d.is_empty()) {
        return Ok(Factor{scope:step.output.clone(),rows:out});
    }
    let mut indices=vec![0usize;bag.len()];
    let mut assignment=vec![0;bag.len()];
    let mut key=Vec::<Key>::with_capacity(bag.len());
    let mut weights=Vec::<u128>::with_capacity(factors.len());
    loop {
        for (i,d) in values.iter().enumerate() {assignment[i]=d[indices[i]];}
        weights.clear();
        for (f,positions) in factors.iter().zip(&projections) {
            key.clear();
            key.extend(positions.iter().map(|&p|assignment[p]));
            match f.rows().get(key.as_slice()) {
                Some(&w)=>weights.push(w),
                None=>break,
            }
        }
        // Verify all support before multiplying any weights.
        if weights.len()==factors.len() {
            let value=weights.iter().try_fold(1u128,|a,&b|
                a.checked_mul(b).ok_or(Error::Overflow))?;
            key.clear();
            key.extend(output_positions.iter().map(|&p|assignment[p]));
            if let Some(old)=out.get_mut(key.as_slice()) {
                *old=old.checked_add(value).ok_or(Error::Overflow)?;
            } else {out.insert(key.clone(),value);}
        }
        let mut carry=true;
        for i in (0..indices.len()).rev() {
            indices[i]+=1;
            if indices[i]<values[i].len() {carry=false;break;}
            indices[i]=0;
        }
        if carry {break;}
    }
    Ok(Factor{scope:step.output.clone(),rows:out})
}

/// Reuse the residual representation after an admitted bounded-width
/// prefix. The caller restarts structural classification. On arithmetic
/// failure the query fails (as in the existing exact contraction paths).
pub(crate) fn rewrite(factors:&mut Vec<Factor<u128>>,work:&mut usize)
    ->Result<bool,Error>
{
    if factors.len()<2 || factors.len()>MAX_FACTORS || *work==0 {return Ok(false);}
    // Cheap scope gate: at least one currently eliminable variable.
    let mut bags=BTreeMap::<Var,BTreeSet<Var>>::new();
    for f in factors.iter() {
        if charge(work,f.scope().len().saturating_mul(f.scope().len().max(1))
            .saturating_add(1)).is_none() {return Ok(false);}
        for &v in f.scope() {
            if !bags.contains_key(&v) && bags.len()>=MAX_VARIABLES {return Ok(false);}
            let b=bags.entry(v).or_default();
            if b.len()<=MAX_BAG {
                b.extend(f.scope().iter().copied().take(MAX_BAG+1));
            }
        }
    }
    if !bags.values().any(|b|b.len()<=MAX_BAG) {return Ok(false);}
    drop(bags);
    let Some(domains)=domains(factors,work) else {return Ok(false);};
    if domains.values().any(|d|d.is_empty()) {
        *factors=vec![Factor::scalar(0)];
        return Ok(true);
    }
    let steps=plan(factors,&domains,work);
    if steps.is_empty() {return Ok(false);}

    // Domains are globally necessary, not merely bucket-local. No
    // additional filtering pass over untouched factors is needed:
    // every original contributing assignment already belongs
    // to these domains, and every eliminated coordinate is summed only
    // within them. Uneliminated coordinates outside these domains still
    // have zero support in the residual, because all factors involving
    // them were either retained or replaced by restricted messages.
    let mut slots:Vec<_>=std::mem::take(factors).into_iter().map(Some).collect();
    for step in &steps {
        let next=evaluate(step,&slots,&domains)?;
        if next.rows().is_empty() {
            *factors=vec![Factor::scalar(0)];
            return Ok(true);
        }
        for &i in &step.inputs {slots[i]=None;}
        slots.push(Some(next));
    }
    *factors=slots.into_iter().flatten().collect();
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn weighted_triangle_matches_generic_contraction() {
        let factors=vec![
            Factor::new(vec![0,1],[(vec![0,0],2u128),(vec![0,1],3),(vec![1,0],5)]).unwrap(),
            Factor::new(vec![1,2],[(vec![0,0],7u128),(vec![1,1],11)]).unwrap(),
            Factor::new(vec![0,2],[(vec![0,0],13u128),(vec![0,1],17),(vec![1,0],19)]).unwrap(),
        ];
        let expected=crate::evaluate_projected(factors.clone(),&[]).unwrap();
        let mut actual=factors;
        let mut work=WORK;
        assert!(rewrite(&mut actual,&mut work).unwrap());
        assert_eq!(crate::evaluate_projected(actual,&[]).unwrap(),expected);
        assert_eq!(expected.rows().values().copied().next(),Some(1408));
    }
    #[test]
    fn removes_only_admitted_prefix_of_wide_core() {
        // A 5-variable clique has no width-three first step. A separate
        // small interface variable can nevertheless be marginalized.
        let mut f=vec![Factor::new(vec![0,5],[(vec![0,0],2u128),(vec![0,1],3)]).unwrap()];
        for a in 0..5 {
            for b in a+1..5 {
                f.push(Factor::new(vec![a,b],[(vec![0,0],1u128)]).unwrap());
            }
        }
        let expected=crate::evaluate_projected(f.clone(),&[]).unwrap();
        let mut work=WORK;
        assert!(rewrite(&mut f,&mut work).unwrap());
        assert!(f.iter().all(|x|!x.scope().contains(&5)));
        assert_eq!(crate::evaluate_projected(f,&[]).unwrap(),expected);
    }
}
