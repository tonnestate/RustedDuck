//! Composable exact scalar graph transformations. Every successful
//! transformation becomes the new representation; never enumerate
//! multiple complete plans. The general factor planner is the fallback.
use crate::{bounded_width,composition,evaluate_projected,forest,join_tree,memo::Memo,normalize,prism,separator,Error,Factor,Var};
use std::collections::BTreeMap;

// Shared across all structural components in this execution.
// These are work/round guards, not byte budgets or calibrated costs.
const MAX_REWRITES:usize=8;
const MAX_NORMALIZATIONS:usize=2;
const MAX_PRISM_ATTEMPTS:usize=3;
const MAX_SEPARATOR_ATTEMPTS:usize=3;
const MAX_LOCAL_PAIR_ROWS:usize=16_384;
const MAX_LOCAL_WORK:usize=131_072;
const MAX_LOCAL_INCIDENCES:usize=8192;

struct Budget {
    rewrites:usize,
    normalizations:usize,
    prism_attempts:usize,
    separator_attempts:usize,
    work:usize,
    join_tree_work:usize,
    width_work:usize,
}
impl Budget {
    fn new()->Self {Self{rewrites:MAX_REWRITES,normalizations:MAX_NORMALIZATIONS,prism_attempts:MAX_PRISM_ATTEMPTS,
        separator_attempts:MAX_SEPARATOR_ATTEMPTS,work:MAX_LOCAL_WORK,join_tree_work:join_tree::STRUCTURAL_WORK,width_work:bounded_width::WORK}}
}

/// Components of the current incidence graph, not the original query.
/// Scalars are isolated; factors sharing any variable stay together.
fn components(factors:&[Factor<u128>])->Vec<Vec<usize>> {
    let n=factors.len();
    let mut parent:Vec<usize>=(0..n).collect();
    let mut size=vec![1usize;n];
    let mut first=BTreeMap::<Var,usize>::new();
    fn root(parent:&mut [usize],mut i:usize)->usize {
        while parent[i]!=i {
            parent[i]=parent[parent[i]];
            i=parent[i];
        }
        i
    }
    for (i,f) in factors.iter().enumerate() {
        for &v in f.scope() {
            if let Some(&j)=first.get(&v) {
                let (mut a,mut b)=(root(&mut parent,i),root(&mut parent,j));
                if a!=b {
                    if size[a]<size[b] {std::mem::swap(&mut a,&mut b);}
                    parent[b]=a;size[a]+=size[b];
                }
            } else {first.insert(v,i);}
        }
    }
    let mut groups=BTreeMap::<usize,Vec<usize>>::new();
    for i in 0..n {groups.entry(root(&mut parent,i)).or_default().push(i);}
    groups.into_values().collect()
}

/// Choose a cheap exact local reduction, without speculative execution.
/// Private variables are projected in one operation per factor; otherwise
/// use a degree-two variable and bound the potential pair combinations.
/// General selector/basis admission remains in the ordinary planner.
enum Local {
    Project {index:usize,keep:Vec<Var>,work:usize},
    Contract {var:Var,work:usize},
}
fn choose_local(factors:&[Factor<u128>],remaining:&mut usize)->Option<Local> {
    let mut occurrences=BTreeMap::<Var,Vec<usize>>::new();
    let mut incidences=0usize;
    for (i,f) in factors.iter().enumerate() {
        incidences=incidences.saturating_add(f.scope().len());
        if incidences>MAX_LOCAL_INCIDENCES {return None;}
        for &v in f.scope() {occurrences.entry(v).or_default().push(i);}
    }
    let mut best:Option<((usize,usize,Var,usize),Local)>=None;
    let mut offer=|score,plan| {
        if best.as_ref().map_or(true,|(old,_)|score<*old) {best=Some((score,plan));}
    };
    for (i,f) in factors.iter().enumerate() {
        let keep:Vec<Var>=f.scope().iter().copied().filter(|v|occurrences[v].len()>1).collect();
        if keep.len()==f.scope().len() {continue;}
        let work=f.rows().len().saturating_mul(f.scope().len().max(1));
        if work<=*remaining {
            offer((work,0,f.scope()[0],i),Local::Project{index:i,keep,work});
        }
    }
    for (&var,incident) in &occurrences {
        if incident.len()!=2 {continue;}
        let a=&factors[incident[0]];
        let b=&factors[incident[1]];
        let pairs=a.rows().len().saturating_mul(b.rows().len());
        let width=a.scope().len().saturating_add(b.scope().len()).max(1);
        let baseline=pairs.saturating_add(a.rows().len()).saturating_add(b.rows().len())
            .saturating_mul(width);
        let mut work=baseline;
        let mut compatible=pairs;
        // Only analyse pairs whose Cartesian bound prevents admission.
        // Exact full common-key histograms can certify a small join even
        // when the formal Cartesian product is large.
        if (pairs>MAX_LOCAL_PAIR_ROWS || baseline>*remaining) && *remaining>0 {
            let mut allowance=(*remaining).min(crate::semantic::MAX_ANALYSIS_WORK/4);
            let before=allowance;
            let cost=crate::semantic::profile(vec![a,b],var,&mut allowance);
            *remaining-=before-allowance;
            if let Some(cost)=cost {
                compatible=usize::try_from(cost.compatible).unwrap_or(usize::MAX);
                // Keep the original conservative per-pair work proxy,
                // using exact compatible pairs instead of Cartesian pairs.
                work=compatible.saturating_add(a.rows().len()).saturating_add(b.rows().len())
                    .saturating_mul(width);
            }
        }
        if compatible<=MAX_LOCAL_PAIR_ROWS && work<=*remaining {
            offer((work,1,var,incident[0]),Local::Contract{var,work});
        }
    }
    best.and_then(|((work,_,_,_),plan)|(work<=*remaining).then_some(plan))
}

/// One shared budget per logical COUNT execution. A successful local
/// rewrite decreases the number of distinct variables or factors (GYO
/// ears, functional block substitution, projection, contraction, normalization).
/// Thus there is no rewrite cycle.
/// Structural decomposition never materializes a cross product.
pub(crate) fn count(factors:Vec<Factor<u128>>)->Result<u128,Error> {
    let mut budget=Budget::new();
    let mut memo=Memo::new();
    let mut pending=vec![factors];
    let mut counts=Vec::<u128>::new();
    while let Some(mut local)=pending.pop() {
        let mut signature=None;
        let mut attempted=false;
        loop {
            if local.iter().any(|f|f.rows().is_empty()) {return Ok(0);}
            let groups=components(&local);
            if groups.len()>1 {
                let mut slots:Vec<_>=local.into_iter().map(Some).collect();
                for group in groups {
                    pending.push(group.into_iter().map(|i|slots[i].take().expect("component partition")).collect());
                }
                break;
            }
            // Try a component signature at most once, before rewriting.
            // If it later splits, discard this parent signature; children
            // use their own keys. Avoid overhead on an isolated component
            // with no prior memo entries and no pending siblings.
            if !attempted {
                attempted=true;
                if !pending.is_empty() || !memo.is_empty() {
                    let refs:Vec<_>=local.iter().collect();
                    signature=memo.signature(&refs);
                    if let Some(value)=signature.as_deref().and_then(|key|memo.lookup(key)) {
                        if value==0 {return Ok(0);}
                        counts.push(value);
                        break;
                    }
                }
            }
            // A repeated transition chain would otherwise be consumed
            // by the forest path one edge at a time. Try the bounded
            // composition certificate first; rejection is non-mutating.
            if let Some(value)=composition::try_count(&local) {
                if value==0 {return Ok(0);}
                memo.remember(signature.take(),value);
                counts.push(value);
                break;
            }
            if let Some(value)=forest::count(&local)? {
                if value==0 {return Ok(0);}
                memo.remember(signature.take(),value);
                counts.push(value);
                break;
            }

            // The incidence forest test is stricter than hypergraph
            // alpha-acyclicity. Try weighted multi-key GYO ears, also
            // on a cyclic graph with acyclic appendages. A successful
            // batch strictly decreases the number of factors.
            if budget.rewrites>0 && budget.join_tree_work>0 &&
                join_tree::rewrite(&mut local,&mut budget.join_tree_work,&mut budget.work)?
            {
                budget.rewrites-=1;
                continue;
            }

            // Prefer a certified functional coordinate reduction before
            // compound coding can conceal the original selector structure.
            if budget.prism_attempts>0 && budget.rewrites>0 && budget.work>0 {
                budget.prism_attempts-=1;
                if prism::rewrite(&mut local,&mut budget.work) {
                    budget.rewrites-=1;
                    continue;
                }
            }

            // Preserve a smaller normalized representation even if it is
            // still cyclic; separator and local contraction can build on it.
            if budget.normalizations>0 && budget.rewrites>0 {
                budget.normalizations-=1;
                if let Some(next)=normalize::rewrite(&local)? {
                    budget.rewrites-=1;
                    local=next;
                    continue;
                }
            }
            if budget.separator_attempts>0 {
                budget.separator_attempts-=1;
                if let Some(value)=separator::count(&local,&mut memo)? {
                    if value==0 {return Ok(0);}
                    memo.remember(signature.take(),value);
                    counts.push(value);
                    break;
                }
            }
            // A small live elimination bag can be evaluated directly
            // even in a cyclic graph. Retain any admitted prefix and
            // reclassify; do not require a complete low-width order.
            if budget.rewrites>0 && budget.width_work>0 &&
                bounded_width::rewrite(&mut local,&mut budget.width_work)?
            {
                budget.rewrites-=1;
                continue;
            }
            if budget.rewrites>0 {
                if let Some(step)=choose_local(&local,&mut budget.work) {
                    let work=match step {
                        Local::Project{index,keep,work}=>{
                            local[index]=local[index].project(&keep)?;
                            work
                        }
                        Local::Contract{var,work}=>{
                            // The ordinary pair kernel may select an exact
                            // compressed contraction. Its output scope no
                            // longer includes the eliminated variable.
                            crate::eliminate(&mut local,var)?;
                            work
                        }
                    };
                    budget.work-=work;
                    budget.rewrites-=1;
                    continue;
                }
            }
            // No admitted cheap structural step remains. Continue from
            // the transformed factors, not the original representation.
            let value=evaluate_projected(local,&[])?.rows().values().next().copied().unwrap_or(0);
            if value==0 {return Ok(0);}
            memo.remember(signature.take(),value);
            counts.push(value);
            break;
        }
    }
    counts.into_iter().try_fold(1u128,|a,b|a.checked_mul(b).ok_or(Error::Overflow))
}
