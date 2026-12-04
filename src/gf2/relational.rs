//! Certified affine-support shortcut for the ordinary finite-factor kernel.
//! Admission checks every observed tuple and exact natural multiplicity.
//! No parity is inferred from numeric SQL keys: a binary dictionary is
//! built independently for each variable.
use super::{BinaryBasis, scale};
use super::dynamic::{BitVector, DynamicBasis};
use crate::{Factor, Key, Semiring, Var};
use std::collections::{BTreeMap, BTreeSet};

const MAX_WIDTH:usize=1024;
const MAX_LOCAL_WIDTH:usize=128;
const MAX_ROWS:usize=32_768;
const MAX_BIT_WORK:usize=2_000_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AffineCount {
    pub value:u128,
    pub rank:usize,
    pub width:usize,
}

#[derive(Default)]
struct Domain {
    keys:BTreeSet<Key>,
}

/// Only admit a true natural-number semiring. Unsupported shapes,
/// intermediate overflow and resource limits decline to the ordinary
/// exact factor evaluator. All observed domains must have at most two
/// literal values; one-valued domains are handled by affine constraints.
pub(crate) fn try_count<S:Semiring>(factors:&[Factor<S>])->Option<AffineCount>{
    S::quotient_from_natural(0)?;
    let variables:Vec<Var>=factors.iter().flat_map(|f|f.scope().iter().copied())
        .collect::<BTreeSet<_>>().into_iter().collect();
    let width=variables.len();
    if width>MAX_WIDTH{return None;}
    if factors.iter().any(|f|f.rows().is_empty()){
        return Some(AffineCount{value:0,rank:0,width});
    }

    let mut domains=BTreeMap::<Var,Domain>::new();
    let mut work=0usize;
    let mut rows=0usize;
    for f in factors{
        let n=f.scope().len();
        if n>MAX_LOCAL_WIDTH{return None;}
        rows=rows.checked_add(f.rows().len())?;
        work=work.checked_add(n.max(1).checked_mul(f.rows().len())?)?;
        if rows>MAX_ROWS||work>MAX_BIT_WORK{return None;}
        for row in f.rows().keys(){
            for (&var,&key) in f.scope().iter().zip(row){
                let domain=domains.entry(var).or_default();
                domain.keys.insert(key);
                if domain.keys.len()>2{return None;}
            }
        }
    }

    // Column zero holds the RHS; every nonzero linear form has a higher
    // pivot, so the unit vector at zero is exactly the inconsistency test.
    let mut equations=DynamicBasis::new(width+1);
    let contradiction=BitVector::from_indices(width+1,&[0]).ok()?;
    let mut weights=Vec::with_capacity(factors.len());
    for f in factors{
        let n=f.scope().len();
        let size=f.rows().len();
        if !size.is_power_of_two(){return None;}
        let expected_rank=size.trailing_zeros() as usize;
        if expected_rank>n{return None;}
        let weight=f.rows().values().next()?.quotient_natural()?;
        if weight==0||f.rows().values().any(|w|w.quotient_natural()!=Some(weight)){
            return None;
        }
        weights.push(weight);

        let mut points=Vec::with_capacity(size);
        for row in f.rows().keys(){
            let mut point=0u128;
            for (i,(&var,&key)) in f.scope().iter().zip(row).enumerate(){
                let first=*domains.get(&var)?.keys.first()?;
                if key!=first{point|=1u128<<i;}
            }
            points.push(point);
        }
        let offset=*points.first()?;
        let mut span=BinaryBasis::new(n).ok()?;
        for point in points{span.insert(point^offset).ok()?;}
        // Since all input tuples are distinct and the dictionaries are
        // injective, rank = log2(size) certifies the entire affine support.
        if span.rank()!=expected_rank{return None;}
        let basis=span.vectors();
        let pivots=basis.iter().fold(0u128,|m,&row|
            m | (1u128<<(127-row.leading_zeros())));
        let global:Vec<usize>=f.scope().iter().map(|v|
            variables.binary_search(v).ok().map(|i|i+1)).collect::<Option<_>>()?;

        // Construct a basis of the annihilator of the local tangent span.
        // Echelon rows are ordered by increasing highest pivot.
        for j in 0..n{
            if pivots>>j&1!=0{continue;}
            let mut normal=1u128<<j;
            for &row in &basis{
                if (row&normal).count_ones()&1!=0{
                    normal^=1u128<<(127-row.leading_zeros());
                }
            }
            debug_assert!(basis.iter().all(|r|(r&normal).count_ones()&1==0));
            let mut equation=BitVector::zero(width+1);
            equation.set(0,(normal&offset).count_ones()&1!=0).ok()?;
            for (i,&g) in global.iter().enumerate(){
                if normal>>i&1!=0{equation.set(g,true).ok()?;}
            }
            equations.insert(equation).ok()?;
        }
    }
    if equations.contains(contradiction).ok()?{
        return Some(AffineCount{value:0,rank:equations.rank().saturating_sub(1),width});
    }
    let rank=equations.rank();
    let product=weights.into_iter().try_fold(1u128,|a,b|a.checked_mul(b))?;
    let value=scale(product,width.checked_sub(rank)?).ok()?;
    Some(AffineCount{value,rank,width})
}

/// Conservative admission for a scalar aggregation. Small expressions
/// stay with the ordinary planner. This shortcut never changes projection,
/// SQL null/error semantics, custom semirings or nonbinary key domains.
pub(crate) fn try_scalar<S:Semiring>(factors:&[Factor<S>])->Option<Factor<S>>{
    if factors.len()<4{return None;}
    let result=try_count(factors)?;
    Some(Factor::scalar(S::quotient_from_natural(result.value)?))
}

#[cfg(test)]
mod tests{
    use super::*;
    fn f(scope:Vec<Var>,rows:Vec<(Vec<Key>,u128)>)->Factor<u128>{
        Factor::new(scope,rows).unwrap()
    }
    fn eq(a:Var,b:Var,weight:u128)->Factor<u128>{
        f(vec![a,b],vec![(vec![10,100],weight),(vec![20,200],weight)])
    }
    fn conventional(factors:Vec<Factor<u128>>)->u128{
        let order:Vec<_>=factors.iter().flat_map(|f|f.scope().iter().copied())
            .collect::<BTreeSet<_>>().into_iter().collect();
        let result=crate::evaluate(factors,&order).unwrap();
        result.rows().get(&Vec::new()).copied().unwrap_or(0)
    }

    #[test]
    fn affine_support_count_with_opaque_binary_keys(){
        let factors=vec![
            eq(0,1,2),
            f(vec![1,2],vec![(vec![100,4],3),(vec![200,9],3)]),
            f(vec![0,2],vec![(vec![10,4],5),(vec![20,9],5)]),
            f(vec![2],vec![(vec![4],7),(vec![9],7)]),
        ];
        let result=try_count(&factors).unwrap();
        assert_eq!((result.value,result.rank,result.width),(420,2,3));
        assert_eq!(result.value,conventional(factors.clone()));
        let projected=crate::evaluate_projected(factors,&[]).unwrap();
        assert_eq!(projected,Factor::scalar(420));
    }

    #[test]
    fn singleton_domains_and_inconsistency_are_exact(){
        let a=f(vec![0,1],vec![(vec![10,20],2),(vec![10,30],2)]);
        let b=f(vec![1],vec![(vec![20],3)]);
        let c=f(vec![1],vec![(vec![30],1)]);
        assert_eq!(try_count(&[a.clone(),b.clone()]).unwrap().value,6);
        assert_eq!(try_count(&[a,b,c]).unwrap().value,0);
    }

    #[test]
    fn nonaffine_nonbinary_and_nonuniform_decline(){
        let nonlinear=f(vec![0,1,2],vec![(vec![0,0,0],1),(vec![0,0,1],1),
            (vec![0,1,0],1),(vec![1,0,0],1)]);
        assert!(try_count(&[nonlinear]).is_none());
        let keys=f(vec![0],vec![(vec![0],1),(vec![1],1),(vec![2],1)]);
        assert!(try_count(&[keys]).is_none());
        let weights=f(vec![0],vec![(vec![0],1),(vec![1],2)]);
        assert!(try_count(&[weights]).is_none());
        let boolean=Factor::new(vec![0],[(vec![0],true)]).unwrap();
        assert!(try_count(&[boolean]).is_none());
    }

    #[test]
    fn large_affine_chain_counts_without_materializing_assignments(){
        let factors:Vec<_>=(0..255).map(|i|
            f(vec![i,i+1],vec![(vec![0,0],1),(vec![1,1],1)])).collect();
        let result=try_count(&factors).unwrap();
        assert_eq!((result.value,result.rank,result.width),(2,255,256));
        assert_eq!(crate::evaluate_projected(factors,&[]).unwrap(),Factor::scalar(2));
    }

    #[test]
    fn all_small_uniform_supports_match_conventional_count(){
        for a in 1u16..16{
            for b in 1u16..16{
                let table=|scope:Vec<Var>,mask:u16|{
                    f(scope,(0..4).filter(|i|mask>>i&1!=0).map(|i|
                        (vec![(i&1) as u64,(i>>1) as u64],2)).collect())
                };
                let factors=vec![table(vec![0,1],a),table(vec![1,2],b)];
                if let Some(result)=try_count(&factors){
                    assert_eq!(result.value,conventional(factors));
                }
            }
        }
    }

    #[test]
    fn checked_result_overflow_declines(){
        let factors:Vec<_>=(0..128).map(|i|
            f(vec![i],vec![(vec![0],1),(vec![1],1)])).collect();
        assert!(try_count(&factors).is_none());
    }
}
