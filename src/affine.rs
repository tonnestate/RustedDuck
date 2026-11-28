//! Exact rational affine-hull inference for the native i64 COUNT binder.
//! Run only before compound coordinate coding. The residual sparse factors
//! retain all nonlinear constraints, holes in support and bag weights.
use crate::{basis::Rational as Q,query::decode_i64,Factor,Var};
use std::collections::{BTreeMap,BTreeSet};

const MAX_VARIABLES:usize=32;
const MAX_LOCAL_WIDTH:usize=8;
const MAX_FACTORS:usize=64;
const MAX_WORK:usize=262_144;
type Row=Vec<Q>;

pub(crate) enum Reduction {
    Empty,
    Factors(Vec<Factor<u128>>),
}

struct Work(usize);
impl Work {
    fn charge(&mut self,n:usize)->Option<()> {
        self.0=self.0.checked_sub(n)?;
        Some(())
    }
}

/// Incremental reduced row echelon form. Each basis row has a unit pivot,
/// and all other basis rows vanish at that pivot. Only coefficient columns
/// are eligible in a global augmented equation system.
fn insert(basis:&mut BTreeMap<usize,Row>,mut row:Row,columns:usize,work:&mut Work)
    ->Option<bool>
{
    for (&pivot,r) in basis.iter() {
        let c=row[pivot];
        if c.is_zero() {continue;}
        work.charge(row.len().saturating_mul(2))?;
        let c=c.neg()?;
        for (x,&y) in row.iter_mut().zip(r) {*x=x.add(y.mul(c)?)?;}
    }
    let Some(pivot)=(0..columns).find(|&j|!row[j].is_zero()) else {
        // False means 0 = nonzero in an augmented system.
        return Some(row[columns..].iter().all(|x|x.is_zero()));
    };
    work.charge(row.len())?;
    let inverse=Q::ONE.div(row[pivot])?;
    for x in &mut row {*x=x.mul(inverse)?;}
    for r in basis.values_mut() {
        let c=r[pivot];
        if c.is_zero() {continue;}
        work.charge(row.len().saturating_mul(2))?;
        let c=c.neg()?;
        for (x,&y) in r.iter_mut().zip(&row) {*x=x.add(y.mul(c)?)?;}
    }
    basis.insert(pivot,row);
    Some(true)
}

fn integer(key:u64)->Option<Q> {Q::new(decode_i64(key) as i128,1)}

/// Determine the orthogonal complement of the span of (x,1).
/// Full rank certifies that there is no nontrivial affine equation.
/// For lower rank every support row has been processed exactly.
fn local_equations(f:&Factor<u128>,work:&mut Work)->Option<Vec<Row>> {
    let n=f.scope.len()+1;
    let mut basis=BTreeMap::<usize,Row>::new();
    for row in f.rows.keys() {
        work.charge(n)?;
        let mut r:Row=row.iter().map(|&x|integer(x)).collect::<Option<_>>()?;
        r.push(Q::ONE);
        insert(&mut basis,r,n,work)?;
        if basis.len()==n {return Some(Vec::new());}
    }
    let mut equations=Vec::new();
    for free in (0..n).filter(|j|!basis.contains_key(j)) {
        let mut equation=vec![Q::ZERO;n];
        equation[free]=Q::ONE;
        for (&pivot,row) in &basis {equation[pivot]=row[free].neg()?;}
        equations.push(equation);
    }
    Some(equations)
}

/// A pivot may be dropped only if every factor containing it also
/// contains all nonzero free-coordinate dependencies of its equation.
/// No factor expansion, multiplication, or approximation is needed.
struct Pivot {
    var:Var,
    rhs:Q,
    coefficients:Vec<(Var,Q)>,
}
struct BoundPivot {
    position:usize,
    rhs:Q,
    coefficients:Vec<(usize,Q)>,
}

pub(crate) fn reduce_i64(factors:&[Factor<u128>])->Option<Reduction> {
    if factors.iter().any(|f|f.rows.is_empty()) {return Some(Reduction::Empty);}
    if factors.len()>MAX_FACTORS {return None;}
    let vars:Vec<Var>=factors.iter().flat_map(|f|f.scope.iter().copied())
        .collect::<BTreeSet<_>>().into_iter().collect();
    let n=vars.len();
    if n==0 || n>MAX_VARIABLES {return None;}
    let mut work=Work(MAX_WORK);
    let mut global=BTreeMap::<usize,Row>::new();
    for f in factors {
        let width=f.scope.len();
        if width==0 || width>MAX_LOCAL_WIDTH {continue;}
        let positions:Vec<usize>=f.scope.iter().map(|v|vars.binary_search(v).expect("bound variable")).collect();
        for local in local_equations(f,&mut work)? {
            let mut eq=vec![Q::ZERO;n+1];
            for (p,&j) in positions.iter().enumerate() {eq[j]=local[p];}
            eq[n]=local[width].neg()?;
            if !insert(&mut global,eq,n,&mut work)? {return Some(Reduction::Empty);}
        }
    }

    let mut pivots=Vec::<Pivot>::new();
    for (&p,row) in &global {
        let var=vars[p];
        let coefficients:Vec<(Var,Q)>=(0..n).filter(|&j|j!=p && !row[j].is_zero())
            .map(|j|(vars[j],row[j])).collect();
        if factors.iter().filter(|f|f.scope.binary_search(&var).is_ok()).all(|f|
            coefficients.iter().all(|(v,_)|f.scope.binary_search(v).is_ok()))
        {
            pivots.push(Pivot{var,rhs:row[n],coefficients});
        }
    }
    if pivots.is_empty() {return None;}

    // All RREF dependencies refer only to free variables, not any other
    // pivot. Therefore every admitted pivot can be removed simultaneously.
    // The local check x_p + sum_j a_j*x_j = rhs also rejects nonintegral
    // or out-of-domain implied values without rounding or integer casts.
    let mut changed=Vec::new();
    for (i,f) in factors.iter().enumerate() {
        let bound:Vec<BoundPivot>=pivots.iter().filter_map(|p| {
            let position=f.scope.binary_search(&p.var).ok()?;
            let coefficients=p.coefficients.iter().map(|(v,c)|
                (f.scope.binary_search(v).expect("certified dependency"),*c)).collect();
            Some(BoundPivot{position,rhs:p.rhs,coefficients})
        }).collect();
        if bound.is_empty() {continue;}
        let keep:Vec<usize>=(0..f.scope.len()).filter(|j|
            !bound.iter().any(|p|p.position==*j)).collect();
        let scope=keep.iter().map(|&j|f.scope[j]).collect();
        let mut rows=BTreeMap::new();
        'row: for (row,&weight) in &f.rows {
            work.charge(f.scope.len())?;
            for p in &bound {
                work.charge(p.coefficients.len().saturating_mul(3).saturating_add(1))?;
                let mut value=integer(row[p.position])?;
                for &(j,c) in &p.coefficients {value=value.add(integer(row[j])?.mul(c)?)?;}
                if value!=p.rhs {continue 'row;}
            }
            let key=keep.iter().map(|&j|row[j]).collect::<Vec<_>>();
            // On a surviving row the projected coordinates uniquely
            // determine all removed pivots. A collision is not admissible.
            if rows.insert(key,weight).is_some() {return None;}
        }
        if rows.is_empty() {return Some(Reduction::Empty);}
        changed.push((i,Factor{scope,rows}));
    }
    if changed.is_empty() {return None;}
    // Avoid copying untouched maps until the caller consumes the rewrite.
    let mut replacements:BTreeMap<usize,Factor<u128>>=changed.into_iter().collect();
    Some(Reduction::Factors(factors.iter().enumerate().map(|(i,f)|
        replacements.remove(&i).unwrap_or_else(||f.clone())).collect()))
}
