//! Certified Krylov closure and exact reduced polynomial powering.
//! This operates on explicit finite weighted transition matrices over Q.
//! No extrapolation from a finite scalar sample is used.
use crate::basis::Rational as Q;

const MAX_RANK:usize=8;
const MAX_WORK:usize=65_536;
// Charge rational arithmetic more heavily than native integer products.
// This is an engineering proxy, not a measured latency ratio.
const RATIONAL_COST:usize=4;

struct Work(usize);
impl Work {
    fn charge(&mut self,operations:usize)->Option<()> {
        self.0=self.0.checked_sub(operations.saturating_mul(RATIONAL_COST))?;
        Some(())
    }
}

struct Vector {
    pivot:usize,
    entries:Vec<Q>,
    // Exact expression in the original Krylov vectors.
    combination:Vec<Q>,
}

fn subtract_scaled(a:&mut [Q],b:&[Q],c:Q,work:&mut Work)->Option<()> {
    if c.is_zero() {return Some(());}
    work.charge(a.len().saturating_mul(2).saturating_add(1))?;
    let c=c.neg()?;
    for (x,&y) in a.iter_mut().zip(b) {*x=x.add(y.mul(c)?)?;}
    Some(())
}
fn dot(a:&[Q],b:&[Q],work:&mut Work)->Option<Q> {
    work.charge(a.len().saturating_mul(2))?;
    a.iter().zip(b).try_fold(Q::ZERO,|s,(&x,&y)|s.add(x.mul(y)?))
}

/// Multiply two polynomials and reduce modulo x^r - sum c_i x^i.
/// All coefficients are exact checked rationals.
fn product(a:&[Q],b:&[Q],c:&[Q],work:&mut Work)->Option<Vec<Q>> {
    let r=c.len();
    let mut out=vec![Q::ZERO;2*r-1];
    work.charge(r.saturating_mul(r).saturating_mul(4))?;
    for i in 0..r {
        if a[i].is_zero() {continue;}
        for j in 0..r {
            if !b[j].is_zero() {out[i+j]=out[i+j].add(a[i].mul(b[j])?)?;}
        }
    }
    for k in (r..out.len()).rev() {
        let w=out[k];
        if w.is_zero() {continue;}
        for j in 0..r {
            out[k-r+j]=out[k-r+j].add(w.mul(c[j])?)?;
        }
    }
    out.truncate(r);
    Some(out)
}
fn polynomial_power(mut steps:u64,c:&[Q],work:&mut Work)->Option<Vec<Q>> {
    let r=c.len();
    let mut acc=vec![Q::ZERO;r];
    acc[0]=Q::ONE;
    let mut base=vec![Q::ZERO;r];
    if r==1 {base[0]=c[0];} else {base[1]=Q::ONE;}
    while steps!=0 {
        if steps&1!=0 {acc=product(&acc,&base,c,work)?;}
        steps>>=1;
        if steps!=0 {base=product(&base,&base,c,work)?;}
    }
    Some(acc)
}

/// Discover the first exact dependence M^r b = sum c_j M^j b.
/// Its existence certifies closure for all future powers by linearity.
/// The left endpoint is applied only to independent Krylov vectors.
/// Return None on full/high rank, arithmetic failure or budget exhaustion.
pub(crate) fn try_count(matrix:&[u128],d:usize,left:&[u128],right:&[u128],
    steps:u64,allowance:usize)->Option<u128>
{
    if d<2 || steps<8 || matrix.len()!=d.checked_mul(d)? ||
        left.len()!=d || right.len()!=d {return None;}
    let cap=MAX_RANK.min(d-1);
    let mut work=Work(allowance.min(MAX_WORK));
    work.charge(matrix.len().saturating_add(2*d))?;
    let m:Vec<Q>=matrix.iter().map(|&x|Q::from_natural(x)).collect::<Option<_>>()?;
    let l:Vec<Q>=left.iter().map(|&x|Q::from_natural(x)).collect::<Option<_>>()?;
    let mut current:Vec<Q>=right.iter().map(|&x|Q::from_natural(x)).collect::<Option<_>>()?;
    let mut basis=Vec::<Vector>::new();
    let mut observations=Vec::<Q>::new();

    for t in 0..=cap {
        work.charge(d.saturating_add(cap+1))?;
        let mut residual=current.clone();
        let mut combination=vec![Q::ZERO;cap+1];
        combination[t]=Q::ONE;
        // In insertion order, each later basis vector is zero on all
        // earlier pivot coordinates. Thus subtraction cannot reintroduce
        // an already eliminated pivot.
        for b in &basis {
            let coefficient=residual[b.pivot];
            subtract_scaled(&mut residual,&b.entries,coefficient,&mut work)?;
            subtract_scaled(&mut combination,&b.combination,coefficient,&mut work)?;
        }
        let pivot=residual.iter().position(|q|!q.is_zero());
        if pivot.is_none() {
            if t==0 {return Some(0);}
            // combination[t] is exactly one because all older basis
            // expressions have support only on earlier Krylov indices.
            if combination[t]!=Q::ONE {return None;}
            let coefficients:Vec<Q>=combination[..t].iter().map(|q|q.neg()).collect::<Option<_>>()?;
            let power=polynomial_power(steps,&coefficients,&mut work)?;
            return dot(&power,&observations,&mut work)?.natural();
        }
        if t==cap {return None;}
        let pivot=pivot?;
        work.charge(d.saturating_add(cap+2))?;
        let inverse=Q::ONE.div(residual[pivot])?;
        for q in &mut residual {*q=q.mul(inverse)?;}
        for q in &mut combination {*q=q.mul(inverse)?;}
        basis.push(Vector{pivot,entries:residual,combination});
        observations.push(dot(&l,&current,&mut work)?);
        current=m.chunks_exact(d).map(|row|dot(row,&current,&mut work)).collect::<Option<_>>()?;
    }
    None
}

/// An exact orbit certificate. The independent starting vectors and
/// closing recurrence are immutable and reusable across powers.
#[derive(Clone,Debug)]
pub(crate) struct KrylovCertificate{
    sequence:Vec<Vec<Q>>,
    coefficients:Vec<Q>,
}
impl KrylovCertificate{
pub(crate) fn discover(matrix:&[Q],d:usize,start:&[Q],allowance:usize)
    ->Option<(Self,usize)>
{
    if d==0||matrix.len()!=d.checked_mul(d)?||start.len()!=d{return None;}
    let cap=MAX_RANK.min(d);
    let initial=allowance.min(MAX_WORK);
    let mut work=Work(initial);
    work.charge(matrix.len().saturating_add(d))?;
    let mut current=start.to_vec();
    let mut basis=Vec::<Vector>::new();
    let mut sequence=Vec::<Vec<Q>>::new();
    for t in 0..=cap{
        work.charge(d+cap+1)?;
        let mut residual=current.clone();
        let mut combination=vec![Q::ZERO;cap+1];combination[t]=Q::ONE;
        for b in &basis{
            let coefficient=residual[b.pivot];
            subtract_scaled(&mut residual,&b.entries,coefficient,&mut work)?;
            subtract_scaled(&mut combination,&b.combination,coefficient,&mut work)?;
        }
        let pivot=residual.iter().position(|q|!q.is_zero());
        if pivot.is_none(){
            if t==0{return None;}
            if combination[t]!=Q::ONE{return None;}
            let coefficients=combination[..t].iter().map(|q|q.neg()).collect::<Option<Vec<_>>>()?;
            return Some((Self{sequence,coefficients},initial-work.0));
        }
        if t==cap{return None;}
        let pivot=pivot?;
        work.charge(d+cap+2)?;
        let inverse=Q::ONE.div(residual[pivot])?;
        for q in &mut residual{*q=q.mul(inverse)?;}
        for q in &mut combination{*q=q.mul(inverse)?;}
        basis.push(Vector{pivot,entries:residual,combination});
        sequence.push(current.clone());
        current=matrix.chunks_exact(d).map(|row|dot(row,&current,&mut work)).collect::<Option<_>>()?;
    }
    None
}

    pub(crate) fn rank(&self)->usize{self.coefficients.len()}
    pub(crate) fn evaluate(&self,steps:u64,allowance:usize)->Option<(Vec<Q>,usize)>{
        let r=self.rank();let d=self.sequence.first()?.len();
        let initial=allowance.min(MAX_WORK);let mut work=Work(initial);
        let power=polynomial_power(steps,&self.coefficients,&mut work)?;
        work.charge(2*d*r)?;
        let mut out=vec![Q::ZERO;d];
        for (v,&c) in self.sequence.iter().zip(&power){
            if c.is_zero(){continue;}
            for (x,&y) in out.iter_mut().zip(v){*x=x.add(y.mul(c)?)?;}
        }
        Some((out,initial-work.0))
    }
    /// Prove the same entire orbit for a different operator, rather
    /// than assuming that a matching recurrence polynomial suffices.
    pub(crate) fn revalidate(&self,matrix:&[Q],start:&[Q],allowance:usize)->Option<usize>{
        let r=self.rank();let d=start.len();
        if self.sequence.first()?.as_slice()!=start||matrix.len()!=d.checked_mul(d)?{return None;}
        let initial=allowance.min(MAX_WORK);let mut work=Work(initial);
        work.charge(2*d*r)?;
        let mut closing=vec![Q::ZERO;d];
        for (v,&c) in self.sequence.iter().zip(&self.coefficients){
            for (x,&y) in closing.iter_mut().zip(v){*x=x.add(y.mul(c)?)?;}
        }
        for i in 0..r{
            let expected=if i+1<r{&self.sequence[i+1]}else{&closing};
            for (row,&y) in matrix.chunks_exact(d).zip(expected){
                if dot(row,&self.sequence[i],&mut work)?!=y{return None;}
            }
        }
        Some(initial-work.0)
    }
}
