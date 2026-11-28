//! Exact composition of repeated weighted binary transitions.
//! All transition weights are natural numbers; absent edges are zero.
//! The finite operator is constructed from actual support, not inferred
//! from a graph fingerprint or a numeric pattern in opaque keys.
use crate::{Factor,Key,Var};
use std::collections::{BTreeMap,BTreeSet};

const MAX_DIM:usize=16;
const MAX_FACTORS:usize=4096;
const MAX_CERTIFICATE_ROWS:usize=262_144;
const MIN_STEPS:usize=8;

/// A compact square operator on the union of observed source and target
/// keys. The explicit API accepts a repetition count without allocating
/// a factor for every step. Arithmetic failure returns None.
pub struct RepeatedTransition {
    domain:Vec<Key>,
    matrix:Vec<u128>,
}
impl RepeatedTransition {
    /// Orient a binary factor by its input variable. Source and target
    /// share the same literal key domain; no implicit relabelling.
    pub fn from_factor(factor:&Factor<u128>,source:Var)->Option<Self> {
        if factor.scope.len()!=2 {return None;}
        let pos=factor.scope.binary_search(&source).ok()?;
        if factor.rows.len()>MAX_DIM*MAX_DIM {return None;}
        let domain:Vec<Key>=factor.rows.keys().flat_map(|r|r.iter().copied())
            .collect::<BTreeSet<_>>().into_iter().collect();
        let d=domain.len();
        if d==0 || d>MAX_DIM {return None;}
        let mut matrix=vec![0u128;d*d];
        for (row,&weight) in &factor.rows {
            let i=domain.binary_search(&row[pos]).ok()?;
            let j=domain.binary_search(&row[1-pos]).ok()?;
            matrix[i*d+j]=weight;
        }
        Some(Self{domain,matrix})
    }
    pub fn domain(&self)->&[Key] {&self.domain}
    fn endpoint(&self,weights:Option<&BTreeMap<Key,u128>>)->Vec<u128> {
        self.domain.iter().map(|k|weights.map_or(1,|w|w.get(k).copied().unwrap_or(0))).collect()
    }
    /// Weighted walk count l^T M^steps r on the observed domain.
    /// None endpoint means unrestricted (all-one vector); absent keys
    /// in an explicit endpoint map carry weight zero. At steps=0 the
    /// result is the dot product on this same domain.
    pub fn count(&self,steps:u64,left:Option<&BTreeMap<Key,u128>>,
        right:Option<&BTreeMap<Key,u128>>)->Option<u128>
    {
        self.count_vectors(steps,&self.endpoint(left),self.endpoint(right))
    }
    fn count_vectors(&self,steps:u64,left:&[u128],right:Vec<u128>)->Option<u128> {
        self.count_vectors_limited(steps,left,right,None)
    }
    fn count_vectors_limited(&self,mut steps:u64,left:&[u128],mut right:Vec<u128>,
        limit:Option<usize>)->Option<u128>
    {
        let d=self.domain.len();
        if left.iter().all(|&x|x==0) || right.iter().all(|&x|x==0) {return Some(0);}
        if steps==0 {return dot(left,&right);}
        let squares=(u64::BITS-1-steps.leading_zeros()) as usize;
        let bits=steps.count_ones() as usize;
        let dense=d*d*d*squares+d*d*bits;
        let allowed=limit.unwrap_or(usize::MAX);
        // An invariant one-dimensional observable: M*1=lambda*1.
        // This is a sufficient condition for scalar powering, not a
        // claim of minimum observable rank.
        if d*d+squares+bits<=allowed && right.iter().all(|&x|x==1) {
            if let Some(lambda)=self.uniform_row_sum() {
                if lambda==0 {return Some(0);}
                let n=left.iter().try_fold(0u128,|s,&x|s.checked_add(x))?;
                return n.checked_mul(power(lambda,steps)?);
            }
        }
        // Exact closure and polynomial powering are an optional
        // alternative. Charge setup as well as reduced evaluation;
        // do not select a lower rank merely because it exists.
        if let Some(value)=crate::observable::try_count(&self.matrix,d,left,&right,
            steps,allowed.min(dense)/2) {return Some(value);}
        if dense>allowed {return None;}
        let mut matrix=self.matrix.clone();
        while steps!=0 {
            if steps&1!=0 {right=apply(&matrix,&right,d)?;}
            steps>>=1;
            if steps!=0 {matrix=multiply(&matrix,&matrix,d)?;}
        }
        dot(left,&right)
    }
    /// Closed weighted walk count tr(M^steps). At steps=0, trace(I)=d.
    pub fn closed_count(&self,mut steps:u64)->Option<u128> {
        let d=self.domain.len();
        if steps==0 {return Some(d as u128);}
        let mut matrix=self.matrix.clone();
        let mut acc:Option<Vec<u128>>=None;
        while steps!=0 {
            if steps&1!=0 {
                acc=Some(match acc {
                    None=>matrix.clone(),
                    Some(old)=>multiply(&old,&matrix,d)?,
                });
            }
            steps>>=1;
            if steps!=0 {matrix=multiply(&matrix,&matrix,d)?;}
        }
        let acc=acc?;
        (0..d).try_fold(0u128,|s,i|s.checked_add(acc[i*d+i]))
    }
    fn uniform_row_sum(&self)->Option<u128> {
        let d=self.domain.len();
        let mut sums=self.matrix.chunks_exact(d).map(|row|
            row.iter().try_fold(0u128,|s,&x|s.checked_add(x)));
        let first=sums.next()??;
        if sums.all(|n|n==Some(first)) {Some(first)} else {None}
    }
}

fn power(mut base:u128,mut exp:u64)->Option<u128> {
    let mut result=1u128;
    while exp!=0 {
        if exp&1!=0 {result=result.checked_mul(base)?;}
        exp>>=1;
        if exp!=0 {base=base.checked_mul(base)?;}
    }
    Some(result)
}
fn dot(a:&[u128],b:&[u128])->Option<u128> {
    a.iter().zip(b).try_fold(0u128,|s,(&x,&y)|s.checked_add(x.checked_mul(y)?))
}
fn apply(matrix:&[u128],v:&[u128],d:usize)->Option<Vec<u128>> {
    matrix.chunks_exact(d).map(|row|dot(row,v)).collect()
}
fn multiply(a:&[u128],b:&[u128],d:usize)->Option<Vec<u128>> {
    let mut out=vec![0u128;d*d];
    for i in 0..d {
        for k in 0..d {
            let x=a[i*d+k];
            if x==0 {continue;}
            for j in 0..d {
                let y=b[k*d+j];
                if y==0 {continue;}
                let at=i*d+j;
                out[at]=out[at].checked_add(x.checked_mul(y)?)?;
            }
        }
    }
    Some(out)
}

/// Detect a complete path or cycle of identical oriented binary
/// factors. Unary factors are allowed at path endpoints only.
/// Called on a single connected scalar component, before forest
/// execution. Reject without mutation on any failed certificate.
pub(crate) fn try_count(factors:&[Factor<u128>])->Option<u128> {
    if factors.len()<MIN_STEPS || factors.len()>MAX_FACTORS {return None;}
    let mut adjacency=BTreeMap::<Var,Vec<(Var,usize)>>::new();
    let mut unary=BTreeMap::<Var,Vec<usize>>::new();
    let mut edges=0usize;
    let mut rows=0usize;
    for (i,f) in factors.iter().enumerate() {
        rows=rows.checked_add(f.rows.len())?;
        if rows>MAX_CERTIFICATE_ROWS {return None;}
        match f.scope.as_slice() {
            &[a,b]=>{
                adjacency.entry(a).or_default().push((b,i));
                adjacency.entry(b).or_default().push((a,i));
                if adjacency[&a].len()>2 || adjacency[&b].len()>2 {return None;}
                edges+=1;
            }
            &[a]=>{unary.entry(a).or_default().push(i);}
            _=>return None,
        }
    }
    if edges<MIN_STEPS {return None;}
    let ends:Vec<Var>=adjacency.iter().filter_map(|(&v,n)|(n.len()==1).then_some(v)).collect();
    let closed=ends.is_empty();
    if closed {
        if !unary.is_empty() {return None;}
    } else if ends.len()!=2 || unary.keys().any(|v|!ends.contains(v)) {return None;}
    let start=if closed {*adjacency.keys().next()?} else {ends[0]};
    let mut current=start;
    let mut seen=BTreeSet::<usize>::new();
    let mut path=Vec::<(usize,Var)>::with_capacity(edges);
    loop {
        let next=adjacency.get(&current)?.iter().find(|(_,i)|!seen.contains(i)).copied();
        let Some((target,i))=next else {break;};
        seen.insert(i);
        path.push((i,current));
        current=target;
        if closed && current==start {break;}
    }
    if path.len()!=edges || (closed && current!=start) ||
        (!closed && current!=ends[1]) {return None;}

    let (first,source)=path[0];
    let reference=&factors[first];
    let operator=RepeatedTransition::from_factor(reference,source)?;
    let d=operator.domain.len();
    let exp=edges as u64;
    let squares=(u64::BITS-1-exp.leading_zeros()) as usize;
    let bits=exp.count_ones() as usize;
    let scalar=!closed && !unary.contains_key(&current) && operator.uniform_row_sum().is_some();
    // Compare dense arithmetic to a sparse scan proxy. Full equality
    // certification still costs a scan of all explicit input edges;
    // no total sublinear-time claim for an explicitly represented path.
    let cube=d*d*d;
    let arithmetic=if scalar {d*d+squares+bits}
        else if closed {cube.saturating_mul(squares+bits.saturating_sub(1))}
        else {cube.saturating_mul(squares).saturating_add(d*d*bits)};
    let baseline=edges.saturating_mul(reference.rows.len());
    if closed && arithmetic.saturating_mul(2)>baseline {return None;}
    // For paths a certified low-rank observable may fit even if dense
    // powering does not. Require at least enough budget for setup.
    if !closed && arithmetic.saturating_mul(2)>baseline &&
        (d*d+2*d).saturating_mul(8)>baseline {return None;}

    let first_pos=reference.scope.binary_search(&source).ok()?;
    for &(i,source) in &path[1..] {
        let f=&factors[i];
        if f.rows.len()!=reference.rows.len() {return None;}
        let pos=f.scope.binary_search(&source).ok()?;
        if pos==first_pos {
            if f.rows!=reference.rows {return None;}
        } else {
            for (row,&weight) in &reference.rows {
                if f.rows.get(&[row[1],row[0]][..])!=Some(&weight) {return None;}
            }
        }
    }
    if closed {return operator.closed_count(exp);}
    fn weights(domain:&[Key],factors:&[Factor<u128>],ids:Option<&Vec<usize>>)->Option<Vec<u128>> {
        let mut out=vec![1u128;domain.len()];
        if let Some(ids)=ids {
            for (j,&k) in domain.iter().enumerate() {
                if ids.iter().any(|&i|!factors[i].rows.contains_key(&[k][..])) {
                    out[j]=0;continue;
                }
                for &i in ids {
                    out[j]=out[j].checked_mul(*factors[i].rows.get(&[k][..])?)?;
                }
            }
        }
        Some(out)
    }
    let left=weights(&operator.domain,factors,unary.get(&start))?;
    let right=weights(&operator.domain,factors,unary.get(&current))?;
    operator.count_vectors_limited(exp,&left,right,Some(baseline/2))
}
