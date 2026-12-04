//! Exact single-coordinate feedback separator for scalar factor graphs.
//! Select by actual common support and bounded repeated work, certify
//! the residual graph is acyclic, then evaluate disjoint conditioned
//! branches using borrowed factors and sparse forest messages.
use crate::{forest,memo::Memo,Error,Factor,Key,Var,Semiring};
use std::collections::{BTreeMap,BTreeSet};

const MAX_INCIDENCES:usize=8192;
const MAX_CANDIDATES:usize=16;
const MAX_ANALYSIS_ROWS:usize=262_144;
const MAX_BRANCHES:usize=32;
const MAX_EXECUTION_CELLS:usize=524_288;

struct UnionFind {parent:Vec<usize>,size:Vec<usize>}
impl UnionFind {
    fn new(n:usize)->Self {Self{parent:(0..n).collect(),size:vec![1;n]}}
    fn root(&mut self,mut x:usize)->usize {
        while self.parent[x]!=x {
            self.parent[x]=self.parent[self.parent[x]];
            x=self.parent[x];
        }
        x
    }
    fn connect(&mut self,a:usize,b:usize)->bool {
        let (mut a,mut b)=(self.root(a),self.root(b));
        if a==b {return false;}
        if self.size[a]<self.size[b] {std::mem::swap(&mut a,&mut b);}
        self.parent[b]=a;
        self.size[a]+=self.size[b];
        true
    }
}

struct Candidate {
    variable:Var,
    incident:Vec<(usize,usize)>,
    keys:BTreeSet<Key>,
    work:usize,
}

/// None means no admitted separator. No approximate count is returned.
/// The graph certificate is independent of data values; support and
/// execution scores are used only for choosing an admitted plan.
pub(crate) fn count(factors:&[Factor<u128>],memo:&mut Memo)->Result<Option<u128>,Error> {
    let mut work=usize::MAX;
    condition(factors,None,&mut work,|refs|{
        let signature=memo.signature(refs);
        if let Some(value)=signature.as_deref().and_then(|key|memo.lookup(key)){
            return Ok(Some(value));
        }
        let value=forest::count_refs(refs)?;
        if let Some(v)=value{memo.remember(signature,v);}
        Ok(value)
    })
}

/// Generic exact feedback-coordinate conditioning, with an optional
/// specified separator (including a certified algebraic rank coordinate).
pub(crate) fn count_weighted<S:Semiring>(factors:&[Factor<S>],variable:Option<Var>,
    work:&mut usize)->Result<Option<S>,Error>
{
    condition(factors,variable,work,|refs|forest::count_generic_refs(refs))
}

fn charge(work:&mut usize,n:usize)->bool{
    if n>*work{*work=0;false}else{*work-=n;true}
}
fn condition<S:Semiring>(factors:&[Factor<S>],variable:Option<Var>,budget:&mut usize,
    mut evaluate:impl FnMut(&[&Factor<S>])->Result<Option<S>,Error>)
    ->Result<Option<S>,Error>
{
    if factors.iter().any(|f|f.rows().is_empty()) {return Ok(Some(S::zero()));}
    let mut incidences=0usize;
    let mut cells=0usize;
    let mut occurrences=BTreeMap::<Var,Vec<(usize,usize)>>::new();
    for (i,f) in factors.iter().enumerate() {
        incidences=incidences.saturating_add(f.scope().len());
        cells=cells.saturating_add(f.rows().len().saturating_mul(f.scope().len().max(1)));
        if incidences>MAX_INCIDENCES || cells>MAX_EXECUTION_CELLS {return Ok(None);}
        for (pos,&v) in f.scope().iter().enumerate() {
            occurrences.entry(v).or_default().push((i,pos));
        }
    }
    if !charge(budget,cells.saturating_add(incidences)){return Ok(None);}
    let ids:BTreeMap<Var,usize>=occurrences.keys().enumerate()
        .map(|(i,&v)|(v,factors.len()+i)).collect();
    let mut edges=Vec::with_capacity(incidences);
    for (&v,incident) in &occurrences {
        for &(i,_) in incident {edges.push((i,ids[&v],v));}
    }
    // Candidates are ranked cheaply by the smallest participating
    // support, then descending incidence degree. High degree alone is
    // not a cost measure. Only a fixed number of certificates is tried.
    let mut candidates:Vec<_>=occurrences.iter().filter(|(v,incident)|incident.len()>1&&variable.map_or(true,|x|x==**v)).collect();
    candidates.sort_by_key(|(v,incident)|(
        incident.iter().map(|(i,_)|factors[*i].rows().len()).min().unwrap_or(0),
        std::cmp::Reverse(incident.len()),**v));
    let mut remaining=MAX_ANALYSIS_ROWS;
    let mut best:Option<Candidate>=None;
    for (&v,incident) in candidates.into_iter().take(MAX_CANDIDATES) {
        if !charge(budget,edges.len().saturating_add(factors.len()).saturating_add(ids.len())){return Ok(None);}
        let mut uf=UnionFind::new(factors.len()+ids.len());
        if !edges.iter().filter(|(_,_,x)|*x!=v).all(|&(i,j,_)|uf.connect(i,j)) {
            continue;
        }
        let scan=incident.iter().fold(0usize,|n,(i,_)|n.saturating_add(factors[*i].rows().len()));
        if scan>remaining {continue;}
        remaining-=scan;
        if !charge(budget,scan){return Ok(None);}
        let mut ordered=incident.clone();
        ordered.sort_by_key(|(i,_)|factors[*i].rows().len());
        let (anchor,pos)=ordered[0];
        let mut common:BTreeSet<Key>=factors[anchor].rows().keys().map(|r|r[pos]).collect();
        for &(i,pos) in &ordered[1..] {
            let present:BTreeSet<Key>=factors[i].rows().keys().filter_map(|r|
                common.contains(&r[pos]).then_some(r[pos])).collect();
            common=present;
            if common.is_empty() {return Ok(Some(S::zero()));}
        }
        if common.is_empty() {return Ok(Some(S::zero()));}
        if common.len()>MAX_BRANCHES {continue;}
        // Incident rows are partitioned once among branches. Unchanged
        // factors can be borrowed, but their message computations repeat.
        let incident_cells=incident.iter().fold(0usize,|n,(i,_)|
            n.saturating_add(factors[*i].rows().len().saturating_mul(factors[*i].scope().len().max(1))));
        let unchanged=cells.saturating_sub(incident_cells);
        let work=incident_cells.saturating_mul(2)
            .saturating_add(unchanged.saturating_mul(common.len()))
            .saturating_add(incidences.saturating_mul(common.len()));
        if work>MAX_EXECUTION_CELLS||work>*budget {continue;}
        let score=(work,common.len(),v);
        if best.as_ref().map_or(true,|old|score<(old.work,old.keys.len(),old.variable)) {
            best=Some(Candidate{variable:v,incident:incident.clone(),keys:common,work});
        }
    }
    let Some(plan)=best else {return Ok(None);};
    if !charge(budget,plan.work){return Ok(None);}

    // Partition each incident factor once by the selected separator.
    // Removing a fixed coordinate is injective inside a branch, so
    // weights do not need to be merged and no joined row is created.
    let mut partitions:BTreeMap<Key,Vec<Option<Factor<S>>>>=plan.keys.iter().map(|&k|
        (k,(0..plan.incident.len()).map(|_|None).collect())).collect();
    let mut slots=vec![None;factors.len()];
    for (slot,&(i,pos)) in plan.incident.iter().enumerate() {
        slots[i]=Some(slot);
        let f=&factors[i];
        let mut scope=f.scope().to_vec();
        scope.remove(pos);
        let mut grouped=BTreeMap::<Key,BTreeMap<Vec<Key>,S>>::new();
        for (row,weight) in f.rows() {
            let k=row[pos];
            if !plan.keys.contains(&k) {continue;}
            let mut projected=Vec::with_capacity(row.len()-1);
            projected.extend_from_slice(&row[..pos]);
            projected.extend_from_slice(&row[pos+1..]);
            grouped.entry(k).or_default().insert(projected,weight.clone());
        }
        for (key,rows) in grouped {
            partitions.get_mut(&key).expect("admitted key")[slot]=Some(Factor::new(scope.clone(),rows)?);
        }
    }

    // Every branch is independently certified by the forest executor.
    // Unchanged factors are borrowed; branches are consumed one by one.
    let mut total=S::zero();
    for (_,branch) in partitions {
        let mut refs=Vec::with_capacity(factors.len());
        for (i,f) in factors.iter().enumerate() {
            refs.push(match slots[i] {
                Some(slot)=>branch[slot].as_ref().expect("common observed key"),
                None=>f,
            });
        }
        // Conditioning may produce the same residual weighted graph
        // for distinct separator keys. Compute it once, but add its
        // contribution once per disjoint original branch.
        let Some(value)=evaluate(&refs)? else{return Ok(None);};
        total=total.add(&value)?;
    }
    Ok(Some(total))
}


// A binary factor is a matrix on its two observed boundary domains.
// Replace M(x,y) by sum_h U(x,h)V(y,h), with a fresh internal variable
// h. Conditioning on h instead of x or y can expose a forest with far
// fewer branches. The zero entries of M are part of the certificate.
const MAX_RANK_TRIALS:usize=4;
const MAX_RANK_SETUP:usize=262_144;
const RANK_TRIAL_RESERVE:usize=170_000;

fn rank_split<S:Semiring>(factor:&Factor<S>,latent:Var,work:&mut usize,
    to_integer:impl Fn(&S)->Option<i128>,from_integer:impl Fn(i128)->Option<S>)
    ->Option<(Factor<S>,Factor<S>,usize)>
{
    if factor.scope().len()!=2{return None;}
    rank_split_cut(factor,1,latent,work,to_integer,from_integer)
}

// Unfold a bounded higher-order factor across a partition of its
// actual observed boundary tuples. Absent entries are exact zeros.
// No individual coordinate is identified with a latent rank label.
fn rank_split_cut<S:Semiring>(factor:&Factor<S>,cut:usize,latent:Var,work:&mut usize,
    to_integer:impl Fn(&S)->Option<i128>,from_integer:impl Fn(i128)->Option<S>)
    ->Option<(Factor<S>,Factor<S>,usize)>
{
    let width=factor.scope().len();
    if !(2..=4).contains(&width)||cut==0||cut>=width||
        latent<=*factor.scope().last()?||factor.rows().len()<8||
        factor.rows().len()>crate::tensor::MAX_DIM*crate::tensor::MAX_DIM{return None;}
    if !charge(work,factor.rows().len().saturating_mul(width.saturating_add(2))){return None;}
    let left:Vec<Vec<Key>>=factor.rows().keys().map(|k|k[..cut].to_vec())
        .collect::<BTreeSet<_>>().into_iter().collect();
    let right:Vec<Vec<Key>>=factor.rows().keys().map(|k|k[cut..].to_vec())
        .collect::<BTreeSet<_>>().into_iter().collect();
    if left.len()>crate::tensor::MAX_DIM||right.len()>crate::tensor::MAX_DIM||
        left.len().min(right.len())<2{return None;}
    let cells=left.len().checked_mul(right.len())?;
    if !charge(work,cells){return None;}
    let mut m=vec![vec![0i128;right.len()];left.len()];
    for (key,value) in factor.rows(){
        let i=left.binary_search_by(|v|v.as_slice().cmp(&key[..cut])).ok()?;
        let j=right.binary_search_by(|v|v.as_slice().cmp(&key[cut..])).ok()?;
        m[i][j]=to_integer(value)?;
    }
    if *work<RANK_TRIAL_RESERVE{return None;}
    *work-=RANK_TRIAL_RESERVE;
    let (u,v,estimate)=crate::tensor::factor_costed(&m)?;
    *work+=RANK_TRIAL_RESERVE.saturating_sub(estimate);
    let rank=v.len();
    if rank==0||rank>=left.len().min(right.len()){return None;}
    let mut a=Vec::new();let mut b=Vec::new();
    for (i,key) in left.iter().enumerate(){
        for (h,&value) in u[i].iter().enumerate(){
            if value!=0{let mut k=key.clone();k.push(h as Key);a.push((k,from_integer(value)?));}
        }
    }
    for (h,row) in v.iter().enumerate(){
        for (j,&value) in row.iter().enumerate(){
            if value!=0{let mut k=right[j].clone();k.push(h as Key);b.push((k,from_integer(value)?));}
        }
    }
    // Count key coordinates as well as weights. Strictly shrink the
    // stored interface, even when a wider tensor cut is selected.
    let old=factor.rows().len().checked_mul(width+1)?;
    let new=a.len().checked_mul(cut+2)?.checked_add(b.len().checked_mul(width-cut+2)?)?;
    if a.len().checked_add(b.len())?>=factor.rows().len()||new>=old{return None;}
    let mut x=factor.scope()[..cut].to_vec();x.push(latent);
    let mut y=factor.scope()[cut..].to_vec();y.push(latent);
    Some((Factor::new(x,a).ok()?,Factor::new(y,b).ok()?,rank))
}

/// Bounded optional rank-coordinate separator. No new SQL key values
/// are invented: the latent axis is eliminated entirely inside the
/// exact factor expression. Decline if the residual is not a forest,
/// the integer representation fails, or the shared budget is exhausted.
pub(crate) fn count_ranked<S:Semiring>(factors:&[Factor<S>],work:&mut usize,
    to_integer:impl Fn(&S)->Option<i128>+Copy,from_integer:impl Fn(i128)->Option<S>+Copy)
    ->Result<Option<S>,Error>
{
    let Some(max)=factors.iter().flat_map(|f|f.scope()).copied().max()else{return Ok(None);};
    let Some(latent)=max.checked_add(1)else{return Ok(None);};
    let mut candidates:Vec<_>=factors.iter().enumerate().filter(|(_,f)|
        f.scope().len()==2&&(8..=1024).contains(&f.rows().len())).map(|(i,f)|(i,f.rows().len())).collect();
    candidates.sort_by_key(|&(i,n)|(std::cmp::Reverse(n),i));
    let mut setup=(*work).min(MAX_RANK_SETUP);
    for (index,_) in candidates.into_iter().take(MAX_RANK_TRIALS){
        let before=setup;
        let split=rank_split(&factors[index],latent,&mut setup,to_integer,from_integer);
        *work-=before-setup;
        let Some((a,b,_rank))=split else{continue;};
        let copy=factors.iter().enumerate().filter(|(i,_)|*i!=index).fold(0usize,|n,(_,f)|
            n.saturating_add(f.rows().len().saturating_mul(f.scope().len().saturating_add(1))));
        if copy>*work{return Ok(None);}
        *work-=copy;
        let mut trial:Vec<_>=factors.iter().enumerate().filter(|(i,_)|*i!=index)
            .map(|(_,f)|f.clone()).collect();
        trial.push(a);trial.push(b);
        // A transformed intermediate can overflow even though the
        // original contraction fits. Never publish a partial branch sum.
        match count_weighted(&trial,Some(latent),work){
            Ok(Some(value))=>return Ok(Some(value)),
            Ok(None)|Err(Error::Overflow)=>{},
            Err(e)=>return Err(e),
        }
        setup=setup.min(*work);
    }
    Ok(None)
}


const MAX_MULTI_VARIABLES:usize=16;
const MAX_MULTI_TRIALS:usize=128;
const MAX_MULTI_BRANCHES:usize=64;

struct MultiCut{
    vars:Vec<Var>,
    assignments:Vec<Vec<Key>>,
    work:usize,
}

// An exact feedback-set certificate and a joint support restriction.
// Unary intersections are only necessary conditions. Additionally check
// each factor's entire observed projection on the selected coordinates;
// never multiply independent unary counts as if they were joint support.
fn multi_cut<S:Semiring>(factors:&[Factor<S>],required:&[Var],work:&mut usize)
    ->Option<MultiCut>
{
    if factors.is_empty()||required.len()>3{return None;}
    let mut occurrences=BTreeMap::<Var,Vec<(usize,usize)>>::new();
    let mut cells=0usize;let mut incidences=0usize;
    for (i,f) in factors.iter().enumerate(){
        cells=cells.saturating_add(f.rows().len().saturating_mul(f.scope().len()+1));
        incidences=incidences.saturating_add(f.scope().len());
        if cells>MAX_EXECUTION_CELLS||incidences>MAX_INCIDENCES{return None;}
        for (p,&v) in f.scope().iter().enumerate(){occurrences.entry(v).or_default().push((i,p));}
    }
    if !charge(work,cells.saturating_add(incidences)){return None;}
    let ids:BTreeMap<_,_>=occurrences.keys().enumerate().map(|(i,&v)|(v,factors.len()+i)).collect();
    let mut edges=Vec::new();
    for (&v,list) in &occurrences{for &(i,_) in list{edges.push((i,ids[&v],v));}}
    let mut candidates:Vec<_>=occurrences.iter().filter(|(_,l)|l.len()>1)
        .map(|(&v,l)|(v,l.iter().map(|(i,_)|factors[*i].rows().len()).min().unwrap_or(0)))
        .collect();
    candidates.sort_by_key(|&(v,n)|(!required.contains(&v),n,v));
    candidates.truncate(MAX_MULTI_VARIABLES);
    let mut domains=BTreeMap::<Var,Vec<Key>>::new();
    for (v,_) in candidates{
        let list=&occurrences[&v];
        let mut common:Option<BTreeSet<Key>>=None;
        for &(i,p) in list{
            if !charge(work,factors[i].rows().len()){return None;}
            let next:BTreeSet<_>=factors[i].rows().keys().map(|row|row[p])
                .filter(|k|common.as_ref().map_or(true,|old|old.contains(k))).collect();
            common=Some(next);
        }
        let d:Vec<_>=common?.into_iter().collect();
        if d.is_empty(){
            // Global support is empty, independent of graph topology.
            return Some(MultiCut{vars:vec![],assignments:vec![],work:0});
        }
        if d.len()<=MAX_MULTI_BRANCHES{domains.insert(v,d);}
    }
    if required.iter().any(|v|!domains.contains_key(v)){return None;}
    let vars:Vec<_>=domains.keys().copied().collect();
    let mut combinations=Vec::<Vec<Var>>::new();
    // One coordinate is permitted when a network split made it useful;
    // otherwise the ordinary single-separator path has already tried it.
    if required.len()==1{combinations.push(required.to_vec());}
    for i in 0..vars.len(){for j in i+1..vars.len(){
        let pair=vec![vars[i],vars[j]];
        if required.iter().all(|v|pair.contains(v)){combinations.push(pair);}
    }}
    for i in 0..vars.len(){for j in i+1..vars.len(){for k in j+1..vars.len(){
        let triple=vec![vars[i],vars[j],vars[k]];
        if required.iter().all(|v|triple.contains(v)){combinations.push(triple);}
    }}}
    combinations.sort_by_key(|v|(v.iter().fold(1usize,|n,x|n.saturating_mul(domains[x].len())),v.len(),v.clone()));
    let mut best:Option<MultiCut>=None;
    for selected in combinations.into_iter().take(MAX_MULTI_TRIALS){
        let branches=selected.iter().fold(1usize,|n,v|n.saturating_mul(domains[v].len()));
        if branches>MAX_MULTI_BRANCHES{continue;}
        let certificate_cost=edges.len().saturating_add(factors.len()).saturating_add(ids.len());
        let support_cost=cells.saturating_add(branches.saturating_mul(incidences.saturating_add(factors.len())));
        // Keep enough allowance to execute the best already-certified
        // candidate. A later unsuccessful probe cannot spend it.
        let reserved=best.as_ref().map_or(0,|p|p.work);
        if certificate_cost.saturating_add(support_cost)>work.saturating_sub(reserved){continue;}
        if !charge(work,certificate_cost){break;}
        let mut uf=UnionFind::new(factors.len()+ids.len());
        if !edges.iter().filter(|(_,_,v)|!selected.contains(v)).all(|&(i,j,_)|uf.connect(i,j)){continue;}
        // Bound worst-case branch scans before performing support
        // discovery. This is a conservative structural work proxy.
        let execution=cells.saturating_add(incidences).saturating_add(factors.len())
            .saturating_mul(branches);
        if execution>MAX_EXECUTION_CELLS||execution>work.saturating_sub(support_cost){continue;}
        if !charge(work,cells){break;}
        let projections:Vec<_>=factors.iter().map(|f|{
            let positions:Vec<_>=selected.iter().enumerate().filter_map(|(j,v)|
                f.scope().binary_search(v).ok().map(|p|(j,p))).collect();
            let support:BTreeSet<Vec<Key>>=f.rows().keys().map(|row|
                positions.iter().map(|&(_,p)|row[p]).collect()).collect();
            (positions,support)
        }).collect();
        let mut assignments=vec![Vec::<Key>::new()];
        for v in &selected{
            let mut next=Vec::with_capacity(assignments.len()*domains[v].len());
            for prefix in assignments{
                for &x in &domains[v]{let mut p=prefix.clone();p.push(x);next.push(p);}
            }
            assignments=next;
        }
        if !charge(work,branches.saturating_mul(incidences.saturating_add(factors.len()))){break;}
        assignments.retain(|row|projections.iter().all(|(positions,support)|{
            let key:Vec<_>=positions.iter().map(|&(j,_)|row[j]).collect();
            support.contains(&key)
        }));
        if assignments.is_empty(){return Some(MultiCut{vars:selected,assignments,work:0});}
        let cost=cells.saturating_add(incidences).saturating_add(factors.len())
            .saturating_mul(assignments.len());
        if best.as_ref().map_or(true,|p|(cost,selected.len())<(p.work,p.vars.len())){
            best=Some(MultiCut{vars:selected,assignments,work:cost});
        }
    }
    best
}

fn evaluate_multi<S:Semiring>(factors:&[Factor<S>],cut:MultiCut,work:&mut usize)
    ->Result<Option<S>,Error>
{
    if !charge(work,cut.work){return Ok(None);}
    let mut total=S::zero();
    for assignment in cut.assignments{
        let mut conditioned=Vec::<Option<Factor<S>>>::with_capacity(factors.len());
        for f in factors{
            let fixed:Vec<_>=cut.vars.iter().enumerate().filter_map(|(i,v)|
                f.scope().binary_search(v).ok().map(|p|(p,assignment[i]))).collect();
            if fixed.is_empty(){conditioned.push(None);continue;}
            let keep:Vec<_>=(0..f.scope().len()).filter(|p|!fixed.iter().any(|(q,_)|p==q)).collect();
            let scope=keep.iter().map(|&p|f.scope()[p]).collect();
            let rows=f.rows().iter().filter(|(k,_)|fixed.iter().all(|&(p,v)|k[p]==v))
                .map(|(k,w)|(keep.iter().map(|&p|k[p]).collect(),w.clone()));
            conditioned.push(Some(Factor::new(scope,rows)?));
        }
        let refs:Vec<_>=factors.iter().zip(&conditioned).map(|(old,new)|new.as_ref().unwrap_or(old)).collect();
        let Some(value)=forest::count_generic_refs(&refs)?else{return Ok(None);};
        total=total.add(&value)?;
    }
    Ok(Some(total))
}

/// Two- or three-coordinate feedback sets; no rank assumption needed.
pub(crate) fn count_multi<S:Semiring>(factors:&[Factor<S>],work:&mut usize)
    ->Result<Option<S>,Error>
{
    if factors.iter().any(|f|f.rows().is_empty()){return Ok(Some(S::zero()));}
    let Some(cut)=multi_cut(factors,&[],work)else{return Ok(None);};
    evaluate_multi(factors,cut,work)
}

/// Compose up to two independently certified unfoldings. New latent
/// axes are fresh and internal to this scalar contraction. Re-check
/// actual support and forest structure after every basis change.
pub(crate) fn count_network<S:Semiring>(factors:&[Factor<S>],work:&mut usize,
    to_integer:impl Fn(&S)->Option<i128>+Copy,from_integer:impl Fn(i128)->Option<S>+Copy)
    ->Result<Option<S>,Error>
{
    let Some(mut latent)=factors.iter().flat_map(|f|f.scope()).copied().max()
        .and_then(|v|v.checked_add(1))else{return Ok(None);};
    let copy=factors.iter().fold(0usize,|n,f|n.saturating_add(f.rows().len().saturating_mul(f.scope().len()+1)));
    if copy>MAX_EXECUTION_CELLS||!charge(work,copy){return Ok(None);}
    let mut trial=factors.to_vec();
    let mut required=Vec::new();let mut setup=(*work).min(MAX_RANK_SETUP);
    let mut attempts=0usize;
    for _ in 0..2{
        let mut candidates:Vec<_>=trial.iter().enumerate().filter(|(_,f)|
            (2..=4).contains(&f.scope().len())&&(8..=1024).contains(&f.rows().len()))
            .map(|(i,f)|(i,f.rows().len(),f.scope().len())).collect();
        candidates.sort_by_key(|&(i,n,_)|(std::cmp::Reverse(n),i));
        let mut selected=None;
        'cuts: for (i,_,width) in candidates{
            for cut in 1..width{
                if attempts>=MAX_RANK_TRIALS{break 'cuts;}
                attempts+=1;
                let before=setup;
                let split=rank_split_cut(&trial[i],cut,latent,&mut setup,to_integer,from_integer);
                *work-=before-setup;
                if let Some((a,b,_))=split{selected=Some((i,a,b));break 'cuts;}
            }
        }
        let Some((i,a,b))=selected else{break;};
        trial.swap_remove(i);trial.push(a);trial.push(b);
        required.push(latent);
        if let Some(cut)=multi_cut(&trial,&required,work){
            match evaluate_multi(&trial,cut,work){
                Ok(Some(v))=>return Ok(Some(v)),
                Ok(None)|Err(Error::Overflow)=>{},
                Err(e)=>return Err(e),
            }
        }
        setup=setup.min(*work);
        let Some(next)=latent.checked_add(1)else{break;};latent=next;
    }
    Ok(None)
}

#[cfg(test)]
mod rank_tests{
    use super::*;
    #[derive(Clone,Copy,Debug,PartialEq,Eq)]
    struct Z(i128);
    impl Semiring for Z{
        fn zero()->Self{Self(0)}
        fn one()->Self{Self(1)}
        fn add(&self,rhs:&Self)->Result<Self,Error>{self.0.checked_add(rhs.0).map(Self).ok_or(Error::Overflow)}
        fn mul(&self,rhs:&Self)->Result<Self,Error>{self.0.checked_mul(rhs.0).map(Self).ok_or(Error::Overflow)}
    }
    #[test]
    fn higher_order_rank_split_reconstructs_sparse_signed_tensor(){
        let f=Factor::new(vec![0,1,2],(0..4u64).flat_map(|x|
            (0..3u64).flat_map(move|y|(0..2u64).map(move|z|
                (vec![x,y,z],Z((x as i128-1)*(y as i128+z as i128+1))))))).unwrap();
        let mut work=1_000_000;
        let (a,b,rank)=rank_split_cut(&f,1,3,&mut work,|w|Some(w.0),|n|Some(Z(n))).unwrap();
        assert_eq!(rank,1);
        assert_eq!(a.join_sum_out(&b,3).unwrap(),f);
    }

    fn two_cycles()->Vec<Factor<Z>>{
        let center=Factor::new(vec![0,1,2,3],(0..2u64).flat_map(|a|
            (0..2u64).flat_map(move|b|(0..2u64).flat_map(move|c|
                (0..2u64).map(move|d|(vec![a,b,c,d],Z(1))))))).unwrap();
        let mut factors=vec![center];
        for scope in [vec![0,4],vec![1,4],vec![2,5],vec![3,5]]{
            factors.push(Factor::new(scope,(0..2u64).flat_map(|a|
                (0..2u64).map(move|b|(vec![a,b],Z(1))))).unwrap());
        }
        factors
    }

    #[test]
    fn joint_feedback_set_and_rank_network_break_two_cycles(){
        let f=two_cycles();
        let mut work=1_000_000;
        assert_eq!(count_weighted(&f,None,&mut work).unwrap(),None);
        assert_eq!(count_multi(&f,&mut work).unwrap(),Some(Z(64)));
        assert_eq!(count_network(&f,&mut work,|w|Some(w.0),|n|Some(Z(n))).unwrap(),Some(Z(64)));
        assert_eq!(count_multi(&f,&mut 1usize).unwrap(),None);
    }

    #[test]
    fn signed_rank_separator_matches_triangle(){
        let m=Factor::new(vec![0,1],(0..8u64).flat_map(|x|(0..8u64).map(move|y|
            (vec![x,y],Z((x as i128-3)*(y as i128+1)))))).unwrap();
        let b=Factor::new(vec![1,2],(0..8u64).flat_map(|y|(0..8u64).map(move|z|
            (vec![y,z],Z((y+z+1) as i128))))).unwrap();
        let c=Factor::new(vec![0,2],(0..8u64).flat_map(|x|(0..8u64).map(move|z|
            (vec![x,z],Z((x as i128)-(z as i128)))))).unwrap();
        let mut work=1_000_000;
        let (u,v,r)=rank_split(&m,3,&mut work,|w|Some(w.0),|n|Some(Z(n))).unwrap();
        assert_eq!(r,1);
        assert!(u.rows().len()+v.rows().len()<m.rows().len());
        assert_eq!(u.join_sum_out(&v,3).unwrap(),m);
        let factors=vec![m,b,c];
        let expected=crate::evaluate_projected(factors.clone(),&[]).unwrap();
        let actual=count_ranked(&factors,&mut work,|w|Some(w.0),|n|Some(Z(n))).unwrap().unwrap();
        assert_eq!(actual,expected.rows().values().next().copied().unwrap_or(Z(0)));
        assert_eq!(count_weighted(&factors,None,&mut work).unwrap(),Some(actual));
    }
    #[test]
    fn rank_separator_declines_nonprofitable_or_unrepresentable(){
        let identity=Factor::new(vec![0,1],(0..8u64).map(|i|(vec![i,i],Z(1)))).unwrap();
        let mut work=1_000_000;
        assert!(rank_split(&identity,2,&mut work,|w|Some(w.0),|n|Some(Z(n))).is_none());
        let signed=Factor::new(vec![0,1],(0..4u64).flat_map(|x|(0..4u64).map(move|y|
            (vec![x,y],Z((x as i128-2)*(y as i128+1)))))).unwrap();
        assert!(rank_split(&signed,2,&mut 10usize,|w|Some(w.0),|n|Some(Z(n))).is_none());
    }
}
