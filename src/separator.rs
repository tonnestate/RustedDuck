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
