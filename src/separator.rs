//! Exact single-coordinate feedback separator for scalar factor graphs.
//! Select by actual common support and bounded repeated work, certify
//! the residual graph is acyclic, then evaluate disjoint conditioned
//! branches using borrowed factors and sparse forest messages.
use crate::{forest,memo::Memo,Error,Factor,Key,Var};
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
    if factors.iter().any(|f|f.rows().is_empty()) {return Ok(Some(0));}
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
    let ids:BTreeMap<Var,usize>=occurrences.keys().enumerate()
        .map(|(i,&v)|(v,factors.len()+i)).collect();
    let mut edges=Vec::with_capacity(incidences);
    for (&v,incident) in &occurrences {
        for &(i,_) in incident {edges.push((i,ids[&v],v));}
    }
    // Candidates are ranked cheaply by the smallest participating
    // support, then descending incidence degree. High degree alone is
    // not a cost measure. Only a fixed number of certificates is tried.
    let mut candidates:Vec<_>=occurrences.iter().filter(|(_,v)|v.len()>1).collect();
    candidates.sort_by_key(|(v,incident)|(
        incident.iter().map(|(i,_)|factors[*i].rows().len()).min().unwrap_or(0),
        std::cmp::Reverse(incident.len()),**v));
    let mut remaining=MAX_ANALYSIS_ROWS;
    let mut best:Option<Candidate>=None;
    for (&v,incident) in candidates.into_iter().take(MAX_CANDIDATES) {
        let mut uf=UnionFind::new(factors.len()+ids.len());
        if !edges.iter().filter(|(_,_,x)|*x!=v).all(|&(i,j,_)|uf.connect(i,j)) {
            continue;
        }
        let scan=incident.iter().fold(0usize,|n,(i,_)|n.saturating_add(factors[*i].rows().len()));
        if scan>remaining {continue;}
        remaining-=scan;
        let mut ordered=incident.clone();
        ordered.sort_by_key(|(i,_)|factors[*i].rows().len());
        let (anchor,pos)=ordered[0];
        let mut common:BTreeSet<Key>=factors[anchor].rows().keys().map(|r|r[pos]).collect();
        for &(i,pos) in &ordered[1..] {
            let present:BTreeSet<Key>=factors[i].rows().keys().filter_map(|r|
                common.contains(&r[pos]).then_some(r[pos])).collect();
            common=present;
            if common.is_empty() {return Ok(Some(0));}
        }
        if common.is_empty() {return Ok(Some(0));}
        if common.len()>MAX_BRANCHES {continue;}
        // Incident rows are partitioned once among branches. Unchanged
        // factors can be borrowed, but their message computations repeat.
        let incident_cells=incident.iter().fold(0usize,|n,(i,_)|
            n.saturating_add(factors[*i].rows().len().saturating_mul(factors[*i].scope().len().max(1))));
        let unchanged=cells.saturating_sub(incident_cells);
        let work=incident_cells.saturating_mul(2)
            .saturating_add(unchanged.saturating_mul(common.len()))
            .saturating_add(incidences.saturating_mul(common.len()));
        if work>MAX_EXECUTION_CELLS {continue;}
        let score=(work,common.len(),v);
        if best.as_ref().map_or(true,|old|score<(old.work,old.keys.len(),old.variable)) {
            best=Some(Candidate{variable:v,incident:incident.clone(),keys:common,work});
        }
    }
    let Some(plan)=best else {return Ok(None);};

    // Partition each incident factor once by the selected separator.
    // Removing a fixed coordinate is injective inside a branch, so
    // weights do not need to be merged and no joined row is created.
    let mut partitions:BTreeMap<Key,Vec<Option<Factor<u128>>>>=plan.keys.iter().map(|&k|
        (k,(0..plan.incident.len()).map(|_|None).collect())).collect();
    let mut slots=vec![None;factors.len()];
    for (slot,&(i,pos)) in plan.incident.iter().enumerate() {
        slots[i]=Some(slot);
        let f=&factors[i];
        let mut scope=f.scope().to_vec();
        scope.remove(pos);
        let mut grouped=BTreeMap::<Key,BTreeMap<Vec<Key>,u128>>::new();
        for (row,&weight) in f.rows() {
            let k=row[pos];
            if !plan.keys.contains(&k) {continue;}
            let mut projected=Vec::with_capacity(row.len()-1);
            projected.extend_from_slice(&row[..pos]);
            projected.extend_from_slice(&row[pos+1..]);
            grouped.entry(k).or_default().insert(projected,weight);
        }
        for (key,rows) in grouped {
            partitions.get_mut(&key).expect("admitted key")[slot]=Some(Factor::new(scope.clone(),rows)?);
        }
    }

    // Every branch is independently certified by the forest executor.
    // Unchanged factors are borrowed; branches are consumed one by one.
    let mut total=0u128;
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
        let signature=memo.signature(&refs);
        let hit=signature.as_deref().and_then(|key|memo.lookup(key));
        let value=match hit {
            Some(value)=>value,
            None=>{
                let Some(value)=forest::count_refs(&refs)? else {return Ok(None);};
                memo.remember(signature,value);
                value
            }
        };
        total=total.checked_add(value).ok_or(Error::Overflow)?;
    }
    Ok(Some(total))
}
