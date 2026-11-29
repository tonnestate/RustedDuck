//! Versioned graph rows with stable logical node identifiers.
//! Unchanged adjacency segments are shared across immutable versions.
//! Raw parallel weights are retained: editing a row must not normalize
//! already normalized probabilities. CSR execution remains a separate
//! derived snapshot and can reuse the bounded resolvent cache.
use super::{Edge,GraphError,WeightedGraph,MAX_NODES,MAX_EDGES,resolvent::FactorCache};
use std::collections::{BTreeMap,BTreeSet};
use std::sync::Arc;
use super::persistent_index::Index;

const MAX_EDIT_WORK:usize=64_000_000;
#[derive(Clone,Copy,Debug,PartialEq)]
pub enum GraphEdit{
    AddNode(i64),
    /// Remove the node and every incoming/outgoing raw edge.
    RemoveNode(i64),
    /// Add one parallel edge. Zero weight contributes no edge.
    AddEdge(Edge),
    /// Replace all parallel edges of this ordered pair by one weight.
    /// A zero weight removes the pair.
    SetEdge(Edge),
    /// Remove every parallel edge of this ordered pair.
    RemoveEdges{source:i64,target:i64},
}
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct GraphUpdateStats{
    pub shared_rows:usize,
    pub normalized_rows:usize,
    pub added_nodes:usize,
    pub removed_nodes:usize,
    pub raw_edges:usize,
    pub logical_edges:usize,
    /// Bounded edit work proxy; excludes derived CSR planning.
    pub edit_work:usize,
}
#[derive(Clone,Debug,Default)]
struct Row{
    raw:Vec<(i64,f64)>,
    normalized:Vec<(i64,f64)>,
}
impl Row{
    fn normalize(&mut self){
        self.raw.sort_unstable_by(|a,b|a.0.cmp(&b.0).then_with(||a.1.total_cmp(&b.1)));
        self.normalized.clear();
        if self.raw.is_empty(){return;}
        let scale=self.raw.iter().map(|e|e.1).fold(0.0f64,f64::max);
        let sum=self.raw.iter().map(|e|e.1/scale).sum::<f64>();
        let mut j=0;
        while j<self.raw.len(){
            let target=self.raw[j].0;
            let mut weight=0.0;
            while j<self.raw.len()&&self.raw[j].0==target{
                weight+=self.raw[j].1/scale;j+=1;
            }
            let p=weight/sum;
            if p>0.0{self.normalized.push((target,p));}
        }
    }
}
#[derive(Clone,Debug)]
pub struct DynamicGraph{
    rows:Index<Arc<Row>>,
    incoming:Index<Index<()>>,
    raw_edges:usize,
    logical_edges:usize,
    cache:FactorCache,
}
fn valid_weight(w:f64)->Result<(),GraphError>{
    if !w.is_finite()||w<0.0{return Err(GraphError::InvalidWeight);}
    Ok(())
}
fn charge(work:&mut usize,n:usize)->Result<(),GraphError>{
    *work=work.checked_add(n).ok_or(GraphError::WorkLimit)?;
    if *work>MAX_EDIT_WORK{return Err(GraphError::WorkLimit);}
    Ok(())
}
impl DynamicGraph{
    pub fn new(nodes:&[i64],edges:&[Edge])->Result<Self,GraphError>{
        if nodes.is_empty(){return Err(GraphError::EmptyGraph);}
        if nodes.len()>MAX_NODES||edges.len()>MAX_EDGES{return Err(GraphError::SizeLimit);}
        let mut rows=BTreeMap::<i64,Arc<Row>>::new();
        for &id in nodes{
            if rows.insert(id,Arc::new(Row::default())).is_some(){return Err(GraphError::DuplicateNode);}
        }
        let mut raw_edges=0;
        for e in edges{
            valid_weight(e.weight)?;
            if !rows.contains_key(&e.target){return Err(GraphError::UnknownNode);}
            let row=rows.get_mut(&e.source).ok_or(GraphError::UnknownNode)?;
            if e.weight>0.0{Arc::make_mut(row).raw.push((e.target,e.weight));raw_edges+=1;}
        }
        let mut reverse=BTreeMap::<i64,BTreeSet<i64>>::new();
        let mut logical_edges=0;
        for (&source,row) in rows.iter_mut(){
            let row=Arc::make_mut(row);row.normalize();
            logical_edges+=row.normalized.len();
            // Index raw positive support, including probabilities that
            // underflowed during normalization.
            for &(target,_) in &row.raw{reverse.entry(target).or_default().insert(source);}
        }
        let incoming=reverse.into_iter().map(|(target,sources)|{
            let sources=sources.into_iter().map(|source|(source,())).collect::<Vec<_>>();
            (target,Index::from_sorted(&sources))
        }).collect::<Vec<_>>();
        let rows=Index::from_sorted(&rows.into_iter().collect::<Vec<_>>());
        Ok(Self{rows,incoming:Index::from_sorted(&incoming),raw_edges,logical_edges,cache:FactorCache::default()})
    }
    pub fn node_count(&self)->usize{self.rows.len()}
    pub fn raw_edge_count(&self)->usize{self.raw_edges}
    pub fn logical_edge_count(&self)->usize{self.logical_edges}
    /// Unique source IDs with positive raw edge weight to target.
    pub fn incoming_sources(&self,target:i64)->Result<Vec<i64>,GraphError>{
        if !self.rows.contains(target){return Err(GraphError::UnknownNode);}
        Ok(self.incoming.get(target).map_or_else(Vec::new,|s|s.iter().map(|(id,_)|id).collect()))
    }
    fn index_cost(&self)->usize{1+8*(self.rows.depth()+self.incoming.depth()+1)}
    fn reverse_set(&mut self,source:i64,target:i64,present:bool,work:&mut usize)->Result<(),GraphError>{
        let mut set=self.incoming.get(target).cloned().unwrap_or_default();
        if set.contains(source)==present{return Ok(());}
        charge(work,self.index_cost()+8*(set.depth()+1))?;
        if present{set.insert(source,());}else{set.remove(source);}
        if set.is_empty(){self.incoming.remove(target);}else{self.incoming.insert(target,set);}
        Ok(())
    }
    fn raw_row(&self,id:i64)->Result<Arc<Row>,GraphError>{
        self.rows.get(id).cloned().ok_or(GraphError::UnknownNode)
    }
    /// Apply a batch in supplied order. Either return a new graph version
    /// or leave the original unchanged. Both directories path-copy AVL
    /// search paths. Deletion visits only incident raw adjacency rows.
    pub fn apply(&self,edits:&[GraphEdit])->Result<(Self,GraphUpdateStats),GraphError>{
        if edits.len()>MAX_EDGES{return Err(GraphError::SizeLimit);}
        let mut next=self.clone();
        let mut dirty=BTreeSet::new();
        let mut touched=BTreeSet::new();
        let mut work=0;
        for &edit in edits{
            charge(&mut work,next.index_cost())?;
            match edit{
                GraphEdit::AddNode(id)=>{
                    if next.rows.contains(id){return Err(GraphError::DuplicateNode);}
                    if next.rows.len()==MAX_NODES{return Err(GraphError::SizeLimit);}
                    next.rows.insert(id,Arc::new(Row::default()));
                    dirty.insert(id);touched.insert(id);
                }
                GraphEdit::RemoveNode(id)=>{
                    let removed=next.raw_row(id)?;
                    let incoming=next.incoming.get(id).cloned().unwrap_or_default();
                    charge(&mut work,removed.raw.len()+incoming.len())?;
                    // Remove outgoing support once per raw target.
                    // A dirty row need not be sorted yet.
                    let targets=removed.raw.iter().map(|e|e.0).collect::<BTreeSet<_>>();
                    for target in targets{next.reverse_set(id,target,false,&mut work)?;}
                    next.incoming.remove(id);
                    next.rows.remove(id);
                    next.raw_edges-=removed.raw.len();dirty.remove(&id);touched.insert(id);
                    for (source,_) in incoming.iter(){
                        if source==id{continue;} // self-loop already removed
                        let mut row=next.raw_row(source)?;
                        charge(&mut work,next.index_cost()+row.raw.len())?;
                        let edit=Arc::make_mut(&mut row);
                        let before=edit.raw.len();
                        edit.raw.retain(|e|e.0!=id);
                        next.raw_edges-=before-edit.raw.len();
                        next.rows.insert(source,row);
                        dirty.insert(source);touched.insert(source);
                    }
                }
                GraphEdit::AddEdge(e)=>{
                    valid_weight(e.weight)?;
                    if !next.rows.contains(e.target){return Err(GraphError::UnknownNode);}
                    let mut row=next.raw_row(e.source)?;
                    if e.weight>0.0{
                        if next.raw_edges==MAX_EDGES{return Err(GraphError::SizeLimit);}
                        charge(&mut work,1+row.raw.len())?;
                        next.reverse_set(e.source,e.target,true,&mut work)?;
                        Arc::make_mut(&mut row).raw.push((e.target,e.weight));
                        next.rows.insert(e.source,row);
                        next.raw_edges+=1;dirty.insert(e.source);touched.insert(e.source);
                    }
                }
                GraphEdit::SetEdge(e)=>{
                    valid_weight(e.weight)?;
                    if next.replace_pair(e.source,e.target,e.weight,&mut work)?{
                        dirty.insert(e.source);touched.insert(e.source);
                    }
                }
                GraphEdit::RemoveEdges{source,target}=>{
                    if next.replace_pair(source,target,0.0,&mut work)?{
                        dirty.insert(source);touched.insert(source);
                    }
                }
            }
        }
        if next.rows.is_empty(){return Err(GraphError::EmptyGraph);}
        for &id in &dirty{
            let mut row=next.raw_row(id)?;
            let len=row.raw.len();
            let log=usize::BITS-len.max(1).leading_zeros();
            charge(&mut work,next.index_cost()+len.saturating_mul(log as usize+2))?;
            Arc::make_mut(&mut row).normalize();
            next.rows.insert(id,row);
        }
        // Derive exact counters solely from touched logical IDs, even
        // for remove/reinsert batches. No full directory traversal.
        let mut stats=GraphUpdateStats{normalized_rows:dirty.len(),raw_edges:next.raw_edges,
            shared_rows:self.rows.len(),..GraphUpdateStats::default()};
        let mut logical=self.logical_edges;
        for id in touched{
            charge(&mut work,next.index_cost())?;
            let old=self.rows.get(id);let new=next.rows.get(id);
            if let Some(old)=old{logical-=old.normalized.len();}
            if let Some(new)=new{logical+=new.normalized.len();}
            match (old,new){
                (Some(a),Some(b)) if !Arc::ptr_eq(a,b)=>stats.shared_rows-=1,
                (None,Some(_))=>stats.added_nodes+=1,
                (Some(_),None)=>{stats.removed_nodes+=1;stats.shared_rows-=1;},
                _=>{}
            }
        }
        next.logical_edges=logical;stats.logical_edges=logical;stats.edit_work=work;
        Ok((next,stats))
    }
    fn replace_pair(&mut self,source:i64,target:i64,weight:f64,work:&mut usize)->Result<bool,GraphError>{
        if !self.rows.contains(target){return Err(GraphError::UnknownNode);}
        let mut row=self.raw_row(source)?;
        charge(work,1+row.raw.len())?;
        let count=row.raw.iter().filter(|e|e.0==target).count();
        if count==0&&weight==0.0{return Ok(false);}
        if count==1&&weight>0.0&&row.raw.iter().any(|e|e.0==target&&e.1.to_bits()==weight.to_bits()){return Ok(false);}
        let total=self.raw_edges-count+usize::from(weight>0.0);
        if total>MAX_EDGES{return Err(GraphError::SizeLimit);}
        self.reverse_set(source,target,weight>0.0,work)?;
        let edit=Arc::make_mut(&mut row);
        edit.raw.retain(|e|e.0!=target);
        if weight>0.0{edit.raw.push((target,weight));}
        self.rows.insert(source,row);
        self.raw_edges=total;
        Ok(true)
    }
    /// Compile existing normalized row segments into a queryable CSR
    /// snapshot. No raw edge sorting or normalization is repeated here.
    /// Global profile compression and basis discovery still run anew.
    pub fn snapshot(&self)->WeightedGraph{
        let nodes=self.rows.iter().map(|(id,_)|id).collect::<Vec<_>>();
        let index=nodes.iter().enumerate().map(|(i,&id)|(id,i)).collect::<BTreeMap<_,_>>();
        let mut offsets=Vec::with_capacity(nodes.len()+1);
        let mut targets=Vec::with_capacity(self.logical_edge_count());
        let mut probabilities=Vec::with_capacity(targets.capacity());
        offsets.push(0);
        for (_,row) in self.rows.iter(){
            for &(id,p) in &row.normalized{
                targets.push(index[&id]);probabilities.push(p);
            }
            offsets.push(targets.len());
        }
        WeightedGraph::from_normalized_csr(nodes,offsets,targets,probabilities,self.cache.clone())
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::graph::{Seed,PprOptions};
    fn e(source:i64,target:i64,weight:f64)->Edge{Edge{source,target,weight}}
    fn compare(a:&DynamicGraph,nodes:&[i64],edges:&[Edge]){
        let a=a.snapshot();let b=WeightedGraph::new(nodes,edges).unwrap();
        assert_eq!(a.edge_count(),b.edge_count());
        for &node in nodes{
            let seed=[Seed{node,weight:1.0}];
            let a=a.personalized_pagerank(&seed,PprOptions::default()).unwrap();
            let b=b.personalized_pagerank(&seed,PprOptions::default()).unwrap();
            for (a,b) in a.scores.iter().zip(&b.scores){
                assert_eq!(a.node,b.node);assert!((a.score-b.score).abs()<2e-10);
            }
        }
    }
    #[test]
    fn edits_share_rows_and_preserve_old_snapshot(){
        let old=DynamicGraph::new(&[1,2,3,4],&[e(1,2,2.0),e(1,2,3.0),e(1,3,1.0),e(2,1,1.0),e(4,3,2.0)]).unwrap();
        let (next,s)=old.apply(&[GraphEdit::SetEdge(e(1,2,4.0)),GraphEdit::AddEdge(e(1,3,2.0))]).unwrap();
        assert_eq!(s.normalized_rows,1);assert_eq!(s.shared_rows,3);
        assert_eq!(s.raw_edges,5);assert_eq!(s.logical_edges,4);
        compare(&next,&[1,2,3,4],&[e(1,2,4.0),e(1,3,1.0),e(1,3,2.0),e(2,1,1.0),e(4,3,2.0)]);
        compare(&old,&[1,2,3,4],&[e(1,2,2.0),e(1,2,3.0),e(1,3,1.0),e(2,1,1.0),e(4,3,2.0)]);
    }
    #[test]
    fn node_growth_removal_and_atomic_failure(){
        let old=DynamicGraph::new(&[10,20,30],&[e(10,20,1.0),e(20,30,1.0),e(30,20,1.0)]).unwrap();
        let (next,s)=old.apply(&[GraphEdit::AddNode(-5),GraphEdit::RemoveNode(20),GraphEdit::AddEdge(e(10,-5,1.0))]).unwrap();
        assert_eq!(s.added_nodes,1);assert_eq!(s.removed_nodes,1);assert_eq!(s.normalized_rows,3);
        assert_eq!(next.raw_edge_count(),1);compare(&next,&[-5,10,30],&[e(10,-5,1.0)]);
        assert!(old.apply(&[GraphEdit::RemoveNode(20),GraphEdit::AddEdge(e(10,20,1.0))]).is_err());
        assert_eq!(old.raw_edge_count(),3);assert_eq!(old.node_count(),3);
        assert!(old.apply(&[GraphEdit::SetEdge(e(10,20,f64::NAN))]).is_err());
    }
    #[test]
    fn reverse_index_handles_parallel_self_loops_and_underflow(){
        let old=DynamicGraph::new(&[1,2,3,4],&[e(1,2,1.0),e(1,2,2.0),e(2,2,3.0),
            e(3,2,f64::MIN_POSITIVE),e(3,4,f64::MAX),e(4,1,1.0)]).unwrap();
        assert_eq!(old.incoming_sources(2).unwrap(),vec![1,2,3]);
        let (next,s)=old.apply(&[GraphEdit::RemoveNode(2)]).unwrap();
        assert_eq!(s.normalized_rows,2);assert_eq!(s.shared_rows,1);
        assert_eq!(s.raw_edges,2);assert_eq!(s.logical_edges,2);
        assert_eq!(next.incoming_sources(4).unwrap(),vec![3]);
        assert_eq!(old.incoming_sources(2).unwrap(),vec![1,2,3]);
        compare(&next,&[1,3,4],&[e(3,4,f64::MAX),e(4,1,1.0)]);
    }
    #[test]
    fn sparse_edits_do_not_scan_node_directory(){
        let nodes=(0..100_000).collect::<Vec<i64>>();
        let old=DynamicGraph::new(&nodes,&[e(1,2,1.0),e(3,2,1.0)]).unwrap();
        let (next,s)=old.apply(&[GraphEdit::RemoveNode(2),GraphEdit::AddNode(2),GraphEdit::AddEdge(e(1,2,2.0))]).unwrap();
        assert_eq!(s.shared_rows,99_997);
        assert_eq!(s.added_nodes,0);assert_eq!(s.removed_nodes,0);
        assert_eq!(s.normalized_rows,3);assert_eq!(s.logical_edges,1);
        assert!(s.edit_work<10_000);
        assert_eq!(next.incoming_sources(2).unwrap(),vec![1]);
        assert_eq!(old.incoming_sources(2).unwrap(),vec![1,3]);
        assert_eq!(old.logical_edge_count(),2);
    }
    #[test]
    fn parallel_extreme_weights_and_noop_share_storage(){
        let old=DynamicGraph::new(&[1,2,3],&[e(1,2,f64::MAX),e(1,2,f64::MAX),e(1,3,f64::MAX)]).unwrap();
        let (next,s)=old.apply(&[GraphEdit::RemoveEdges{source:2,target:3},GraphEdit::AddEdge(e(1,3,0.0))]).unwrap();
        assert_eq!(s.shared_rows,3);assert_eq!(s.normalized_rows,0);
        compare(&next,&[1,2,3],&[e(1,2,f64::MAX),e(1,2,f64::MAX),e(1,3,f64::MAX)]);
        let (next,s)=next.apply(&[GraphEdit::RemoveEdges{source:1,target:2}]).unwrap();
        assert_eq!(s.raw_edges,1);compare(&next,&[1,2,3],&[e(1,3,f64::MAX)]);
    }
}
