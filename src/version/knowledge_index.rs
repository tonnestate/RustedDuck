//! Incremental index of declared knowledge dependencies.
//! The index is bound to an immutable local snapshot. It tracks impact,
//! not freshness or truth; full audit_knowledge remains authoritative.
use super::*;
use std::collections::VecDeque;
mod review;
pub use review::{ReviewIndex, ReviewLimits, ReviewAdvance, ReviewTransition, ReviewStats,
    ReviewCertificateLimits, ReviewCertificateError};

#[derive(Clone,Copy,Debug)]
pub struct ImpactLimits{
    pub max_objects:usize,
    pub max_records:usize,
    pub max_edges:usize,
    pub max_metadata_bytes:usize,
    pub max_changes:usize,
    pub max_affected:usize,
    pub max_traversed_edges:usize,
}
impl Default for ImpactLimits{
    fn default()->Self{
        Self{max_objects:1_000_000,max_records:1_000_000,max_edges:2_000_000,
            max_metadata_bytes:64*1024*1024,max_changes:1_000_000,
            max_affected:1_000_000,max_traversed_edges:4_000_000}
    }
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ImpactStats{
    pub changed_snapshot_keys:usize,
    pub decoded_records:usize,
    pub affected_keys:usize,
    pub traversed_edges:usize,
    pub skipped_snapshot_entries:usize,
}
#[derive(Debug)]
pub struct KnowledgeImpact{
    pub delta:KnowledgeDelta,
    pub stats:ImpactStats,
}
#[derive(Debug)]
pub enum ImpactError{
    Version(VersionError),
    Knowledge(KnowledgeError),
    Limit(&'static str),
    ForeignSnapshot,
}
impl From<VersionError> for ImpactError{fn from(e:VersionError)->Self{Self::Version(e)}}
impl From<KnowledgeError> for ImpactError{fn from(e:KnowledgeError)->Self{Self::Knowledge(e)}}
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<(),ImpactError>{
    let next=total.checked_add(n).ok_or(ImpactError::Limit(label))?;
    if next>max{return Err(ImpactError::Limit(label));}
    *total=next;Ok(())
}
#[derive(Debug)]
struct IndexedRecord{
    declaration:knowledge::Record,
    target:ObjectKey,
    inputs:Vec<ObjectKey>,
    bytes:usize,
}
fn record(key:&ObjectKey,bytes:&[u8])->Result<IndexedRecord,ImpactError>{
    let declaration=knowledge::decode(key,bytes)?;
    let (target,inputs)=match &declaration{
        knowledge::Record::Derivation(d)=>(d.target.key.clone(),d.premises.iter().map(|p|p.key.clone()).collect()),
        knowledge::Record::Refutation(r)=>(r.target.key.clone(),vec![r.evidence.key.clone()]),
    };
    Ok(IndexedRecord{declaration,target,inputs,bytes:bytes.len()})
}
type Children=BTreeMap<ObjectKey,usize>;
type Reverse=BTreeMap<ObjectKey,Children>;
/// The edge count is a multiplicity, since derivation and refutation
/// declarations can name the same source and target simultaneously.
#[derive(Debug)]
pub struct KnowledgeIndex{
    at:CommitId,
    snapshot:Arc<Snapshot>,
    records:BTreeMap<ObjectKey,IndexedRecord>,
    reverse:Reverse,
    metadata_bytes:usize,
    edges:usize,
    limits:ImpactLimits,
}
impl KnowledgeIndex{
    pub fn at(&self)->CommitId{self.at}
    pub fn record_count(&self)->usize{self.records.len()}
    pub fn edge_count(&self)->usize{self.edges}
    pub fn metadata_bytes(&self)->usize{self.metadata_bytes}
    pub fn direct_dependents(&self,key:&ObjectKey)->impl Iterator<Item=&ObjectKey>{
        self.reverse.get(key).into_iter().flat_map(|m|m.keys())
    }
    fn check_base(&self,store:&VersionStore)->Result<(),ImpactError>{
        if !Arc::ptr_eq(&self.snapshot,&store.get_commit(self.at)?.snapshot){
            return Err(ImpactError::ForeignSnapshot);
        }
        Ok(())
    }
    /// Advance across arbitrary historical snapshots of the same store.
    /// Decode changed metadata only. Stage sparse adjacency replacements
    /// and compute both old and new downstream closures before publication.
    /// On any error the entire index remains at its original revision.
    pub fn advance(&mut self,store:&VersionStore,after:CommitId)->Result<KnowledgeImpact,ImpactError>{
        self.advance_checked(store,after,|_,_,_,_,_|Ok(())).map(|(impact,())|impact)
    }
    // Stage both the adjacency and declaration edits before consulting
    // the incremental reviewer. A failed review cannot advance the index.
    fn advance_checked<T>(&mut self,store:&VersionStore,after:CommitId,
        check:impl FnOnce(&Self,&Snapshot,&Reverse,&BTreeMap<ObjectKey,Option<IndexedRecord>>,&mut KnowledgeImpact)
            ->Result<T,ImpactError>)->Result<(KnowledgeImpact,T),ImpactError>{
        self.check_base(store)?;
        let snapshot=Arc::clone(&store.get_commit(after)?.snapshot);
        let l=self.limits;
        if snapshot.len()>l.max_objects{return Err(ImpactError::Limit("snapshot objects"));}
        let (changes,sharing)=store.diff_with_stats(self.at,after)?;
        if changes.len()>l.max_changes{return Err(ImpactError::Limit("snapshot changes"));}
        let mut stats=ImpactStats{changed_snapshot_keys:changes.len(),
            skipped_snapshot_entries:sharing.skipped_entries,..ImpactStats::default()};
        let mut changed_objects=BTreeSet::new();
        let mut changed_metadata_targets=BTreeSet::new();
        let mut updates=BTreeMap::<ObjectKey,Option<IndexedRecord>>::new();
        let mut overlay=Reverse::new();
        let mut bytes=self.metadata_bytes;let mut edges=self.edges;let mut records=self.records.len();
        // Remove all old declarations before adding new ones, so bounds
        // apply to the final graph rather than an arbitrary edit order.
        for change in &changes{
            if !knowledge::is_metadata(&change.key){
                changed_objects.insert(change.key.clone());continue;
            }
            if let Some(old)=self.records.get(&change.key){
                changed_metadata_targets.insert(old.target.clone());
                records-=1;bytes-=old.bytes;edges-=old.inputs.len();
                for input in &old.inputs{
                    let children=overlay.entry(input.clone()).or_insert_with(||
                        self.reverse.get(input).cloned().unwrap_or_default());
                    let count=children.get_mut(&old.target).expect("indexed edge");
                    *count-=1;if *count==0{children.remove(&old.target);}
                }
            }
        }
        for change in changes{
            if !knowledge::is_metadata(&change.key){continue;}
            let next=match change.after{
                None=>None,
                Some(id)=>{
                    let payload=store.content(id).expect("snapshot content");
                    charge(&mut records,1,l.max_records,"metadata records")?;
                    charge(&mut bytes,payload.len(),l.max_metadata_bytes,"metadata bytes")?;
                    let next=record(&change.key,payload)?;
                    stats.decoded_records+=1;
                    charge(&mut edges,next.inputs.len(),l.max_edges,"dependency edges")?;
                    changed_metadata_targets.insert(next.target.clone());
                    for input in &next.inputs{
                        let children=overlay.entry(input.clone()).or_insert_with(||
                            self.reverse.get(input).cloned().unwrap_or_default());
                        *children.entry(next.target.clone()).or_default()+=1;
                    }
                    Some(next)
                }
            };
            updates.insert(change.key,next);
        }
        let seeds: BTreeSet<_>=changed_objects.union(&changed_metadata_targets).cloned().collect();
        let mut affected=closure(&self.reverse,None,&seeds,l,&mut stats.traversed_edges)?;
        let next=closure(&self.reverse,Some(&overlay),&seeds,l,&mut stats.traversed_edges)?;
        for key in next{
            if !affected.contains(&key)&&affected.len()>=l.max_affected{return Err(ImpactError::Limit("affected keys"));}
            affected.insert(key);
        }
        stats.affected_keys=affected.len();
        let mut impact=KnowledgeImpact{delta:KnowledgeDelta{changed_objects,changed_metadata_targets,affected},stats};
        let checked=check(self,&snapshot,&overlay,&updates,&mut impact)?;
        // No fallible logical checks after this boundary.
        for (key,next) in updates{
            match next{Some(r)=>{self.records.insert(key,r);},None=>{self.records.remove(&key);}}
        }
        for (key,children) in overlay{
            if children.is_empty(){self.reverse.remove(&key);}
            else{self.reverse.insert(key,children);}
        }
        self.at=after;self.snapshot=snapshot;self.metadata_bytes=bytes;self.edges=edges;
        Ok((impact,checked))
    }
}
fn closure(reverse:&Reverse,overlay:Option<&Reverse>,seeds:&BTreeSet<ObjectKey>,
    l:ImpactLimits,work:&mut usize)->Result<BTreeSet<ObjectKey>,ImpactError>{
    if seeds.len()>l.max_affected{return Err(ImpactError::Limit("affected keys"));}
    let mut seen=seeds.clone();let mut queue:VecDeque<_>=seeds.iter().cloned().collect();
    while let Some(key)=queue.pop_front(){
        let children=overlay.and_then(|m|m.get(&key)).or_else(||reverse.get(&key));
        if let Some(children)=children{
            charge(work,children.len(),l.max_traversed_edges,"traversed edges")?;
            for child in children.keys(){
                if seen.contains(child){continue;}
                if seen.len()>=l.max_affected{return Err(ImpactError::Limit("affected keys"));}
                seen.insert(child.clone());queue.push_back(child.clone());
            }
        }
    }
    Ok(seen)
}
impl VersionStore{
    pub fn knowledge_index(&self,at:CommitId,limits:ImpactLimits)->Result<KnowledgeIndex,ImpactError>{
        let snapshot=Arc::clone(&self.get_commit(at)?.snapshot);
        if snapshot.len()>limits.max_objects{return Err(ImpactError::Limit("snapshot objects"));}
        let mut index=KnowledgeIndex{at,snapshot,records:BTreeMap::new(),reverse:BTreeMap::new(),
            metadata_bytes:0,edges:0,limits};
        for (key,id) in index.snapshot.iter().filter(|(k,_)|knowledge::is_metadata(k)){
            if index.records.len()>=limits.max_records{return Err(ImpactError::Limit("metadata records"));}
            let bytes=self.content(*id).expect("snapshot content");
            charge(&mut index.metadata_bytes,bytes.len(),limits.max_metadata_bytes,"metadata bytes")?;
            let next=record(key,bytes)?;
            charge(&mut index.edges,next.inputs.len(),limits.max_edges,"dependency edges")?;
            for input in &next.inputs{
                *index.reverse.entry(input.clone()).or_default().entry(next.target.clone()).or_default()+=1;
            }
            index.records.insert(key.clone(),next);
        }
        Ok(index)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,s)}
    fn put(s:&str,value:&[u8])->Edit{Edit::Put(k(s),value.to_vec())}
    fn fixture()->(VersionStore,CommitId){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![put("a",b"a"),put("b",b"b"),put("c",b"c"),put("d",b"d")],"base").unwrap();
        let edges=vec![s.derivation_edit(a,&k("b"),&[k("a")]).unwrap(),
            s.derivation_edit(a,&k("c"),&[k("b")]).unwrap()];
        let b=s.commit("main",a,edges,"dependencies").unwrap();(s,b)
    }
    fn compare(s:&VersionStore,index:&mut KnowledgeIndex,after:CommitId)->ImpactStats{
        let full=s.knowledge_delta(index.at(),after,KnowledgeLimits::default()).unwrap();
        let result=index.advance(s,after).unwrap();
        assert_eq!(result.delta.changed_objects,full.changed_objects);
        assert_eq!(result.delta.changed_metadata_targets,full.changed_metadata_targets);
        assert_eq!(result.delta.affected,full.affected);
        result.stats
    }
    #[test]
    fn only_changed_declarations_are_decoded_and_old_edges_survive_impact(){
        let (mut s,b)=fixture();let mut index=s.knowledge_index(b,ImpactLimits::default()).unwrap();
        let c=s.commit("main",b,vec![put("a",b"changed")],"edit").unwrap();
        assert_eq!(compare(&s,&mut index,c).decoded_records,0);
        let d=s.commit("main",c,vec![Derivation::removal(&k("b"))],"remove edge").unwrap();
        assert_eq!(compare(&s,&mut index,d).decoded_records,0);
        assert_eq!(index.edge_count(),1);
        assert_eq!(index.direct_dependents(&k("a")).count(),0);
        assert_eq!(compare(&s,&mut index,b).decoded_records,1);
        assert_eq!(index.edge_count(),2);
    }
    #[test]
    fn parallel_edges_and_cycle_changes_match_full_audit(){
        let (mut s,b)=fixture();let mut index=s.knowledge_index(b,ImpactLimits::default()).unwrap();
        let edge=s.refutation_edit(b,&k("b"),&k("a")).unwrap();
        let c=s.commit("main",b,vec![edge],"refute").unwrap();
        compare(&s,&mut index,c);assert_eq!(index.edge_count(),3);
        let d=s.commit("main",c,vec![Derivation::removal(&k("b"))],"remove derivation").unwrap();
        compare(&s,&mut index,d);assert_eq!(index.direct_dependents(&k("a")).count(),1);
        let edge=s.derivation_edit(d,&k("a"),&[k("c")]).unwrap();
        let e=s.commit("main",d,vec![edge],"cycle").unwrap();compare(&s,&mut index,e);
        let f=s.commit("main",e,vec![put("a",b"a2")],"change").unwrap();compare(&s,&mut index,f);
    }
    #[test]
    fn rejected_advance_keeps_the_exact_original_index(){
        let (mut s,b)=fixture();let mut index=s.knowledge_index(b,ImpactLimits{max_affected:1,..ImpactLimits::default()}).unwrap();
        let c=s.commit("main",b,vec![put("a",b"changed")],"edit").unwrap();
        assert!(index.advance(&s,c).is_err());assert_eq!(index.at(),b);
        assert_eq!(index.edge_count(),2);
        let d=s.commit("main",c,vec![Edit::Put(knowledge::metadata_key(0,&k("b")),b"invalid".to_vec())],"bad").unwrap();
        assert!(index.advance(&s,d).is_err());assert_eq!(index.at(),b);
        let reopened=VersionStore::from_archive(&s.to_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert!(matches!(index.advance(&reopened,c),Err(ImpactError::ForeignSnapshot)));
    }
}
