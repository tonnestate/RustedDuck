//! Incremental freshness review over a downstream-closed affected region.
//! Incoming edges from outside that region retain their previous blocker
//! and cycle-residual status. Recompute the same conservative fixed points
//! as the full audit, including recovery when a cycle or refutation is removed.
use super::*;
mod certificate;
pub use certificate::{ReviewCertificateLimits, ReviewCertificateError};

#[derive(Clone,Copy,Debug)]
pub struct ReviewLimits{
    pub impact:ImpactLimits,
    /// Same global logical graph and distinct pinned-content byte limits
    /// as a complete audit. A separate counter bounds work per advance.
    pub knowledge:KnowledgeLimits,
    pub max_rechecked_edges:usize,
}
impl Default for ReviewLimits{
    fn default()->Self{
        Self{impact:ImpactLimits::default(),knowledge:KnowledgeLimits::default(),max_rechecked_edges:8_000_000}
    }
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ReviewStats{
    pub rechecked_keys:usize,
    pub reused_keys:usize,
    pub rechecked_edges:usize,
    pub revision_bytes:usize,
    pub closure_edges:usize,
    pub logical_revision_bytes:usize,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ReviewTransition{
    pub key:ObjectKey,
    pub before:Option<ReviewState>,
    pub after:Option<ReviewState>,
}
#[derive(Debug)]
pub struct ReviewAdvance{
    pub impact:KnowledgeImpact,
    pub stats:ReviewStats,
    pub transitions:Vec<ReviewTransition>,
}
#[derive(Debug)]
pub struct ReviewIndex{
    index:KnowledgeIndex,
    states:BTreeMap<ObjectKey,ReviewState>,
    issues:BTreeMap<ObjectKey,Vec<ReviewIssue>>,
    blocked:usize,
    pins_by_target:BTreeMap<ObjectKey,BTreeSet<ContentId>>,
    pin_counts:BTreeMap<ContentId,usize>,
    logical_revision_bytes:usize,
    limits:ReviewLimits,
}
fn issue_key(issue:&ReviewIssue)->&ObjectKey{
    match issue{
        ReviewIssue::TargetChanged(key)|ReviewIssue::CycleBlocked(key)=>key,
        ReviewIssue::PremiseChanged{target,..}|ReviewIssue::EvidenceChanged{target,..}|
        ReviewIssue::RefutationDeclared{target,..}=>target,
    }
}
fn blocked(state:ReviewState)->bool{
    !matches!(state,ReviewState::Current|ReviewState::Untracked)
}
fn mark(state:&mut ReviewState){
    if !blocked(*state){*state=ReviewState::NeedsReview;}
}
fn cycle(issues:Option<&Vec<ReviewIssue>>)->bool{
    issues.map_or(false,|v|v.iter().any(|i|matches!(i,ReviewIssue::CycleBlocked(_))))
}
fn children<'a>(index:&'a KnowledgeIndex,overlay:&'a Reverse,key:&ObjectKey)->Option<&'a Children>{
    overlay.get(key).or_else(||index.reverse.get(key))
}
fn declaration<'a>(index:&'a KnowledgeIndex,updates:&'a BTreeMap<ObjectKey,Option<IndexedRecord>>,
    mode:u8,key:&ObjectKey)->Option<&'a IndexedRecord>{
    let meta=knowledge::metadata_key(mode,key);
    match updates.get(&meta){Some(value)=>value.as_ref(),None=>index.records.get(&meta)}
}
struct Local{
    state:ReviewState,
    issues:Vec<ReviewIssue>,
    indegree:usize,
    outside_blocker:bool,
    pins:BTreeSet<ContentId>,
}
fn pin_matches(store:&VersionStore,snapshot:&Snapshot,r:&Revision,seen:&mut BTreeSet<ContentId>,
    pins:&mut BTreeSet<ContentId>,stats:&mut ReviewStats,l:ReviewLimits)->Result<bool,ImpactError>{
    let Some(id)=snapshot.get(&r.key).copied()else{return Ok(false);};
    pins.insert(id);
    if seen.insert(id){
        let size=store.content(id).expect("snapshot content").len();
        charge(&mut stats.revision_bytes,size,l.knowledge.max_hashed_payload_bytes,"review revision bytes")?;
    }
    Ok(store.content_digest(id)==Some(r.digest))
}
fn direct_review(store:&VersionStore,snapshot:&Snapshot,key:&ObjectKey,present:bool,
    d:Option<&IndexedRecord>,r:Option<&IndexedRecord>,seen:&mut BTreeSet<ContentId>,
    stats:&mut ReviewStats,l:ReviewLimits)->Result<Local,ImpactError>{
        let mut node=Local{state:if present{ReviewState::Untracked}else{ReviewState::Missing},
            issues:Vec::new(),indegree:0,outside_blocker:false,pins:BTreeSet::new()};
        if let Some(record)=d{
            let knowledge::Record::Derivation(d)=&record.declaration else{unreachable!()};
            if pin_matches(store,snapshot,&d.target,seen,&mut node.pins,stats,l)?{
                node.state=ReviewState::Current;
            }else{
                mark(&mut node.state);node.issues.push(ReviewIssue::TargetChanged(key.clone()));
            }
            for p in &d.premises{
                if !pin_matches(store,snapshot,p,seen,&mut node.pins,stats,l)?{
                    mark(&mut node.state);
                    node.issues.push(ReviewIssue::PremiseChanged{target:key.clone(),premise:p.key.clone()});
                }
            }
        }
        if let Some(record)=r{
            let knowledge::Record::Refutation(r)=&record.declaration else{unreachable!()};
            if !pin_matches(store,snapshot,&r.target,seen,&mut node.pins,stats,l)?{
                mark(&mut node.state);node.issues.push(ReviewIssue::TargetChanged(key.clone()));
            }else if !pin_matches(store,snapshot,&r.evidence,seen,&mut node.pins,stats,l)?{
                mark(&mut node.state);
                node.issues.push(ReviewIssue::EvidenceChanged{target:key.clone(),evidence:r.evidence.key.clone()});
            }else{
                node.state=ReviewState::DeclaredRefuted;
                node.issues.push(ReviewIssue::RefutationDeclared{target:key.clone(),evidence:r.evidence.key.clone()});
            }
        }
    Ok(node)
}

struct ReviewPatch{
    local:BTreeMap<ObjectKey,Local>,
    region:BTreeSet<ObjectKey>,
    blocked:usize,
    stats:ReviewStats,
    transitions:Vec<ReviewTransition>,
    pin_counts:BTreeMap<ContentId,usize>,
    logical_revision_bytes:usize,
}
fn prepare_review(store:&VersionStore,index:&KnowledgeIndex,snapshot:&Snapshot,overlay:&Reverse,
    updates:&BTreeMap<ObjectKey,Option<IndexedRecord>>,impact:&KnowledgeImpact,
    states:&BTreeMap<ObjectKey,ReviewState>,issues:&BTreeMap<ObjectKey,Vec<ReviewIssue>>,
    old_blocked:usize,pins_by_target:&BTreeMap<ObjectKey,BTreeSet<ContentId>>,
    pin_counts:&BTreeMap<ContentId,usize>,old_revision_bytes:usize,l:ReviewLimits)->Result<ReviewPatch,ImpactError>{
    // Changed declarations can create or remove a missing premise vertex
    // even when that vertex is upstream of the original impact closure.
    let mut seeds=impact.delta.affected.clone();
    for (key,next) in updates{
        for record in [index.records.get(key),next.as_ref()].into_iter().flatten(){
            for input in &record.inputs{
                if !seeds.contains(input)&&seeds.len()>=l.impact.max_affected{
                    return Err(ImpactError::Limit("review keys"));
                }
                seeds.insert(input.clone());
            }
        }
    }
    // Close over the new graph, including these extra vertices. There
    // can be no edge from the region to a vertex outside it afterwards.
    let mut work=impact.stats.traversed_edges;
    let region=closure(&index.reverse,Some(overlay),&seeds,l.impact,&mut work)?;
    let mut stats=ReviewStats{rechecked_keys:region.len(),closure_edges:work-impact.stats.traversed_edges,..ReviewStats::default()};
    let mut local=BTreeMap::<ObjectKey,Local>::new();let mut seen=BTreeSet::new();
    for key in &region{
        let d=declaration(index,updates,0,key);
        let r=declaration(index,updates,1,key);
        let present=snapshot.contains_key(key);
        if !present&&d.is_none()&&r.is_none()&&children(index,overlay,key).map_or(true,|c|c.is_empty()){
            // A deleted object with no remaining declarations/references
            // is not a Missing graph vertex: it disappears entirely.
            continue;
        }
        let mut node=direct_review(store,snapshot,key,present,d,r,&mut seen,&mut stats,l)?;
        for record in [d,r].into_iter().flatten(){
            for input in &record.inputs{
                charge(&mut stats.rechecked_edges,1,l.max_rechecked_edges,"review edges")?;
                if region.contains(input){
                    node.indegree+=1;
                }else{
                    // A boundary predecessor cannot have changed: all
                    // changed keys and changed declaration targets seeded
                    // the downstream closure, as did new premise vertices.
                    let state=states.get(input).copied().ok_or(ImpactError::ForeignSnapshot)?;
                    if blocked(state){node.outside_blocker=true;}
                    if cycle(issues.get(input)){node.indegree+=1;}
                }
            }
        }
        local.insert(key.clone(),node);
    }
    // Kahn elimination with outside residual edges held fixed. This
    // reproduces cycle descendants, including those outside a true SCC.
    let mut queue:VecDeque<_>=local.iter().filter(|(_,n)|n.indegree==0).map(|(k,_)|k.clone()).collect();
    while let Some(key)=queue.pop_front(){
        if let Some(c)=children(index,overlay,&key){
            for (child,count) in c{
                charge(&mut stats.rechecked_edges,*count,l.max_rechecked_edges,"review edges")?;
                let node=local.get_mut(child).ok_or(ImpactError::ForeignSnapshot)?;
                node.indegree=node.indegree.checked_sub(*count).ok_or(ImpactError::ForeignSnapshot)?;
                if node.indegree==0{queue.push_back(child.clone());}
            }
        }
    }
    for (key,node) in &mut local{
        if node.indegree!=0{
            mark(&mut node.state);node.issues.push(ReviewIssue::CycleBlocked(key.clone()));
        }
        if node.outside_blocker{mark(&mut node.state);}
    }
    // Least fixed point of blocker propagation on the new region.
    let mut visited:BTreeSet<_>=local.iter().filter(|(_,n)|blocked(n.state)).map(|(k,_)|k.clone()).collect();
    let mut queue:VecDeque<_>=visited.iter().cloned().collect();
    while let Some(key)=queue.pop_front(){
        if let Some(c)=children(index,overlay,&key){
            for child in c.keys(){
                charge(&mut stats.rechecked_edges,1,l.max_rechecked_edges,"review edges")?;
                let node=local.get_mut(child).ok_or(ImpactError::ForeignSnapshot)?;
                mark(&mut node.state);
                if visited.insert(child.clone()){queue.push_back(child.clone());}
            }
        }
    }
    let old_count=region.iter().filter(|key|states.contains_key(*key)).count();
    stats.reused_keys=states.len()-old_count;
    if local.len()>l.knowledge.max_objects.saturating_sub(stats.reused_keys){
        return Err(ImpactError::Limit("review vertices"));
    }
    let removed_blockers=region.iter().filter(|key|states.get(*key).copied().map_or(false,blocked)).count();
    let blocked_count=old_blocked-removed_blockers+local.values().filter(|node|blocked(node.state)).count();
    let transitions=region.iter().filter_map(|key|{
        let before=states.get(key).copied();
        let after=local.get(key).map(|node|node.state);
        (before!=after).then(||ReviewTransition{key:key.clone(),before,after})
    }).collect();
    // Remove all previous references in the region before installing
    // replacements. Charge each distinct present ContentId only once,
    // just as full audit_knowledge does, including its refutation branch.
    let mut counts=BTreeMap::<ContentId,usize>::new();
    let mut revision_bytes=old_revision_bytes;
    for key in &region{
        if let Some(pins)=pins_by_target.get(key){
            for id in pins{
                let count=counts.entry(*id).or_insert_with(||*pin_counts.get(id).expect("indexed pin"));
                *count-=1;
                if *count==0{revision_bytes-=store.content(*id).expect("historical content").len();}
            }
        }
    }
    for node in local.values(){
        for id in &node.pins{
            let count=counts.entry(*id).or_insert_with(||pin_counts.get(id).copied().unwrap_or(0));
            if *count==0{
                charge(&mut revision_bytes,store.content(*id).expect("snapshot content").len(),
                    l.knowledge.max_hashed_payload_bytes,"global review revision bytes")?;
            }
            *count+=1;
        }
    }
    stats.logical_revision_bytes=revision_bytes;
    Ok(ReviewPatch{local,region,blocked:blocked_count,stats,transitions,
        pin_counts:counts,logical_revision_bytes:revision_bytes})
}
impl ReviewIndex{
    pub fn at(&self)->CommitId{self.index.at()}
    pub fn states(&self)->&BTreeMap<ObjectKey,ReviewState>{&self.states}
    pub fn state(&self,key:&ObjectKey)->Option<ReviewState>{self.states.get(key).copied()}
    pub fn issues(&self,key:&ObjectKey)->&[ReviewIssue]{self.issues.get(key).map_or(&[],Vec::as_slice)}
    pub fn all_issues(&self)->impl Iterator<Item=&ReviewIssue>{self.issues.values().flatten()}
    pub fn is_clear(&self)->bool{self.blocked==0}
    pub fn blocker_count(&self)->usize{self.blocked}
    pub fn limits(&self)->ReviewLimits{self.limits}
    pub fn logical_revision_bytes(&self)->usize{self.logical_revision_bytes}
    /// The view is valid only for the exact immutable local snapshot.
    pub(in crate::version) fn check_at(&self,store:&VersionStore,at:CommitId)->Result<(),ImpactError>{
        if at!=self.at(){return Err(ImpactError::ForeignSnapshot);}
        self.index.check_base(store)
    }
    pub fn advance(&mut self,store:&VersionStore,after:CommitId)->Result<ReviewAdvance,ImpactError>{
        let states=&self.states;let issues=&self.issues;let blocked=self.blocked;let limits=self.limits;
        let pins=&self.pins_by_target;let counts=&self.pin_counts;let logical=self.logical_revision_bytes;
        let (impact,patch)=self.index.advance_checked(store,after,|index,snapshot,overlay,updates,impact|
            prepare_review(store,index,snapshot,overlay,updates,impact,states,issues,blocked,pins,counts,logical,limits))?;
        for key in &patch.region{self.states.remove(key);self.issues.remove(key);self.pins_by_target.remove(key);}
        for (key,node) in patch.local{
            self.states.insert(key.clone(),node.state);
            if !node.pins.is_empty(){self.pins_by_target.insert(key.clone(),node.pins);}
            if !node.issues.is_empty(){self.issues.insert(key,node.issues);}
        }
        for (id,count) in patch.pin_counts{
            if count==0{self.pin_counts.remove(&id);}else{self.pin_counts.insert(id,count);}
        }
        self.logical_revision_bytes=patch.logical_revision_bytes;
        self.blocked=patch.blocked;
        Ok(ReviewAdvance{impact,stats:patch.stats,transitions:patch.transitions})
    }
}
impl VersionStore{
    pub fn review_index(&self,at:CommitId,mut limits:ReviewLimits)->Result<ReviewIndex,ImpactError>{
        let k=limits.knowledge;
        limits.impact.max_objects=limits.impact.max_objects.min(k.max_objects);
        limits.impact.max_edges=limits.impact.max_edges.min(k.max_edges);
        limits.impact.max_metadata_bytes=limits.impact.max_metadata_bytes.min(k.max_metadata_bytes);
        let audit=self.audit_knowledge(at,k)?;
        let index=self.knowledge_index(at,limits.impact)?;
        let blocked=audit.states.values().filter(|s|blocked(**s)).count();
        let mut issues=BTreeMap::<ObjectKey,Vec<ReviewIssue>>::new();
        for issue in audit.issues{issues.entry(issue_key(&issue).clone()).or_default().push(issue);}
        let mut pins_by_target=BTreeMap::<ObjectKey,BTreeSet<ContentId>>::new();
        let snapshot=&index.snapshot;
        for record in index.records.values(){
            let pins=pins_by_target.entry(record.target.clone()).or_default();
            match &record.declaration{
                knowledge::Record::Derivation(d)=>{
                    if let Some(id)=snapshot.get(&d.target.key){pins.insert(*id);}
                    for p in &d.premises{if let Some(id)=snapshot.get(&p.key){pins.insert(*id);}}
                }
                knowledge::Record::Refutation(r)=>{
                    if let Some(id)=snapshot.get(&r.target.key){
                        pins.insert(*id);
                        // Full audit tests evidence only when the target pin matches.
                        if self.content_digest(*id)==Some(r.target.digest){
                            if let Some(evidence)=snapshot.get(&r.evidence.key){pins.insert(*evidence);}
                        }
                    }
                }
            }
        }
        pins_by_target.retain(|_,pins|!pins.is_empty());
        let mut pin_counts=BTreeMap::<ContentId,usize>::new();let mut logical_revision_bytes=0;
        for pins in pins_by_target.values(){
            for id in pins{
                let count=pin_counts.entry(*id).or_default();
                if *count==0{
                    charge(&mut logical_revision_bytes,self.content(*id).expect("snapshot content").len(),
                        k.max_hashed_payload_bytes,"global review revision bytes")?;
                }
                *count+=1;
            }
        }
        Ok(ReviewIndex{index,states:audit.states,issues,blocked,pins_by_target,pin_counts,logical_revision_bytes,limits})
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,s)}
    fn put(s:&str,v:&[u8])->Edit{Edit::Put(k(s),v.to_vec())}
    fn check(s:&VersionStore,index:&ReviewIndex){
        let full=s.audit_knowledge(index.at(),KnowledgeLimits::default()).unwrap();
        assert_eq!(index.states(),&full.states);
        assert_eq!(index.is_clear(),full.is_clear());
        let mut expected:Vec<_>=full.issues.iter().map(|i|format!("{i:?}")).collect();
        let mut actual:Vec<_>=index.all_issues().map(|i|format!("{i:?}")).collect();
        expected.sort();actual.sort();assert_eq!(actual,expected);
    }
    #[test]
    fn cycle_boundary_and_recovery_match_full_review(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![put("a",b"a"),put("b",b"b"),put("c",b"c"),put("d",b"d"),put("other",b"other")],"base").unwrap();
        let edges=vec![s.derivation_edit(a,&k("a"),&[k("b")]).unwrap(),
            s.derivation_edit(a,&k("b"),&[k("a")]).unwrap(),
            s.derivation_edit(a,&k("c"),&[k("a")]).unwrap()];
        let b=s.commit("main",a,edges,"cycle").unwrap();
        let mut index=s.review_index(b,ReviewLimits::default()).unwrap();check(&s,&index);
        let edge=s.derivation_edit(b,&k("d"),&[k("c")]).unwrap();
        let c=s.commit("main",b,vec![edge],"downstream").unwrap();
        index.advance(&s,c).unwrap();check(&s,&index);
        let d=s.commit("main",c,vec![put("d",b"changed")],"change downstream only").unwrap();
        let stats=index.advance(&s,d).unwrap().stats;check(&s,&index);
        assert_eq!(stats.rechecked_keys,1);assert!(stats.reused_keys>=4);
        assert!(cycle(index.issues.get(&k("d"))));
        let e=s.commit("main",d,vec![Derivation::removal(&k("a"))],"break cycle").unwrap();
        index.advance(&s,e).unwrap();check(&s,&index);
        assert!(!cycle(index.issues.get(&k("d"))));
        index.advance(&s,b).unwrap();check(&s,&index);
    }
    #[test]
    fn missing_vertices_parallel_edges_and_refutation_recovery(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![put("x",b"x"),put("y",b"y")],"base").unwrap();
        let edge=s.derivation_edit(a,&k("y"),&[k("x")]).unwrap();
        let refute=s.refutation_edit(a,&k("y"),&k("x")).unwrap();
        let b=s.commit("main",a,vec![edge,refute],"two edges").unwrap();
        let mut index=s.review_index(b,ReviewLimits::default()).unwrap();
        let c=s.commit("main",b,vec![Edit::Remove(k("x"))],"missing").unwrap();
        index.advance(&s,c).unwrap();check(&s,&index);
        assert_eq!(index.state(&k("x")),Some(ReviewState::Missing));
        let d=s.commit("main",c,vec![Derivation::removal(&k("y"))],"remove one edge").unwrap();
        index.advance(&s,d).unwrap();check(&s,&index);
        let e=s.commit("main",d,vec![Refutation::removal(&k("y"))],"remove last edge").unwrap();
        index.advance(&s,e).unwrap();check(&s,&index);
        assert_eq!(index.state(&k("x")),None);assert!(index.is_clear());
        index.advance(&s,b).unwrap();check(&s,&index);
    }
    #[test]
    fn mixed_revision_edits_match_full_audit_across_history(){
        let mut s=VersionStore::new();let mut head=s.genesis();
        let mut index=s.review_index(head,ReviewLimits::default()).unwrap();
        let mut seed=17u64;
        for i in 0..240usize{
            seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let name=format!("v{}",(seed>>32)%8);
            let other=format!("v{}",(seed>>40)%8);
            let key=k(&name);let p=k(&other);
            let revision=|key:&ObjectKey|{
                Revision::from_payload(key.clone(),s.get(head,key).unwrap().unwrap_or(b"missing")).unwrap()
            };
            let edits=match i%7{
                0|1=>vec![Edit::Put(key,seed.to_le_bytes().to_vec())],
                2 if s.get(head,&key).unwrap().is_some()=>vec![Edit::Remove(key)],
                3=>vec![Derivation{target:revision(&key),premises:vec![revision(&p)]}.into_edit().unwrap()],
                4 if key!=p=>vec![Refutation{target:revision(&key),evidence:revision(&p)}.into_edit().unwrap()],
                5 if s.get(head,&knowledge::metadata_key(0,&key)).unwrap().is_some()=>vec![Derivation::removal(&key)],
                6 if s.get(head,&knowledge::metadata_key(1,&key)).unwrap().is_some()=>vec![Refutation::removal(&key)],
                _=>Vec::new(),
            };
            head=s.commit("main",head,edits,"mixed edits").unwrap();
            index.advance(&s,head).unwrap();check(&s,&index);
            if i%19==0{
                index.advance(&s,s.genesis()).unwrap();check(&s,&index);
                index.advance(&s,head).unwrap();check(&s,&index);
            }
        }
    }

    #[test]
    fn global_distinct_revision_budget_survives_incremental_reuse(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![put("a",b"aa"),put("b",b"bb"),put("c",b"cc"),put("d",b"dd")],"base").unwrap();
        let edges=vec![s.derivation_edit(a,&k("b"),&[k("a")]).unwrap(),
            s.derivation_edit(a,&k("d"),&[k("c")]).unwrap()];
        let b=s.commit("main",a,edges,"edges").unwrap();
        let knowledge=KnowledgeLimits{max_hashed_payload_bytes:8,..KnowledgeLimits::default()};
        let mut index=s.review_index(b,ReviewLimits{knowledge,..ReviewLimits::default()}).unwrap();
        assert_eq!(index.logical_revision_bytes(),8);
        let c=s.commit("main",b,vec![put("a",b"aaaa")],"expand one region").unwrap();
        assert!(s.audit_knowledge(c,knowledge).is_err());
        assert!(index.advance(&s,c).is_err());
        assert_eq!(index.at(),b);assert_eq!(index.logical_revision_bytes(),8);
        let d=s.commit("main",c,vec![put("a",b"cc")],"share another region's payload").unwrap();
        let delta=index.advance(&s,d).unwrap();check(&s,&index);
        assert_eq!(delta.stats.logical_revision_bytes,6);
        assert!(s.audit_knowledge(d,KnowledgeLimits{max_hashed_payload_bytes:6,..knowledge}).is_ok());
    }
    #[test]
    fn advance_failure_does_not_change_review_or_dependency_index(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![put("x",b"x"),put("y",b"y")],"base").unwrap();
        let edge=s.derivation_edit(a,&k("y"),&[k("x")]).unwrap();
        let b=s.commit("main",a,vec![edge],"derive").unwrap();
        let mut index=s.review_index(b,ReviewLimits{max_rechecked_edges:0,..ReviewLimits::default()}).unwrap();
        let c=s.commit("main",b,vec![put("x",b"x2")],"change").unwrap();
        assert!(index.advance(&s,c).is_err());assert_eq!(index.at(),b);check(&s,&index);
        assert!(index.advance(&s,b).unwrap().transitions.is_empty());
    }
}
