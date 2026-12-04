//! Deterministic budgeted context selection. Every admitted root brings its
//! complete upstream closure. Optional roots are considered by descending
//! explicit priority, with canonical key ties. No relevance or tokenization
//! inference; costs are exact payload bytes and conservative metadata bytes.
use super::*;

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ContextCandidate{
    pub key:ObjectKey,
    pub priority:u64,
}
#[derive(Clone,Copy,Debug)]
pub struct ContextPlanLimits{
    pub context:ContextLimits,
    pub max_candidates:usize,
    pub max_work_objects:usize,
    pub max_work_edges:usize,
    pub max_work_bytes:usize,
}
impl Default for ContextPlanLimits{
    fn default()->Self{
        Self{context:ContextLimits::default(),max_candidates:1024,
            max_work_objects:65536,max_work_edges:524288,max_work_bytes:256*1024*1024}
    }
}
#[derive(Debug)]
pub enum ContextPlanError{
    Context(ContextError),
    Invalid(&'static str),
    WorkLimit(&'static str),
}
impl From<ContextError> for ContextPlanError{fn from(e:ContextError)->Self{Self::Context(e)}}
impl From<KnowledgeError> for ContextPlanError{fn from(e:KnowledgeError)->Self{Self::Context(e.into())}}
impl From<VersionError> for ContextPlanError{fn from(e:VersionError)->Self{Self::Context(e.into())}}
type Result<T>=std::result::Result<T,ContextPlanError>;

#[derive(Clone,Debug,Eq,PartialEq)]
pub enum ContextOmission{
    Budget(&'static str),
    Review{key:ObjectKey,state:ReviewState},
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ContextDecision{
    pub key:ObjectKey,
    pub priority:u64,
    pub marginal_objects:usize,
    pub marginal_logical_bytes:usize,
    pub marginal_transfer_bytes:usize,
    pub omission:Option<ContextOmission>,
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ContextPlanStats{
    pub work_objects:usize,
    pub work_edges:usize,
    pub work_bytes:usize,
    /// Sum over admitted keys, including aliases of identical content.
    pub expanded_payload_bytes:usize,
    pub distinct_payload_bytes:usize,
    pub inventory_saved_bytes:usize,
    pub alias_saved_bytes:usize,
    pub metadata_and_key_bytes:usize,
}
#[derive(Debug)]
pub struct ContextPlan{
    pub package:ContextPackage,
    pub decisions:Vec<ContextDecision>,
    pub stats:ContextPlanStats,
}
#[derive(Default)]
struct Cost{
    keys:usize,edges:usize,logical:usize,transfer:usize,expanded:usize,
}
#[derive(Default)]
struct Selection{
    entries:BTreeMap<ObjectKey,ContextEntry>,
    ids:BTreeMap<VersionDigest,ContentId>,
    payloads:BTreeMap<VersionDigest,Arc<[u8]>>,
    cost:Cost,
}
fn work(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<()>{
    let next=total.checked_add(n).ok_or(ContextPlanError::WorkLimit(label))?;
    if next>max{return Err(ContextPlanError::WorkLimit(label));}
    *total=next;Ok(())
}
fn marginal(total:&mut usize,base:usize,n:usize,max:usize,label:&'static str)->Result<()>{
    charge(total,n,max.saturating_sub(base),label)?;Ok(())
}
struct Planner<'a>{
    store:&'a VersionStore,
    snapshot:&'a Snapshot,
    states:&'a BTreeMap<ObjectKey,ReviewState>,
    known:&'a BTreeSet<VersionDigest>,
    policy:ContextPolicy,
    limits:ContextPlanLimits,
    stats:ContextPlanStats,
    selected:Selection,
}
impl Planner<'_>{
    fn enqueue(&self,key:&ObjectKey,stage:&mut Selection,seen:&mut BTreeSet<ObjectKey>,
        queue:&mut VecDeque<ObjectKey>)->Result<()>{
        if self.selected.entries.contains_key(key)||seen.contains(key){return Ok(());}
        knowledge::check_key(key)?;
        let c=self.limits.context;
        if seen.len()>=c.max_objects.saturating_sub(self.selected.entries.len()){
            return Err(ContextError::Limit("context objects").into());
        }
        marginal(&mut stage.cost.keys,self.selected.cost.keys,key.name.len(),c.max_key_bytes,"context key bytes")?;
        seen.insert(key.clone());queue.push_back(key.clone());Ok(())
    }

    /// Build a sparse candidate overlay. Only missing vertices are
    /// visited; already admitted closures cannot have missing premises.
    /// On rejection all staged entries disappear, but work stays charged.
    fn stage(&mut self,root:&ObjectKey)->Result<Selection>{
        let c=self.limits.context;let mut next=Selection::default();
        let mut seen=BTreeSet::new();let mut queue=VecDeque::new();
        self.enqueue(root,&mut next,&mut seen,&mut queue)?;
        while let Some(key)=queue.pop_front(){
            work(&mut self.stats.work_objects,1,self.limits.max_work_objects,"plan objects")?;
            work(&mut self.stats.work_bytes,key.name.len(),self.limits.max_work_bytes,"plan bytes")?;
            let state=self.states.get(&key).copied().unwrap_or(ReviewState::Missing);
            if self.policy==ContextPolicy::CurrentOnly&&!matches!(state,ReviewState::Current|ReviewState::Untracked){
                return Err(ContextError::ReviewRequired(key,state).into());
            }
            let digest=if let Some(&id)=self.snapshot.get(&key){
                let bytes=&self.store.content[id.0];
                work(&mut self.stats.work_bytes,bytes.len(),self.limits.max_work_bytes,"plan bytes")?;
                charge(&mut next.cost.expanded,bytes.len(),usize::MAX,"expanded payload bytes")?;
                let d=self.store.content_digest(id).expect("snapshot content");
                if let Some(old)=self.selected.ids.get(&d).or_else(||next.ids.get(&d)){
                    if *old!=id{return Err(ContextError::HashCollision(d).into());}
                }else{
                    marginal(&mut next.cost.logical,self.selected.cost.logical,bytes.len(),c.max_logical_payload_bytes,"logical payload bytes")?;
                    if !self.known.contains(&d){
                        marginal(&mut next.cost.transfer,self.selected.cost.transfer,bytes.len(),c.max_transfer_bytes,"transfer bytes")?;
                        next.payloads.insert(d,Arc::clone(bytes));
                    }
                    next.ids.insert(d,id);
                }
                Some(d)
            }else{None};
            let mut derivation=None;let mut refutation=None;
            for mode in [0,1]{
                let mkey=knowledge::metadata_key(mode,&key);
                let Some(&id)=self.snapshot.get(&mkey)else{continue;};
                let bytes=self.store.content(id).expect("snapshot content");
                work(&mut self.stats.work_bytes,bytes.len(),self.limits.max_work_bytes,"plan bytes")?;
                marginal(&mut next.cost.keys,self.selected.cost.keys,bytes.len(),c.max_key_bytes,"context key bytes")?;
                match knowledge::decode(&mkey,bytes)?{
                    Record::Derivation(d)=>{
                        work(&mut self.stats.work_edges,d.premises.len(),self.limits.max_work_edges,"plan edges")?;
                        marginal(&mut next.cost.edges,self.selected.cost.edges,d.premises.len(),c.max_edges,"context edges")?;
                        for premise in &d.premises{self.enqueue(&premise.key,&mut next,&mut seen,&mut queue)?;}
                        derivation=Some(d);
                    }
                    Record::Refutation(r)=>{
                        work(&mut self.stats.work_edges,1,self.limits.max_work_edges,"plan edges")?;
                        marginal(&mut next.cost.edges,self.selected.cost.edges,1,c.max_edges,"context edges")?;
                        self.enqueue(&r.evidence.key,&mut next,&mut seen,&mut queue)?;
                        refutation=Some(r);
                    }
                }
            }
            next.entries.insert(key,ContextEntry{state,digest,derivation,refutation});
        }
        Ok(next)
    }
    fn admit(&mut self,next:Selection)->Result<()>{
        charge(&mut self.selected.cost.expanded,next.cost.expanded,usize::MAX,"expanded payload bytes")?;
        self.selected.cost.keys+=next.cost.keys;self.selected.cost.edges+=next.cost.edges;
        self.selected.cost.logical+=next.cost.logical;self.selected.cost.transfer+=next.cost.transfer;
        self.selected.entries.extend(next.entries);self.selected.ids.extend(next.ids);
        self.selected.payloads.extend(next.payloads);Ok(())
    }
}
impl VersionStore{
    /// Required roots are admitted in canonical order or the entire plan
    /// fails. Optional roots are greedily admitted by priority, charging
    /// the exact marginal union cost. This is not a knapsack optimum.
    pub fn plan_context(&self,at:CommitId,required:&[ObjectKey],optional:&[ContextCandidate],
        known:&BTreeSet<VersionDigest>,policy:ContextPolicy,limits:ContextPlanLimits)->Result<ContextPlan>{
        let audit=self.audit_knowledge(at,limits.context.knowledge)?;
        self.plan_context_states(at,required,optional,known,policy,limits,&audit.states)
    }
    /// Reuse an already validated freshness index, never just a digest.
    pub fn plan_context_indexed(&self,at:CommitId,required:&[ObjectKey],optional:&[ContextCandidate],
        known:&BTreeSet<VersionDigest>,policy:ContextPolicy,limits:ContextPlanLimits,index:&ReviewIndex)->Result<ContextPlan>{
        index.check_at(self,at).map_err(|_|ContextPlanError::Invalid("review snapshot mismatch"))?;
        let cap=index.limits().knowledge;let l=limits.context.knowledge;
        if cap.max_objects>l.max_objects||cap.max_edges>l.max_edges||
            cap.max_metadata_bytes>l.max_metadata_bytes||cap.max_hashed_payload_bytes>l.max_hashed_payload_bytes{
            return Err(ContextPlanError::Invalid("review limits exceed context limits"));
        }
        self.plan_context_states(at,required,optional,known,policy,limits,index.states())
    }
    fn plan_context_states(&self,at:CommitId,required:&[ObjectKey],optional:&[ContextCandidate],
        known:&BTreeSet<VersionDigest>,policy:ContextPolicy,limits:ContextPlanLimits,
        states:&BTreeMap<ObjectKey,ReviewState>)->Result<ContextPlan>{
        let c=limits.context;
        if required.len()>c.max_objects||optional.len()>limits.max_candidates||known.len()>c.max_inventory{
            return Err(ContextError::Limit("plan roots or inventory").into());
        }
        let mut roots=BTreeSet::new();let mut candidates=BTreeSet::new();
        for key in required{
            knowledge::check_key(key)?;
            if !roots.insert(key.clone()){return Err(ContextPlanError::Invalid("duplicate required root"));}
        }
        for item in optional{
            knowledge::check_key(&item.key)?;
            if roots.contains(&item.key)||!candidates.insert(&item.key){
                return Err(ContextPlanError::Invalid("duplicate optional root"));
            }
        }
        let mut ordered:Vec<_>=optional.iter().collect();
        ordered.sort_unstable_by(|a,b|b.priority.cmp(&a.priority).then_with(||a.key.cmp(&b.key)));
        let mut p=Planner{store:self,snapshot:self.get_commit(at)?.snapshot(),states,known,policy,limits,
            stats:ContextPlanStats::default(),selected:Selection::default()};
        for root in &roots{let next=p.stage(root)?;p.admit(next)?;}
        let mut decisions=Vec::with_capacity(ordered.len());
        for item in ordered{
            let mut d=ContextDecision{key:item.key.clone(),priority:item.priority,
                marginal_objects:0,marginal_logical_bytes:0,marginal_transfer_bytes:0,omission:None};
            match p.stage(&item.key){
                Ok(next)=>{
                    d.marginal_objects=next.entries.len();d.marginal_logical_bytes=next.cost.logical;
                    d.marginal_transfer_bytes=next.cost.transfer;
                    p.admit(next)?;roots.insert(item.key.clone());
                }
                Err(ContextPlanError::Context(ContextError::Limit(label)))=>d.omission=Some(ContextOmission::Budget(label)),
                Err(ContextPlanError::Context(ContextError::ReviewRequired(key,state)))=>
                    d.omission=Some(ContextOmission::Review{key,state}),
                Err(e)=>return Err(e),
            }
            decisions.push(d);
        }
        let cost=p.selected.cost;
        p.stats.expanded_payload_bytes=cost.expanded;p.stats.distinct_payload_bytes=cost.logical;
        p.stats.inventory_saved_bytes=cost.logical-cost.transfer;
        p.stats.alias_saved_bytes=cost.expanded-cost.logical;
        p.stats.metadata_and_key_bytes=cost.keys;
        let package=ContextPackage{manifest:ContextManifest{commit:at,roots,entries:p.selected.entries},
            payloads:p.selected.payloads,logical_bytes:cost.logical,transfer_bytes:cost.transfer};
        Ok(ContextPlan{package,decisions,stats:p.stats})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::Fact,s)}
    fn candidate(s:&str,priority:u64)->ContextCandidate{ContextCandidate{key:k(s),priority}}
    #[test]
    fn exact_marginal_union_and_inventory_reuse(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![
            Edit::Put(k("premise"),b"same".to_vec()),Edit::Put(k("alias"),b"same".to_vec()),
            Edit::Put(k("a"),b"a".to_vec()),Edit::Put(k("b"),b"b".to_vec()),
            Edit::Put(k("large"),vec![0;100])],"base").unwrap();
        let edges=vec![s.derivation_edit(a,&k("a"),&[k("premise")]).unwrap(),
            s.derivation_edit(a,&k("b"),&[k("premise"),k("alias")]).unwrap()];
        let b=s.commit("main",a,edges,"dependencies").unwrap();
        let known=BTreeSet::from([VersionStore::payload_digest(b"same")]);
        let l=ContextPlanLimits{context:ContextLimits{max_logical_payload_bytes:6,max_transfer_bytes:2,..ContextLimits::default()},..ContextPlanLimits::default()};
        let result=s.plan_context(b,&[k("a")],&[candidate("large",10),candidate("b",5),candidate("premise",1)],&known,ContextPolicy::CurrentOnly,l).unwrap();
        assert_eq!(result.decisions[0].omission,Some(ContextOmission::Budget("logical payload bytes")));
        assert_eq!(result.decisions[1].marginal_objects,2);assert_eq!(result.decisions[1].marginal_transfer_bytes,1);
        assert_eq!(result.decisions[2].marginal_objects,0);
        assert_eq!(result.stats.alias_saved_bytes,4);assert_eq!(result.stats.inventory_saved_bytes,4);
        let full=s.recall_context(b,&[k("a"),k("b"),k("premise")],&known,ContextPolicy::CurrentOnly,l.context).unwrap();
        assert_eq!(result.package.manifest(),full.manifest());assert_eq!(result.package.payloads(),full.payloads());
    }
    #[test]
    fn rejected_optional_closure_never_leaks_partial_objects(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("a"),b"a".to_vec()),
            Edit::Put(k("b"),b"b".to_vec()),Edit::Put(k("c"),b"c".to_vec())],"base").unwrap();
        let edge=s.derivation_edit(a,&k("a"),&[k("b"),k("c")]).unwrap();
        let b=s.commit("main",a,vec![edge],"derive").unwrap();
        let l=ContextPlanLimits{context:ContextLimits{max_objects:2,..ContextLimits::default()},..ContextPlanLimits::default()};
        let p=s.plan_context(b,&[],&[candidate("a",9),candidate("c",1)],&BTreeSet::new(),ContextPolicy::CurrentOnly,l).unwrap();
        assert!(p.decisions[0].omission.is_some());assert_eq!(p.package.manifest().entries().len(),1);
        assert!(p.package.manifest().entries().contains_key(&k("c")));
        assert!(s.plan_context(b,&[k("a")],&[],&BTreeSet::new(),ContextPolicy::CurrentOnly,l).is_err());
        let tight=ContextPlanLimits{max_work_objects:0,..l};
        assert!(matches!(s.plan_context(b,&[],&[candidate("c",1)],&BTreeSet::new(),ContextPolicy::CurrentOnly,tight),
            Err(ContextPlanError::WorkLimit(_))));
    }
    #[test]
    fn indexed_planning_rejects_stale_review_and_reports_blocked_roots(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("a"),b"a".to_vec()),Edit::Put(k("b"),b"b".to_vec())],"base").unwrap();
        let edge=s.derivation_edit(a,&k("b"),&[k("a")]).unwrap();
        let b=s.commit("main",a,vec![edge],"derive").unwrap();
        let mut review=s.review_index(b,ReviewLimits::default()).unwrap();
        let c=s.commit("main",b,vec![Edit::Put(k("a"),b"new".to_vec())],"change").unwrap();
        let l=ContextPlanLimits::default();let candidates=[candidate("b",9),candidate("a",1)];
        assert!(s.plan_context_indexed(c,&[],&candidates,&BTreeSet::new(),ContextPolicy::CurrentOnly,l,&review).is_err());
        review.advance(&s,c).unwrap();
        let p=s.plan_context_indexed(c,&[],&candidates,&BTreeSet::new(),ContextPolicy::CurrentOnly,l,&review).unwrap();
        assert!(matches!(p.decisions[0].omission,Some(ContextOmission::Review{..})));
        assert_eq!(p.package.manifest().roots(),&BTreeSet::from([k("a")]));
    }
}
