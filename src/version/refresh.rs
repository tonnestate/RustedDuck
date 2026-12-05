//! Explicitly authorized refresh of impacted stored computation graphs.
//! Only recipes reproduced at the baseline are eligible; changed recipe,
//! output, derivation or refutation records block replacement. All selected
//! graphs are updated atomically or none are published.
use super::*;
use super::reason_graph::graph_recipe_key;

#[derive(Clone,Copy,Debug)]
pub struct RefreshLimits{
    pub max_graphs:usize,
    pub max_total_nodes:usize,
    pub max_total_recipe_bytes:usize,
    pub max_total_output_bytes:usize,
    pub impact:ImpactLimits,
    pub graph:GraphLimits,
}
impl Default for RefreshLimits{
    fn default()->Self{
        Self{max_graphs:128,max_total_nodes:32768,max_total_recipe_bytes:32*1024*1024,
            max_total_output_bytes:32*1024*1024,impact:ImpactLimits::default(),graph:GraphLimits::default()}
    }
}
#[derive(Debug)]
pub enum RefreshError{
    Version(VersionError),
    Knowledge(KnowledgeError),
    Reason(ReasonError),
    Impact(ImpactError),
    Invalid(&'static str),
    Limit(&'static str),
    Changed(ObjectKey),
    Refutation(ObjectKey),
    Cycle,
}
impl From<VersionError> for RefreshError{fn from(e:VersionError)->Self{Self::Version(e)}}
impl From<KnowledgeError> for RefreshError{fn from(e:KnowledgeError)->Self{Self::Knowledge(e)}}
impl From<ReasonError> for RefreshError{fn from(e:ReasonError)->Self{Self::Reason(e)}}
impl From<ImpactError> for RefreshError{fn from(e:ImpactError)->Self{Self::Impact(e)}}
#[derive(Debug)]
pub struct GraphRefreshEntry{
    pub key:ObjectKey,
    pub commit:CommitId,
    pub changed_value:bool,
    pub stats:GraphStats,
    pub review:ReviewStats,
}
#[derive(Debug)]
pub struct RefreshReceipt{
    pub baseline:CommitId,
    pub before:CommitId,
    pub commit:CommitId,
    pub impact:ImpactStats,
    pub initial_review:Option<ReviewStats>,
    pub refreshed:Vec<GraphRefreshEntry>,
}
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<(),RefreshError>{
    let next=total.checked_add(n).ok_or(RefreshError::Limit(label))?;
    if next>max{return Err(RefreshError::Limit(label));}
    *total=next;Ok(())
}
fn derivation(graph:&ReasonGraph,output:&ObjectKey,result:&[u8],recipe:&ObjectKey,encoded:&[u8])
    ->Result<Edit,RefreshError>{
    let mut premises=BTreeMap::<ObjectKey,Revision>::new();
    for node in &graph.nodes{
        if let GraphNode::Input(r)=node{
            if r.key==*output||r.key==*recipe{return Err(RefreshError::Cycle);}
            if let Some(old)=premises.insert(r.key.clone(),r.clone()){
                if old!=*r{return Err(RefreshError::Invalid("inconsistent input pins"));}
            }
        }
    }
    premises.insert(recipe.clone(),Revision::from_payload(recipe.clone(),encoded)?);
    Ok(Derivation{target:Revision::from_payload(output.clone(),result)?,
        premises:premises.into_values().collect()}.into_edit()?)
}
impl VersionStore{
    /// Refresh the intersection of the declared impact closure and the
    /// caller's explicit allowlist. Baseline must be an ancestor of HEAD.
    /// Unsupported or blocked dependencies are never silently re-pinned.
    /// Start with a full baseline audit, then maintain exact freshness
    /// incrementally across the staged revisions.
    pub fn refresh_affected_graphs(&mut self,branch:&str,expected:CommitId,baseline:CommitId,
        allowed:&BTreeSet<ObjectKey>,limits:RefreshLimits)->Result<RefreshReceipt,RefreshError>{
        self.check_head(branch,expected)?;
        if allowed.len()>limits.max_graphs{return Err(RefreshError::Limit("allowed graphs"));}
        if !self.ancestors(expected)?.contains(&baseline){
            return Err(RefreshError::Invalid("baseline is not an ancestor"));
        }
        for output in allowed{
            knowledge::check_key(output)?;
            if output.kind!=ObjectKind::State{return Err(RefreshError::Invalid("graph output must be state"));}
            if output.name.starts_with("mvc:materialized:v1:"){return Err(RefreshError::Invalid("immutable materialization; rebind and materialize a new key"));}
        }
        let mut index=self.knowledge_index(baseline,limits.impact)?;
        let mut impact=index.advance(self,expected)?;
        // Refresh also replaces the recipe's revision. Other graphs may
        // explicitly consume that procedure object rather than its result.
        // Conservatively close the impact set over these prospective edits.
        let mut queue=std::collections::VecDeque::new();
        for key in allowed.intersection(&impact.delta.affected){
            queue.push_back(graph_recipe_key(key));
        }
        let mut visited=BTreeSet::new();
        while let Some(key)=queue.pop_front(){
            if !visited.insert(key.clone()){continue;}
            if !impact.delta.affected.contains(&key)&&impact.delta.affected.len()>=limits.impact.max_affected{
                return Err(RefreshError::Limit("refresh impact keys"));
            }
            if allowed.contains(&key){queue.push_back(graph_recipe_key(&key));}
            for child in index.direct_dependents(&key){
                charge(&mut impact.stats.traversed_edges,1,limits.impact.max_traversed_edges,"refresh impact edges")?;
                if !visited.contains(child){queue.push_back(child.clone());}
            }
            impact.delta.affected.insert(key);
        }
        impact.stats.affected_keys=impact.delta.affected.len();
        let selected:BTreeSet<_>=allowed.intersection(&impact.delta.affected).cloned().collect();
        if selected.is_empty(){
            return Ok(RefreshReceipt{baseline,before:expected,commit:expected,impact:impact.stats,
                initial_review:None,refreshed:Vec::new()});
        }
        let mut review=self.review_index(baseline,ReviewLimits{impact:limits.impact,
            knowledge:limits.graph.reason.knowledge,..ReviewLimits::default()})?;
        let mut graphs=BTreeMap::<ObjectKey,ReasonGraph>::new();
        let mut owners=BTreeMap::<ObjectKey,ObjectKey>::new();
        let mut nodes=0;let mut recipe_bytes=0;
        for key in &selected{
            let recipe=graph_recipe_key(key);
            knowledge::check_key(&recipe)?;
            let meta=knowledge::metadata_key(0,key);
            for item in [key,&recipe,&meta]{
                if self.get(baseline,item)?!=self.get(expected,item)?{
                    return Err(RefreshError::Changed(item.clone()));
                }
            }
            for at in [baseline,expected]{
                for item in [key,&recipe]{
                    if self.get(at,&knowledge::metadata_key(1,item))?.is_some(){
                        return Err(RefreshError::Refutation(item.clone()));
                    }
                }
            }
            let encoded=self.get(baseline,&recipe)?.ok_or(RefreshError::Invalid("missing baseline graph recipe"))?;
            charge(&mut recipe_bytes,encoded.len(),limits.max_total_recipe_bytes,"baseline recipes")?;
            let graph=ReasonGraph::decode_recipe(encoded,limits.graph)?;
            charge(&mut nodes,graph.nodes.len(),limits.max_total_nodes,"graph nodes")?;
            let stored=self.get(baseline,key)?.ok_or(RefreshError::Invalid("missing baseline result"))?;
            let Edit::Put(_,edge)=derivation(&graph,key,stored,&recipe,encoded)?else{unreachable!()};
            if self.get(baseline,&meta)?!=Some(edge.as_slice()){
                return Err(RefreshError::Changed(meta));
            }
            if !self.verify_stored_graph_indexed(baseline,key,&review,limits.graph)?{
                return Err(RefreshError::Invalid("baseline replay mismatch"));
            }
            owners.insert(key.clone(),key.clone());
            owners.insert(recipe,key.clone());
            graphs.insert(key.clone(),graph);
        }
        // Topologically order selected outputs (and their recipe revisions).
        // Non-selected stale prerequisites still block the actual evaluator.
        let mut incoming=BTreeMap::<ObjectKey,usize>::new();
        let mut reverse=BTreeMap::<ObjectKey,BTreeSet<ObjectKey>>::new();
        for (key,graph) in &graphs{
            let mut parents=BTreeSet::new();
            for node in &graph.nodes{
                if let GraphNode::Input(r)=node{
                    if let Some(parent)=owners.get(&r.key){parents.insert(parent.clone());}
                }
            }
            incoming.insert(key.clone(),parents.len());
            for parent in parents{reverse.entry(parent).or_default().insert(key.clone());}
        }
        let mut ready:BTreeSet<_>=incoming.iter().filter(|(_,n)|**n==0).map(|(k,_)|k.clone()).collect();
        let mut order=Vec::with_capacity(graphs.len());
        while let Some(key)=ready.pop_first(){
            if let Some(children)=reverse.get(&key){
                for child in children{
                    let n=incoming.get_mut(child).expect("selected graph");*n-=1;
                    if *n==0{ready.insert(child.clone());}
                }
            }
            order.push(key);
        }
        if order.len()!=graphs.len(){return Err(RefreshError::Cycle);}
        let initial_review=review.advance(self,expected)?.stats;
        let point=self.savepoint();
        let result=(||->Result<RefreshReceipt,RefreshError>{
            let mut head=expected;let mut refreshed=Vec::new();let mut result_bytes=0;let mut new_recipe_bytes=0;
            for key in order{
                let graph=&graphs[&key];
                let recipe=graph_recipe_key(&key);
                let (next,_)=self.rebind_graph(baseline,head,graph,limits.graph)?;
                let encoded=next.encode_recipe(limits.graph)?;
                charge(&mut new_recipe_bytes,encoded.len(),limits.max_total_recipe_bytes,"refreshed recipes")?;
                let run=self.reason_graph_indexed(head,&next,&review,limits.graph)?;
                let payload=run.outputs[0].payload.as_ref();
                charge(&mut result_bytes,payload.len(),limits.max_total_output_bytes,"refreshed outputs")?;
                let edge=derivation(&next,&key,payload,&recipe,&encoded)?;
                let changed_value=self.get(head,&key)?!=Some(payload);
                let mut edits=Vec::new();
                if changed_value{edits.push(Edit::Put(key.clone(),payload.to_vec()));}
                if self.get(head,&recipe)?!=Some(encoded.as_slice()){edits.push(Edit::Put(recipe,encoded));}
                if let Edit::Put(k,v)=edge{
                    if self.get(head,&k)?!=Some(v.as_slice()){edits.push(Edit::Put(k,v));}
                }
                if !edits.is_empty(){head=self.commit(branch,head,edits,format!("refresh graph {}",key.name))?;}
                let review_stats=review.advance(self,head)?.stats;
                let state=review.state(&key).unwrap_or(ReviewState::Missing);
                if state!=ReviewState::Current{
                    return Err(ReasonError::ReviewRequired(key,state).into());
                }
                refreshed.push(GraphRefreshEntry{key,commit:head,changed_value,stats:run.stats,review:review_stats});
            }
            // Later recipe updates can invalidate indirect prerequisites
            // of an earlier graph. Check the entire selected set against
            // the final state before exposing any of the staged commits.
            if !refreshed.is_empty(){
                for entry in &refreshed{
                    let state=review.state(&entry.key).unwrap_or(ReviewState::Missing);
                    if state!=ReviewState::Current{
                        return Err(ReasonError::ReviewRequired(entry.key.clone(),state).into());
                    }
                }
            }
            Ok(RefreshReceipt{baseline,before:expected,commit:head,impact:impact.stats,initial_review:Some(initial_review),refreshed})
        })();
        if result.is_err(){self.rollback_to(point);}
        result
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,s)}
    fn graph(s:&VersionStore,at:CommitId,input:&str,n:i128)->ReasonGraph{
        ReasonGraph{nodes:vec![GraphNode::Input(s.revision(at,&k(input)).unwrap()),GraphNode::Integer(n),
            GraphNode::Apply{operation:GraphOp::IntegerAdd,operands:vec![0,1]}],outputs:vec![2]}
    }
    fn fixture()->(VersionStore,CommitId){
        let mut s=VersionStore::new();let g=s.genesis();let l=GraphLimits::default();
        let a=s.commit("main",g,vec![Edit::Put(k("x"),ReasonValue::Integer(1).to_payload())],"input").unwrap();
        let b=s.reason_graph_commit("main",a,&graph(&s,a,"x",2),k("z"),"first",l).unwrap();
        let c=s.reason_graph_commit("main",b,&graph(&s,b,"z",3),k("a"),"second",l).unwrap();
        (s,c)
    }
    #[test]
    fn refresh_orders_dependencies_and_reproduces_new_outputs(){
        let (mut s,b)=fixture();let l=RefreshLimits::default();
        let c=s.commit("main",b,vec![Edit::Put(k("x"),ReasonValue::Integer(10).to_payload())],"change").unwrap();
        let r=s.refresh_affected_graphs("main",c,b,&BTreeSet::from([k("a"),k("z")]),l).unwrap();
        assert_eq!(r.refreshed.iter().map(|e|e.key.clone()).collect::<Vec<_>>(),vec![k("z"),k("a")]);
        assert_eq!(s.get(r.commit,&k("a")).unwrap(),Some(ReasonValue::Integer(15).to_payload().as_slice()));
        assert!(s.verify_stored_graph(r.commit,&k("a"),l.graph).unwrap());
        assert!(s.verify_stored_graph(r.commit,&k("z"),l.graph).unwrap());
        assert!(r.initial_review.is_some());
        assert!(r.refreshed.iter().any(|entry|entry.review.reused_keys>0));
        assert!(s.verify_stored_graph(b,&k("a"),l.graph).unwrap());
    }
    #[test]
    fn recipe_consumers_are_included_in_prospective_impact(){
        let (mut s,b)=fixture();let l=RefreshLimits::default();
        let recipe=graph_recipe_key(&k("z"));
        let r=s.revision(b,&recipe).unwrap();
        let graph=ReasonGraph{nodes:vec![GraphNode::Input(r),
            GraphNode::Apply{operation:GraphOp::Kernel(ReasonOp::Equal),operands:vec![0,0]}],outputs:vec![1]};
        let p=s.reason_graph_commit("main",b,&graph,k("recipe-consumer"),"reader",l.graph).unwrap();
        let c=s.commit("main",p,vec![Edit::Put(k("x"),ReasonValue::Integer(10).to_payload())],"change").unwrap();
        let receipt=s.refresh_affected_graphs("main",c,p,&BTreeSet::from([k("z"),k("a"),k("recipe-consumer")]),l).unwrap();
        assert_eq!(receipt.refreshed.len(),3);
        assert!(s.verify_stored_graph(receipt.commit,&k("recipe-consumer"),l.graph).unwrap());
    }
    #[test]
    fn blocked_input_and_expansion_failure_do_not_publish_partial_refresh(){
        let (mut s,b)=fixture();let l=RefreshLimits::default();
        let c=s.commit("main",b,vec![Edit::Put(k("x"),ReasonValue::Integer(10).to_payload())],"change").unwrap();
        let before=s.to_archive().unwrap();
        assert!(s.refresh_affected_graphs("main",c,b,&BTreeSet::from([k("a")]),l).is_err());
        assert_eq!(s.to_archive().unwrap(),before);
        let short=RefreshLimits{max_total_output_bytes:24,..l};
        assert!(s.refresh_affected_graphs("main",c,b,&BTreeSet::from([k("a"),k("z")]),short).is_err());
        assert_eq!(s.to_archive().unwrap(),before);
    }
    #[test]
    fn manual_recipe_changes_and_refutations_block_refresh(){
        let (mut s,b)=fixture();let l=RefreshLimits::default();
        let c=s.commit("main",b,vec![Edit::Put(k("x"),ReasonValue::Integer(10).to_payload()),
            Edit::Put(graph_recipe_key(&k("z")),b"edited".to_vec())],"manual").unwrap();
        assert!(matches!(s.refresh_affected_graphs("main",c,b,&BTreeSet::from([k("z")]),l),Err(RefreshError::Changed(_))));
        s.create_branch("review",b).unwrap();
        let edge=s.refutation_edit(b,&k("z"),&k("x")).unwrap();
        let d=s.commit("review",b,vec![edge],"refute").unwrap();
        assert!(matches!(s.refresh_affected_graphs("review",d,b,&BTreeSet::from([k("z")]),l),Err(RefreshError::Refutation(_))));
    }
}


/// Demand roots are separate from the caller's write allowlist. Only graph
/// ancestors reachable from those roots can be selected for refresh.
#[derive(Debug)]
pub struct DemandRefreshReceipt{
    pub requested:BTreeSet<ObjectKey>,
    pub dependency_graphs:BTreeSet<ObjectKey>,
    pub scanned_nodes:usize,
    pub scanned_recipe_bytes:usize,
    pub refresh:RefreshReceipt,
}
#[derive(Debug)]
pub struct DemandRefreshPlan{
    pub baseline:CommitId,
    pub at:CommitId,
    pub requested:BTreeSet<ObjectKey>,
    pub dependency_graphs:BTreeSet<ObjectKey>,
    pub scanned_nodes:usize,
    pub scanned_recipe_bytes:usize,
}
impl VersionStore{
    /// Discover a bounded upstream graph closure using the baseline's
    /// exact recipes. No arithmetic or mutation takes place here. The
    /// allowlist is an explicit write boundary, not a discovery heuristic.
    /// Unsupported intermediaries are not silently traversed or rewritten.
    pub fn plan_demanded_graphs(&self,at:CommitId,baseline:CommitId,requested:&BTreeSet<ObjectKey>,
        allowed:&BTreeSet<ObjectKey>,limits:RefreshLimits)->Result<DemandRefreshPlan,RefreshError>{
        if requested.len()>limits.max_graphs||allowed.len()>limits.max_graphs{
            return Err(RefreshError::Limit("demand graphs"));
        }
        if !self.ancestors(at)?.contains(&baseline){
            return Err(RefreshError::Invalid("baseline is not an ancestor"));
        }
        for key in allowed{
            knowledge::check_key(key)?;
            if key.kind!=ObjectKind::State{return Err(RefreshError::Invalid("graph output must be state"));}
            if key.name.starts_with("mvc:materialized:v1:"){
                return Err(RefreshError::Invalid("immutable materialization; rebind and materialize a new key"));
            }
        }
        if !requested.is_subset(allowed){return Err(RefreshError::Invalid("demand outside allowlist"));}
        let owners:BTreeMap<_,_>=allowed.iter().map(|key|(graph_recipe_key(key),key.clone())).collect();
        let mut seen=requested.clone();
        let mut pending=requested.clone();
        let mut nodes=0usize;
        let mut recipe_bytes=0usize;
        while let Some(key)=pending.pop_first(){
            let recipe=graph_recipe_key(&key);
            let meta=knowledge::metadata_key(0,&key);
            let payload=self.get(baseline,&key)?.ok_or(RefreshError::Invalid("missing demand baseline result"))?;
            let encoded=self.get(baseline,&recipe)?.ok_or(RefreshError::Invalid("missing demand baseline recipe"))?;
            charge(&mut recipe_bytes,encoded.len(),limits.max_total_recipe_bytes,"demand recipe bytes")?;
            if payload.len()>limits.graph.max_result_bytes||payload.len()>limits.graph.reason.max_output_bytes{
                return Err(RefreshError::Limit("demand baseline output bytes"));
            }
            for item in [&key,&recipe,&meta]{
                if self.get(baseline,item)?!=self.get(at,item)?{return Err(RefreshError::Changed(item.clone()));}
            }
            for commit in [baseline,at]{
                for item in [&key,&recipe]{
                    if self.get(commit,&knowledge::metadata_key(1,item))?.is_some(){
                        return Err(RefreshError::Refutation(item.clone()));
                    }
                }
            }
            let graph=ReasonGraph::decode_recipe(encoded,limits.graph)?;
            charge(&mut nodes,graph.nodes.len(),limits.max_total_nodes,"demand graph nodes")?;
            let Edit::Put(_,edge)=derivation(&graph,&key,payload,&recipe,encoded)?else{unreachable!()};
            if self.get(baseline,&meta)?!=Some(edge.as_slice()){
                return Err(RefreshError::Changed(meta));
            }
            for node in &graph.nodes{
                if let GraphNode::Input(r)=node{
                    let parent=if allowed.contains(&r.key){Some(&r.key)}else{owners.get(&r.key)};
                    if let Some(parent)=parent{
                        if seen.insert(parent.clone()){
                            if seen.len()>limits.max_graphs{return Err(RefreshError::Limit("demand closure"));}
                            pending.insert(parent.clone());
                        }
                    }
                }
            }
        }
        Ok(DemandRefreshPlan{baseline,at,requested:requested.clone(),dependency_graphs:seen,
            scanned_nodes:nodes,scanned_recipe_bytes:recipe_bytes})
    }

    /// Refresh only impacted graph ancestors of requested roots. The
    /// existing refresh engine orders writes, replays baseline arithmetic
    /// and preserves atomicity. A final freshness check also covers demand
    /// roots which did not themselves require arithmetic. No model or
    /// external procedure runs implicitly.
    pub fn refresh_demanded_graphs(&mut self,branch:&str,expected:CommitId,baseline:CommitId,
        requested:&BTreeSet<ObjectKey>,allowed:&BTreeSet<ObjectKey>,limits:RefreshLimits)
        ->Result<DemandRefreshReceipt,RefreshError>{
        self.check_head(branch,expected)?;
        let plan=self.plan_demanded_graphs(expected,baseline,requested,allowed,limits)?;
        let point=self.savepoint();
        let result=(||->Result<DemandRefreshReceipt,RefreshError>{
            let refresh=self.refresh_affected_graphs(branch,expected,baseline,&plan.dependency_graphs,limits)?;
            let audit=self.audit_knowledge(refresh.commit,limits.graph.reason.knowledge)?;
            for key in &plan.dependency_graphs{
                let state=audit.states.get(key).copied().unwrap_or(ReviewState::Missing);
                if state!=ReviewState::Current{
                    return Err(ReasonError::ReviewRequired(key.clone(),state).into());
                }
            }
            Ok(DemandRefreshReceipt{requested:plan.requested,dependency_graphs:plan.dependency_graphs,
                scanned_nodes:plan.scanned_nodes,scanned_recipe_bytes:plan.scanned_recipe_bytes,refresh})
        })();
        if result.is_err(){self.rollback_to(point);}
        result
    }
}

#[cfg(test)]
mod demand_tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,s)}
    fn graph(s:&VersionStore,at:CommitId,input:&str,n:i128)->ReasonGraph{
        ReasonGraph{nodes:vec![GraphNode::Input(s.revision(at,&k(input)).unwrap()),GraphNode::Integer(n),
            GraphNode::Apply{operation:GraphOp::IntegerAdd,operands:vec![0,1]}],outputs:vec![2]}
    }
    fn fixture()->(VersionStore,CommitId,CommitId){
        let mut s=VersionStore::new();let l=GraphLimits::default();
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("x"),ReasonValue::Integer(1).to_payload())],"input").unwrap();
        let z=graph(&s,a,"x",2);
        let b=s.reason_graph_commit("main",a,&z,k("z"),"first",l).unwrap();
        let g=graph(&s,b,"z",3);
        let c=s.reason_graph_commit("main",b,&g,k("a"),"second",l).unwrap();
        let other=graph(&s,c,"x",100);
        let d=s.reason_graph_commit("main",c,&other,k("unrequested"),"other",l).unwrap();
        let e=s.commit("main",d,vec![Edit::Put(k("x"),ReasonValue::Integer(10).to_payload())],"change").unwrap();
        (s,d,e)
    }
    #[test]
    fn demand_closure_excludes_unrequested_descendants(){
        let (mut s,b,c)=fixture();let l=RefreshLimits::default();
        let requested=BTreeSet::from([k("a")]);
        let allowed=BTreeSet::from([k("a"),k("z"),k("unrequested")]);
        let plan=s.plan_demanded_graphs(c,b,&requested,&allowed,l).unwrap();
        assert_eq!(plan.dependency_graphs,BTreeSet::from([k("a"),k("z")]));
        let r=s.refresh_demanded_graphs("main",c,b,&requested,&allowed,l).unwrap();
        assert_eq!(r.refresh.refreshed.iter().map(|e|e.key.clone()).collect::<Vec<_>>(),vec![k("z"),k("a")]);
        let head=r.refresh.commit;
        assert_eq!(s.get(head,&k("a")).unwrap(),Some(ReasonValue::Integer(15).to_payload().as_slice()));
        assert_eq!(s.get(head,&k("unrequested")).unwrap(),s.get(c,&k("unrequested")).unwrap());
        assert_eq!(s.audit_knowledge(head,l.graph.reason.knowledge).unwrap().states[&k("unrequested")],ReviewState::NeedsReview);
        let again=s.refresh_demanded_graphs("main",head,head,&requested,&allowed,l).unwrap();
        assert_eq!(again.refresh.commit,head);
        assert!(again.refresh.refreshed.is_empty());
    }
    #[test]
    fn demand_boundary_and_budget_are_atomic(){
        let (mut s,b,c)=fixture();let l=RefreshLimits::default();
        let requested=BTreeSet::from([k("a")]);
        let original=s.to_archive().unwrap();
        assert!(s.refresh_demanded_graphs("main",c,b,&requested,&requested,l).is_err());
        assert_eq!(s.to_archive().unwrap(),original);
        let allowed=BTreeSet::from([k("a"),k("z")]);
        let tiny=RefreshLimits{max_total_nodes:3,..l};
        assert!(matches!(s.refresh_demanded_graphs("main",c,b,&requested,&allowed,tiny),Err(RefreshError::Limit(_))));
        assert_eq!(s.to_archive().unwrap(),original);
    }
    #[test]
    fn immutable_content_addressed_result_cannot_be_refreshed_in_place(){
        let (mut s,b,c)=fixture();let l=RefreshLimits::default();
        let fake=BTreeSet::from([k("mvc:materialized:v1:abc")]);
        assert!(matches!(s.refresh_affected_graphs("main",c,b,&fake,l),Err(RefreshError::Invalid(_))));
        assert_eq!(s.head("main").unwrap(),c);
    }
}
