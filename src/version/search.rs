//! Snapshot-bound inverted index and declared association traversal.
//! Retrieval evidence is not semantic similarity or logical implication.
use super::*;

const TOKEN_BYTES:usize=128;
#[derive(Clone,Copy,Debug)]
pub struct KnowledgeSearchLimits{
    pub knowledge:KnowledgeLimits,
    pub association:AssociationLimits,
    pub max_documents:usize,
    pub max_document_bytes:usize,
    pub max_scan_bytes:usize,
    pub max_postings:usize,
    pub max_term_bytes:usize,
    pub max_posting_visits:usize,
    pub max_candidates:usize,
    pub max_path_edges:usize,
    pub max_path_bytes:usize,
}
impl Default for KnowledgeSearchLimits{
    fn default()->Self{
        Self{knowledge:KnowledgeLimits::default(),association:AssociationLimits::default(),
            max_documents:100_000,max_document_bytes:1024*1024,max_scan_bytes:128*1024*1024,
            max_postings:2_000_000,max_term_bytes:16*1024*1024,max_posting_visits:2_000_000,max_candidates:16384,
            max_path_edges:65536,max_path_bytes:32*1024*1024}
    }
}
#[derive(Debug)]
pub enum KnowledgeSearchError{
    Version(VersionError),Knowledge(KnowledgeError),Association(AssociationError),
    Invalid(&'static str),Limit(&'static str),ForeignSnapshot,
}
impl From<VersionError> for KnowledgeSearchError{fn from(e:VersionError)->Self{Self::Version(e)}}
impl From<KnowledgeError> for KnowledgeSearchError{fn from(e:KnowledgeError)->Self{Self::Knowledge(e)}}
impl From<AssociationError> for KnowledgeSearchError{fn from(e:AssociationError)->Self{Self::Association(e)}}
type Result<T>=std::result::Result<T,KnowledgeSearchError>;
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<()>{
    let next=total.checked_add(n).ok_or(KnowledgeSearchError::Limit(label))?;
    if next>max{return Err(KnowledgeSearchError::Limit(label));}
    *total=next;Ok(())
}
fn searchable(key:&ObjectKey)->bool{!knowledge::is_metadata(key)&&!key.name.starts_with("mvc:")}
fn plain_text(bytes:&[u8])->Option<&str>{
    let s=std::str::from_utf8(bytes).ok()?;
    if s.chars().any(|c|c.is_control()&&!matches!(c,'\n'|'\r'|'\t')){return None;}
    Some(s)
}
// No stemming or partial matching of overlong tokens. The query and index
// use exactly the same Unicode lowercase token boundaries.
fn tokens(s:&str,mut emit:impl FnMut(&str)->Result<()>)->Result<usize>{
    let mut term=String::new();let mut over=false;let mut skipped=0usize;
    for c in s.chars().chain(std::iter::once(' ')){
        if c.is_alphanumeric()||c=='_'{
            if !over{
                for low in c.to_lowercase(){
                    if term.len()+low.len_utf8()>TOKEN_BYTES{over=true;term.clear();break;}
                    term.push(low);
                }
            }
        }else{
            if over{skipped+=1;}else if !term.is_empty(){emit(&term)?;}
            term.clear();over=false;
        }
    }
    Ok(skipped)
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct KnowledgeSearchIndexStats{
    pub documents:usize,pub skipped_noncurrent:usize,pub skipped_internal:usize,
    pub skipped_binary:usize,pub skipped_large:usize,pub skipped_long_tokens:usize,
    pub scan_bytes:usize,pub postings:usize,pub term_bytes:usize,
}
#[derive(Clone,Copy,Debug)]
struct Posting{doc:usize,in_name:bool}
#[derive(Debug)]
pub struct KnowledgeSearchIndex{
    at:CommitId,snapshot:Arc<Snapshot>,documents:Vec<Revision>,
    by_key:BTreeMap<ObjectKey,usize>,postings:BTreeMap<String,Vec<Posting>>,
    stats:KnowledgeSearchIndexStats,limits:KnowledgeSearchLimits,
}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum SearchMatch{Any,All}
#[derive(Clone,Debug)]
pub struct KnowledgeSearchQuery<'a>{
    pub text:&'a str,pub matching:SearchMatch,pub kind:Option<ObjectKind>,
    pub seed:Option<&'a ObjectKey>,pub graph_depth:usize,pub graph_neighbors:usize,
    pub direction:AssociationDirection,pub label:Option<&'a str>,pub limit:usize,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct SearchPath{
    pub seed:Revision,pub edges:Vec<AssociationHit>,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct KnowledgeSearchHit{
    pub revision:Revision,pub matched_terms:usize,pub name_matches:usize,
    pub explicit_seed:bool,pub path:Option<SearchPath>,
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct KnowledgeSearchStats{
    pub posting_visits:usize,pub graph_edge_visits:usize,pub candidates:usize,
}
#[derive(Debug)]
pub struct KnowledgeSearchResult{
    pub at:CommitId,pub terms:Vec<String>,pub hits:Vec<KnowledgeSearchHit>,
    pub stats:KnowledgeSearchStats,
}
#[derive(Default)]
struct Match{terms:usize,names:usize,seed:bool,path:Option<SearchPath>}
fn add_match(map:&mut BTreeMap<usize,Match>,doc:usize,max:usize)->Result<&mut Match>{
    if !map.contains_key(&doc)&&map.len()>=max{return Err(KnowledgeSearchError::Limit("search candidates"));}
    Ok(map.entry(doc).or_default())
}
impl KnowledgeSearchIndex{
    pub fn at(&self)->CommitId{self.at}
    pub fn stats(&self)->KnowledgeSearchIndexStats{self.stats}
    /// Exact lexical coverage first, then shortest declared graph paths.
    /// If graph expansion is requested, use an explicit seed or the best
    /// lexical result. The index never makes a write or invokes a model.
    pub fn search(&self,store:&VersionStore,q:KnowledgeSearchQuery<'_>,
        associations:Option<&AssociationIndex>)->Result<KnowledgeSearchResult>{
        if !Arc::ptr_eq(&self.snapshot,&store.get_commit(self.at)?.snapshot){
            return Err(KnowledgeSearchError::ForeignSnapshot);
        }
        let l=self.limits;
        if q.text.len()>8192||q.limit>l.max_candidates||q.graph_depth>l.association.max_depth||
            (q.graph_depth>0&&q.graph_neighbors>=l.association.max_visited){
            return Err(KnowledgeSearchError::Limit("search query"));
        }
        if q.graph_depth>0&&associations.is_none(){return Err(KnowledgeSearchError::Invalid("association index required"));}
        if let Some(ix)=associations{if ix.at()!=self.at{return Err(KnowledgeSearchError::ForeignSnapshot);}}
        if q.graph_depth==0&&(q.graph_neighbors!=0||q.label.is_some()){
            return Err(KnowledgeSearchError::Invalid("graph options without graph depth"));
        }
        let mut terms=BTreeSet::new();
        if tokens(q.text,|term|{
            if !terms.contains(term)&&terms.len()>=64{return Err(KnowledgeSearchError::Limit("query terms"));}
            terms.insert(term.to_owned());Ok(())
        })?>0{return Err(KnowledgeSearchError::Invalid("overlong query token"));}
        if terms.is_empty()&&q.seed.is_none(){return Err(KnowledgeSearchError::Invalid("empty search"));}
        let mut matches=BTreeMap::new();let mut stats=KnowledgeSearchStats::default();
        for term in &terms{
            for p in self.postings.get(term).into_iter().flatten(){
                charge(&mut stats.posting_visits,1,l.max_posting_visits,"posting visits")?;
                let m=add_match(&mut matches,p.doc,l.max_candidates)?;
                m.terms+=1;if p.in_name{m.names+=1;}
            }
        }
        if q.matching==SearchMatch::All{matches.retain(|_,m|m.terms==terms.len());}
        let seed=if let Some(seed)=q.seed{
            let doc=*self.by_key.get(seed).ok_or(KnowledgeSearchError::Invalid("unknown or noncurrent seed"))?;
            add_match(&mut matches,doc,l.max_candidates)?.seed=true;Some(doc)
        }else{
            matches.iter().min_by(|(a,x),(b,y)|y.terms.cmp(&x.terms)
                .then_with(||y.names.cmp(&x.names))
                .then_with(||self.documents[**a].key.cmp(&self.documents[**b].key))).map(|(doc,_)|*doc)
        };
        if let (Some(ix),Some(doc))=(associations,seed){
            if q.graph_depth>0{
                let seed=&self.documents[doc];
                let recall=ix.recall(store,&seed.key,q.direction,q.label,q.graph_depth,q.graph_neighbors)?;
                stats.graph_edge_visits=recall.edge_visits;
                let mut paths=BTreeMap::<ObjectKey,(Vec<AssociationHit>,usize)>::new();
                let mut path_edges=0usize;let mut path_bytes=0usize;
                for hit in recall.hits{
                    let parent=if hit.parent==seed.key{None}else{
                        Some(paths.get(&hit.parent).ok_or(KnowledgeSearchError::Invalid("missing graph predecessor"))?)
                    };
                    let depth=parent.map_or(0,|(p,_)|p.len()).saturating_add(1);
                    let edge_bytes=hit.revision.key.name.len().saturating_add(hit.parent.name.len())
                        .saturating_add(hit.relation.key.name.len()).saturating_add(hit.label.len()).saturating_add(64);
                    let bytes=parent.map_or(0,|(_,n)|*n).saturating_add(edge_bytes);
                    // Bound duplicated paths before cloning them. Charge
                    // both predecessor storage and returned search paths.
                    let target=self.by_key.get(&hit.revision.key).copied();
                    let copies=if target.is_some(){2}else{1};
                    charge(&mut path_edges,depth.saturating_mul(copies),l.max_path_edges,"search path edges")?;
                    let charge_bytes=bytes.saturating_mul(copies)
                        .saturating_add(hit.revision.key.name.len())
                        .saturating_add(if target.is_some(){seed.key.name.len()}else{0});
                    charge(&mut path_bytes,charge_bytes,l.max_path_bytes,"search path bytes")?;
                    let mut path=parent.map_or_else(Vec::new,|(p,_)|p.clone());
                    path.push(hit.clone());
                    paths.insert(hit.revision.key.clone(),(path.clone(),bytes));
                    if let Some(target)=target{
                        add_match(&mut matches,target,l.max_candidates)?.path=Some(SearchPath{seed:seed.clone(),edges:path});
                    }
                }
            }
        }
        stats.candidates=matches.len();
        let mut hits:Vec<_>=matches.into_iter().filter_map(|(doc,m)|{
            let revision=&self.documents[doc];
            if q.kind.is_some_and(|kind|kind!=revision.key.kind){return None;}
            Some(KnowledgeSearchHit{revision:revision.clone(),matched_terms:m.terms,
                name_matches:m.names,explicit_seed:m.seed,path:m.path})
        }).collect();
        hits.sort_unstable_by(|a,b|b.explicit_seed.cmp(&a.explicit_seed)
            .then_with(||b.matched_terms.cmp(&a.matched_terms))
            .then_with(||b.name_matches.cmp(&a.name_matches))
            .then_with(||a.path.as_ref().map_or(usize::MAX,|p|p.edges.len())
                .cmp(&b.path.as_ref().map_or(usize::MAX,|p|p.edges.len())))
            .then_with(||a.revision.key.cmp(&b.revision.key)));
        hits.truncate(q.limit);
        Ok(KnowledgeSearchResult{at:self.at,terms:terms.into_iter().collect(),hits,stats})
    }
}
impl VersionStore{
    /// Public current/untracked object names and bounded plain UTF-8
    /// payloads are indexed. Binary and oversized payloads are counted
    /// but not interpreted as text; their names remain discoverable.
    pub fn knowledge_search_index(&self,at:CommitId,limits:KnowledgeSearchLimits)->Result<KnowledgeSearchIndex>{
        let snapshot=Arc::clone(&self.get_commit(at)?.snapshot);
        let audit=self.audit_knowledge(at,limits.knowledge)?;
        let mut index=KnowledgeSearchIndex{at,snapshot,documents:Vec::new(),by_key:BTreeMap::new(),
            postings:BTreeMap::new(),stats:KnowledgeSearchIndexStats::default(),limits};
        for (key,id) in index.snapshot.iter(){
            if !searchable(key){index.stats.skipped_internal+=1;continue;}
            if !matches!(audit.states.get(key),Some(ReviewState::Current|ReviewState::Untracked)){
                index.stats.skipped_noncurrent+=1;continue;
            }
            charge(&mut index.stats.documents,1,limits.max_documents,"search documents")?;
            charge(&mut index.stats.scan_bytes,key.name.len(),limits.max_scan_bytes,"search scan bytes")?;
            let mut local=BTreeMap::<String,bool>::new();
            let cap=limits.max_postings.saturating_sub(index.stats.postings);
            let mut local_bytes=0usize;
            let mut add=|term:&str,in_name:bool|->Result<()>{
                if let Some(old)=local.get_mut(term){*old|=in_name;return Ok(());}
                if local.len()>=cap{return Err(KnowledgeSearchError::Limit("search postings"));}
                charge(&mut local_bytes,term.len(),limits.max_term_bytes,"document term bytes")?;
                local.insert(term.to_owned(),in_name);Ok(())
            };
            index.stats.skipped_long_tokens+=tokens(&key.name,|t|add(t,true))?;
            let bytes=self.content(*id).expect("snapshot content");
            if bytes.len()>limits.max_document_bytes{index.stats.skipped_large+=1;}
            else{
                charge(&mut index.stats.scan_bytes,bytes.len(),limits.max_scan_bytes,"search scan bytes")?;
                if let Some(s)=plain_text(bytes){
                    index.stats.skipped_long_tokens+=tokens(s,|t|add(t,false))?;
                }else{index.stats.skipped_binary+=1;}
            }
            let doc=index.documents.len();
            index.documents.push(Revision{key:key.clone(),digest:self.content_digest(*id).expect("snapshot digest")});
            index.by_key.insert(key.clone(),doc);
            for (term,in_name) in local{
                charge(&mut index.stats.postings,1,limits.max_postings,"search postings")?;
                if !index.postings.contains_key(&term){
                    charge(&mut index.stats.term_bytes,term.len(),limits.max_term_bytes,"search term bytes")?;
                }
                index.postings.entry(term).or_default().push(Posting{doc,in_name});
            }
        }
        Ok(index)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::Fact,s)}
    fn query(text:&str)->KnowledgeSearchQuery<'_>{
        KnowledgeSearchQuery{text,matching:SearchMatch::All,kind:None,seed:None,
            graph_depth:0,graph_neighbors:0,direction:AssociationDirection::Both,label:None,limit:10}
    }
    #[test]
    fn exact_terms_rank_and_payload_boundaries(){
        let mut s=VersionStore::new();
        let at=s.commit("main",s.genesis(),vec![
            Edit::Put(k("ALPHA"),b"Beta alpha alpha".to_vec()),
            Edit::Put(k("other"),b"alpha beta".to_vec()),
            Edit::Put(k("partial"),b"alphabet beta".to_vec()),
            Edit::Put(k("binary"),b"alpha\0beta".to_vec()),
            Edit::Put(k("mvc:hidden"),b"alpha beta".to_vec())],"facts").unwrap();
        let ix=s.knowledge_search_index(at,KnowledgeSearchLimits::default()).unwrap();
        let r=ix.search(&s,query("alpha BETA"),None).unwrap();
        assert_eq!(r.hits.iter().map(|h|h.revision.key.clone()).collect::<Vec<_>>(),vec![k("ALPHA"),k("other")]);
        assert_eq!(r.hits[0].matched_terms,2);assert_eq!(r.hits[0].name_matches,1);
        assert_eq!(ix.stats().skipped_binary,1);assert_eq!(ix.stats().skipped_internal,1);
        let reopened=VersionStore::from_archive(&s.to_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert!(matches!(ix.search(&reopened,query("alpha"),None),Err(KnowledgeSearchError::ForeignSnapshot)));
        let tiny=KnowledgeSearchLimits{max_postings:1,..KnowledgeSearchLimits::default()};
        assert!(matches!(s.knowledge_search_index(at,tiny),Err(KnowledgeSearchError::Limit(_))));
    }
    #[test]
    fn lexical_to_graph_paths_are_exact_and_historical(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("a"),b"needle".to_vec()),
            Edit::Put(k("b"),b"second".to_vec()),Edit::Put(k("c"),b"third".to_vec())],"facts").unwrap();
        let ab=Association{source:s.revision(a,&k("a")).unwrap(),target:s.revision(a,&k("b")).unwrap(),label:"related".into()};
        let b=s.write_association("main",a,&ab,AssociationLimits::default()).unwrap().commit;
        let bc=Association{source:s.revision(b,&k("b")).unwrap(),target:s.revision(b,&k("c")).unwrap(),label:"related".into()};
        let c=s.write_association("main",b,&bc,AssociationLimits::default()).unwrap().commit;
        let l=KnowledgeSearchLimits::default();
        let ix=s.knowledge_search_index(c,l).unwrap();let ax=s.association_index(c,l.association).unwrap();
        let q=||KnowledgeSearchQuery{graph_depth:2,graph_neighbors:10,..query("needle")};
        let r=ix.search(&s,q(),Some(&ax)).unwrap();
        assert_eq!(r.hits.len(),3);
        assert_eq!(r.hits[2].revision.key,k("c"));
        assert_eq!(r.hits[2].path.as_ref().unwrap().edges.len(),2);
        let d=s.commit("main",c,vec![Edit::Put(k("b"),b"changed".to_vec())],"change").unwrap();
        let new=s.knowledge_search_index(d,l).unwrap();let next=s.association_index(d,l.association).unwrap();
        assert_eq!(new.search(&s,q(),Some(&next)).unwrap().hits.len(),1);
        assert_eq!(ix.search(&s,q(),Some(&ax)).unwrap().hits.len(),3);
        let bounded=s.knowledge_search_index(c,KnowledgeSearchLimits{max_path_edges:1,..l}).unwrap();
        assert!(matches!(bounded.search(&s,q(),Some(&ax)),Err(KnowledgeSearchError::Limit("search path edges"))));
        assert!(matches!(new.search(&s,q(),Some(&ax)),Err(KnowledgeSearchError::ForeignSnapshot)));
    }
}


/// Search and compilation share one immutable snapshot. The caller must
/// explicitly supply protected material; ranking never assigns authority.
#[derive(Clone,Copy,Debug)]
pub struct SearchCompileLimits{
    pub cognitive:CognitiveLimits,
    pub max_path_edges:usize,
    pub max_receipt_key_bytes:usize,
}
#[derive(Debug)]
pub enum SearchCompileError{
    Search(KnowledgeSearchError),Cognitive(CognitiveError),
    Invalid(&'static str),Limit(&'static str),
}
impl From<KnowledgeSearchError> for SearchCompileError{
    fn from(e:KnowledgeSearchError)->Self{Self::Search(e)}
}
impl From<CognitiveError> for SearchCompileError{
    fn from(e:CognitiveError)->Self{Self::Cognitive(e)}
}
#[derive(Debug)]
pub struct SearchCompileResult{
    pub search:KnowledgeSearchResult,
    pub cognitive:CognitivePlan,
    pub receipt_path_edges:usize,
    pub receipt_key_bytes:usize,
}
impl KnowledgeSearchIndex{
    /// Compose the existing search and exact cognitive planner. Hits are
    /// optional C2 (lexical) or C3 (graph-only). Explicit candidates override
    /// defaults even if classified C5, whether or not they match the query.
    /// Paths are source handles in the receipt, not claims that the entire
    /// path was admitted into the working context.
    pub fn compile_context(&self,store:&VersionStore,query:KnowledgeSearchQuery<'_>,
        associations:Option<&AssociationIndex>,profile:&str,explicit:&[CognitiveCandidate],
        known:&BTreeSet<VersionDigest>,limits:SearchCompileLimits)
        ->std::result::Result<SearchCompileResult,SearchCompileError>{
        let cap=limits.cognitive.plan.max_candidates;
        if explicit.len()>cap{return Err(SearchCompileError::Limit("explicit candidates"));}
        let mut candidates=BTreeMap::<ObjectKey,CognitiveCandidate>::new();
        for candidate in explicit{
            if candidates.insert(candidate.revision.key.clone(),candidate.clone()).is_some(){
                return Err(SearchCompileError::Invalid("duplicate explicit candidate"));
            }
        }
        let search=self.search(store,query,associations)?;
        let mut path_edges=0usize;
        let mut key_bytes=0usize;
        let charge_receipt=|total:&mut usize,n:usize,max:usize,label:&'static str|
            ->std::result::Result<(),SearchCompileError>{
            let next=total.checked_add(n).ok_or(SearchCompileError::Limit(label))?;
            if next>max{return Err(SearchCompileError::Limit(label));}
            *total=next;Ok(())
        };
        for candidate in explicit{
            charge_receipt(&mut key_bytes,candidate.revision.key.name.len(),
                limits.max_receipt_key_bytes,"search receipt keys")?;
        }
        for (rank,hit) in search.hits.iter().enumerate(){
            charge_receipt(&mut key_bytes,hit.revision.key.name.len(),
                limits.max_receipt_key_bytes,"search receipt keys")?;
            if let Some(path)=&hit.path{
                charge_receipt(&mut path_edges,path.edges.len(),limits.max_path_edges,"search receipt paths")?;
                charge_receipt(&mut key_bytes,path.seed.key.name.len(),limits.max_receipt_key_bytes,"search receipt keys")?;
                for edge in &path.edges{
                    for key in [&edge.revision.key,&edge.parent,&edge.relation.key]{
                        charge_receipt(&mut key_bytes,key.name.len(),limits.max_receipt_key_bytes,"search receipt keys")?;
                    }
                }
            }
            if let Some(old)=candidates.get(&hit.revision.key){
                if old.revision!=hit.revision{
                    return Err(CognitiveError::StaleRevision(hit.revision.key.clone()).into());
                }
                continue;
            }
            if candidates.len()>=cap{return Err(SearchCompileError::Limit("combined candidates"));}
            let criticality=if hit.matched_terms>0||hit.explicit_seed{Criticality::C2}else{Criticality::C3};
            let relevance=u32::MAX.saturating_sub(u32::try_from(rank).unwrap_or(u32::MAX));
            candidates.insert(hit.revision.key.clone(),CognitiveCandidate{
                revision:hit.revision.clone(),criticality,relevance,
            });
        }
        let candidates:Vec<_>=candidates.into_values().collect();
        let cognitive=store.plan_cognitive_context(self.at,profile,&candidates,known,limits.cognitive)?;
        Ok(SearchCompileResult{search,cognitive,receipt_path_edges:path_edges,receipt_key_bytes:key_bytes})
    }
}

#[cfg(test)]
mod compile_tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::Fact,s)}
    fn caps(bytes:usize)->SearchCompileLimits{
        SearchCompileLimits{cognitive:CognitiveLimits{plan:ContextPlanLimits::default(),max_expanded_payload_bytes:bytes},
            max_path_edges:1024,max_receipt_key_bytes:1024*1024}
    }
    fn query()->KnowledgeSearchQuery<'static>{
        KnowledgeSearchQuery{text:"needle",matching:SearchMatch::All,kind:None,seed:None,
            graph_depth:0,graph_neighbors:0,direction:AssociationDirection::Both,label:None,limit:10}
    }
    #[test]
    fn protected_nonmatches_and_explicit_noise_override_search(){
        let mut s=VersionStore::new();
        let at=s.commit("main",s.genesis(),vec![
            Edit::Put(k("constraint"),b"must".to_vec()),
            Edit::Put(k("a"),b"needle".to_vec()),
            Edit::Put(k("b"),b"needle".to_vec())],"facts").unwrap();
        let index=s.knowledge_search_index(at,KnowledgeSearchLimits::default()).unwrap();
        let explicit=[
            CognitiveCandidate{revision:s.revision(at,&k("constraint")).unwrap(),criticality:Criticality::C0,relevance:0},
            CognitiveCandidate{revision:s.revision(at,&k("a")).unwrap(),criticality:Criticality::C5,relevance:u32::MAX},
        ];
        let result=index.compile_context(&s,query(),None,"worker",&explicit,&BTreeSet::new(),caps(10)).unwrap();
        assert_eq!(result.search.hits.len(),2);
        assert_eq!(result.cognitive.plan.package.manifest().roots(),&BTreeSet::from([k("constraint"),k("b")]));
        assert!(result.cognitive.receipt.iter().any(|r|r.candidate.revision.key==k("a")&&r.disposition==CognitiveDisposition::Noise));
        assert!(index.compile_context(&s,query(),None,"worker",&explicit,&BTreeSet::new(),caps(3)).is_err());
    }
    #[test]
    fn historical_path_handles_survive_budget_folding(){
        let mut s=VersionStore::new();
        let at=s.commit("main",s.genesis(),vec![Edit::Put(k("a"),b"needle".to_vec()),
            Edit::Put(k("b"),b"other".to_vec())],"facts").unwrap();
        let a=Association{source:s.revision(at,&k("a")).unwrap(),target:s.revision(at,&k("b")).unwrap(),label:"related".into()};
        let head=s.write_association("main",at,&a,AssociationLimits::default()).unwrap().commit;
        let l=KnowledgeSearchLimits::default();
        let index=s.knowledge_search_index(head,l).unwrap();
        let associations=s.association_index(head,l.association).unwrap();
        let q=||KnowledgeSearchQuery{graph_depth:1,graph_neighbors:10,..query()};
        let result=index.compile_context(&s,q(),Some(&associations),"worker",&[],&BTreeSet::new(),caps(6)).unwrap();
        assert_eq!(result.receipt_path_edges,1);
        assert_eq!(result.cognitive.plan.package.manifest().roots(),&BTreeSet::from([k("a")]));
        let path=result.search.hits[1].path.as_ref().unwrap();
        let relation=&path.edges[0].relation;
        assert_eq!(&s.revision(head,&relation.key).unwrap(),relation);
        let mut tight=caps(6);tight.max_path_edges=0;
        assert!(matches!(index.compile_context(&s,q(),Some(&associations),"worker",&[],&BTreeSet::new(),tight),
            Err(SearchCompileError::Limit(_))));
        assert_eq!(s.head("main").unwrap(),head);
    }
}
