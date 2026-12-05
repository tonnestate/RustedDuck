//! Conservative cross-domain freshness overlay. A changed SQL snapshot
//! requests review; it does not refute historical observations or prove that
//! their query results changed. No stored SQL executes during an audit.
use super::*;
use crate::database::storage::{PairedBlockCache,PairedBlockPins,PairedLaneMemo};
use crate::version::protocol::{decode_sql_observation,encode_sql_observation};

const PREFIX:&str="sql-observation:";

#[derive(Clone,Debug)]
pub struct SqlObservationStatus{
    pub source:Revision,
    pub captured_snapshot:VersionDigest,
    pub snapshot_matches:bool,
    /// Effective dependency freshness, distinct from full snapshot equality.
    pub dependencies_match:bool,
    pub table_scoped:bool,
    pub table_count:usize,
    pub column_scoped:bool,
    pub column_count:usize,
    pub block_scoped:bool,
    pub schema_matches:Option<bool>,
    /// Zero-based positions in the ordered native block sequence.
    pub changed_blocks:Option<Vec<usize>>,
    pub review_state:ReviewState,
}
#[derive(Clone,Debug)]
pub struct SqlAffectedObject{
    pub key:ObjectKey,
    pub review_state:ReviewState,
}
#[derive(Clone,Debug)]
pub struct SqlFreshnessReport{
    pub revision:UnifiedRevision,
    pub knowledge_commit:CommitId,
    pub sql_snapshot:VersionDigest,
    pub observations:Vec<SqlObservationStatus>,
    /// Stale sources and their declared downstream dependency closure.
    pub affected:Vec<SqlAffectedObject>,
    pub scanned_observation_bytes:usize,
    pub checked_tables:usize,
    pub hashed_table_bytes:u64,
    pub checked_column_scopes:usize,
    pub hashed_lane_blocks:usize,
    pub reused_lane_blocks:usize,
    pub warm_lane_blocks:usize,
    /// Best-effort durable memo for the current SQL identity.
    pub lane_memo_persisted:bool,
}
#[derive(Clone,Debug)]
pub struct SqlObservationCheck{
    pub revision:UnifiedRevision,
    pub knowledge_commit:CommitId,
    pub source:Revision,
    pub captured_snapshot:VersionDigest,
    pub current_snapshot:VersionDigest,
    /// Exact ordered typed-result encoding equality at recheck time.
    /// No assertion about semantic equivalence or future executions.
    pub result_matches:bool,
    pub result_stats:crate::database::PairedResultStats,
}
pub(super) fn decode(store:&VersionStore,at:CommitId,key:&ObjectKey,l:UnifiedLimits)
    ->Result<(Revision,VersionDigest,String,Option<BTreeMap<String,VersionDigest>>,Option<BTreeSet<String>>,Option<PairedBlockPins>)>{
    if key.kind!=ObjectKind::Source||!key.name.starts_with(PREFIX){
        return Err(UnifiedError::Json(MemoryJsonError::Invalid("SQL observation key")));
    }
    let bytes=store.get(at,key).map_err(MemoryJsonError::Version)?
        .ok_or(UnifiedError::Json(MemoryJsonError::Invalid("missing SQL observation")))?;
    if bytes.len()>l.archive.max_payload_bytes||bytes.len()>l.batch.json.context.max_logical_payload_bytes{
        return Err(UnifiedError::Limit("SQL observation bytes"));
    }
    let revision=store.revision(at,key).map_err(MemoryJsonError::Knowledge)?;
    if key.name!=format!("{PREFIX}{}",hex(&revision.digest)){
        return Err(UnifiedError::Json(MemoryJsonError::Invalid("SQL observation content identity")));
    }
    let (snapshot,sql,tables,columns,blocks)=decode_sql_observation(bytes)?;
    Ok((revision,snapshot,sql,tables,columns,blocks))
}
// Hash each referenced table at most once in an audit, with a shared
// encoded-byte cap. Missing tables are cached too. Do not execute SQL.
struct TableDigestCache<'a>{
    values:BTreeMap<(String,Option<BTreeSet<String>>),Option<VersionDigest>>,
    max:u64,used:u64,
    block_cache:PairedBlockCache<'a>,
    block_values:BTreeMap<(String,BTreeSet<String>),Option<Arc<PairedBlockPins>>>,
    retained_block_bytes:usize,
}
impl<'a> TableDigestCache<'a>{
    fn new(db:&'a Database,max:u64)->Self{
        Self{values:BTreeMap::new(),max,used:0,block_cache:PairedBlockCache::new(db),
            block_values:BTreeMap::new(),retained_block_bytes:0}
    }
    fn with_warm(db:&'a Database,max:u64,warm:&'a PairedLaneMemo)->Self{
        let mut cache=Self::new(db,max);cache.block_cache=PairedBlockCache::with_warm(db,warm);cache
    }
    fn get_blocks(&mut self,name:&str,columns:&BTreeSet<String>)->Result<Option<Arc<PairedBlockPins>>>{
        let key=(name.to_owned(),columns.clone());
        if let Some(value)=self.block_values.get(&key){return Ok(value.clone());}
        let value=self.block_cache.fingerprint(name,columns,self.max-self.used)?.map(Arc::new);
        let bytes=value.as_ref().map_or(0,|p|p.blocks.len().saturating_mul(32))
            .saturating_add(name.len()).saturating_add(columns.iter().map(|c|c.len().saturating_add(32)).sum::<usize>())
            .saturating_add(128);
        charge(&mut self.retained_block_bytes,bytes,32*1024*1024,"block scope cache bytes")?;
        self.block_values.insert(key,value.clone());Ok(value)
    }
    fn get(&mut self,db:&Database,name:&str,columns:Option<&BTreeSet<String>>)->Result<Option<VersionDigest>>{
        let key=(name.to_owned(),columns.cloned());
        if let Some(value)=self.values.get(&key){return Ok(*value);}
        let fingerprint=match columns{
            Some(columns)=>db.paired_column_digest(name,columns,self.max-self.used-self.block_cache.bytes)?,
            None=>db.paired_table_digest(name,self.max-self.used-self.block_cache.bytes)?,
        };
        let value=match fingerprint{
            None=>None,
            Some((digest,bytes))=>{
                self.used=self.used.checked_add(bytes).ok_or(UnifiedError::Limit("table digest bytes"))?;
                if self.used>self.max{return Err(UnifiedError::Limit("table digest bytes"));}
                Some(digest)
            }
        };
        self.values.insert(key,value);Ok(value)
    }
}
pub(super) fn observation_tables(db:&Database,sql:&str,l:UnifiedLimits,warm:&PairedLaneMemo)
    ->Result<(Option<BTreeMap<String,VersionDigest>>,Option<BTreeSet<String>>,Option<PairedBlockPins>)>{
    let Some(names)=db.paired_select_tables(sql)else{return Ok((None,None,None));};
    if names.is_empty()||names.len()>l.sql.max_tables.min(4096){return Ok((None,None,None));}
    let mut cache=TableDigestCache::with_warm(db,l.max_sql_file_bytes,warm);
    if let Some((table,columns))=db.paired_select_columns(sql){
        if let Some(pins)=cache.get_blocks(&table,&columns)?{
            return Ok((Some(BTreeMap::from([(table,pins.root())])),Some(columns),Some((*pins).clone())));
        }
        // Large block sequences or an unavailable V4 scope retain V3.
        if let Some(digest)=cache.get(db,&table,Some(&columns))?{
            return Ok((Some(BTreeMap::from([(table,digest)])),Some(columns),None));
        }
    }
    let mut tables=BTreeMap::new();
    for name in names{
        if name.len()>65536{return Ok((None,None,None));}
        let Some(digest)=cache.get(db,&name,None)?else{return Ok((None,None,None));};
        tables.insert(name,digest);
    }
    Ok((Some(tables),None,None))
}
pub(super) fn audit(db:&Database,store:&VersionStore,revision:UnifiedRevision,at:CommitId,
    max_entries:usize,l:UnifiedLimits,warm:&PairedLaneMemo)->Result<(SqlFreshnessReport,PairedLaneMemo)>{
    let limits=l.batch.json.context.knowledge;
    let snapshot=store.get_commit(at).map_err(MemoryJsonError::Version)?.snapshot();
    let review=store.audit_knowledge(at,limits).map_err(MemoryJsonError::Knowledge)?;
    let sql_snapshot=db.paired_snapshot_digest(l.max_sql_file_bytes)?;
    let mut observations=Vec::new();let mut seeds=BTreeSet::new();
    let mut scanned_observation_bytes=0usize;
    let mut table_cache=TableDigestCache::with_warm(db,l.max_sql_file_bytes,warm);
    let max_entries=max_entries.min(limits.max_objects);
    let mut diagnostic_bytes=0usize;
    for (key,id) in snapshot.iter(){
        if key.kind!=ObjectKind::Source||!key.name.starts_with(PREFIX){continue;}
        if observations.len()>=max_entries{return Err(UnifiedError::Limit("observation entries"));}
        let size=store.content(*id).ok_or(UnifiedError::Invalid("observation content"))?.len();
        charge(&mut scanned_observation_bytes,size,limits.max_hashed_payload_bytes,"observation scan bytes")?;
        let (source,captured_snapshot,sql,tables,columns,blocks)=decode(store,at,key,l)?;
        let snapshot_matches=captured_snapshot==sql_snapshot;
        let table_scoped=tables.is_some();
        let table_count=tables.as_ref().map_or(0,BTreeMap::len);
        let column_scoped=columns.is_some();
        let column_count=columns.as_ref().map_or(0,BTreeSet::len);
        let block_scoped=blocks.is_some();
        let mut schema_matches=None;let mut changed_blocks=None;
        let dependencies_match=match (&tables,&columns,&blocks){
            (None,None,None)=>snapshot_matches,
            (Some(pins),Some(columns),Some(previous))=>{
                match db.paired_select_columns(&sql){
                    Some((name,current)) if &current==columns&&pins.len()==1&&pins.contains_key(&name)=>{
                        match table_cache.get_blocks(&name,columns)?{
                            Some(current)=>{
                                schema_matches=Some(previous.schema==current.schema);
                                let n=previous.blocks.len().max(current.blocks.len());
                                let mut changed=Vec::new();
                                for i in 0..n{
                                    if previous.blocks.get(i)!=current.blocks.get(i){
                                        charge(&mut diagnostic_bytes,std::mem::size_of::<usize>(),
                                            limits.max_hashed_payload_bytes,"block diagnostic bytes")?;
                                        changed.push(i);
                                    }
                                }
                                let matches=previous==current.as_ref();
                                changed_blocks=Some(changed);
                                matches
                            }
                            None=>false,
                        }
                    }
                    _=>false,
                }
            }
            (Some(pins),Some(columns),None)=>{
                match db.paired_select_columns(&sql){
                    Some((name,current)) if &current==columns&&pins.len()==1&&pins.contains_key(&name)=>
                        table_cache.get(db,&name,Some(columns))?==pins.get(&name).copied(),
                    _=>false,
                }
            }
            (Some(pins),None,None)=>{
                // Re-derive names from the current native parser: a partial
                // or no-longer-supported scope must not clear stale evidence.
                match db.paired_select_tables(&sql){
                    Some(names) if names.iter().eq(pins.keys())=>{
                        let mut matches=true;
                        for (name,digest) in pins{
                            if table_cache.get(db,name,None)?!=Some(*digest){matches=false;}
                        }
                        matches
                    }
                    _=>false,
                }
            }
            _=>false,
        };
        if !dependencies_match{seeds.insert(key.clone());}
        let review_state=review.states.get(key).copied().unwrap_or(ReviewState::Missing);
        observations.push(SqlObservationStatus{source,captured_snapshot,snapshot_matches,dependencies_match,
            table_scoped,table_count,column_scoped,column_count,block_scoped,schema_matches,changed_blocks,review_state});
    }
    // The existing audit has already bounded the graph. Traverse only
    // declared edges, never inferred relationships or arbitrary SQL.
    let closure=review.affected_by(seeds);
    if closure.len()>max_entries{return Err(UnifiedError::Limit("SQL affected entries"));}
    let affected=closure.into_iter().map(|key|{
        let review_state=review.states.get(&key).copied().unwrap_or(ReviewState::Missing);
        SqlAffectedObject{key,review_state}
    }).collect();
    let report=SqlFreshnessReport{revision,knowledge_commit:at,sql_snapshot,observations,affected,scanned_observation_bytes,
        checked_tables:table_cache.values.keys().map(|(name,_)|name)
            .chain(table_cache.block_values.keys().map(|(name,_)|name)).collect::<BTreeSet<_>>().len(),
        hashed_table_bytes:table_cache.used+table_cache.block_cache.bytes,
        checked_column_scopes:table_cache.values.keys().filter(|(_,columns)|columns.is_some()).count()+table_cache.block_values.len(),
        hashed_lane_blocks:table_cache.block_cache.lane_blocks,reused_lane_blocks:table_cache.block_cache.reused_lane_blocks,
        warm_lane_blocks:table_cache.block_cache.warm_lane_blocks,lane_memo_persisted:false};
    Ok((report,table_cache.block_cache.into_memo()))
}


/// Refresh only an explicitly selected source. Rebind selected ordinary
/// facts only when the ordered, typed result is exactly unchanged.
/// Historical sources are retained, and other dependency edges are untouched.
pub(super) fn refresh(db:&mut Database,store:&mut VersionStore,input:&str,l:UnifiedLimits,
    warm:&PairedLaneMemo,memo:&mut crate::database::knowledge_view::PairedResultMemo,
    payload_budget:usize,reply_budget:usize)->Result<String>{
    use crate::version::protocol::{decode_sql_refresh_request,sql_refresh_reply};
    let request=decode_sql_refresh_request(input,l.batch.json)?;
    let at=request.expected;
    if request.branch.len()>l.archive.max_string_bytes{return Err(UnifiedError::Limit("branch name"));}
    if store.head(&request.branch).map_err(MemoryJsonError::Version)?!=at{
        return Err(UnifiedError::StaleRevision);
    }
    let (previous,captured_snapshot,recorded_sql,previous_tables,previous_columns,previous_blocks)=decode(store,at,&request.source.key,l)?;
    if previous!=request.source||recorded_sql!=request.sql{return Err(UnifiedError::StaleRevision);}
    let knowledge_limits=l.batch.json.context.knowledge;
    let review=store.audit_knowledge(at,knowledge_limits).map_err(MemoryJsonError::Knowledge)?;
    // Historical observations are raw sources, not derived or refuted claims.
    if review.states.get(&previous.key)!=Some(&ReviewState::Untracked){
        return Err(UnifiedError::Json(MemoryJsonError::Invalid("SQL refresh source must be untracked")));
    }
    let current_snapshot=db.paired_snapshot_digest(l.max_sql_file_bytes)?;
    let (current_tables,current_columns,current_blocks)=observation_tables(db,&request.sql,l,warm)?;
    let (result,result_stats)=db.paired_incremental_select(&request.sql,current_blocks.as_ref(),memo)?;
    let max=l.archive.max_payload_bytes.min(l.batch.json.context.max_logical_payload_bytes);
    let comparison=encode_sql_observation(&request.sql,&captured_snapshot,previous_tables.as_ref(),previous_columns.as_ref(),previous_blocks.as_ref(),&result,max)?;
    let stored=store.get(at,&previous.key).map_err(MemoryJsonError::Version)?
        .ok_or(UnifiedError::Invalid("SQL observation disappeared"))?;
    let result_matches=comparison.as_slice()==stored;
    drop(comparison);
    // Never preserve the validity of a claim from changed evidence simply
    // by substituting the source revision. A separate derivation is needed.
    if !result_matches&&!request.targets.is_empty(){
        return Err(UnifiedError::Json(MemoryJsonError::Invalid("changed SQL result cannot rebind facts")));
    }
    let bytes=encode_sql_observation(&request.sql,&current_snapshot,current_tables.as_ref(),current_columns.as_ref(),current_blocks.as_ref(),&result,max)?;
    decode_sql_observation(&bytes)?;
    let key=ObjectKey::new(ObjectKind::Source,format!("{PREFIX}{}",hex(&VersionStore::payload_digest(&bytes))));
    let source=Revision::from_payload(key.clone(),&bytes).map_err(MemoryJsonError::Knowledge)?;
    let created=match store.get(at,&key).map_err(MemoryJsonError::Version)?{
        Some(existing)=>{
            if existing!=bytes.as_slice(){return Err(UnifiedError::Invalid("SQL observation identity collision"));}
            if review.states.get(&key)!=Some(&ReviewState::Untracked){
                return Err(UnifiedError::Json(MemoryJsonError::Invalid("replacement source must be untracked")));
            }
            false
        }
        None=>true,
    };
    let mut edits=Vec::new();let mut rebound=Vec::new();let mut edit_bytes=0usize;
    if created{
        charge(&mut edit_bytes,bytes.len(),payload_budget,"SQL refresh payload bytes")?;
        edits.push(Edit::Put(key,bytes));
    }
    for target in &request.targets{
        if target.key.kind!=ObjectKind::Fact||target.key.name.starts_with("mvc:"){
            return Err(UnifiedError::Json(MemoryJsonError::Invalid("SQL refresh target must be an ordinary fact")));
        }
        let actual=store.revision(at,&target.key).map_err(MemoryJsonError::Knowledge)?;
        if actual!=*target||review.states.get(&target.key)!=Some(&ReviewState::Current){
            return Err(UnifiedError::StaleRevision);
        }
        let meta=knowledge::metadata_key(0,&target.key);
        let raw=store.get(at,&meta).map_err(MemoryJsonError::Version)?
            .ok_or(UnifiedError::Invalid("SQL refresh missing derivation"))?;
        let knowledge::Record::Derivation(mut derivation)=knowledge::decode(&meta,raw).map_err(MemoryJsonError::Knowledge)? else{
            return Err(UnifiedError::Invalid("SQL refresh expected derivation"));
        };
        if derivation.target!=*target{
            return Err(UnifiedError::StaleRevision);
        }
        let Some(index)=derivation.premises.iter().position(|p|p==&previous)else{
            return Err(UnifiedError::Json(MemoryJsonError::Invalid("SQL refresh target lacks exact direct source premise")));
        };
        if previous==source{continue;}
        if derivation.premises.iter().any(|p|p.key==source.key){
            return Err(UnifiedError::Json(MemoryJsonError::Invalid("SQL refresh duplicate replacement premise")));
        }
        derivation.premises[index]=source.clone();
        let edit=derivation.into_edit().map_err(MemoryJsonError::Knowledge)?;
        if let Edit::Put(_,ref payload)=edit{
            charge(&mut edit_bytes,payload.len(),payload_budget,"SQL refresh payload bytes")?;
        }
        edits.push(edit);rebound.push(target.clone());
    }
    if edits.len()>l.batch.json.max_edits{return Err(UnifiedError::Limit("SQL refresh edits"));}
    let next=if edits.is_empty(){at}else{CommitId(store.commit_count())};
    let reply=sql_refresh_reply(next,&previous,&source,result_matches,&rebound,created,result_stats,reply_budget)?;
    if edits.is_empty(){return Ok(reply);}
    let committed=store.commit(&request.branch,at,edits,"refresh selected SQL observation")
        .map_err(MemoryJsonError::Version)?;
    if committed!=next{return Err(UnifiedError::Invalid("SQL refresh commit identity"));}
    // The entire enclosing batch is still private. Fail closed if new
    // metadata violates graph bounds or any rebound target is not current.
    let after=store.audit_knowledge(committed,knowledge_limits).map_err(MemoryJsonError::Knowledge)?;
    if after.states.get(&source.key)!=Some(&ReviewState::Untracked)||
        rebound.iter().any(|r|after.states.get(&r.key)!=Some(&ReviewState::Current)){
        return Err(UnifiedError::Invalid("SQL refresh postcondition"));
    }
    Ok(reply)
}

impl UnifiedDatabase{
    /// Diagnose freshness against the current relational snapshot and
    /// an explicit historical knowledge commit, without mutating either.
    pub fn audit_sql_freshness(&self,at:CommitId,max_entries:usize)->Result<SqlFreshnessReport>{
        let (db,store)=self.read_pair()?;
        self.audit_verified_pair(&db,&store,at,max_entries)
    }
    /// Called only on a freshly verified authoritative pair. Never accept
    /// a caller-owned Database or a staged mutation as a warm-cache source.
    pub(super) fn audit_verified_pair(&self,db:&Database,store:&VersionStore,at:CommitId,max_entries:usize)
        ->Result<SqlFreshnessReport>{
        let revision=self.revision()?;
        let mut warm=self.lane_memo.lock().unwrap_or_else(|e|e.into_inner());
        let (mut report,next)=audit(db,store,revision,at,max_entries,self.limits,&warm.memo)?;
        warm.replace(&self.root,self.head,next);
        report.lane_memo_persisted=warm.persisted;
        Ok(report)
    }
    /// Recheck a particular observation only with caller-supplied SQL
    /// identical to its recorded query. Stored text is never dispatched
    /// implicitly, even on a snapshot mismatch.
    pub fn recheck_sql_observation(&self,at:CommitId,source:&Revision,sql:&str)->Result<SqlObservationCheck>{
        let revision=self.revision()?;let l=self.limits;
        if sql.len()>l.batch.json.max_request_bytes{return Err(UnifiedError::Limit("SQL request bytes"));}
        let (mut db,store)=self.read_pair()?;
        let (actual,captured_snapshot,recorded_sql,tables,columns,blocks)=decode(&store,at,&source.key,l)?;
        if actual!=*source||recorded_sql!=sql{return Err(UnifiedError::StaleRevision);}
        let current_snapshot=db.paired_snapshot_digest(l.max_sql_file_bytes)?;
        let (result,result_stats)=self.evaluate_verified_sql(&mut db,sql)?;
        let max=l.archive.max_payload_bytes.min(l.batch.json.context.max_logical_payload_bytes);
        let encoded=encode_sql_observation(sql,&captured_snapshot,tables.as_ref(),columns.as_ref(),blocks.as_ref(),&result,max)?;
        let stored=store.get(at,&source.key).map_err(MemoryJsonError::Version)?
            .ok_or(UnifiedError::Invalid("observation disappeared"))?;
        Ok(SqlObservationCheck{revision,knowledge_commit:at,source:actual,captured_snapshot,current_snapshot,
            result_matches:encoded.as_slice()==stored,result_stats})
    }
}
