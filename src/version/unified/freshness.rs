//! Conservative cross-domain freshness overlay. A changed SQL snapshot
//! requests review; it does not refute historical observations or prove that
//! their query results changed. No stored SQL executes during an audit.
use super::*;
use crate::version::protocol::{decode_sql_observation,encode_sql_observation};

const PREFIX:&str="sql-observation:";

#[derive(Clone,Debug)]
pub struct SqlObservationStatus{
    pub source:Revision,
    pub captured_snapshot:VersionDigest,
    pub snapshot_matches:bool,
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
}
fn decode(store:&VersionStore,at:CommitId,key:&ObjectKey,l:UnifiedLimits)
    ->Result<(Revision,VersionDigest,String)>{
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
    let (snapshot,sql)=decode_sql_observation(bytes)?;
    Ok((revision,snapshot,sql))
}
pub(super) fn audit(db:&Database,store:&VersionStore,revision:UnifiedRevision,at:CommitId,
    max_entries:usize,l:UnifiedLimits)->Result<SqlFreshnessReport>{
    let limits=l.batch.json.context.knowledge;
    let snapshot=store.get_commit(at).map_err(MemoryJsonError::Version)?.snapshot();
    let review=store.audit_knowledge(at,limits).map_err(MemoryJsonError::Knowledge)?;
    let sql_snapshot=db.paired_snapshot_digest(l.max_sql_file_bytes)?;
    let mut observations=Vec::new();let mut seeds=BTreeSet::new();
    let mut scanned_observation_bytes=0usize;
    let max_entries=max_entries.min(limits.max_objects);
    for (key,id) in snapshot.iter(){
        if key.kind!=ObjectKind::Source||!key.name.starts_with(PREFIX){continue;}
        if observations.len()>=max_entries{return Err(UnifiedError::Limit("observation entries"));}
        let size=store.content(*id).ok_or(UnifiedError::Invalid("observation content"))?.len();
        charge(&mut scanned_observation_bytes,size,limits.max_hashed_payload_bytes,"observation scan bytes")?;
        let (source,captured_snapshot,_)=decode(store,at,key,l)?;
        let snapshot_matches=captured_snapshot==sql_snapshot;
        if !snapshot_matches{seeds.insert(key.clone());}
        let review_state=review.states.get(key).copied().unwrap_or(ReviewState::Missing);
        observations.push(SqlObservationStatus{source,captured_snapshot,snapshot_matches,review_state});
    }
    // The existing audit has already bounded the graph. Traverse only
    // declared edges, never inferred relationships or arbitrary SQL.
    let closure=review.affected_by(seeds);
    if closure.len()>max_entries{return Err(UnifiedError::Limit("SQL affected entries"));}
    let affected=closure.into_iter().map(|key|{
        let review_state=review.states.get(&key).copied().unwrap_or(ReviewState::Missing);
        SqlAffectedObject{key,review_state}
    }).collect();
    Ok(SqlFreshnessReport{revision,knowledge_commit:at,sql_snapshot,observations,affected,scanned_observation_bytes})
}

impl UnifiedDatabase{
    /// Diagnose freshness against the current relational snapshot and
    /// an explicit historical knowledge commit, without mutating either.
    pub fn audit_sql_freshness(&self,at:CommitId,max_entries:usize)->Result<SqlFreshnessReport>{
        let revision=self.revision()?;
        let (db,store)=self.read_pair()?;
        audit(&db,&store,revision,at,max_entries,self.limits)
    }
    /// Recheck a particular observation only with caller-supplied SQL
    /// identical to its recorded query. Stored text is never dispatched
    /// implicitly, even on a snapshot mismatch.
    pub fn recheck_sql_observation(&self,at:CommitId,source:&Revision,sql:&str)->Result<SqlObservationCheck>{
        let revision=self.revision()?;let l=self.limits;
        if sql.len()>l.batch.json.max_request_bytes{return Err(UnifiedError::Limit("SQL request bytes"));}
        let (mut db,store)=self.read_pair()?;
        let (actual,captured_snapshot,recorded_sql)=decode(&store,at,&source.key,l)?;
        if actual!=*source||recorded_sql!=sql{return Err(UnifiedError::StaleRevision);}
        let current_snapshot=db.paired_snapshot_digest(l.max_sql_file_bytes)?;
        let result=db.execute_snapshot_select(sql)?;
        let max=l.archive.max_payload_bytes.min(l.batch.json.context.max_logical_payload_bytes);
        let encoded=encode_sql_observation(sql,&captured_snapshot,&result,max)?;
        let stored=store.get(at,&source.key).map_err(MemoryJsonError::Version)?
            .ok_or(UnifiedError::Invalid("observation disappeared"))?;
        Ok(SqlObservationCheck{revision,knowledge_commit:at,source:actual,captured_snapshot,current_snapshot,
            result_matches:encoded.as_slice()==stored})
    }
}
