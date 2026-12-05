//! Explicit two-way bridge between SQL snapshots and versioned knowledge.
//! Observations are historical evidence, not live truth or a proof of
//! SQL semantics. The query executes once against the private staged DB.
use super::*;
use crate::version::protocol::{encode_sql_observation,decode_sql_observation,sql_observation_reply};

pub(super) fn project(db:&mut Database,store:&VersionStore,at:CommitId,
    include_payload:bool,l:UnifiedLimits)->Result<KnowledgeSqlStats>{
    let d=KnowledgeSqlLimits::default();
    let caps=KnowledgeSqlLimits{sql:l.sql,knowledge:l.batch.json.context.knowledge,
        max_payload_bytes:d.max_payload_bytes.min(l.batch.json.context.max_logical_payload_bytes),..d};
    let projection=store.knowledge_sql_view(at,include_payload,caps).map_err(|e|match e{
        KnowledgeSqlError::Version(e)=>UnifiedError::Json(MemoryJsonError::Version(e)),
        KnowledgeSqlError::Knowledge(e)=>UnifiedError::Json(MemoryJsonError::Knowledge(e)),
        KnowledgeSqlError::Sql(e)=>UnifiedError::Sql(e),
        KnowledgeSqlError::Limit(s)=>UnifiedError::Limit(s),
        _=>UnifiedError::Json(MemoryJsonError::Invalid("knowledge projection")),
    })?;
    let stats=projection.stats();
    db.attach_knowledge_projection(projection.into_projection())?;
    Ok(stats)
}

pub(super) fn capture(db:&mut Database,store:&mut VersionStore,branch:&str,expected:CommitId,
    sql:&str,l:UnifiedLimits,payload_budget:usize,reply_budget:usize)->Result<String>{
    // Check branch authority before executing the SELECT. The paired
    // transaction independently checks its entire generation token.
    let head=store.head(branch).map_err(MemoryJsonError::Version)?;
    if head!=expected{return Err(UnifiedError::StaleRevision);}
    if l.batch.json.max_edits<1{return Err(UnifiedError::Limit("observation edits"));}
    let snapshot=db.paired_snapshot_digest(l.max_sql_file_bytes)?;
    let result=db.execute_snapshot_select(sql)?;
    let max=payload_budget.min(l.archive.max_payload_bytes)
        .min(l.batch.json.context.max_logical_payload_bytes);
    let bytes=encode_sql_observation(sql,&snapshot,&result,max)?;
    // Admit only records that future bounded audit/recheck can parse.
    decode_sql_observation(&bytes)?;
    let key=ObjectKey::new(ObjectKind::Source,format!("sql-observation:{}",hex(&VersionStore::payload_digest(&bytes))));
    let revision=Revision::from_payload(key.clone(),&bytes).map_err(MemoryJsonError::Knowledge)?;
    if let Some(old)=store.get(expected,&key).map_err(MemoryJsonError::Version)?{
        if old!=bytes.as_slice(){return Err(UnifiedError::Invalid("observation identity collision"));}
        return Ok(sql_observation_reply(expected,&revision,false,reply_budget)?);
    }
    // Reserve the complete response before the staged commit, using the
    // next local commit ID. A failure still discards the entire batch.
    let next=CommitId(store.commit_count());
    let reply=sql_observation_reply(next,&revision,true,reply_budget)?;
    let at=store.commit(branch,expected,vec![Edit::Put(key,bytes)],"capture SQL observation")
        .map_err(MemoryJsonError::Version)?;
    if at!=next{return Err(UnifiedError::Invalid("observation commit identity"));}
    Ok(reply)
}

impl UnifiedDatabase{
    /// Join ordinary SQL tables with the five native knowledge projection
    /// tables at an explicit historical memory commit. All tables are
    /// detached from the same authoritative paired generation.
    pub fn query_federated_sql(&self,at:CommitId,include_payload:bool,sql:&str)
        ->Result<(ResultSet,KnowledgeSqlStats)>{
        let (mut db,store)=self.read_pair()?;
        let stats=project(&mut db,&store,at,include_payload,self.limits)?;
        Ok((db.execute_snapshot_select(sql)?,stats))
    }
}
