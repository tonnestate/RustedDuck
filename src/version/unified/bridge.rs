//! Explicit two-way bridge between SQL snapshots and versioned knowledge.
//! Observations are historical evidence, not live truth or a proof of
//! SQL semantics. The query executes once against the private staged DB.
use super::*;
use crate::version::protocol::{encode_sql_observation,decode_sql_observation,sql_observation_reply};

pub(super) fn project(db:&mut Database,store:&VersionStore,at:CommitId,
    include_payload:bool,l:UnifiedLimits)->Result<KnowledgeSqlStats>{
    project_between(db,store,at,None,include_payload,l)
}
fn project_between(db:&mut Database,store:&VersionStore,at:CommitId,before:Option<CommitId>,
    include_payload:bool,l:UnifiedLimits)->Result<KnowledgeSqlStats>{
    let d=KnowledgeSqlLimits::default();
    let caps=KnowledgeSqlLimits{sql:l.sql,knowledge:l.batch.json.context.knowledge,
        max_payload_bytes:d.max_payload_bytes.min(l.batch.json.context.max_logical_payload_bytes),..d};
    let projection=store.knowledge_sql_view_between(at,before,include_payload,caps).map_err(|e|match e{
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
    sql:&str,l:UnifiedLimits,warm:&crate::database::storage::PairedLaneMemo,
    memo:&mut crate::database::knowledge_view::PairedResultMemo,payload_budget:usize,reply_budget:usize)->Result<String>{
    // Check branch authority before executing the SELECT. The paired
    // transaction independently checks its entire generation token.
    let head=store.head(branch).map_err(MemoryJsonError::Version)?;
    if head!=expected{return Err(UnifiedError::StaleRevision);}
    if l.batch.json.max_edits<1{return Err(UnifiedError::Limit("observation edits"));}
    let snapshot=db.paired_snapshot_digest(l.max_sql_file_bytes)?;
    let (tables,columns,blocks)=freshness::observation_tables(db,sql,l,warm)?;
    let (result,result_stats)=db.paired_incremental_select(sql,blocks.as_ref(),memo)?;
    let max=payload_budget.min(l.archive.max_payload_bytes)
        .min(l.batch.json.context.max_logical_payload_bytes);
    let bytes=encode_sql_observation(sql,&snapshot,tables.as_ref(),columns.as_ref(),blocks.as_ref(),&result,max)?;
    // Admit only records that future bounded audit/recheck can parse.
    decode_sql_observation(&bytes)?;
    let key=ObjectKey::new(ObjectKind::Source,format!("sql-observation:{}",hex(&VersionStore::payload_digest(&bytes))));
    let revision=Revision::from_payload(key.clone(),&bytes).map_err(MemoryJsonError::Knowledge)?;
    if let Some(old)=store.get(expected,&key).map_err(MemoryJsonError::Version)?{
        if old!=bytes.as_slice(){return Err(UnifiedError::Invalid("observation identity collision"));}
        return Ok(sql_observation_reply(expected,&revision,false,result_stats,reply_budget)?);
    }
    // Reserve the complete response before the staged commit, using the
    // next local commit ID. A failure still discards the entire batch.
    let next=CommitId(store.commit_count());
    let reply=sql_observation_reply(next,&revision,true,result_stats,reply_budget)?;
    let at=store.commit(branch,expected,vec![Edit::Put(key,bytes)],"capture SQL observation")
        .map_err(MemoryJsonError::Version)?;
    if at!=next{return Err(UnifiedError::Invalid("observation commit identity"));}
    Ok(reply)
}

// Expose the cross-domain overlay separately from the native knowledge
// audit. A NULL snapshot match denotes a downstream object, not a source.
fn install_freshness(db:&mut Database,report:&SqlFreshnessReport,stats:&mut KnowledgeSqlStats,l:UnifiedLimits)->Result<()>{
    use crate::database::{Value,LogicalType};
    let d=KnowledgeSqlLimits::default();
    let mut keys=BTreeMap::new();
    for o in &report.observations{keys.insert(o.source.key.clone(),(Some(o),o.review_state,false));}
    for o in &report.affected{
        let item=keys.entry(o.key.clone()).or_insert((None,o.review_state,false));
        item.2=true;
    }
    let mut rows=Vec::new();
    for (key,(observation,review,affected)) in keys{
        if rows.len()>=l.sql.max_table_rows{return Err(UnifiedError::Limit("freshness projection rows"));}
        charge(&mut stats.rows,1,d.max_rows,"freshness projection rows")?;
        let kind=match key.kind{
            ObjectKind::Fact=>"fact",ObjectKind::Rule=>"rule",ObjectKind::Theorem=>"theorem",
            ObjectKind::Proof=>"proof",ObjectKind::Witness=>"witness",ObjectKind::Constraint=>"constraint",
            ObjectKind::Procedure=>"procedure",ObjectKind::State=>"state",ObjectKind::Obligation=>"obligation",
            ObjectKind::Source=>"source",ObjectKind::Relation=>"relation",
        };
        let state=match review{
            ReviewState::Current=>"current",ReviewState::Untracked=>"untracked",ReviewState::NeedsReview=>"needs_review",
            ReviewState::DeclaredRefuted=>"declared_refuted",ReviewState::Missing=>"missing",
        };
        let text=|s:&str|Value::Text(Arc::from(s));
        let row=vec![text(kind),text(&key.name),text(state),Value::Boolean(affected),
            observation.map_or(Value::Null,|o|Value::Boolean(o.snapshot_matches)),
            observation.map_or(Value::Null,|o|text(&hex(&o.captured_snapshot))),
            observation.map_or(Value::Null,|o|Value::Boolean(o.dependencies_match)),
            observation.map_or(Value::Null,|o|Value::Boolean(o.table_scoped)),
            observation.map_or(Value::Null,|o|Value::Boolean(o.column_scoped)),
            observation.map_or(Value::Null,|o|Value::Boolean(o.block_scoped)),
            observation.and_then(|o|o.schema_matches).map_or(Value::Null,Value::Boolean),
            observation.and_then(|o|o.changed_blocks.as_ref()).map_or(Value::Null,|v|Value::Integer(v.len() as i128))];
        for v in &row{
            let bytes=match v{Value::Text(s)=>s.len(),Value::Boolean(_)=>1,Value::Integer(_)=>16,_=>0};
            charge(&mut stats.cell_bytes,bytes,d.max_cell_bytes,"freshness projection bytes")?;
        }
        rows.push(row);
    }
    const T:LogicalType=LogicalType::Varchar;
    const B:LogicalType=LogicalType::Boolean;
    db.install_snapshot_relation("knowledge_sql_freshness",&[
        ("object_kind",T),("object_name",T),("review_state",T),("needs_sql_review",B),
        ("snapshot_matches",B),("captured_snapshot",T),("dependencies_match",B),("table_scoped",B),("column_scoped",B),("block_scoped",B),("schema_matches",B),
        ("changed_block_count",LogicalType::BigInt)],rows)?;
    Ok(())
}

impl UnifiedDatabase{
    /// Join ordinary SQL tables with the native knowledge projection
    /// tables at an explicit historical memory commit. All tables are
    /// detached from the same authoritative paired generation.
    pub fn query_federated_sql(&self,at:CommitId,include_payload:bool,sql:&str)
        ->Result<(ResultSet,KnowledgeSqlStats)>{
        self.query_federated_sql_between(at,None,include_payload,sql)
    }
    pub fn query_federated_sql_between(&self,at:CommitId,before:Option<CommitId>,include_payload:bool,sql:&str)
        ->Result<(ResultSet,KnowledgeSqlStats)>{
        let (mut db,store)=self.read_pair()?;
        let report=self.audit_verified_pair(&db,&store,at,KnowledgeSqlLimits::default().max_rows)?;
        let mut stats=project_between(&mut db,&store,at,before,include_payload,self.limits)?;
        install_freshness(&mut db,&report,&mut stats,self.limits)?;
        Ok((db.execute_snapshot_select(sql)?,stats))
    }
}
