//! Strict JSON-lines transport for the shared SQL/MVC coordinator.
//! All mutation replies reserve their complete envelope before publication.
use super::{Fields,Writer,array,unhex,write_knowledge_sql_value,MemoryJsonError};
use crate::json::{self,Kind,Node};
use crate::database::ResultSet;
use crate::version::{UnifiedDatabase,UnifiedRevision,UnifiedCommand,UnifiedReply,UnifiedError};
type Result<T>=std::result::Result<T,UnifiedError>;

fn invalid(s:&'static str)->UnifiedError{UnifiedError::Json(MemoryJsonError::Invalid(s))}
fn limit(s:&'static str)->UnifiedError{UnifiedError::Limit(s)}
fn parse_revision(node:&Node)->Result<UnifiedRevision>{
    let f=Fields::parse(node)?;f.allow(&["sequence","generation"])?;
    let sequence=f.text("sequence")?;
    if sequence.is_empty()||(sequence.len()>1&&sequence.starts_with('0'))||
        !sequence.bytes().all(|b|b.is_ascii_digit()){
        return Err(invalid("unified sequence"));
    }
    let sequence=sequence.parse::<u64>().map_err(|_|invalid("unified sequence"))?;
    let generation=f.text("generation")?;
    if generation.len()!=32{return Err(invalid("unified generation length"));}
    let generation=unhex(generation,16)?.try_into().map_err(|_|invalid("unified generation"))?;
    Ok(UnifiedRevision{sequence,generation})
}
fn write_revision(w:&mut Writer,r:UnifiedRevision)->Result<()>{
    w.raw("{\"sequence\":")?;w.string(&r.sequence.to_string())?;
    w.raw(",\"generation\":")?;w.hex(&r.generation)?;w.raw("}")?;Ok(())
}
fn begin(w:&mut Writer,r:UnifiedRevision)->Result<()>{
    w.raw("{\"ok\":true,\"revision\":")?;write_revision(w,r)
}
fn number(w:&mut Writer,key:&str,n:impl ToString)->Result<()>{
    w.raw(",")?;w.string(key)?;w.raw(":")?;w.string(&n.to_string())?;Ok(())
}
fn review_name(state:crate::version::ReviewState)->&'static str{
    use crate::version::ReviewState::*;
    match state{Untracked=>"untracked",Current=>"current",NeedsReview=>"needs_review",
        DeclaredRefuted=>"declared_refuted",Missing=>"missing"}
}
impl UnifiedError{
    /// Stable coarse codes, without exposing SQL, file paths or payloads.
    pub fn json_code(&self)->&'static str{
        match self{
            Self::Json(e)=>e.code(),
            Self::Invalid(_)=>"invalid_or_corrupt",
            Self::Limit(_)=>"limit",
            Self::Locked=>"locked",
            Self::StaleRevision=>"stale_revision",
            Self::Poisoned=>"poisoned",
            Self::PublicationUncertain=>"publication_uncertain",
            Self::Sql(crate::database::DatabaseError::Io(_))=>"storage_error",
            Self::Sql(_)=>"sql_error",
            Self::Archive(_)|Self::Io(_)=>"storage_error",
        }
    }
    pub fn error_json(&self)->String{format!(r#"{{"ok":false,"error":"{}"}}"#,self.json_code())}
    /// An uncertain publication must never be automatically retried.
    pub fn requires_reopen(&self)->bool{
        matches!(self,Self::PublicationUncertain|Self::Poisoned|Self::Io(_)|Self::Archive(_)|Self::Invalid(_)|Self::Sql(crate::database::DatabaseError::Io(_)))
    }
}
impl UnifiedDatabase{
    /// One strict request and one bounded response. Revision tokens bind
    /// both SQL and memory state, not just the current knowledge branch.
    pub fn execute_unified_json(&mut self,input:&str)->Result<String>{
        let l=self.limits();let b=l.batch;let max=b.max_response_bytes;
        if input.len()>b.max_request_bytes{return Err(limit("unified request bytes"));}
        let node=json::parse(input).map_err(|e|match e{
            json::Error::Limit=>limit("JSON parser"),
            _=>invalid("JSON syntax"),
        })?;
        let f=Fields::parse(&node)?;
        let mut w=Writer::new(max);
        match f.text("op")?{
            "head"=>{
                f.allow(&["op"])?;
                begin(&mut w,self.revision()?)?;
            }
            "query_sql"|"query_federated_sql"=>{
                let federated=f.text("op")?=="query_federated_sql";
                if federated{f.allow(&["op","sql","at","before","include_payload"])?;}
                else{f.allow(&["op","sql"])?;}
                let sql=f.text("sql")?;
                if sql.len()>b.json.max_request_bytes{return Err(limit("SQL request bytes"));}
                let at=self.revision()?;
                let (result,projection,result_stats)=if federated{
                    let include=match f.optional("include_payload"){
                        None=>false,
                        Some(n) if matches!(&n.kind,Kind::Bool)=>n.raw(input)=="true",
                        _=>return Err(invalid("include_payload boolean")),
                    };
                    let commit=f.id("at")?;
                    let before=f.optional("before").map(|n|super::commit_id(super::text(n)?)).transpose()?;
                    let (result,stats)=self.query_federated_sql_between(commit,before,include,sql)?;
                    (result,Some((commit,stats)),None)
                }else{let (result,stats)=self.query_incremental_sql(sql)?;(result,None,Some(stats))};
                let ResultSet::Rows{columns,rows}=result else{return Err(invalid("SQL rows required"));};
                begin(&mut w,at)?;
                if let Some((commit,stats))=projection{
                    number(&mut w,"knowledge_commit",commit.0)?;
                    number(&mut w,"projection_rows",stats.rows)?;
                    number(&mut w,"projection_bytes",stats.cell_bytes)?;
                }
                if let Some(stats)=result_stats{
                    super::write_result_stats(&mut w,stats)?;
                    w.raw(",\"result_memo_persisted\":")?;
                    w.raw(if self.result_memo_persisted()?{"true"}else{"false"})?;
                }
                w.raw(",\"columns\":[")?;
                for (i,c) in columns.iter().enumerate(){if i>0{w.raw(",")?;}w.string(c)?;}
                w.raw("],\"rows\":[")?;
                for (i,row) in rows.iter().enumerate(){
                    if i>0{w.raw(",")?;}w.raw("[")?;
                    for (j,v) in row.iter().enumerate(){
                        if j>0{w.raw(",")?;}write_knowledge_sql_value(&mut w,v)?;
                    }
                    w.raw("]")?;
                }
                w.raw("]")?;
            }
            "execute"=>{
                f.allow(&["op","expected","commands"])?;
                let expected=parse_revision(f.required("expected")?)?;
                let items=array(f.required("commands")?,b.max_commands)?;
                if items.is_empty(){return Err(invalid("empty unified batch"));}
                let mut commands=Vec::with_capacity(items.len());
                for item in items{
                    let member=Fields::parse(item)?;member.allow(&["sql","knowledge","capture_sql","refresh_sql"])?;
                    match (member.optional("sql"),member.optional("knowledge"),member.optional("capture_sql"),member.optional("refresh_sql")){
                        (Some(sql),None,None,None)=>commands.push(UnifiedCommand::Sql(super::text(sql)?)),
                        (None,Some(knowledge),None,None) if matches!(&knowledge.kind,Kind::Object(_))=>
                            commands.push(UnifiedCommand::Knowledge(knowledge.raw(input))),
                        (None,None,None,Some(refresh)) if matches!(&refresh.kind,Kind::Object(_))=>
                            commands.push(UnifiedCommand::RefreshSql(refresh.raw(input))),
                        (None,None,Some(capture),None)=>{
                            let capture=Fields::parse(capture)?;
                            capture.allow(&["sql","branch","expected"])?;
                            commands.push(UnifiedCommand::CaptureSql{sql:capture.text("sql")?,
                                branch:capture.text("branch")?,expected:capture.id("expected")?});
                        }
                        _=>return Err(invalid("one SQL, knowledge, capture or refresh member required")),
                    }
                }
                // 512 covers the fixed envelope, revision and byte counters
                // even at maximum u64 values. Each wrapper is <64 bytes.
                let reserve=512usize.checked_add(commands.len().checked_mul(64)
                    .ok_or_else(||limit("unified reply envelope"))?).ok_or_else(||limit("unified reply envelope"))?;
                let budget=max.checked_sub(reserve).ok_or_else(||limit("unified reply envelope"))?;
                let receipt=self.execute_bounded(expected,&commands,budget)?;
                begin(&mut w,receipt.revision)?;
                w.raw(",\"replies\":[")?;
                for (i,reply) in receipt.replies.iter().enumerate(){
                    if i>0{w.raw(",")?;}
                    match reply{
                        UnifiedReply::SqlAffected(n)=>{w.raw("{\"sql_affected\":")?;w.string(&n.to_string())?;w.raw("}")?;}
                        UnifiedReply::Knowledge(json)=>{w.raw("{\"knowledge\":")?;w.raw(json)?;w.raw("}")?;}
                    }
                }
                w.raw("]")?;
                number(&mut w,"sql_written_bytes",receipt.writes.sql_written_bytes)?;
                number(&mut w,"knowledge_written_bytes",receipt.writes.knowledge_written_bytes)?;
                number(&mut w,"sql_reused_bytes",receipt.writes.sql_reused_bytes)?;
                number(&mut w,"knowledge_reused_bytes",receipt.writes.knowledge_reused_bytes)?;
            }
            "audit_sql_freshness"=>{
                f.allow(&["op","at","max_entries"])?;
                let cap=f.text("max_entries")?.parse::<usize>().map_err(|_|invalid("max_entries"))?;
                if cap>l.batch.json.context.knowledge.max_objects{return Err(limit("freshness entries"));}
                let report=self.audit_sql_freshness(f.id("at")?,cap)?;
                begin(&mut w,report.revision)?;
                number(&mut w,"knowledge_commit",report.knowledge_commit.0)?;
                w.raw(",\"sql_snapshot_digest\":")?;w.hex(&report.sql_snapshot)?;
                number(&mut w,"scanned_observation_bytes",report.scanned_observation_bytes)?;
                number(&mut w,"checked_tables",report.checked_tables)?;
                number(&mut w,"checked_column_scopes",report.checked_column_scopes)?;
                number(&mut w,"hashed_lane_blocks",report.hashed_lane_blocks)?;
                number(&mut w,"reused_lane_blocks",report.reused_lane_blocks)?;
                number(&mut w,"warm_lane_blocks",report.warm_lane_blocks)?;
                w.raw(",\"lane_memo_persisted\":")?;w.raw(if report.lane_memo_persisted{"true"}else{"false"})?;
                number(&mut w,"hashed_table_bytes",report.hashed_table_bytes)?;
                w.raw(",\"observations\":[")?;
                for (i,o) in report.observations.iter().enumerate(){
                    if i>0{w.raw(",")?;}
                    w.raw("{\"source\":")?;w.revision(&o.source)?;
                    w.raw(",\"captured_snapshot\":")?;w.hex(&o.captured_snapshot)?;
                    w.raw(",\"snapshot_matches\":")?;w.raw(if o.snapshot_matches{"true"}else{"false"})?;
                    w.raw(",\"dependencies_match\":")?;w.raw(if o.dependencies_match{"true"}else{"false"})?;
                    w.raw(",\"table_scoped\":")?;w.raw(if o.table_scoped{"true"}else{"false"})?;
                    number(&mut w,"table_count",o.table_count)?;
                    w.raw(",\"column_scoped\":")?;w.raw(if o.column_scoped{"true"}else{"false"})?;
                    number(&mut w,"column_count",o.column_count)?;
                    w.raw(",\"block_scoped\":")?;w.raw(if o.block_scoped{"true"}else{"false"})?;
                    w.raw(",\"schema_matches\":")?;
                    w.raw(match o.schema_matches{Some(true)=>"true",Some(false)=>"false",None=>"null"})?;
                    w.raw(",\"changed_blocks\":")?;
                    if let Some(blocks)=&o.changed_blocks{
                        w.raw("[")?;
                        for (i,b) in blocks.iter().enumerate(){if i>0{w.raw(",")?;}w.string(&b.to_string())?;}
                        w.raw("]")?;
                    }else{w.raw("null")?;}
                    w.raw(",\"review_state\":")?;w.string(review_name(o.review_state))?;w.raw("}")?;
                }
                w.raw("],\"affected\":[")?;
                for (i,o) in report.affected.iter().enumerate(){
                    if i>0{w.raw(",")?;}
                    w.raw("{\"key\":")?;w.key(&o.key)?;
                    w.raw(",\"review_state\":")?;w.string(review_name(o.review_state))?;w.raw("}")?;
                }
                w.raw("]")?;
            }
            "recheck_sql_observation"=>{
                f.allow(&["op","at","source","sql"])?;
                let source=super::revision(f.required("source")?)?;
                let check=self.recheck_sql_observation(f.id("at")?,&source,f.text("sql")?)?;
                begin(&mut w,check.revision)?;
                number(&mut w,"knowledge_commit",check.knowledge_commit.0)?;
                w.raw(",\"source\":")?;w.revision(&check.source)?;
                w.raw(",\"captured_snapshot\":")?;w.hex(&check.captured_snapshot)?;
                w.raw(",\"current_snapshot\":")?;w.hex(&check.current_snapshot)?;
                w.raw(",\"result_matches\":")?;w.raw(if check.result_matches{"true"}else{"false"})?;
                super::write_result_stats(&mut w,check.result_stats)?;
                w.raw(",\"result_memo_persisted\":")?;
                w.raw(if self.result_memo_persisted()?{"true"}else{"false"})?;
            }
            "storage_stats"=>{
                f.allow(&["op","max_entries"])?;
                let cap=f.text("max_entries")?.parse::<usize>().map_err(|_|invalid("max_entries"))?;
                if cap>1_000_000{return Err(limit("directory entries"));}
                let at=self.revision()?;
                let stats=self.storage_stats(cap)?;
                begin(&mut w,at)?;
                number(&mut w,"complete_generations",stats.complete_generations)?;
                number(&mut w,"obsolete_generations",stats.obsolete_generations)?;
                number(&mut w,"referenced_bytes",stats.referenced_bytes)?;
                number(&mut w,"unique_file_bytes",stats.unique_file_bytes)?;
                number(&mut w,"active_file_bytes",stats.active_file_bytes)?;
                number(&mut w,"obsolete_only_file_bytes",stats.obsolete_only_file_bytes)?;
                number(&mut w,"shared_file_bytes",stats.shared_file_bytes)?;
                w.raw(",\"result_memo_persisted\":")?;
                w.raw(if self.result_memo_persisted()?{"true"}else{"false"})?;
            }
            "clear_result_memo"=>{
                f.allow(&["op","expected"])?;
                let expected=parse_revision(f.required("expected")?)?;
                if max<256{return Err(limit("cache clear reply envelope"));}
                self.clear_result_memo(expected)?;
                begin(&mut w,expected)?;
                w.raw(",\"result_memo_persisted\":false")?;
            }
            "prune"=>{
                f.allow(&["op","expected"])?;
                let expected=parse_revision(f.required("expected")?)?;
                if self.revision()?!=expected{return Err(UnifiedError::StaleRevision);}
                if max<256{return Err(limit("prune reply envelope"));}
                let removed=self.prune_obsolete()?;
                begin(&mut w,expected)?;number(&mut w,"removed",removed)?;
            }
            _=>return Err(invalid("unified operation")),
        }
        w.raw("}")?;Ok(w.out)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::version::UnifiedLimits;
    use std::path::PathBuf;
    struct Temp(PathBuf);
    impl Temp{
        fn new()->Self{
            let mut id=[0;16];getrandom::getrandom(&mut id).unwrap();
            let name=id.iter().map(|b|format!("{b:02x}")).collect::<String>();
            let p=std::env::temp_dir().join(format!("rd-unified-json-{name}"));
            std::fs::create_dir(&p).unwrap();Self(p)
        }
    }
    impl Drop for Temp{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
    fn token(db:&UnifiedDatabase)->String{
        let mut w=Writer::new(256);write_revision(&mut w,db.revision().unwrap()).unwrap();w.out
    }
    const PUT:&str=r#"{"op":"remember","branch":"main","expected":"0","message":"fact","edits":[{"action":"put","key":{"kind":"fact","name":"x"},"encoding":"utf8","payload":"evidence"}]}"#;
    #[test]
    fn mixed_json_batch_reopens_and_rejects_stale_revision(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();let zero=token(&db);
        let command=format!(r#"{{"op":"execute","expected":{zero},"commands":[{{"sql":"CREATE TABLE t (x BIGINT)"}},{{"knowledge":{PUT}}},{{"sql":"INSERT INTO t VALUES (7)"}}]}}"#);
        let response=db.execute_unified_json(&command).unwrap();
        assert!(json::parse(&response).is_ok());
        assert!(response.contains(r#""sql_affected""#));
        assert!(response.contains(r#""knowledge":{"ok":true"#));
        assert!(matches!(db.execute_unified_json(&command),Err(UnifiedError::StaleRevision)));
        drop(db);let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let rows=db.execute_unified_json(r#"{"op":"query_sql","sql":"SELECT x FROM t"}"#).unwrap();
        assert!(rows.contains(r#""rows":[[{"integer":"7"}]]"#));
        let current=token(&db);
        let prune=format!(r#"{{"op":"prune","expected":{current}}}"#);
        assert!(db.execute_unified_json(&prune).unwrap().contains(r#""removed":"1""#));
    }
    #[test]
    fn strict_schema_and_response_reservation_prevent_mutation(){
        let t=Temp::new();let mut l=UnifiedLimits::default();l.batch.max_response_bytes=600;
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();let zero=token(&db);
        let command=format!(r#"{{"op":"execute","expected":{zero},"commands":[{{"sql":"CREATE TABLE t (x BIGINT)"}}]}}"#);
        assert!(matches!(db.execute_unified_json(&command),Err(UnifiedError::Limit(_))));
        assert_eq!(token(&db),zero);
        assert!(db.query_sql("SELECT x FROM t").is_err());
        assert!(db.execute_unified_json(r#"{"op":"head","op":"head"}"#).is_err());
        assert!(db.execute_unified_json(r#"{"op":"head","extra":true}"#).is_err());
        let ambiguous=format!(r#"{{"op":"execute","expected":{zero},"commands":[{{"sql":"CREATE TABLE t(x BIGINT)","knowledge":{PUT}}}]}}"#);
        assert!(db.execute_unified_json(&ambiguous).is_err());
        assert_eq!(token(&db),zero);
    }

    #[test]
    fn capture_and_federated_read_transport(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();let zero=token(&db);
        let command=format!(r#"{{"op":"execute","expected":{zero},"commands":[{{"sql":"CREATE TABLE t (x BIGINT)"}},{{"sql":"INSERT INTO t VALUES (7)"}},{{"capture_sql":{{"sql":"SELECT x FROM t","branch":"main","expected":"0"}}}}]}}"#);
        let receipt=db.execute_unified_json(&command).unwrap();
        assert!(receipt.contains(r#""assurance":"captured_sql_result""#));
        let current=token(&db);
        let result=db.execute_unified_json(r#"{"op":"query_federated_sql","at":"1","sql":"SELECT object_kind FROM knowledge_objects"}"#).unwrap();
        assert!(result.contains(r#""knowledge_commit":"1""#));
        assert!(result.contains(r#""rows":[["source"]]"#));
        assert!(db.execute_unified_json(r#"{"op":"query_federated_sql","at":"1","include_payload":"true","sql":"SELECT object_kind FROM knowledge_objects"}"#).is_err());
        assert_eq!(token(&db),current);
    }


    #[test]
    fn freshness_json_reports_snapshot_and_affected_objects(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let zero=token(&db);
        let command=format!(r#"{{"op":"execute","expected":{zero},"commands":[{{"sql":"CREATE TABLE t(x BIGINT)"}},{{"sql":"INSERT INTO t VALUES (7)"}},{{"capture_sql":{{"sql":"SELECT x FROM t","branch":"main","expected":"0"}}}}]}}"#);
        db.execute_unified_json(&command).unwrap();
        let report=db.execute_unified_json(r#"{"op":"audit_sql_freshness","at":"1","max_entries":"10"}"#).unwrap();
        assert!(report.contains(r#""snapshot_matches":true"#));
        assert!(report.contains(r#""affected":[]"#));
        let store=db.read_knowledge().unwrap();
        let at=store.head("main").unwrap();
        let key=store.get_commit(at).unwrap().snapshot().keys().find(|k|k.kind==crate::version::ObjectKind::Source).unwrap();
        let source=store.revision(at,key).unwrap();
        let mut w=Writer::new(1024);w.revision(&source).unwrap();let source_json=w.out;
        let current=token(&db);
        let command=format!(r#"{{"op":"execute","expected":{current},"commands":[{{"sql":"UPDATE t SET x = 9"}}]}}"#);
        db.execute_unified_json(&command).unwrap();
        let report=db.execute_unified_json(r#"{"op":"audit_sql_freshness","at":"1","max_entries":"10"}"#).unwrap();
        assert!(report.contains(r#""snapshot_matches":false"#));
        let request=format!(r#"{{"op":"recheck_sql_observation","at":"1","source":{source_json},"sql":"SELECT x FROM t"}}"#);
        assert!(db.execute_unified_json(&request).unwrap().contains(r#""result_matches":false"#));
    }


    #[test]
    fn refresh_sql_json_creates_new_source_without_rebinding_changed_results(){
        let t=Temp::new();let mut db=UnifiedDatabase::open(&t.0,UnifiedLimits::default()).unwrap();
        let zero=token(&db);
        let command=format!(r#"{{"op":"execute","expected":{zero},"commands":[{{"sql":"CREATE TABLE t(x BIGINT)"}},{{"sql":"INSERT INTO t VALUES (7)"}},{{"capture_sql":{{"sql":"SELECT x FROM t","branch":"main","expected":"0"}}}}]}}"#);
        db.execute_unified_json(&command).unwrap();
        let store=db.read_knowledge().unwrap();
        let at=store.head("main").unwrap();
        let key=store.get_commit(at).unwrap().snapshot().keys().find(|k|k.kind==crate::version::ObjectKind::Source).unwrap();
        let source=store.revision(at,key).unwrap();
        let mut w=Writer::new(1024);w.revision(&source).unwrap();let source_json=w.out;
        let current=token(&db);
        let command=format!(r#"{{"op":"execute","expected":{current},"commands":[{{"sql":"UPDATE t SET x = 9"}},{{"refresh_sql":{{"branch":"main","expected":"1","sql":"SELECT x FROM t","source":{source_json},"targets":[]}}}}]}}"#);
        let reply=db.execute_unified_json(&command).unwrap();
        assert!(reply.contains(r#""result_matches":false"#));
        assert!(reply.contains(r#""rebound":[]"#));
        assert!(reply.contains(r#""previous_source":"#));
        let current=token(&db);
        let invalid=format!(r#"{{"op":"execute","expected":{current},"commands":[{{"refresh_sql":{{"branch":"main","expected":"2","sql":"SELECT x FROM t","source":{source_json},"targets":[],"unknown":true}}}}]}}"#);
        assert!(db.execute_unified_json(&invalid).is_err());
        assert_eq!(token(&db),current);
    }

}
