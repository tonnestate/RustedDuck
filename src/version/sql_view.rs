//! Read-only relational projection of one immutable knowledge snapshot.
//! Native SQL execution over the existing Database catalog; no second
//! relational engine, write-back, or persistent copy of the knowledge store.
use super::*;
use crate::database::{Database,DatabaseError,Limits,LogicalType,ResultSet,Value};
use std::fmt::Write as _;

#[derive(Clone,Copy)]
pub struct KnowledgeSqlLimits{
    pub knowledge:KnowledgeLimits,
    pub sql:Limits,
    pub max_rows:usize,
    /// Logical projected cell bytes, not allocator or codec scratch space.
    pub max_cell_bytes:usize,
    pub max_payload_bytes:usize,
}
impl Default for KnowledgeSqlLimits{
    fn default()->Self{
        Self{knowledge:KnowledgeLimits::default(),sql:Limits::default(),
            max_rows:250_000,max_cell_bytes:64*1024*1024,max_payload_bytes:16*1024*1024}
    }
}
#[derive(Debug)]
pub enum KnowledgeSqlError{
    Version(VersionError),Knowledge(KnowledgeError),Association(AssociationError),
    Sql(DatabaseError),Limit(&'static str),Invalid(&'static str),
}
impl From<VersionError> for KnowledgeSqlError{fn from(e:VersionError)->Self{Self::Version(e)}}
impl From<KnowledgeError> for KnowledgeSqlError{fn from(e:KnowledgeError)->Self{Self::Knowledge(e)}}
impl From<AssociationError> for KnowledgeSqlError{fn from(e:AssociationError)->Self{Self::Association(e)}}
impl From<DatabaseError> for KnowledgeSqlError{fn from(e:DatabaseError)->Self{Self::Sql(e)}}
type Result<T>=std::result::Result<T,KnowledgeSqlError>;

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct KnowledgeSqlStats{
    pub objects:usize,pub declarations:usize,pub dependencies:usize,pub associations:usize,
    pub rows:usize,pub cell_bytes:usize,pub payload_bytes:usize,
}
pub struct KnowledgeSqlView{
    at:CommitId,digest:VersionDigest,db:Database,stats:KnowledgeSqlStats,
}
impl KnowledgeSqlView{
    pub fn at(&self)->CommitId{self.at}
    pub fn digest(&self)->VersionDigest{self.digest}
    pub fn stats(&self)->KnowledgeSqlStats{self.stats}
    #[cfg(unix)]
    pub(super) fn into_projection(self)->Database{self.db}
    /// SELECT and SELECT-based CTEs use the native SQL parser/executor.
    /// No statement may mutate this catalog or the originating store.
    pub fn query(&mut self,statement:&str)->Result<ResultSet>{
        Ok(self.db.execute_snapshot_select(statement)?)
    }
}
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<()>{
    let next=total.checked_add(n).ok_or(KnowledgeSqlError::Limit(label))?;
    if next>max{return Err(KnowledgeSqlError::Limit(label));}
    *total=next;Ok(())
}
fn text(s:impl AsRef<str>)->Value{Value::Text(Arc::from(s.as_ref()))}
fn num(n:usize)->Value{Value::Integer(n as i128)}
fn hex(d:&VersionDigest)->Value{
    let mut s=String::with_capacity(64);
    for b in d{write!(&mut s,"{b:02x}").expect("String write");}
    Value::Text(Arc::from(s))
}
fn kind(k:ObjectKind)->&'static str{
    match k{
        ObjectKind::Fact=>"fact",ObjectKind::Rule=>"rule",ObjectKind::Theorem=>"theorem",
        ObjectKind::Proof=>"proof",ObjectKind::Witness=>"witness",ObjectKind::Constraint=>"constraint",
        ObjectKind::Procedure=>"procedure",ObjectKind::State=>"state",ObjectKind::Obligation=>"obligation",
        ObjectKind::Source=>"source",ObjectKind::Relation=>"relation",
    }
}
fn state(a:&KnowledgeAudit,key:&ObjectKey)->&'static str{
    match a.states.get(key).copied().unwrap_or(ReviewState::Missing){
        ReviewState::Current=>"current",ReviewState::Untracked=>"untracked",
        ReviewState::NeedsReview=>"needs_review",ReviewState::DeclaredRefuted=>"declared_refuted",
        ReviewState::Missing=>"missing",
    }
}
fn revision(r:&Revision)->Vec<Value>{
    vec![text(kind(r.key.kind)),text(&r.key.name),hex(&r.digest)]
}
fn matches_pin(store:&VersionStore,snapshot:&Snapshot,r:&Revision)->bool{
    snapshot.get(&r.key).and_then(|id|store.content_digest(*id))==Some(r.digest)
}
fn push(rows:&mut Vec<Vec<Value>>,row:Vec<Value>,stats:&mut KnowledgeSqlStats,l:KnowledgeSqlLimits)->Result<()>{
    if rows.len()>=l.sql.max_table_rows{return Err(KnowledgeSqlError::Limit("projection table rows"));}
    charge(&mut stats.rows,1,l.max_rows,"projection rows")?;
    for v in &row{
        let n=match v{
            Value::Text(s)=>s.len(),Value::Blob(b)=>b.len(),
            Value::Integer(_)=>16,Value::Boolean(_)=>1,Value::Null=>0,
            _=>return Err(KnowledgeSqlError::Invalid("projection value")),
        };
        charge(&mut stats.cell_bytes,n,l.max_cell_bytes,"projection cell bytes")?;
    }
    rows.push(row);Ok(())
}
const T:LogicalType=LogicalType::Varchar;
const I:LogicalType=LogicalType::BigInt;
const B:LogicalType=LogicalType::Boolean;
const OBJECTS:&[(&str,LogicalType)]=&[
    ("object_kind",T),("object_name",T),("digest",T),("review_state",T),
    ("payload_bytes",I),("payload",LogicalType::Blob),
];
const DECLARATIONS:&[(&str,LogicalType)]=&[
    ("target_kind",T),("target_name",T),("target_digest",T),("declaration_type",T),
    ("target_state",T),("target_pin_matches",B),("premise_count",I),
];
const DEPENDENCIES:&[(&str,LogicalType)]=&[
    ("target_kind",T),("target_name",T),("target_digest",T),
    ("source_kind",T),("source_name",T),("source_digest",T),("declaration_type",T),
    ("target_pin_matches",B),("source_pin_matches",B),("source_state",T),
];
const ASSOCIATIONS:&[(&str,LogicalType)]=&[
    ("relation_name",T),("relation_digest",T),("source_kind",T),("source_name",T),("source_digest",T),
    ("target_kind",T),("target_name",T),("target_digest",T),("label",T),("active",B),
];
const SNAPSHOT:&[(&str,LogicalType)]=&[
    ("commit_id",I),("snapshot_digest",T),("includes_payload",B),
    ("object_count",I),("declaration_count",I),("dependency_count",I),("association_count",I),
];
impl VersionStore{
    /// Build a detached, bounded SQL catalog from exact typed rows. The
    /// source store is not modified or locked for the lifetime of the view.
    /// Payloads are absent by default; inclusion is an explicit capability
    /// of the caller, with a separate logical byte cap.
    pub fn knowledge_sql_view(&self,at:CommitId,include_payload:bool,l:KnowledgeSqlLimits)->Result<KnowledgeSqlView>{
        let snapshot=self.get_commit(at)?.snapshot();
        let digest=self.snapshot_digest(at)?;
        let audit=self.audit_knowledge(at,l.knowledge)?;
        let mut stats=KnowledgeSqlStats::default();
        let mut objects=Vec::new();let mut declarations=Vec::new();
        let mut dependencies=Vec::new();let mut associations=Vec::new();
        for (key,id) in snapshot.iter(){
            let bytes=self.content(*id).expect("snapshot content");
            if knowledge::is_metadata(key){
                let record=knowledge::decode(key,bytes)?;
                let (target,premises,mode)=match record{
                    knowledge::Record::Derivation(d)=>(d.target,d.premises,"derivation"),
                    knowledge::Record::Refutation(r)=>(r.target,vec![r.evidence],"refutation"),
                };
                let target_matches=matches_pin(self,snapshot,&target);
                let mut row=revision(&target);
                row.extend([text(mode),text(state(&audit,&target.key)),Value::Boolean(target_matches),num(premises.len())]);
                push(&mut declarations,row,&mut stats,l)?;
                for source in premises{
                    let mut row=revision(&target);
                    row.extend(revision(&source));
                    row.extend([text(mode),Value::Boolean(target_matches),
                        Value::Boolean(matches_pin(self,snapshot,&source)),text(state(&audit,&source.key))]);
                    push(&mut dependencies,row,&mut stats,l)?;
                }
                continue;
            }
            let r=Revision{key:key.clone(),digest:self.content_digest(*id).expect("snapshot digest")};
            let payload=if include_payload{
                charge(&mut stats.payload_bytes,bytes.len(),l.max_payload_bytes,"projection payload bytes")?;
                Value::Blob(Arc::clone(&self.content[id.0]))
            }else{Value::Null};
            let mut row=revision(&r);
            row.extend([text(state(&audit,key)),num(bytes.len()),payload]);
            push(&mut objects,row,&mut stats,l)?;
            if association::is_association(key){
                let a=Association::decode(bytes)?;
                if a.key()?!=*key{return Err(KnowledgeSqlError::Invalid("association identity mismatch"));}
                let Edit::Put(meta,edge)=a.edge(key,bytes)?else{unreachable!()};
                if self.get(at,&meta)?!=Some(edge.as_slice()){
                    return Err(KnowledgeSqlError::Invalid("association provenance mismatch"));
                }
                let mut row=vec![text(&key.name),hex(&r.digest)];
                row.extend(revision(&a.source));row.extend(revision(&a.target));
                row.extend([text(&a.label),Value::Boolean(audit.states.get(key)==Some(&ReviewState::Current))]);
                push(&mut associations,row,&mut stats,l)?;
            }
        }
        stats.objects=objects.len();stats.declarations=declarations.len();
        stats.dependencies=dependencies.len();stats.associations=associations.len();
        let row=vec![num(at.0),hex(&digest),Value::Boolean(include_payload),num(stats.objects),
            num(stats.declarations),num(stats.dependencies),num(stats.associations)];
        let mut metadata=Vec::new();push(&mut metadata,row,&mut stats,l)?;
        let mut db=Database::new(l.sql);
        for (name,schema,rows) in [
            ("knowledge_snapshot",SNAPSHOT,metadata),("knowledge_objects",OBJECTS,objects),
            ("knowledge_declarations",DECLARATIONS,declarations),("knowledge_dependencies",DEPENDENCIES,dependencies),
            ("knowledge_associations",ASSOCIATIONS,associations),
        ]{db.install_snapshot_relation(name,schema,rows)?;}
        Ok(KnowledgeSqlView{at,digest,db,stats})
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::Fact,s)}
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn native_sql_join_and_historical_pin_status(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("source"),b"evidence".to_vec()),
            Edit::Put(k("claim"),b"claim".to_vec())],"facts").unwrap();
        let edge=s.derivation_edit(a,&k("claim"),&[k("source")]).unwrap();
        let b=s.commit("main",a,vec![edge],"derive").unwrap();
        let l=KnowledgeSqlLimits::default();
        let mut old=s.knowledge_sql_view(b,false,l).unwrap();
        let c=s.commit("main",b,vec![Edit::Put(k("source"),b"changed".to_vec())],"change").unwrap();
        let mut new=s.knowledge_sql_view(c,false,l).unwrap();
        let q="SELECT o.object_name, o.review_state, d.source_pin_matches FROM knowledge_objects o JOIN knowledge_dependencies d ON o.object_name = d.target_name WHERE o.object_kind = 'fact'";
        assert_eq!(rows(old.query(q).unwrap()),vec![vec![text("claim"),text("current"),Value::Boolean(true)]]);
        assert_eq!(rows(new.query(q).unwrap()),vec![vec![text("claim"),text("needs_review"),Value::Boolean(false)]]);
        assert!(new.query("DELETE FROM knowledge_objects").is_err());
        assert!(new.query("SELECT object_name FROM knowledge_objects; DROP TABLE knowledge_objects").is_err());
        assert_eq!(s.head("main").unwrap(),c);
        assert_eq!(old.at(),b);
    }
    #[test]
    fn payload_opt_in_and_projection_bounds(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("x'quoted"),vec![0,255,1])],"binary").unwrap();
        let l=KnowledgeSqlLimits::default();
        let mut metadata=s.knowledge_sql_view(a,false,l).unwrap();
        assert_eq!(rows(metadata.query("SELECT payload FROM knowledge_objects").unwrap()),vec![vec![Value::Null]]);
        let mut with=s.knowledge_sql_view(a,true,l).unwrap();
        assert_eq!(rows(with.query("SELECT payload FROM knowledge_objects").unwrap()),
            vec![vec![Value::Blob(Arc::from([0u8,255,1].as_slice()))]]);
        assert!(matches!(s.knowledge_sql_view(a,true,KnowledgeSqlLimits{max_payload_bytes:2,..l}),Err(KnowledgeSqlError::Limit(_))));
        assert!(matches!(s.knowledge_sql_view(a,false,KnowledgeSqlLimits{max_rows:1,..l}),Err(KnowledgeSqlError::Limit(_))));
    }
    #[test]
    fn typed_associations_refutations_and_stale_links(){
        let mut s=VersionStore::new();
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("a"),b"a".to_vec()),Edit::Put(k("b"),b"b".to_vec())],"facts").unwrap();
        let link=Association{source:s.revision(a,&k("a")).unwrap(),target:s.revision(a,&k("b")).unwrap(),label:"related".into()};
        let b=s.write_association("main",a,&link,AssociationLimits::default()).unwrap().commit;
        let l=KnowledgeSqlLimits::default();
        let mut old=s.knowledge_sql_view(b,false,l).unwrap();
        assert_eq!(rows(old.query("SELECT source_name, target_name, label, active FROM knowledge_associations").unwrap()),
            vec![vec![text("a"),text("b"),text("related"),Value::Boolean(true)]]);
        let c=s.commit("main",b,vec![Edit::Put(k("b"),b"new".to_vec())],"change").unwrap();
        let refutation=s.refutation_edit(c,&k("a"),&k("b")).unwrap();
        let d=s.commit("main",c,vec![refutation],"refute").unwrap();
        let mut new=s.knowledge_sql_view(d,false,l).unwrap();
        assert_eq!(rows(new.query("SELECT active FROM knowledge_associations").unwrap()),vec![vec![Value::Boolean(false)]]);
        assert_eq!(rows(new.query("SELECT target_name FROM knowledge_declarations WHERE declaration_type = 'refutation'").unwrap()),vec![vec![text("a")]]);
    }
}
