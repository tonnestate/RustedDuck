//! Bounded JSON command interface for the native MVC knowledge store.
//! Local commit IDs are decimal strings, content digests are hex strings.
//! This is an embedded trusted-caller API, not an authenticated server.
use super::*;
use super::knowledge;
use crate::json::{self, Kind, Node};

#[cfg(unix)]
mod unified_cli;

#[derive(Clone, Copy, Debug)]
pub struct MemoryJsonLimits {
    pub max_request_bytes: usize,
    pub max_response_bytes: usize,
    pub max_edits: usize,
    pub context: ContextLimits,
}
impl Default for MemoryJsonLimits {
    fn default() -> Self {
        Self { max_request_bytes: 8*1024*1024, max_response_bytes: 32*1024*1024,
            max_edits: 4096, context: ContextLimits::default() }
    }
}

#[derive(Debug)]
pub enum MemoryJsonError {
    Invalid(&'static str),
    Limit(&'static str),
    Version(VersionError),
    Knowledge(KnowledgeError),
    Context(ContextError),
    ContextPlan(ContextPlanError),
    Merge(CheckedMergeError),
    Reason(ReasonError),
    Merkle(MerkleSyncError),
    Replica(ReplicaError),
    Gf2Merge(Gf2MergeError),
    Impact(ImpactError),
    ReviewCertificate(ReviewCertificateError),
    Refresh(RefreshError),
    FactorGraph(FactorGraphError),
}
impl From<VersionError> for MemoryJsonError {
    fn from(e:VersionError)->Self { Self::Version(e) }
}
impl From<KnowledgeError> for MemoryJsonError {
    fn from(e:KnowledgeError)->Self { Self::Knowledge(e) }
}
impl From<ContextError> for MemoryJsonError {
    fn from(e:ContextError)->Self { Self::Context(e) }
}
impl From<CheckedMergeError> for MemoryJsonError {
    fn from(e:CheckedMergeError)->Self { Self::Merge(e) }
}
impl From<ReasonError> for MemoryJsonError {
    fn from(e:ReasonError)->Self { Self::Reason(e) }
}
impl From<MerkleSyncError> for MemoryJsonError {
    fn from(e:MerkleSyncError)->Self { Self::Merkle(e) }
}
impl From<ReplicaError> for MemoryJsonError {
    fn from(e:ReplicaError)->Self { Self::Replica(e) }
}
impl From<Gf2MergeError> for MemoryJsonError {
    fn from(e:Gf2MergeError)->Self { Self::Gf2Merge(e) }
}
impl From<ImpactError> for MemoryJsonError {fn from(e:ImpactError)->Self{Self::Impact(e)}}
impl From<RefreshError> for MemoryJsonError {fn from(e:RefreshError)->Self{Self::Refresh(e)}}
impl From<ReviewCertificateError> for MemoryJsonError {
    fn from(e:ReviewCertificateError)->Self{Self::ReviewCertificate(e)}
}
impl From<ContextPlanError> for MemoryJsonError {fn from(e:ContextPlanError)->Self{Self::ContextPlan(e)}}
impl MemoryJsonError {
    /// Stable coarse error codes. No user payload is echoed.
    pub fn code(&self)->&'static str {
        match self {
            Self::Invalid(_)=>"invalid_request",
            Self::Limit(_)=>"limit",
            Self::Version(VersionError::StaleHead{..})=> "stale_head",
            Self::Version(_)=>"version_error",
            Self::Knowledge(KnowledgeError::Limit(_))=>"limit",
            Self::Knowledge(_)=>"knowledge_error",
            Self::Context(ContextError::ReviewRequired(..))=>"review_required",
            Self::Context(ContextError::Limit(_))=>"limit",
            Self::Context(_)=>"context_error",
            Self::ContextPlan(ContextPlanError::WorkLimit(_))|Self::ContextPlan(ContextPlanError::Context(ContextError::Limit(_)))=>"limit",
            Self::ContextPlan(ContextPlanError::Context(ContextError::ReviewRequired(..)))=>"review_required",
            Self::ContextPlan(ContextPlanError::Invalid(_))=>"invalid_request",
            Self::ContextPlan(_)=>"context_plan_error",
            Self::Merge(CheckedMergeError::ReviewRequired(_))=>"review_required",
            Self::Merge(CheckedMergeError::Version(VersionError::StaleHead{..}))=>"stale_head",
            Self::Merge(_)=>"merge_error",
            Self::Reason(ReasonError::Limit(_))=>"limit",
            Self::Reason(ReasonError::StaleRevision(_))=>"stale_revision",
            Self::Reason(ReasonError::ReviewRequired(..))=>"review_required",
            Self::Reason(ReasonError::Version(VersionError::StaleHead{..}))=>"stale_head",
            Self::Reason(ReasonError::Overflow)=>"overflow",
            Self::Reason(_)=>"reason_error",
            Self::Merkle(MerkleSyncError::Limit(_))=>"limit",
            Self::Merkle(MerkleSyncError::DigestMismatch)=>"digest_mismatch",
            Self::Merkle(_)=>"merkle_error",
            Self::Replica(ReplicaError::Limit(_))=>"limit",
            Self::Replica(ReplicaError::DigestMismatch)=>"digest_mismatch",
            Self::Replica(ReplicaError::Diverged)=>"diverged",
            Self::Replica(ReplicaError::Version(VersionError::StaleHead{..}))=>"stale_head",
            Self::Replica(ReplicaError::MissingCommit(_))=>"missing_commit",
            Self::Replica(ReplicaError::MissingContent(_))=>"missing_content",
            Self::Replica(_)=>"replica_error",
            Self::Gf2Merge(Gf2MergeError::Limit(_))=>"limit",
            Self::Gf2Merge(Gf2MergeError::ReviewRequired(_))=>"review_required",
            Self::Gf2Merge(Gf2MergeError::Version(VersionError::StaleHead{..}))=>"stale_head",
            Self::Gf2Merge(Gf2MergeError::Version(VersionError::MergeConflict(_)))=>"merge_conflict",
            Self::Gf2Merge(_)=>"gf2_merge_error",
            Self::Impact(ImpactError::Limit(_))|Self::Refresh(RefreshError::Limit(_))=>"limit",
            Self::Refresh(RefreshError::Reason(ReasonError::ReviewRequired(..)))|Self::Refresh(RefreshError::Refutation(_))=>"review_required",
            Self::Refresh(RefreshError::Version(VersionError::StaleHead{..}))=>"stale_head",
            Self::Refresh(RefreshError::Changed(_))=>"refresh_conflict",
            Self::Impact(_)=>"impact_error",
            Self::ReviewCertificate(ReviewCertificateError::Limit(_))=>"limit",
            Self::ReviewCertificate(ReviewCertificateError::Impact(ImpactError::Limit(_)))=>"limit",
            Self::ReviewCertificate(ReviewCertificateError::SnapshotMismatch)=>"snapshot_mismatch",
            Self::ReviewCertificate(_)=>"review_certificate_error",
            Self::Refresh(_)=>"refresh_error",
            Self::FactorGraph(FactorGraphError::Version(VersionError::StaleHead{..}))=>"stale_head",
            Self::FactorGraph(FactorGraphError::StaleRevision(_))=>"stale_revision",
            Self::FactorGraph(FactorGraphError::ReviewRequired(..))=>"review_required",
            Self::FactorGraph(FactorGraphError::Conflict(_))=>"factor_graph_conflict",
            Self::FactorGraph(FactorGraphError::Limit(_))|
            Self::FactorGraph(FactorGraphError::Math(crate::dependency::DependencyError::WorkLimit|crate::dependency::DependencyError::SizeLimit))=>"limit",
            Self::FactorGraph(FactorGraphError::Invalid(_))=>"invalid_request",
            Self::FactorGraph(_)=>"factor_graph_error",
        }
    }
    pub fn error_json(&self)->String {
        format!(r#"{{"ok":false,"error":"{}"}}"#,self.code())
    }
}
type Result<T> = std::result::Result<T,MemoryJsonError>;

fn external_error(e:ExternalReferenceError)->MemoryJsonError{
    match e{
        ExternalReferenceError::Invalid(s)=>MemoryJsonError::Invalid(s),
        ExternalReferenceError::Limit(s)=>MemoryJsonError::Limit(s),
        ExternalReferenceError::Version(e)=>MemoryJsonError::Version(e),
    }
}
fn work_error(e:WorkStateError)->MemoryJsonError{
    match e{
        WorkStateError::Invalid(s)=>MemoryJsonError::Invalid(s),
        WorkStateError::Version(e)=>MemoryJsonError::Version(e),
        WorkStateError::Knowledge(e)=>MemoryJsonError::Knowledge(e),
        WorkStateError::Missing(k)=>MemoryJsonError::Knowledge(KnowledgeError::MissingObject(k)),
        WorkStateError::Stale(k)=>MemoryJsonError::Reason(ReasonError::StaleRevision(k)),
        WorkStateError::ReviewRequired(k,s)=>MemoryJsonError::Context(ContextError::ReviewRequired(k,s)),
        #[cfg(unix)]
        WorkStateError::Durable(_)=>MemoryJsonError::Invalid("unexpected durable state error"),
    }
}
fn work_slot(s:&str)->Result<WorkSlot>{
    Ok(match s{
        "normative"=>WorkSlot::Normative,"observed"=>WorkSlot::Observed,
        "judgment"=>WorkSlot::Judgment,"verification"=>WorkSlot::Verification,
        _=>return Err(MemoryJsonError::Invalid("work slot")),
    })
}
fn work_slot_name(s:WorkSlot)->&'static str{
    match s{
        WorkSlot::Normative=>"normative",WorkSlot::Observed=>"observed",
        WorkSlot::Judgment=>"judgment",WorkSlot::Verification=>"verification",
    }
}

struct Fields<'a>(BTreeMap<&'a str,&'a Node>);
impl<'a> Fields<'a> {
    fn parse(node:&'a Node)->Result<Self> {
        let Kind::Object(items)=&node.kind else{return Err(MemoryJsonError::Invalid("object"));};
        let mut map=BTreeMap::new();
        for (k,v) in items {
            if map.insert(k.as_str(),v).is_some(){return Err(MemoryJsonError::Invalid("duplicate field"));}
        }
        Ok(Self(map))
    }
    fn allow(&self,allowed:&[&str])->Result<()> {
        if self.0.keys().any(|k|!allowed.contains(k)){return Err(MemoryJsonError::Invalid("unknown field"));}
        Ok(())
    }
    fn required(&self,k:&str)->Result<&'a Node> {
        self.0.get(k).copied().ok_or(MemoryJsonError::Invalid("missing field"))
    }
    fn optional(&self,k:&str)->Option<&'a Node>{self.0.get(k).copied()}
    fn text(&self,k:&str)->Result<&'a str>{text(self.required(k)?)}
    fn id(&self,k:&str)->Result<CommitId>{commit_id(self.text(k)?)}
}
fn text(n:&Node)->Result<&str>{
    if let Kind::String(s)=&n.kind{Ok(s)}else{Err(MemoryJsonError::Invalid("string"))}
}
fn array(n:&Node,max:usize)->Result<&[Node]>{
    let Kind::Array(v)=&n.kind else{return Err(MemoryJsonError::Invalid("array"));};
    if v.len()>max{return Err(MemoryJsonError::Limit("array entries"));}
    Ok(v)
}
fn commit_id(s:&str)->Result<CommitId>{
    if s.is_empty()||(s.len()>1&&s.starts_with('0'))||!s.bytes().all(|b|b.is_ascii_digit()){
        return Err(MemoryJsonError::Invalid("commit id"));
    }
    Ok(CommitId(s.parse().map_err(|_|MemoryJsonError::Invalid("commit id"))?))
}
fn kind(s:&str)->Result<ObjectKind>{
    Ok(match s{
        "fact"=>ObjectKind::Fact,"rule"=>ObjectKind::Rule,"theorem"=>ObjectKind::Theorem,
        "proof"=>ObjectKind::Proof,"witness"=>ObjectKind::Witness,"constraint"=>ObjectKind::Constraint,
        "procedure"=>ObjectKind::Procedure,"state"=>ObjectKind::State,"obligation"=>ObjectKind::Obligation,
        "source"=>ObjectKind::Source,"relation"=>ObjectKind::Relation,
        _=>return Err(MemoryJsonError::Invalid("object kind")),
    })
}
fn kind_name(k:ObjectKind)->&'static str{
    match k{
        ObjectKind::Fact=>"fact",ObjectKind::Rule=>"rule",ObjectKind::Theorem=>"theorem",
        ObjectKind::Proof=>"proof",ObjectKind::Witness=>"witness",ObjectKind::Constraint=>"constraint",
        ObjectKind::Procedure=>"procedure",ObjectKind::State=>"state",ObjectKind::Obligation=>"obligation",
        ObjectKind::Source=>"source",ObjectKind::Relation=>"relation",
    }
}
fn key(n:&Node)->Result<ObjectKey>{
    let f=Fields::parse(n)?;f.allow(&["kind","name"])?;
    let k=ObjectKey::new(kind(f.text("kind")?)?,f.text("name")?);
    knowledge::check_key(&k)?;Ok(k)
}
fn hex_digit(b:u8)->Result<u8>{
    match b{
        b'0'..=b'9'=>Ok(b-b'0'),b'a'..=b'f'=>Ok(b-b'a'+10),
        b'A'..=b'F'=>Ok(b-b'A'+10),_=>Err(MemoryJsonError::Invalid("hex")),
    }
}
fn unhex(s:&str,max:usize)->Result<Vec<u8>>{
    if s.len()%2!=0{return Err(MemoryJsonError::Invalid("hex length"));}
    if s.len()/2>max{return Err(MemoryJsonError::Limit("hex payload"));}
    s.as_bytes().chunks_exact(2).map(|p|Ok(hex_digit(p[0])?*16+hex_digit(p[1])?)).collect()
}
fn digest(s:&str)->Result<VersionDigest>{
    if s.len()!=64{return Err(MemoryJsonError::Invalid("digest length"));}
    unhex(s,32)?.try_into().map_err(|_|MemoryJsonError::Invalid("digest"))
}
fn revision(n:&Node)->Result<Revision>{
    let f=Fields::parse(n)?;f.allow(&["key","digest"])?;
    Ok(Revision{key:key(f.required("key")?)?,digest:digest(f.text("digest")?)?})
}
fn payload(f:&Fields<'_>,max:usize)->Result<Vec<u8>>{
    match f.text("encoding")?{
        "utf8"=>{let s=f.text("payload")?;
            if s.len()>max{return Err(MemoryJsonError::Limit("payload"));}
            Ok(s.as_bytes().to_vec())}
        "hex"=>unhex(f.text("payload")?,max),
        "i64_vector"=>{
            if max<16{return Err(MemoryJsonError::Limit("vector payload"));}
            let values=array(f.required("payload")?,((max-16)/8).min(1_000_000))?.iter()
                .map(|v|text(v)?.parse::<i64>().map_err(|_|MemoryJsonError::Invalid("i64 lane")))
                .collect::<Result<Vec<_>>>()?;
            Ok(encode_i64_vector(&values))
        }
        "gf2_rows"=>{
            let p=Fields::parse(f.required("payload")?)?;p.allow(&["width","rows"])?;
            let width=p.text("width")?.parse::<usize>().map_err(|_|MemoryJsonError::Invalid("GF2 width"))?;
            if max<24{return Err(MemoryJsonError::Limit("GF2 payload"));}
            let rows=array(p.required("rows")?,((max-24)/16).min(1_000_000))?.iter()
                .map(|v|text(v)?.parse::<u128>().map_err(|_|MemoryJsonError::Invalid("GF2 row")))
                .collect::<Result<Vec<_>>>()?;
            Ok(encode_gf2_rows(width,&rows)?)
        }
        _=>Err(MemoryJsonError::Invalid("encoding")),
    }
}
fn edits(n:&Node,limits:MemoryJsonLimits)->Result<Vec<Edit>>{
    let mut out=Vec::new();let mut total=0usize;
    for n in array(n,limits.max_edits)?{
        let f=Fields::parse(n)?;
        let edit=match f.text("action")?{
            "put"=>{
                f.allow(&["action","key","encoding","payload"])?;
                Edit::Put(key(f.required("key")?)?,payload(&f,limits.context.max_logical_payload_bytes)?)
            }
            "remove"=>{f.allow(&["action","key"])?;Edit::Remove(key(f.required("key")?)?)}
            "derive"=>{
                f.allow(&["action","target","premises"])?;
                let target=revision(f.required("target")?)?;
                let premises=array(f.required("premises")?,limits.context.max_edges)?
                    .iter().map(revision).collect::<Result<Vec<_>>>()?;
                Derivation{target,premises}.into_edit()?
            }
            "refute"=>{
                f.allow(&["action","target","evidence"])?;
                Refutation{target:revision(f.required("target")?)?,
                    evidence:revision(f.required("evidence")?)?}.into_edit()?
            }
            "underive"=>{f.allow(&["action","key"])?;Derivation::removal(&key(f.required("key")?)?)}
            "unrefute"=>{f.allow(&["action","key"])?;Refutation::removal(&key(f.required("key")?)?)}
            _=>return Err(MemoryJsonError::Invalid("edit action")),
        };
        if let Edit::Put(_,b)=&edit{
            total=total.checked_add(b.len()).ok_or(MemoryJsonError::Limit("edit bytes"))?;
            if total>limits.context.max_logical_payload_bytes{return Err(MemoryJsonError::Limit("edit bytes"));}
        }
        out.push(edit);
    }
    Ok(out)
}

fn roots(f:&Fields<'_>,limits:ContextLimits)->Result<Vec<ObjectKey>>{
    array(f.required("roots")?,limits.max_objects)?.iter().map(key).collect()
}
fn inventory(f:&Fields<'_>,limits:ContextLimits)->Result<BTreeSet<VersionDigest>>{
    match f.optional("known"){
        None=>Ok(BTreeSet::new()),
        Some(n)=>array(n,limits.max_inventory)?.iter().map(|n|digest(text(n)?)).collect(),
    }
}
fn policy(f:&Fields<'_>)->Result<ContextPolicy>{
    match f.optional("policy").map(text).transpose()?{
        None|Some("current")=>Ok(ContextPolicy::CurrentOnly),
        Some("diagnostic")=>Ok(ContextPolicy::Diagnostic),
        _=>Err(MemoryJsonError::Invalid("policy")),
    }
}

// Bounded streaming JSON writer. No temporary hex string proportional to
// payload size. UTF-8 is preserved; JSON control characters are escaped.
struct Writer{out:String,max:usize}
impl Writer{
    fn new(max:usize)->Self{Self{out:String::new(),max}}
    fn raw(&mut self,s:&str)->Result<()>{
        if s.len()>self.max.saturating_sub(self.out.len()){
            return Err(MemoryJsonError::Limit("response bytes"));
        }
        self.out.push_str(s);Ok(())
    }
    fn string(&mut self,s:&str)->Result<()>{
        self.raw("\"")?;
        for c in s.chars(){
            match c{
                '"'=>self.raw("\\\"")?,'\\'=>self.raw("\\\\")?,
                '\n'=>self.raw("\\n")?,'\r'=>self.raw("\\r")?,'\t'=>self.raw("\\t")?,
                c if c<'\u{20}'=>self.raw(&format!("\\u{:04x}",c as u32))?,
                c=>{let mut buf=[0;4];self.raw(c.encode_utf8(&mut buf))?;}
            }
        }
        self.raw("\"")
    }
    fn hex(&mut self,b:&[u8])->Result<()>{
        const HEX:&[u8;16]=b"0123456789abcdef";
        self.raw("\"")?;
        if b.len()>self.max.saturating_sub(self.out.len())/2{
            return Err(MemoryJsonError::Limit("response bytes"));
        }
        for &v in b{
            self.out.push(HEX[(v>>4)as usize] as char);
            self.out.push(HEX[(v&15)as usize] as char);
        }
        self.raw("\"")
    }
    fn key(&mut self,k:&ObjectKey)->Result<()>{
        self.raw("{\"kind\":")?;self.string(kind_name(k.kind))?;
        self.raw(",\"name\":")?;self.string(&k.name)?;self.raw("}")
    }
    fn revision(&mut self,r:&Revision)->Result<()>{
        self.raw("{\"key\":")?;self.key(&r.key)?;self.raw(",\"digest\":")?;
        self.hex(&r.digest)?;self.raw("}")
    }
    fn keys<'a>(&mut self,keys:impl IntoIterator<Item=&'a ObjectKey>)->Result<()>{
        self.raw("[")?;
        for(i,k)in keys.into_iter().enumerate(){if i>0{self.raw(",")?;}self.key(k)?;}
        self.raw("]")
    }
    fn entry(&mut self,k:&ObjectKey,e:&ContextEntry)->Result<()>{
        self.raw("{\"key\":")?;self.key(k)?;self.raw(",\"state\":")?;
        self.string(match e.state{
            ReviewState::Untracked=>"untracked",ReviewState::Current=>"current",
            ReviewState::NeedsReview=>"needs_review",ReviewState::DeclaredRefuted=>"declared_refuted",
            ReviewState::Missing=>"missing",
        })?;
        self.raw(",\"digest\":")?;
        match e.digest{Some(d)=>self.hex(&d)?,None=>self.raw("null")?,}
        if let Some(d)=&e.derivation{
            self.raw(",\"derivation\":{\"target\":")?;self.revision(&d.target)?;
            self.raw(",\"premises\":[")?;
            for(i,p)in d.premises.iter().enumerate(){if i>0{self.raw(",")?;}self.revision(p)?;}
            self.raw("]}")?;
        }
        if let Some(r)=&e.refutation{
            self.raw(",\"refutation\":{\"target\":")?;self.revision(&r.target)?;
            self.raw(",\"evidence\":")?;self.revision(&r.evidence)?;self.raw("}")?;
        }
        self.raw("}")
    }
    fn entries(&mut self,entries:&BTreeMap<ObjectKey,ContextEntry>)->Result<()>{
        self.raw("[")?;
        for(i,(k,e))in entries.iter().enumerate(){if i>0{self.raw(",")?;}self.entry(k,e)?;}
        self.raw("]")
    }
    fn payload(&mut self,d:&VersionDigest,b:&[u8])->Result<()>{
        self.raw("{\"digest\":")?;self.hex(d)?;
        match std::str::from_utf8(b){
            Ok(s)=>{self.raw(",\"encoding\":\"utf8\",\"payload\":")?;self.string(s)?;}
            Err(_)=>{self.raw(",\"encoding\":\"hex\",\"payload\":")?;self.hex(b)?;}
        }
        self.raw("}")
    }
    fn payloads(&mut self,p:&ContextPackage)->Result<()>{
        self.raw("[")?;
        for(i,(d,b))in p.payloads().iter().enumerate(){if i>0{self.raw(",")?;}self.payload(d,b.as_ref())?;}
        self.raw("]")
    }
    fn manifest_header(&mut self,m:&ContextManifest)->Result<()>{
        self.raw("{\"ok\":true,\"commit\":")?;self.string(&m.commit().0.to_string())?;
        self.raw(",\"manifest\":")?;self.hex(&m.fingerprint())?;
        self.raw(",\"roots\":")?;self.keys(m.roots())
    }
    fn transfer_stats(&mut self,p:&ContextPackage)->Result<()>{
        self.raw(",\"logical_payload_bytes\":")?;self.raw(&p.logical_payload_bytes().to_string())?;
        self.raw(",\"transfer_payload_bytes\":")?;self.raw(&p.transfer_payload_bytes().to_string())
    }
}
fn reason_op(name:&str)->Result<ReasonOp>{
    Ok(match name{
        "sum"=>ReasonOp::Sum,"dot"=>ReasonOp::Dot,"add"=>ReasonOp::Add,"equal"=>ReasonOp::Equal,
        "gf2_rank"=>ReasonOp::Gf2Rank,"gf2_intersection"=>ReasonOp::Gf2Intersection,
        "gf2_span_equal"=>ReasonOp::Gf2SpanEqual,
        _=>return Err(MemoryJsonError::Invalid("reason operation")),
    })
}
fn reason_inputs(f:&Fields<'_>)->Result<Vec<Revision>>{
    array(f.required("inputs")?,2)?.iter().map(revision).collect()
}
fn reason_limits(limits:MemoryJsonLimits)->ReasonLimits{
    ReasonLimits{max_input_bytes:limits.context.max_logical_payload_bytes,
        max_output_bytes:limits.context.max_logical_payload_bytes,
        knowledge:limits.context.knowledge,..ReasonLimits::default()}
}
fn reason_response(r:&ReasonReceipt,max:usize)->Result<String>{
    let mut w=Writer::new(max);
    w.raw("{\"ok\":true,\"commit\":")?;w.string(&r.at.0.to_string())?;
    w.raw(",\"operation\":")?;w.string(r.operation.name())?;
    w.raw(",\"inputs\":[")?;
    for(i,input)in r.inputs.iter().enumerate(){if i>0{w.raw(",")?;}w.revision(input)?;}
    w.raw("],\"digest\":")?;w.hex(&r.digest())?;
    w.raw(",\"value\":")?;
    match &r.value{
        ReasonValue::Integer(v)=>{w.raw("{\"type\":\"i128\",\"data\":")?;w.string(&v.to_string())?;w.raw("}")?;}
        ReasonValue::Boolean(v)=>{w.raw("{\"type\":\"bool\",\"data\":")?;w.raw(if *v{"true"}else{"false"})?;w.raw("}")?;}
        ReasonValue::Vector(v)=>{
            w.raw("{\"type\":\"i64_vector\",\"data\":[")?;
            for(i,v)in v.iter().enumerate(){if i>0{w.raw(",")?;}w.string(&v.to_string())?;}
            w.raw("]}")?;
        }
    }
    w.raw("}")?;Ok(w.out)
}

fn graph_operation(name:&str)->Result<GraphOp>{
    Ok(match name{
        "integer_add"=>GraphOp::IntegerAdd,"integer_subtract"=>GraphOp::IntegerSubtract,
        "integer_multiply"=>GraphOp::IntegerMultiply,"boolean_and"=>GraphOp::BooleanAnd,
        "boolean_or"=>GraphOp::BooleanOr,"boolean_not"=>GraphOp::BooleanNot,
        name=>GraphOp::Kernel(reason_op(name)?),
    })
}
fn impact_limits(limits:MemoryJsonLimits)->ImpactLimits{
    let k=limits.context.knowledge;
    let d=ImpactLimits::default();
    ImpactLimits{max_objects:k.max_objects.min(d.max_objects),max_records:k.max_objects.min(d.max_records),
        max_edges:k.max_edges.min(d.max_edges),max_metadata_bytes:k.max_metadata_bytes.min(d.max_metadata_bytes),
        max_changes:k.max_objects.min(d.max_changes),max_affected:limits.context.max_objects.min(d.max_affected),
        max_traversed_edges:d.max_traversed_edges.min(k.max_edges.saturating_mul(2))}
}
impl From<FactorGraphError> for MemoryJsonError{
    fn from(e:FactorGraphError)->Self{Self::FactorGraph(e)}
}
fn factor_limits(limits:MemoryJsonLimits)->FactorGraphLimits{
    let l=FactorGraphLimits::default();let bytes=limits.context.max_logical_payload_bytes;
    FactorGraphLimits{knowledge:limits.context.knowledge,max_nodes:l.max_nodes.min(limits.max_edits),
        max_recipe_bytes:l.max_recipe_bytes.min(bytes),max_input_bytes:l.max_input_bytes.min(bytes),
        max_checkpoint_bytes:l.max_checkpoint_bytes.min(bytes),max_result_bytes:l.max_result_bytes.min(bytes),
        max_write_bytes:l.max_write_bytes.min(bytes),..l}
}
fn factor_unsigned<T:std::str::FromStr>(n:&Node)->Result<T>{
    let s=text(n)?;
    if s.is_empty()||(s.len()>1&&s.starts_with('0'))||!s.bytes().all(|b|b.is_ascii_digit()){
        return Err(MemoryJsonError::Invalid("factor unsigned integer"));
    }
    s.parse().map_err(|_|MemoryJsonError::Invalid("factor integer range"))
}
fn factor_scope(n:&Node)->Result<Vec<crate::Var>>{
    array(n,32)?.iter().map(factor_unsigned).collect()
}
fn factor_value(n:&Node,limits:FactorGraphLimits)->Result<crate::dependency::Value>{
    let f=Fields::parse(n)?;f.allow(&["scope","rows"])?;
    let scope=factor_scope(f.required("scope")?)?;
    let mut rows=BTreeMap::new();let mut bytes=16usize.saturating_add(scope.len()*4);
    for n in array(f.required("rows")?,32768)?{
        let row=Fields::parse(n)?;row.allow(&["key","weight"])?;
        let key=array(row.required("key")?,32)?.iter().map(factor_unsigned::<u64>).collect::<Result<Vec<_>>>()?;
        let weight=factor_unsigned::<u128>(row.required("weight")?)?;
        if key.len()!=scope.len()||weight==0||rows.insert(key,weight).is_some(){
            return Err(MemoryJsonError::Invalid("factor row shape, zero weight or duplicate"));
        }
        bytes=bytes.saturating_add(16+scope.len()*8);
        if bytes>limits.max_result_bytes{return Err(MemoryJsonError::Limit("factor payload bytes"));}
    }
    crate::Factor::new(scope,rows).map_err(|e|FactorGraphError::Math(e.into()).into())
}
fn factor_recipe(n:&Node,l:FactorGraphLimits)->Result<FactorGraphRecipe>{
    let f=Fields::parse(n)?;f.allow(&["nodes","output"])?;
    let mut nodes=Vec::new();
    for n in array(f.required("nodes")?,l.max_nodes)?{
        let n=Fields::parse(n)?;
        nodes.push(match n.text("type")?{
            "input"=>{n.allow(&["type","revision"])?;FactorGraphNode::Input(revision(n.required("revision")?)?)}
            "join"=>{n.allow(&["type","left","right"])?;
                FactorGraphNode::Join(graph_index(n.required("left")?)?,graph_index(n.required("right")?)?)}
            "project"=>{n.allow(&["type","input","retained"])?;
                FactorGraphNode::Project{input:graph_index(n.required("input")?)?,retained:factor_scope(n.required("retained")?)?}}
            "contract"=>{n.allow(&["type","inputs","variable"])?;
                FactorGraphNode::Contract{inputs:array(n.required("inputs")?,8)?.iter().map(graph_index).collect::<Result<Vec<_>>>()?,
                    variable:factor_unsigned(n.required("variable")?)?}}
            _=>return Err(MemoryJsonError::Invalid("factor graph node type")),
        });
    }
    Ok(FactorGraphRecipe{nodes,output:graph_index(f.required("output")?)?})
}
fn factor_reply(r:&FactorGraphReceipt,max:usize)->Result<String>{
    let mut w=Writer::new(max);
    w.raw("{\"ok\":true,\"commit\":")?;w.string(&r.at.0.to_string())?;
    w.raw(",\"result_digest\":")?;w.hex(&r.result.digest)?;
    w.raw(",\"created_commit\":")?;w.raw(if r.created_commit{"true"}else{"false"})?;
    w.raw(",\"graph_version\":")?;w.string(&r.graph_version.to_string())?;
    for (name,n) in [("nodes",r.nodes),("result_rows",r.result_rows),("checkpoint_bytes",r.checkpoint_bytes)]{
        w.raw(",")?;w.string(name)?;w.raw(":")?;w.string(&n.to_string())?;
    }
    if let Some(s)=r.update{
        w.raw(",\"update\":{")?;
        for (i,(name,n)) in [
            ("changed_sources",s.changed_sources),("recomputed_nodes",s.recomputed_nodes),
            ("unchanged_results",s.unchanged_results),("changed_results",s.changed_results),
            ("shared_values",s.shared_values),("work_units",s.work_units),("delta_nodes",s.delta_nodes),
            ("projected_rows",s.delta.projected_rows),("joined_keys",s.delta.joined_keys),
            ("contracted_keys",s.delta.contracted_keys),("old_products_upper",s.delta.old_products_upper),
            ("new_products_upper",s.delta.new_products_upper)].into_iter().enumerate(){
            if i>0{w.raw(",")?;}w.string(name)?;w.raw(":")?;w.string(&n.to_string())?;
        }
        w.raw("}")?;
    }
    w.raw("}")?;Ok(w.out)
}

fn graph_limits(limits:MemoryJsonLimits)->GraphLimits{
    GraphLimits{max_nodes:limits.max_edits,reason:reason_limits(limits),..GraphLimits::default()}
}
fn graph_index(n:&Node)->Result<usize>{Ok(commit_id(text(n)?)?.0)}
fn graph_request(n:&Node,source:&str,limits:GraphLimits)->Result<ReasonGraph>{
    let f=Fields::parse(n)?;f.allow(&["nodes","outputs"])?;
    let mut nodes=Vec::new();
    for n in array(f.required("nodes")?,limits.max_nodes)?{
        let f=Fields::parse(n)?;
        let node=match f.text("type")?{
            "input"=>{f.allow(&["type","revision"])?;GraphNode::Input(revision(f.required("revision")?)?)}
            "integer"=>{f.allow(&["type","value"])?;
                GraphNode::Integer(f.text("value")?.parse::<i128>().map_err(|_|MemoryJsonError::Invalid("i128 literal"))?)}
            "boolean"=>{f.allow(&["type","value"])?;
                let n=f.required("value")?;
                if !matches!(&n.kind,Kind::Bool){return Err(MemoryJsonError::Invalid("boolean literal"));}
                GraphNode::Boolean(match n.raw(source){
                    "true"=>true,"false"=>false,_=>return Err(MemoryJsonError::Invalid("boolean literal")),
                })}
            "apply"=>{f.allow(&["type","operation","operands"])?;
                GraphNode::Apply{operation:graph_operation(f.text("operation")?)?,
                    operands:array(f.required("operands")?,2)?.iter().map(graph_index).collect::<Result<Vec<_>>>()?}}
            _=>return Err(MemoryJsonError::Invalid("graph node type")),
        };
        nodes.push(node);
    }
    let outputs=array(f.required("outputs")?,limits.max_outputs)?.iter().map(graph_index).collect::<Result<Vec<_>>>()?;
    Ok(ReasonGraph{nodes,outputs})
}
fn graph_response(r:&GraphReceipt,rebindings:Option<&[GraphRebinding]>,max:usize)->Result<String>{
    let mut w=Writer::new(max);
    w.raw("{\"ok\":true,\"commit\":")?;w.string(&r.at.0.to_string())?;
    w.raw(",\"outputs\":[")?;
    for(i,output)in r.outputs.iter().enumerate(){
        if i>0{w.raw(",")?;}
        w.raw("{\"node\":")?;w.string(&output.node.to_string())?;
        w.raw(",\"expression\":")?;w.hex(&output.expression)?;
        w.raw(",\"content\":")?;w.payload(&output.digest,output.payload.as_ref())?;w.raw("}")?;
    }
    let s=r.stats;
    w.raw(&format!(r#"],"stats":{{"submitted_nodes":{},"unique_nodes":{},"reused_nodes":{},"executed_operations":{},"retained_bytes":{},"work_bytes":{},"cache_hits":{},"cache_misses":{},"reused_work_bytes":{}}}"#,
        s.submitted_nodes,s.unique_nodes,s.reused_nodes,s.executed_operations,s.retained_bytes,s.work_bytes,
        s.cache_hits,s.cache_misses,s.reused_work_bytes))?;
    if let Some(changes)=rebindings{
        w.raw(",\"rebindings\":[")?;
        for(i,change)in changes.iter().enumerate(){
            if i>0{w.raw(",")?;}
            w.raw("{\"node\":")?;w.string(&change.node.to_string())?;
            w.raw(",\"before\":")?;w.revision(&change.before)?;
            w.raw(",\"after\":")?;w.revision(&change.after)?;w.raw("}")?;
        }
        w.raw("]")?;
    }
    w.raw("}")?;Ok(w.out)
}

fn merkle_limits(limits:MemoryJsonLimits)->MerkleSyncLimits{
    let l=MerkleSyncLimits::default();
    MerkleSyncLimits{max_key_bytes:l.max_key_bytes.min(limits.context.max_key_bytes),
        max_payload_bytes:l.max_payload_bytes.min(limits.context.max_transfer_bytes),
        ..l}
}
fn merkle_revision(n:&Node,limits:MerkleSyncLimits)->Result<Revision>{
    let f=Fields::parse(n)?;f.allow(&["key","digest"])?;
    let k=Fields::parse(f.required("key")?)?;k.allow(&["kind","name"])?;
    let name=k.text("name")?;
    if name.len()>limits.max_name_bytes{return Err(MemoryJsonError::Limit("name bytes"));}
    if name.trim().is_empty(){return Err(MemoryJsonError::Invalid("empty key"));}
    // Snapshot replication includes reserved versioned relation records.
    Ok(Revision{key:ObjectKey::new(kind(k.text("kind")?)?,name),digest:digest(f.text("digest")?)?})
}
fn merkle_path(s:&str)->Result<Vec<bool>>{
    if s.len()>256{return Err(MemoryJsonError::Limit("path depth"));}
    s.bytes().map(|b|match b{b'0'=>Ok(false),b'1'=>Ok(true),
        _=>Err(MemoryJsonError::Invalid("path bit"))}).collect()
}
fn merkle_bit(s:&str)->Result<u16>{
    let i=commit_id(s)?.0;
    if i>=256{return Err(MemoryJsonError::Invalid("branch bit"));}
    Ok(i as u16)
}
fn merkle_response(p:&MerklePage,max:usize)->Result<String>{
    let mut w=Writer::new(max);
    w.raw("{\"ok\":true,\"root\":")?;w.hex(&p.root)?;w.raw(",\"node\":")?;
    match &p.record{
        MerkleRecord::Empty=>w.raw("{\"type\":\"empty\"}")?,
        MerkleRecord::Branch{bit,left,right}=>{
            w.raw("{\"type\":\"branch\",\"bit\":")?;w.string(&bit.to_string())?;
            w.raw(",\"left\":")?;w.hex(left)?;w.raw(",\"right\":")?;w.hex(right)?;w.raw("}")?;
        }
        MerkleRecord::Leaf{route,entries}=>{
            w.raw("{\"type\":\"leaf\",\"route\":")?;w.hex(route)?;
            w.raw(",\"entries\":[")?;
            for(i,e)in entries.iter().enumerate(){if i>0{w.raw(",")?;}w.revision(e)?;}
            w.raw("]}")?;
        }
    }
    w.raw(",\"proof\":[")?;
    for(i,p)in p.proof.iter().enumerate(){
        if i>0{w.raw(",")?;}
        w.raw("{\"bit\":")?;w.string(&p.bit.to_string())?;
        w.raw(",\"side\":")?;w.string(if p.right{"1"}else{"0"})?;
        w.raw(",\"sibling\":")?;w.hex(&p.sibling)?;w.raw("}")?;
    }
    w.raw("]}")?;Ok(w.out)
}
fn parse_merkle_reply(input:&str,limits:MemoryJsonLimits)->Result<Node>{
    if input.len()>limits.max_response_bytes{return Err(MemoryJsonError::Limit("reply bytes"));}
    json::parse(input).map_err(|e|match e{
        json::Error::Limit=>MemoryJsonError::Limit("JSON parser"),
        _=>MemoryJsonError::Invalid("JSON syntax"),
    })
}
fn require_success(f:&Fields<'_>,input:&str)->Result<()>{
    let n=f.required("ok")?;
    if !matches!(&n.kind,Kind::Bool)||n.raw(input)!="true"{
        return Err(MemoryJsonError::Invalid("unsuccessful reply"));
    }
    Ok(())
}
impl MerkleNodeCache{
    /// Decode an untrusted JSON page, validate it against a separately
    /// trusted root and the original request, then admit it atomically.
    pub fn admit_json(&mut self,trusted:VersionDigest,request:&MerkleRequest,input:&str,
        limits:MemoryJsonLimits,sync:MerkleSyncLimits)->Result<()>{
        let node=parse_merkle_reply(input,limits)?;
        let f=Fields::parse(&node)?;f.allow(&["ok","root","node","proof"])?;require_success(&f,input)?;
        let root=digest(f.text("root")?)?;
        let n=Fields::parse(f.required("node")?)?;
        let record=match n.text("type")?{
            "empty"=>{n.allow(&["type"])?;MerkleRecord::Empty}
            "branch"=>{n.allow(&["type","bit","left","right"])?;
                MerkleRecord::Branch{bit:merkle_bit(n.text("bit")?)?,
                    left:digest(n.text("left")?)?,right:digest(n.text("right")?)?}}
            "leaf"=>{n.allow(&["type","route","entries"])?;
                let entries=array(n.required("entries")?,sync.max_leaf_entries)?.iter()
                    .map(|v|merkle_revision(v,sync)).collect::<Result<Vec<_>>>()?;
                MerkleRecord::Leaf{route:digest(n.text("route")?)?,entries}}
            _=>return Err(MemoryJsonError::Invalid("Merkle node type")),
        };
        let mut proof=Vec::new();
        for p in array(f.required("proof")?,256)?{
            let p=Fields::parse(p)?;p.allow(&["bit","side","sibling"])?;
            proof.push(MerkleStep{bit:merkle_bit(p.text("bit")?)?,
                right:match p.text("side")?{"0"=>false,"1"=>true,
                    _=>return Err(MemoryJsonError::Invalid("proof side"))},
                sibling:digest(p.text("sibling")?)?});
        }
        self.admit(trusted,request,MerklePage{root,record,proof},sync)?;Ok(())
    }
}
/// Decode and verify a separately fetched payload against a previously
/// authenticated leaf revision. No authenticity is inferred from the reply.
pub fn decode_merkle_payload_json(input:&str,expected:VersionDigest,limits:MemoryJsonLimits)
    ->Result<Vec<u8>>{
    let node=parse_merkle_reply(input,limits)?;
    let f=Fields::parse(&node)?;f.allow(&["ok","content"])?;require_success(&f,input)?;
    let content=Fields::parse(f.required("content")?)?;
    content.allow(&["digest","encoding","payload"])?;
    if digest(content.text("digest")?)?!=expected{
        return Err(MerkleSyncError::DigestMismatch.into());
    }
    if !matches!(content.text("encoding")?,"utf8"|"hex"){
        return Err(MemoryJsonError::Invalid("payload encoding"));
    }
    let bytes=payload(&content,merkle_limits(limits).max_payload_bytes)?;
    if VersionStore::payload_digest(&bytes)!=expected{return Err(MerkleSyncError::DigestMismatch.into());}
    Ok(bytes)
}
fn replica_inventory_field(n:&Node,limits:ReplicaLimits)->Result<ReplicaInventory>{
    let f=Fields::parse(n)?;f.allow(&["commits","contents"])?;
    let parse=|n:&Node|->Result<BTreeSet<VersionDigest>>{
        let mut set=BTreeSet::new();
        for v in array(n,limits.max_index_records)?{
            if !set.insert(digest(text(v)?)?){return Err(MemoryJsonError::Invalid("duplicate inventory digest"));}
        }
        Ok(set)
    };
    Ok(ReplicaInventory{commits:parse(f.required("commits")?)?,contents:parse(f.required("contents")?)?})
}
fn write_inventory(w:&mut Writer,inventory:&ReplicaInventory)->Result<()>{
    w.raw("{\"commits\":[")?;
    for (i,d) in inventory.commits.iter().enumerate(){if i>0{w.raw(",")?;}w.hex(d)?;}
    w.raw("],\"contents\":[")?;
    for (i,d) in inventory.contents.iter().enumerate(){if i>0{w.raw(",")?;}w.hex(d)?;}
    w.raw("]}")
}

fn cognitive_request(f:&Fields<'_>,limits:MemoryJsonLimits)->Result<(CognitiveLimits,Vec<CognitiveCandidate>)>{
    let mut context=limits.context;
    let b=Fields::parse(f.required("budget")?)?;
    b.allow(&["expanded_payload_bytes","objects","edges","key_bytes","logical_payload_bytes","transfer_bytes"])?;
    let expanded=commit_id(b.text("expanded_payload_bytes")?)?.0;
    for (field,cap) in [
        ("objects",&mut context.max_objects),("edges",&mut context.max_edges),
        ("key_bytes",&mut context.max_key_bytes),
        ("logical_payload_bytes",&mut context.max_logical_payload_bytes),
        ("transfer_bytes",&mut context.max_transfer_bytes)]{
        if let Some(value)=b.optional(field){*cap=(*cap).min(commit_id(text(value)?)?.0);}
    }
    let d=ContextPlanLimits::default();
    let plan_limits=ContextPlanLimits{context,max_candidates:d.max_candidates.min(limits.max_edits),..d};
    let mut candidates=Vec::new();
    for n in array(f.required("candidates")?,plan_limits.max_candidates)?{
        let c=Fields::parse(n)?;
        c.allow(&["revision","criticality","relevance"])?;
        let criticality=match c.text("criticality")?{
            "C0"=>Criticality::C0,"C1"=>Criticality::C1,"C2"=>Criticality::C2,
            "C3"=>Criticality::C3,"C4"=>Criticality::C4,"C5"=>Criticality::C5,
            _=>return Err(MemoryJsonError::Invalid("criticality")),
        };
        let raw=c.text("relevance")?;
        if raw.is_empty()||!raw.bytes().all(|b|b.is_ascii_digit()){
            return Err(MemoryJsonError::Invalid("relevance"));
        }
        let relevance=raw.parse::<u32>().map_err(|_|MemoryJsonError::Invalid("relevance"))?;
        candidates.push(CognitiveCandidate{revision:revision(c.required("revision")?)?,criticality,relevance});
    }
    Ok((CognitiveLimits{plan:plan_limits,max_expanded_payload_bytes:expanded},candidates))
}
fn cognitive_error(e:CognitiveError)->MemoryJsonError{
    match e{
        CognitiveError::Plan(e)=>MemoryJsonError::ContextPlan(e),
        CognitiveError::Invalid(s)=>MemoryJsonError::Invalid(s),
        CognitiveError::StaleRevision(k)=>MemoryJsonError::Reason(ReasonError::StaleRevision(k)),
        CognitiveError::Fidelity(_)=>MemoryJsonError::Invalid("cognitive fidelity failure"),
    }
}
fn write_cognitive(w:&mut Writer,compiled:&CognitivePlan,expanded:usize)->Result<()>{
    let p=&compiled.plan.package;
    w.manifest_header(p.manifest())?;
    w.raw(",\"profile\":")?;w.string(&compiled.profile)?;
    w.raw(",\"fidelity\":\"exact_revision_retention\"")?;
    w.raw(",\"entries\":")?;w.entries(p.manifest().entries())?;
    w.raw(",\"payloads\":")?;w.payloads(p)?;w.transfer_stats(p)?;
    w.raw(&format!(",\"expanded_payload_bytes\":{},\"expanded_payload_budget\":{},\"receipt\":[",
        compiled.plan.stats.expanded_payload_bytes,expanded))?;
    for (i,r) in compiled.receipt.iter().enumerate(){
        if i>0{w.raw(",")?;}
        w.raw("{\"revision\":")?;w.revision(&r.candidate.revision)?;
        w.raw(",\"criticality\":")?;w.string(match r.candidate.criticality{
            Criticality::C0=>"C0",Criticality::C1=>"C1",Criticality::C2=>"C2",
            Criticality::C3=>"C3",Criticality::C4=>"C4",Criticality::C5=>"C5",
        })?;
        w.raw(&format!(",\"relevance\":{},\"disposition\":",r.candidate.relevance))?;
        w.string(match &r.disposition{
            CognitiveDisposition::Root=>"root",CognitiveDisposition::Dependency=>"dependency",
            CognitiveDisposition::Deferred(_)=>"deferred",CognitiveDisposition::Noise=>"noise",
        })?;
        match &r.disposition{
            CognitiveDisposition::Deferred(ContextOmission::Budget(label))=>{
                w.raw(",\"limit\":")?;w.string(label)?;
            }
            CognitiveDisposition::Deferred(ContextOmission::Review{key,state})=>{
                w.raw(",\"blocked_key\":")?;w.key(key)?;
                w.raw(",\"review\":")?;w.string(match state{
                    ReviewState::Untracked=>"untracked",ReviewState::Current=>"current",
                    ReviewState::NeedsReview=>"needs_review",ReviewState::DeclaredRefuted=>"declared_refuted",
                    ReviewState::Missing=>"missing",
                })?;
            }
            _=>{}
        }
        w.raw("}")?;
    }
    w.raw("]")
}
fn write_search(w:&mut Writer,result:&KnowledgeSearchResult,stats:KnowledgeSearchIndexStats)->Result<()>{
    w.raw("\"assurance\":\"lexical_and_declared_associations\",\"terms\":[")?;
    for (i,t) in result.terms.iter().enumerate(){if i>0{w.raw(",")?;}w.string(t)?;}
    w.raw("],\"hits\":[")?;
    for (i,h) in result.hits.iter().enumerate(){
        if i>0{w.raw(",")?;}
        w.raw("{\"revision\":")?;w.revision(&h.revision)?;
        w.raw(&format!(",\"matched_terms\":{},\"name_matches\":{},\"explicit_seed\":{}",h.matched_terms,h.name_matches,h.explicit_seed))?;
        if let Some(path)=&h.path{
            w.raw(",\"path\":{\"seed\":")?;w.revision(&path.seed)?;
            w.raw(",\"edges\":[")?;
            for (j,e) in path.edges.iter().enumerate(){
                if j>0{w.raw(",")?;}
                w.raw("{\"revision\":")?;w.revision(&e.revision)?;
                w.raw(",\"relation\":")?;w.revision(&e.relation)?;
                w.raw(",\"parent\":")?;w.key(&e.parent)?;
                w.raw(",\"label\":")?;w.string(&e.label)?;
                w.raw(&format!(",\"distance\":{},\"forward\":{}}}",e.distance,e.forward))?;
            }
            w.raw("]}")?;
        }
        w.raw("}")?;
    }
    w.raw(&format!("],\"stats\":{{\"documents\":{},\"postings\":{},\"skipped_noncurrent\":{},\"skipped_internal\":{},\"skipped_binary\":{},\"skipped_large\":{},\"skipped_long_tokens\":{},\"posting_visits\":{},\"graph_edge_visits\":{},\"candidates\":{}}}}}",
        stats.documents,stats.postings,stats.skipped_noncurrent,stats.skipped_internal,stats.skipped_binary,
        stats.skipped_large,stats.skipped_long_tokens,result.stats.posting_visits,result.stats.graph_edge_visits,result.stats.candidates))?;
    Ok(())
}


// Typed, bounded SQL result transport. Numeric values are decimal strings
// rather than lossy JSON numbers. Nested values retain canonical bytes
// and their schema; lists preserve each NULL lane.
fn sql_tag(w:&mut Writer,tag:&str,value:&str)->Result<()>{
    w.raw("{")?;w.string(tag)?;w.raw(":")?;w.string(value)?;w.raw("}")
}
fn sql_list<T>(w:&mut Writer,tag:&str,items:&[Option<T>],
    mut emit:impl FnMut(&mut Writer,&T)->Result<()>)->Result<()>{
    w.raw("{")?;w.string(tag)?;w.raw(":[")?;
    for (i,item) in items.iter().enumerate(){
        if i>0{w.raw(",")?;}
        match item{Some(value)=>emit(w,value)?,None=>w.raw("null")?,}
    }
    w.raw("]}")
}
fn write_knowledge_sql_value(w:&mut Writer,v:&crate::database::Value)->Result<()>{
    use crate::database::Value;
    use crate::types::LogicalType;
    match v{
        Value::Null=>w.raw("null"),
        Value::Boolean(v)=>w.raw(if *v{"true"}else{"false"}),
        Value::Text(v)=>w.string(v),
        Value::Integer(v)=>sql_tag(w,"integer",&v.to_string()),
        Value::Count(v)|Value::Unsigned(v)=>sql_tag(w,"unsigned",&v.to_string()),
        Value::Decimal(v)=>sql_tag(w,"decimal",&v.to_string()),
        Value::Float(_)=>sql_tag(w,"float",&v.as_float().expect("float").to_string()),
        Value::Date(v)=>sql_tag(w,"date",&crate::temporal::format_date(*v)),
        Value::Time(v)=>sql_tag(w,"time",&crate::temporal::format_time(*v)),
        Value::Timestamp(v)=>sql_tag(w,"timestamp",&crate::temporal::format_timestamp(*v)),
        Value::TimestampS(v)=>sql_tag(w,"timestamp_s",&crate::temporal::format_precise_timestamp(LogicalType::TimestampS,*v)),
        Value::TimestampMs(v)=>sql_tag(w,"timestamp_ms",&crate::temporal::format_precise_timestamp(LogicalType::TimestampMs,*v)),
        Value::TimestampNs(v)=>sql_tag(w,"timestamp_ns",&crate::temporal::format_precise_timestamp(LogicalType::TimestampNs,*v)),
        Value::TimestampTz(v)=>sql_tag(w,"timestamptz",&crate::temporal::format_timestamp_tz(*v)),
        Value::TimeTz(v)=>sql_tag(w,"timetz",&crate::temporal::format_time_tz(*v)),
        Value::Interval(v)=>sql_tag(w,"interval",&v.format()),
        Value::Uuid(v)=>sql_tag(w,"uuid",&crate::uuid::format(*v)),
        Value::Blob(v)=>{w.raw("{\"hex\":")?;w.hex(v)?;w.raw("}")},
        Value::BitString(v)=>{w.raw("{\"bitstring_hex\":")?;w.hex(v)?;w.raw("}")},
        Value::Nested(schema,v)=>{
            w.raw("{\"nested\":{\"schema_hex\":")?;w.hex(schema)?;
            w.raw(",\"value_hex\":")?;w.hex(v)?;w.raw("}}")
        }
        Value::Map(k,v,b)=>{
            w.raw("{\"map\":{\"key_tag\":")?;w.string(&k.to_string())?;
            w.raw(",\"value_tag\":")?;w.string(&v.to_string())?;
            w.raw(",\"value_hex\":")?;w.hex(b)?;w.raw("}}")
        }
        Value::BigIntList(items)=>sql_list(w,"bigint_list",items,|w,v|w.string(&v.to_string())),
        Value::UBigIntList(items)=>sql_list(w,"ubigint_list",items,|w,v|w.string(&v.to_string())),
        Value::BoolList(items)=>sql_list(w,"boolean_list",items,|w,v|w.raw(if *v{"true"}else{"false"})),
        Value::FloatList(items)=>sql_list(w,"float_list",items,|w,v|
            w.string(&Value::Float(*v).as_float().expect("float").to_string())),
        Value::DecimalList(items)=>sql_list(w,"decimal_list",items,|w,v|w.string(&v.to_string())),
        Value::TextList(items)=>sql_list(w,"text_list",items,|w,v|w.string(v)),
    }
}

#[cfg(unix)]
pub(super) fn encode_sql_observation(sql:&str,snapshot:&VersionDigest,tables:Option<&BTreeMap<String,VersionDigest>>,selected:Option<&BTreeSet<String>>,blocks:Option<&crate::database::storage::PairedBlockPins>,result:&crate::database::ResultSet,max:usize)->Result<Vec<u8>>{
    let crate::database::ResultSet::Rows{columns,rows}=result else{
        return Err(MemoryJsonError::Invalid("SQL observation requires rows"));
    };
    let mut w=Writer::new(max);
    w.raw("{\"format\":")?;
    w.string(if blocks.is_some(){"rustedduck/sql-observation/v4"}else if selected.is_some(){"rustedduck/sql-observation/v3"}else if tables.is_some(){"rustedduck/sql-observation/v2"}else{"rustedduck/sql-observation/v1"})?;
    w.raw(",\"sql_snapshot_digest\":")?;w.hex(snapshot)?;w.raw(",\"sql\":")?;w.string(sql)?;
    if let Some(tables)=tables{
        if tables.is_empty(){return Err(MemoryJsonError::Invalid("empty SQL dependency scope"));}
        w.raw(",\"table_dependencies\":[")?;
        for (i,(table,digest)) in tables.iter().enumerate(){
            if i>0{w.raw(",")?;}
            w.raw("{\"table\":")?;w.string(table)?;
            w.raw(",\"digest\":")?;w.hex(digest)?;w.raw("}")?;
        }
        w.raw("]")?;
    }
    if let Some(selected)=selected{
        if selected.is_empty()||tables.map_or(true,|t|t.len()!=1){return Err(MemoryJsonError::Invalid("column dependency scope"));}
        w.raw(",\"column_dependencies\":[")?;
        for (i,column) in selected.iter().enumerate(){if i>0{w.raw(",")?;}w.string(column)?;}
        w.raw("]")?;
    }
    if let Some(blocks)=blocks{
        if selected.is_none()||tables.map_or(true,|t|t.len()!=1||t.values().next()!=Some(&blocks.root()))||
            blocks.blocks.len()>crate::database::storage::MAX_PAIRED_BLOCK_PINS{
            return Err(MemoryJsonError::Invalid("block dependency root"));
        }
        w.raw(",\"block_dependencies\":{\"schema\":")?;w.hex(&blocks.schema)?;
        w.raw(",\"blocks\":[")?;
        for (i,digest) in blocks.blocks.iter().enumerate(){if i>0{w.raw(",")?;}w.hex(digest)?;}
        w.raw("]}")?;
    }
    w.raw(",\"columns\":[")?;
    for (i,column) in columns.iter().enumerate(){if i>0{w.raw(",")?;}w.string(column)?;}
    w.raw("],\"rows\":[")?;
    for (i,row) in rows.iter().enumerate(){
        if i>0{w.raw(",")?;}w.raw("[")?;
        for (j,value) in row.iter().enumerate(){
            if j>0{w.raw(",")?;}write_knowledge_sql_value(&mut w,value)?;
        }
        w.raw("]")?;
    }
    w.raw("]}")?;Ok(w.out.into_bytes())
}
/// Validate the observation envelope and bound the parser. The content
/// address is verified by the caller before trusting the metadata.
#[cfg(unix)]
pub(super) fn decode_sql_observation(bytes:&[u8])->Result<(VersionDigest,String,Option<BTreeMap<String,VersionDigest>>,Option<BTreeSet<String>>,Option<crate::database::storage::PairedBlockPins>)>{
    let input=std::str::from_utf8(bytes).map_err(|_|MemoryJsonError::Invalid("observation UTF-8"))?;
    let node=json::parse(input).map_err(|e|match e{
        json::Error::Limit=>MemoryJsonError::Limit("observation parser"),
        _=>MemoryJsonError::Invalid("observation JSON"),
    })?;
    let f=Fields::parse(&node)?;
    f.allow(&["format","sql_snapshot_digest","sql","columns","rows","table_dependencies","column_dependencies","block_dependencies"])?;
    let tables=match (f.text("format")?,f.optional("table_dependencies")){
        ("rustedduck/sql-observation/v1",None)=>None,
        ("rustedduck/sql-observation/v2"|"rustedduck/sql-observation/v3"|"rustedduck/sql-observation/v4",Some(n))=>{
            let mut tables=BTreeMap::new();
            for entry in array(n,4096)?{
                let entry=Fields::parse(entry)?;entry.allow(&["table","digest"])?;
                let name=entry.text("table")?;
                if name.is_empty()||name.len()>65536||tables.insert(name.to_owned(),digest(entry.text("digest")?)?).is_some(){
                    return Err(MemoryJsonError::Invalid("SQL dependency table identity"));
                }
            }
            if tables.is_empty(){return Err(MemoryJsonError::Invalid("empty SQL dependency scope"));}
            Some(tables)
        }
        _=>return Err(MemoryJsonError::Invalid("observation format")),
    };
    let selected=match (f.text("format")?,f.optional("column_dependencies")){
        ("rustedduck/sql-observation/v3"|"rustedduck/sql-observation/v4",Some(node))=>{
            if tables.as_ref().map_or(true,|t|t.len()!=1){return Err(MemoryJsonError::Invalid("column scope requires one table"));}
            let mut selected=BTreeSet::new();
            for node in array(node,4096)?{
                let name=text(node)?;
                if name.is_empty()||name.len()>65536||!selected.insert(name.to_owned()){
                    return Err(MemoryJsonError::Invalid("column dependency identity"));
                }
            }
            if selected.is_empty(){return Err(MemoryJsonError::Invalid("empty column scope"));}
            Some(selected)
        }
        ("rustedduck/sql-observation/v1"|"rustedduck/sql-observation/v2",None)=>None,
        _=>return Err(MemoryJsonError::Invalid("column scope format")),
    };
    let blocks=match (f.text("format")?,f.optional("block_dependencies")){
        ("rustedduck/sql-observation/v4",Some(node))=>{
            let fields=Fields::parse(node)?;fields.allow(&["schema","blocks"])?;
            let pins=crate::database::storage::PairedBlockPins{
                schema:digest(fields.text("schema")?)?,
                blocks:array(fields.required("blocks")?,crate::database::storage::MAX_PAIRED_BLOCK_PINS)?
                    .iter().map(|n|digest(text(n)?)).collect::<Result<Vec<_>>>()?,
            };
            if selected.is_none()||tables.as_ref().map_or(true,|t|t.len()!=1||t.values().next()!=Some(&pins.root())){
                return Err(MemoryJsonError::Invalid("block dependency root"));
            }
            Some(pins)
        }
        ("rustedduck/sql-observation/v1"|"rustedduck/sql-observation/v2"|"rustedduck/sql-observation/v3",None)=>None,
        _=>return Err(MemoryJsonError::Invalid("block scope format")),
    };
    let columns=array(f.required("columns")?,usize::MAX)?;
    for column in columns{text(column)?;}
    for row in array(f.required("rows")?,usize::MAX)?{
        if array(row,columns.len())?.len()!=columns.len(){return Err(MemoryJsonError::Invalid("observation row shape"));}
    }
    Ok((digest(f.text("sql_snapshot_digest")?)?,f.text("sql")?.to_owned(),tables,selected,blocks))
}

#[cfg(unix)]
fn write_result_stats(w:&mut Writer,stats:crate::database::PairedResultStats)->Result<()>{
    w.raw(",\"incremental\":")?;w.raw(if stats.incremental{"true"}else{"false"})?;
    w.raw(",\"join_pairs\":")?;w.raw(if stats.join_pairs{"true"}else{"false"})?;
    w.raw(",\"join_partitions\":")?;w.raw(if stats.join_partitions{"true"}else{"false"})?;
    w.raw(",\"join_arity\":")?;w.string(&stats.join_arity.to_string())?;
    w.raw(",\"executed_blocks\":")?;w.string(&stats.executed_blocks.to_string())?;
    w.raw(",\"reused_blocks\":")?;w.string(&stats.reused_blocks.to_string())?;
    Ok(())
}

#[cfg(unix)]
pub(super) fn sql_observation_reply(at:CommitId,revision:&Revision,created:bool,stats:crate::database::PairedResultStats,max:usize)->Result<String>{
    let mut w=Writer::new(max);
    w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
    w.raw(",\"source\":")?;w.revision(revision)?;
    w.raw(",\"created\":")?;w.raw(if created{"true"}else{"false"})?;
    write_result_stats(&mut w,stats)?;
    w.raw(",\"assurance\":\"captured_sql_result\"}")?;Ok(w.out)
}

#[cfg(unix)]
pub(super) struct SqlRefreshRequest{
    pub(super) branch:String,
    pub(super) expected:CommitId,
    pub(super) sql:String,
    pub(super) source:Revision,
    pub(super) targets:Vec<Revision>,
}
#[cfg(unix)]
pub(super) fn decode_sql_refresh_request(input:&str,limits:MemoryJsonLimits)->Result<SqlRefreshRequest>{
    if input.len()>limits.max_request_bytes{return Err(MemoryJsonError::Limit("SQL refresh request bytes"));}
    let node=json::parse(input).map_err(|e|match e{
        json::Error::Limit=>MemoryJsonError::Limit("SQL refresh parser"),
        _=>MemoryJsonError::Invalid("SQL refresh JSON"),
    })?;
    let f=Fields::parse(&node)?;
    f.allow(&["branch","expected","sql","source","targets"])?;
    let targets=array(f.required("targets")?,limits.max_edits)?
        .iter().map(revision).collect::<Result<Vec<_>>>()?;
    let mut keys=BTreeSet::new();
    if targets.iter().any(|r|!keys.insert(&r.key)){
        return Err(MemoryJsonError::Invalid("duplicate SQL refresh target"));
    }
    Ok(SqlRefreshRequest{branch:f.text("branch")?.to_owned(),expected:f.id("expected")?,
        sql:f.text("sql")?.to_owned(),source:revision(f.required("source")?)?,targets})
}
#[cfg(unix)]
pub(super) fn sql_refresh_reply(at:CommitId,previous:&Revision,source:&Revision,
    result_matches:bool,rebound:&[Revision],created:bool,stats:crate::database::PairedResultStats,max:usize)->Result<String>{
    let mut w=Writer::new(max);
    w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
    w.raw(",\"previous_source\":")?;w.revision(previous)?;
    w.raw(",\"source\":")?;w.revision(source)?;
    w.raw(",\"result_matches\":")?;w.raw(if result_matches{"true"}else{"false"})?;
    w.raw(",\"created\":")?;w.raw(if created{"true"}else{"false"})?;
    w.raw(",\"rebound\":[")?;
    for (i,target) in rebound.iter().enumerate(){if i>0{w.raw(",")?;}w.revision(target)?;}
    w.raw("]")?;write_result_stats(&mut w,stats)?;
    w.raw(",\"assurance\":\"explicit_exact_result_rebind\"}")?;Ok(w.out)
}

fn acknowledgement(id:CommitId,max:usize)->Result<String>{
    let mut w=Writer::new(max);
    w.raw("{\"ok\":true,\"commit\":")?;w.string(&id.0.to_string())?;w.raw("}")?;
    Ok(w.out)
}

impl VersionStore{
    /// Execute one strict JSON command. Read responses are bounded. Mutating
    /// commands reserve enough response space before mutation, so an output
    /// limit cannot cause a successful write to be reported as a failure.
    /// No implicit disk checkpoint; caller owns durability and authorization.
    pub fn execute_memory_json(&mut self,input:&str,limits:MemoryJsonLimits)->Result<String>{
        if input.len()>limits.max_request_bytes{return Err(MemoryJsonError::Limit("request bytes"));}
        let node=json::parse(input).map_err(|e|match e{
            json::Error::Limit=>MemoryJsonError::Limit("JSON parser"),
            _=>MemoryJsonError::Invalid("JSON syntax"),
        })?;
        let f=Fields::parse(&node)?;
        let op=f.text("op")?;
        if matches!(op,"remember"|"branch"|"merge"|"reason_store"|"reason_graph_store"|"replica_import"|"merge_gf2"|"refresh_graphs"|"refresh_demanded_graphs"|"work_state_write"|"pin_external_refs"|"register_external_provider"|"track_git_ref"|"record_tracked_git")&&limits.max_response_bytes<128{
            return Err(MemoryJsonError::Limit("mutation response reservation"));
        }
        let max=limits.max_response_bytes;
        match op{
            "review_certificate"=>{
                f.allow(&["op","at"])?;
                let at=f.id("at")?;
                let index=self.review_index(at,ReviewLimits{
                    knowledge:limits.context.knowledge,impact:impact_limits(limits),..ReviewLimits::default()})?;
                let c=ReviewCertificateLimits::default();
                let c=ReviewCertificateLimits{max_bytes:c.max_bytes.min(max.saturating_sub(256)/2),..c};
                let cert=index.to_certificate(self,c)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"snapshot_digest\":")?;w.hex(&self.snapshot_digest(at)?)?;
                w.raw(",\"certificate\":")?;w.hex(&cert)?;w.raw("}")?;Ok(w.out)
            }
            "knowledge_review_delta"=>{
                f.allow(&["op","before","after","certificate"])?;
                let before=f.id("before")?;
                let review=ReviewLimits{knowledge:limits.context.knowledge,impact:impact_limits(limits),..ReviewLimits::default()};
                let mut index=if let Some(value)=f.optional("certificate"){
                    let c=ReviewCertificateLimits::default();
                    let c=ReviewCertificateLimits{max_bytes:c.max_bytes.min(limits.max_request_bytes/2),..c};
                    let bytes=unhex(text(value)?,c.max_bytes)?;
                    self.review_from_certificate(before,&bytes,review,c)?
                }else{self.review_index(before,review)?};
                let delta=index.advance(self,f.id("after")?)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&index.at().0.to_string())?;
                w.raw(",\"clear\":")?;w.raw(if index.is_clear(){"true"}else{"false"})?;
                w.raw(",\"transitions\":[")?;
                for (i,t) in delta.transitions.iter().enumerate(){
                    if i>0{w.raw(",")?;}
                    w.raw("{\"key\":")?;w.key(&t.key)?;
                    for (field,state) in [(",\"before\":",t.before),(",\"after\":",t.after)]{
                        w.raw(field)?;
                        match state{
                            None=>w.raw("null")?,
                            Some(s)=>w.string(match s{
                                ReviewState::Untracked=>"untracked",ReviewState::Current=>"current",
                                ReviewState::NeedsReview=>"needs_review",ReviewState::DeclaredRefuted=>"declared_refuted",
                                ReviewState::Missing=>"missing",
                            })?,
                        }
                    }
                    w.raw("}")?;
                }
                let s=delta.stats;
                w.raw(&format!(r#"],"stats":{{"rechecked_keys":{},"reused_keys":{},"rechecked_edges":{},"revision_bytes":{},"closure_edges":{},"logical_revision_bytes":{}}}}}"#,
                    s.rechecked_keys,s.reused_keys,s.rechecked_edges,s.revision_bytes,s.closure_edges,s.logical_revision_bytes))?;
                Ok(w.out)
            }
            "knowledge_impact"=>{
                f.allow(&["op","before","after"])?;
                let mut index=self.knowledge_index(f.id("before")?,impact_limits(limits))?;
                let impact=index.advance(self,f.id("after")?)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"changed_objects\":")?;w.keys(&impact.delta.changed_objects)?;
                w.raw(",\"changed_metadata_targets\":")?;w.keys(&impact.delta.changed_metadata_targets)?;
                w.raw(",\"affected\":")?;w.keys(&impact.delta.affected)?;
                let s=impact.stats;
                w.raw(&format!(r#","stats":{{"changed_snapshot_keys":{},"decoded_records":{},"affected_keys":{},"traversed_edges":{},"skipped_snapshot_entries":{}}}}}"#,
                    s.changed_snapshot_keys,s.decoded_records,s.affected_keys,s.traversed_edges,s.skipped_snapshot_entries))?;
                Ok(w.out)
            }
            "knowledge_sql"=>{
                f.allow(&["op","at","before","sql","include_payload","budget"])?;
                let at=f.id("at")?;
                let before=f.optional("before").map(|v|commit_id(text(v)?)).transpose()?;
                let include=match f.optional("include_payload"){
                    None=>false,
                    Some(n) if matches!(&n.kind,Kind::Bool)=>n.raw(input)=="true",
                    _=>return Err(MemoryJsonError::Invalid("include_payload boolean")),
                };
                let d=KnowledgeSqlLimits::default();
                let mut caps=KnowledgeSqlLimits{knowledge:limits.context.knowledge,
                    max_rows:d.max_rows.min(limits.context.knowledge.max_objects.saturating_add(limits.context.knowledge.max_edges)),
                    max_cell_bytes:d.max_cell_bytes.min(limits.context.knowledge.max_hashed_payload_bytes),
                    max_payload_bytes:d.max_payload_bytes.min(limits.context.max_logical_payload_bytes),..d};
                caps.sql.max_result_rows=caps.sql.max_result_rows.min(limits.context.max_objects);
                if let Some(b)=f.optional("budget"){
                    let b=Fields::parse(b)?;
                    b.allow(&["projection_rows","projection_bytes","payload_bytes","result_rows"])?;
                    for (field,cap) in [("projection_rows",&mut caps.max_rows),("projection_bytes",&mut caps.max_cell_bytes),
                        ("payload_bytes",&mut caps.max_payload_bytes),("result_rows",&mut caps.sql.max_result_rows)]{
                        if let Some(value)=b.optional(field){*cap=(*cap).min(commit_id(text(value)?)?.0);}
                    }
                }
                let map_error=|e:KnowledgeSqlError|match e{
                    KnowledgeSqlError::Version(e)=>MemoryJsonError::Version(e),
                    KnowledgeSqlError::Knowledge(e)=>MemoryJsonError::Knowledge(e),
                    KnowledgeSqlError::Limit(s)=>MemoryJsonError::Limit(s),
                    KnowledgeSqlError::Invalid(s)=>MemoryJsonError::Invalid(s),
                    KnowledgeSqlError::Association(_)=>MemoryJsonError::Invalid("association projection"),
                    KnowledgeSqlError::Sql(_)=>MemoryJsonError::Invalid("knowledge SQL query or projection"),
                };
                let mut view=self.knowledge_sql_view_between(at,before,include,caps).map_err(map_error)?;
                let result=view.query(f.text("sql")?).map_err(map_error)?;
                let crate::database::ResultSet::Rows{columns,rows}=result else{
                    return Err(MemoryJsonError::Invalid("knowledge SQL requires rows"));
                };
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                w.raw(",\"snapshot_digest\":")?;w.hex(&view.digest())?;
                w.raw(",\"columns\":[")?;
                for (i,c) in columns.iter().enumerate(){if i>0{w.raw(",")?;}w.string(c)?;}
                w.raw("],\"rows\":[")?;
                for (i,row) in rows.iter().enumerate(){
                    if i>0{w.raw(",")?;}
                    w.raw("[")?;
                    for (j,v) in row.iter().enumerate(){
                        if j>0{w.raw(",")?;}
                        write_knowledge_sql_value(&mut w,v)?;
                    }
                    w.raw("]")?;
                }
                let s=view.stats();
                w.raw(&format!("],\"projection\":{{\"rows\":{},\"cell_bytes\":{},\"payload_bytes\":{}}}}}",
                    s.rows,s.cell_bytes,s.payload_bytes))?;
                Ok(w.out)
            }
            "search_knowledge"|"compile_search_context"=>{
                let compile=op=="compile_search_context";
                if compile{f.allow(&["op","at","text","matching","kind","seed","graph_depth","graph_neighbors","direction","label","limit","profile","candidates","known","budget"])?;}
                else{f.allow(&["op","at","text","matching","kind","seed","graph_depth","graph_neighbors","direction","label","limit"])?;}
                let at=f.id("at")?;
                let matching=match f.optional("matching").map(text).transpose()?{
                    None|Some("all")=>SearchMatch::All,Some("any")=>SearchMatch::Any,
                    _=>return Err(MemoryJsonError::Invalid("search matching")),
                };
                let filter=f.optional("kind").map(|n|kind(text(n)?)).transpose()?;
                let seed=f.optional("seed").map(key).transpose()?;
                let depth=f.optional("graph_depth").map(|n|commit_id(text(n)?).map(|id|id.0)).transpose()?.unwrap_or(0);
                let neighbors=f.optional("graph_neighbors").map(|n|commit_id(text(n)?).map(|id|id.0)).transpose()?.unwrap_or(if depth>0{32}else{0});
                let direction=match f.optional("direction").map(text).transpose()?{
                    None|Some("both")=>AssociationDirection::Both,
                    Some("outgoing")=>AssociationDirection::Outgoing,Some("incoming")=>AssociationDirection::Incoming,
                    _=>return Err(MemoryJsonError::Invalid("association direction")),
                };
                let label=f.optional("label").map(text).transpose()?;
                let limit=commit_id(f.text("limit")?)?.0;
                let d=KnowledgeSearchLimits::default();
                let a=AssociationLimits::default();
                let l=KnowledgeSearchLimits{knowledge:limits.context.knowledge,
                    association:AssociationLimits{knowledge:limits.context.knowledge,
                        max_visited:a.max_visited.min(limits.context.max_objects),
                        max_record_bytes:a.max_record_bytes.min(limits.context.max_logical_payload_bytes),..a},
                    max_candidates:d.max_candidates.min(limits.context.max_objects),
                    max_scan_bytes:d.max_scan_bytes.min(limits.context.knowledge.max_hashed_payload_bytes),
                    ..d};
                let map_error=|e:KnowledgeSearchError|match e{
                    KnowledgeSearchError::Version(e)=>MemoryJsonError::Version(e),
                    KnowledgeSearchError::Knowledge(e)=>MemoryJsonError::Knowledge(e),
                    KnowledgeSearchError::Invalid(s)=>MemoryJsonError::Invalid(s),
                    KnowledgeSearchError::Limit(s)=>MemoryJsonError::Limit(s),
                    KnowledgeSearchError::ForeignSnapshot=>MemoryJsonError::Invalid("foreign search index"),
                    KnowledgeSearchError::Association(e)=>match e{
                        AssociationError::Version(e)=>MemoryJsonError::Version(e),
                        AssociationError::Knowledge(e)=>MemoryJsonError::Knowledge(e),
                        AssociationError::Invalid(s)=>MemoryJsonError::Invalid(s),
                        AssociationError::Limit(s)=>MemoryJsonError::Limit(s),
                        AssociationError::StaleRevision(k)=>MemoryJsonError::Reason(ReasonError::StaleRevision(k)),
                        AssociationError::ReviewRequired(k,s)=>MemoryJsonError::Context(ContextError::ReviewRequired(k,s)),
                        AssociationError::ForeignSnapshot=>MemoryJsonError::Invalid("foreign association index"),
                    },
                };
                let index=self.knowledge_search_index(at,l).map_err(map_error)?;
                let associations=if depth>0{Some(self.association_index(at,l.association)
                    .map_err(|e|map_error(KnowledgeSearchError::Association(e)))?)}else{None};
                let query=KnowledgeSearchQuery{text:f.optional("text").map(text).transpose()?.unwrap_or(""),
                    matching,kind:filter,seed:seed.as_ref(),graph_depth:depth,graph_neighbors:neighbors,
                    direction,label,limit};
                let stats=index.stats();
                let mut w=Writer::new(max);
                if compile{
                    let (caps,explicit)=cognitive_request(&f,limits)?;
                    let known=inventory(&f,caps.plan.context)?;
                    let compiled=index.compile_context(self,query,associations.as_ref(),f.text("profile")?,&explicit,&known,
                        SearchCompileLimits{cognitive:caps,max_path_edges:caps.plan.context.max_edges,
                            max_receipt_key_bytes:caps.plan.context.max_key_bytes})
                        .map_err(|e|match e{
                            SearchCompileError::Search(e)=>map_error(e),
                            SearchCompileError::Cognitive(e)=>cognitive_error(e),
                            SearchCompileError::Invalid(s)=>MemoryJsonError::Invalid(s),
                            SearchCompileError::Limit(s)=>MemoryJsonError::Limit(s),
                        })?;
                    write_cognitive(&mut w,&compiled.cognitive,caps.max_expanded_payload_bytes)?;
                    w.raw(",\"retrieval\":{")?;
                    write_search(&mut w,&compiled.search,stats)?;
                    w.raw("}")?;
                }else{
                    let result=index.search(self,query,associations.as_ref()).map_err(map_error)?;
                    w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                    w.raw(",")?;write_search(&mut w,&result,stats)?;
                }
                Ok(w.out)
            }
            "associate_knowledge"|"recall_associations"=>{
                let write=op=="associate_knowledge";
                let d=AssociationLimits::default();
                let l=AssociationLimits{knowledge:limits.context.knowledge,
                    max_records:d.max_records.min(limits.context.knowledge.max_objects),
                    max_record_bytes:d.max_record_bytes.min(limits.context.max_logical_payload_bytes),
                    max_visited:d.max_visited.min(limits.context.max_objects),..d};
                let map_error=|e:AssociationError|match e{
                    AssociationError::Version(e)=>MemoryJsonError::Version(e),
                    AssociationError::Knowledge(e)=>MemoryJsonError::Knowledge(e),
                    AssociationError::Invalid(s)=>MemoryJsonError::Invalid(s),
                    AssociationError::Limit(s)=>MemoryJsonError::Limit(s),
                    AssociationError::StaleRevision(k)=>MemoryJsonError::Reason(ReasonError::StaleRevision(k)),
                    AssociationError::ReviewRequired(k,s)=>MemoryJsonError::Context(ContextError::ReviewRequired(k,s)),
                    AssociationError::ForeignSnapshot=>MemoryJsonError::Invalid("foreign association index"),
                };
                if write{
                    f.allow(&["op","branch","expected","source","target","label"])?;
                    if max<512||limits.max_edits<2{return Err(MemoryJsonError::Limit("association response or edits"));}
                    let a=Association{source:revision(f.required("source")?)?,
                        target:revision(f.required("target")?)?,label:f.text("label")?.to_owned()};
                    let r=self.write_association(f.text("branch")?,f.id("expected")?,&a,l).map_err(map_error)?;
                    let mut w=Writer::new(max);
                    w.raw("{\"ok\":true,\"commit\":")?;w.string(&r.commit.0.to_string())?;
                    w.raw(",\"created\":")?;w.raw(if r.created{"true"}else{"false"})?;
                    w.raw(",\"relation\":")?;w.revision(&r.relation)?;
                    w.raw("}")?;Ok(w.out)
                }else{
                    f.allow(&["op","at","seed","direction","label","depth","limit"])?;
                    let at=f.id("at")?;
                    let seed=key(f.required("seed")?)?;
                    let direction=match f.text("direction")?{
                        "outgoing"=>AssociationDirection::Outgoing,
                        "incoming"=>AssociationDirection::Incoming,
                        "both"=>AssociationDirection::Both,
                        _=>return Err(MemoryJsonError::Invalid("association direction")),
                    };
                    let label=f.optional("label").map(text).transpose()?;
                    let depth=commit_id(f.text("depth")?)?.0;
                    let limit=commit_id(f.text("limit")?)?.0;
                    let index=self.association_index(at,l).map_err(map_error)?;
                    let r=index.recall(self,&seed,direction,label,depth,limit).map_err(map_error)?;
                    let stats=index.stats();
                    let mut w=Writer::new(max);
                    w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                    w.raw(",\"seed\":")?;w.revision(&r.seed)?;
                    w.raw(",\"assurance\":\"declared_associations_only\",\"hits\":[")?;
                    for (i,h) in r.hits.iter().enumerate(){
                        if i>0{w.raw(",")?;}
                        w.raw("{\"revision\":")?;w.revision(&h.revision)?;
                        w.raw(",\"parent\":")?;w.key(&h.parent)?;
                        w.raw(",\"relation\":")?;w.revision(&h.relation)?;
                        w.raw(",\"label\":")?;w.string(&h.label)?;
                        w.raw(&format!(",\"distance\":{},\"forward\":{}",h.distance,h.forward))?;
                        w.raw("}")?;
                    }
                    w.raw(&format!("],\"active\":{},\"inactive\":{},\"edge_visits\":{}}}",
                        stats.active,stats.inactive,r.edge_visits))?;
                    Ok(w.out)
                }
            }
            "plan_demanded_graphs"|"refresh_demanded_graphs"=>{
                let write=op=="refresh_demanded_graphs";
                if write{f.allow(&["op","branch","expected","baseline","requested","allowed"])?;}
                else{f.allow(&["op","at","baseline","requested","allowed"])?;}
                let d=RefreshLimits::default();
                let l=RefreshLimits{max_graphs:d.max_graphs.min(limits.max_edits),
                    max_total_nodes:d.max_total_nodes.min(limits.max_edits),
                    max_total_recipe_bytes:d.max_total_recipe_bytes.min(limits.context.max_logical_payload_bytes),
                    max_total_output_bytes:d.max_total_output_bytes.min(limits.context.max_logical_payload_bytes),
                    impact:impact_limits(limits),graph:graph_limits(limits)};
                let mut requested=BTreeSet::new();
                let mut allowed=BTreeSet::new();
                let mut key_bytes=0usize;
                for (field,set) in [("requested",&mut requested),("allowed",&mut allowed)]{
                    for n in array(f.required(field)?,l.max_graphs)?{
                        let k=key(n)?;
                        key_bytes=key_bytes.saturating_add(k.name.len());
                        if key_bytes>limits.context.max_key_bytes{return Err(MemoryJsonError::Limit("demand key bytes"));}
                        if !set.insert(k){return Err(MemoryJsonError::Invalid("duplicate demand graph"));}
                    }
                }
                let baseline=f.id("baseline")?;
                if write{
                    let r=self.refresh_demanded_graphs(f.text("branch")?,f.id("expected")?,baseline,&requested,&allowed,l)?;
                    acknowledgement(r.refresh.commit,max)
                }else{
                    let at=f.id("at")?;
                    let p=self.plan_demanded_graphs(at,baseline,&requested,&allowed,l)?;
                    let mut w=Writer::new(max);
                    w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                    w.raw(",\"baseline\":")?;w.string(&baseline.0.to_string())?;
                    w.raw(",\"requested\":")?;w.keys(&p.requested)?;
                    w.raw(",\"dependency_graphs\":")?;w.keys(&p.dependency_graphs)?;
                    w.raw(&format!(",\"scanned_nodes\":{},\"scanned_recipe_bytes\":{}}}",p.scanned_nodes,p.scanned_recipe_bytes))?;
                    Ok(w.out)
                }
            }
            "refresh_graphs"=>{
                f.allow(&["op","branch","expected","baseline","allowed"])?;
                let d=RefreshLimits::default();
                let l=RefreshLimits{max_graphs:d.max_graphs.min(limits.max_edits),
                    max_total_nodes:d.max_total_nodes.min(limits.max_edits),
                    max_total_recipe_bytes:d.max_total_recipe_bytes.min(limits.context.max_logical_payload_bytes),
                    max_total_output_bytes:d.max_total_output_bytes.min(limits.context.max_logical_payload_bytes),
                    impact:impact_limits(limits),graph:graph_limits(limits)};
                let mut allowed=BTreeSet::new();
                for n in array(f.required("allowed")?,l.max_graphs)?{
                    if !allowed.insert(key(n)?){return Err(MemoryJsonError::Invalid("duplicate allowed graph"));}
                }
                let r=self.refresh_affected_graphs(f.text("branch")?,f.id("expected")?,f.id("baseline")?,&allowed,l)?;
                acknowledgement(r.commit,max)
            }
            "replica_index_stats"=>{
                f.allow(&["op"])?;
                let stats=self.replica_index_stats(ReplicaLimits::default())?;
                let mut w=Writer::new(max);
                w.raw(&format!(r#"{{"ok":true,"contents":"{}","commits":"{}","distinct_commits":"{}","indexed_bytes":"{}"}}"#,
                    stats.contents,stats.commits,stats.distinct_commits,stats.indexed_bytes))?;
                Ok(w.out)
            }
            "replica_resolve"=>{
                f.allow(&["op","digest"])?;
                let resolved=self.resolve_replica_commit(digest(f.text("digest")?)?,ReplicaLimits::default())?;
                let mut w=Writer::new(max);w.raw("{\"ok\":true,\"commit\":")?;
                match resolved{Some(id)=>w.string(&id.0.to_string())?,None=>w.raw("null")?,}
                w.raw("}")?;Ok(w.out)
            }
            "merge_gf2"=>{
                f.allow(&["op","branch","expected","source","message","allowed"])?;
                let l=Gf2MergeLimits{max_allowed_keys:limits.max_edits,
                    max_input_bytes:limits.context.max_logical_payload_bytes,
                    knowledge:limits.context.knowledge,..Gf2MergeLimits::default()};
                let mut allowed=BTreeSet::new();
                for n in array(f.required("allowed")?,l.max_allowed_keys)?{
                    if !allowed.insert(key(n)?){return Err(MemoryJsonError::Invalid("duplicate allowed key"));}
                }
                let receipt=self.merge_gf2_checked(f.text("branch")?,f.id("expected")?,f.id("source")?,
                    &allowed,f.text("message")?,l)?;
                acknowledgement(receipt.commit,max)
            }
            "replica_inventory"=>{
                f.allow(&["op"])?;
                let inventory=self.replica_inventory(ReplicaLimits::default())?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"inventory\":")?;write_inventory(&mut w,&inventory)?;
                w.raw("}")?;Ok(w.out)
            }
            "replica_export"=>{
                f.allow(&["op","at","known"])?;
                let mut l=ReplicaLimits::default();
                l.max_bundle_bytes=l.max_bundle_bytes.min(max.saturating_sub(256)/2);
                l.max_total_payload_bytes=l.max_total_payload_bytes.min(l.max_bundle_bytes);
                l.max_metadata_bytes=l.max_metadata_bytes.min(l.max_bundle_bytes);
                let known=match f.optional("known"){
                    Some(n)=>replica_inventory_field(n,l)?,None=>ReplicaInventory::default(),
                };
                let bundle=self.export_replica(f.id("at")?,&known,l)?;
                let bytes=bundle.to_bytes(l)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"tip\":")?;w.hex(&bundle.tip)?;
                w.raw(",\"bundle\":")?;w.hex(&bytes)?;w.raw("}")?;Ok(w.out)
            }
            "replica_import"=>{
                f.allow(&["op","branch","expected","trusted_tip","bundle"])?;
                let mut l=ReplicaLimits::default();
                l.max_bundle_bytes=l.max_bundle_bytes.min(limits.max_request_bytes/2);
                l.max_total_payload_bytes=l.max_total_payload_bytes.min(l.max_bundle_bytes);
                l.max_metadata_bytes=l.max_metadata_bytes.min(l.max_bundle_bytes);
                let bytes=unhex(f.text("bundle")?,l.max_bundle_bytes)?;
                let bundle=ReplicaBundle::from_bytes(&bytes,l)?;
                let expected=f.optional("expected").map(|n|commit_id(text(n)?)).transpose()?;
                let id=self.import_replica(f.text("branch")?,expected,digest(f.text("trusted_tip")?)?,bundle,l)?;
                acknowledgement(id,max)
            }
            "merkle_page"=>{
                f.allow(&["op","at","path","expected"])?;
                let request=MerkleRequest{path:merkle_path(f.text("path")?)?,expected:digest(f.text("expected")?)?};
                let page=self.merkle_page(f.id("at")?,&request,merkle_limits(limits))?;
                merkle_response(&page,max)
            }
            "merkle_payload"=>{
                f.allow(&["op","at","revision"])?;
                let sync=merkle_limits(limits);
                let revision=merkle_revision(f.required("revision")?,sync)?;
                let bytes=self.merkle_payload(f.id("at")?,&revision,sync)?;
                let mut w=Writer::new(max);w.raw("{\"ok\":true,\"content\":")?;
                w.payload(&revision.digest,&bytes)?;w.raw("}")?;Ok(w.out)
            }
            "snapshot_identity"=>{
                f.allow(&["op","at"])?;
                let at=f.id("at")?;
                let snapshot=self.get_commit(at)?.snapshot();
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                w.raw(",\"snapshot_digest\":")?;w.hex(&snapshot.merkle_digest())?;
                w.raw(",\"objects\":")?;w.raw(&snapshot.len().to_string())?;
                w.raw(",\"nodes\":")?;w.raw(&snapshot.node_count().to_string())?;
                w.raw("}")?;Ok(w.out)
            }
            "snapshot_diff"=>{
                f.allow(&["op","before","after"])?;
                let (changes,stats)=self.diff_with_stats(f.id("before")?,f.id("after")?)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"changes\":[")?;
                for(i,change)in changes.iter().enumerate(){
                    if i>0{w.raw(",")?;}
                    w.raw("{\"key\":")?;w.key(&change.key)?;
                    for (field,id) in [(",\"before\":",change.before),(",\"after\":",change.after)]{
                        w.raw(field)?;
                        match id{
                            Some(id)=>w.hex(&self.content_digest(id).expect("snapshot content"))?,
                            None=>w.raw("null")?,
                        }
                    }
                    w.raw("}")?;
                }
                w.raw(&format!(r#"],"stats":{{"compared_subtrees":{},"shared_subtrees":{},"skipped_entries":{}}}}}"#,
                    stats.compared_subtrees,stats.shared_subtrees,stats.skipped_entries))?;
                Ok(w.out)
            }
            "head"=>{
                f.allow(&["op","branch"])?;
                acknowledgement(self.head(f.text("branch")?)?,max)
            }
            "identify"=>{
                f.allow(&["op","encoding","payload"])?;
                let bytes=payload(&f,limits.context.max_logical_payload_bytes)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"digest\":")?;
                w.hex(&Self::payload_digest(&bytes))?;w.raw("}")?;Ok(w.out)
            }
            "branch"=>{
                f.allow(&["op","name","at"])?;
                let at=f.id("at")?;
                let response=acknowledgement(at,max)?;
                self.create_branch(f.text("name")?,at)?;Ok(response)
            }
            "register_external_provider"|"track_git_ref"|"record_tracked_git"=>{
                let branch=f.text("branch")?;let expected=f.id("expected")?;
                if limits.max_edits<1{return Err(MemoryJsonError::Limit("external registry edits"));}
                let cap=limits.context.max_logical_payload_bytes.min(limits.context.max_key_bytes);
                let id=match op{
                    "register_external_provider"=>{
                        f.allow(&["op","branch","expected","storage","identity"])?;
                        let identity=ExternalIdentity::parse(f.text("identity")?).ok_or(MemoryJsonError::Invalid("external identity"))?;
                        self.register_external_provider_bounded(branch,expected,f.text("storage")?,
                            ExternalProviderSpec{identity},cap,KnowledgeLimits{
                                max_objects:limits.context.knowledge.max_objects.min(limits.context.max_objects),
                                max_metadata_bytes:limits.context.knowledge.max_metadata_bytes.min(limits.context.max_logical_payload_bytes),
                                ..limits.context.knowledge
                            })
                    }
                    "track_git_ref"=>{
                        f.allow(&["op","branch","expected","name","storage","git_ref"])?;
                        let tracking=GitTracking::new(f.text("storage")?,f.text("git_ref")?).map_err(external_error)?;
                        self.track_git_ref(branch,expected,f.text("name")?,tracking,cap)
                    }
                    _=>{
                        f.allow(&["op","branch","expected","name","oid"])?;
                        self.record_tracked_git(branch,expected,f.text("name")?,f.text("oid")?,cap)
                    }
                }.map_err(external_error)?;
                acknowledgement(id,max)
            }
            "audit_external_catalog"=>{
                f.allow(&["op","at"])?;
                let at=f.id("at")?;
                let stats=self.audit_external_catalog(at,
                    limits.context.knowledge.max_objects.min(limits.context.max_objects),
                    limits.context.knowledge.max_metadata_bytes.min(limits.context.max_logical_payload_bytes))
                    .map_err(external_error)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                for (field,value) in [
                    ("providers",stats.providers),("tracking",stats.tracking),
                    ("references",stats.references),("unregistered_references",stats.unregistered_references),
                    ("metadata_bytes",stats.metadata_bytes)]{
                    w.raw(",")?;w.string(field)?;w.raw(":")?;w.string(&value.to_string())?;
                }
                w.raw("}")?;Ok(w.out)
            }
            "external_provider"|"git_tracking"=>{
                let at=f.id("at")?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                if op=="external_provider"{
                    f.allow(&["op","at","storage"])?;
                    w.raw(",\"provider\":")?;
                    if let Some(spec)=self.external_provider(at,f.text("storage")?).map_err(external_error)?{
                        w.raw("{\"storage\":")?;w.string(f.text("storage")?)?;
                        w.raw(",\"identity\":")?;w.string(spec.identity.as_str())?;w.raw("}")?;
                    }else{w.raw("null")?;}
                }else{
                    f.allow(&["op","at","name"])?;
                    w.raw(",\"tracking\":")?;
                    if let Some(track)=self.git_tracking(at,f.text("name")?).map_err(external_error)?{
                        w.raw("{\"name\":")?;w.string(f.text("name")?)?;
                        w.raw(",\"storage\":")?;w.string(track.storage())?;
                        w.raw(",\"git_ref\":")?;w.string(track.git_ref())?;w.raw("}")?;
                    }else{w.raw("null")?;}
                }
                w.raw("}")?;Ok(w.out)
            }
            "pin_external_refs"=>{
                f.allow(&["op","branch","expected","message","entries"])?;
                let mut entries=Vec::new();
                for n in array(f.required("entries")?,limits.max_edits.min(limits.context.max_objects))?{
                    let e=Fields::parse(n)?;
                    e.allow(&["name","storage","identity","kind","oid"])?;
                    let identity=ExternalIdentity::parse(e.text("identity")?).ok_or(MemoryJsonError::Invalid("external identity"))?;
                    let kind=ExternalObjectKind::parse(e.text("kind")?).ok_or(MemoryJsonError::Invalid("external kind"))?;
                    let value=ExternalReference::new(e.text("storage")?,identity,kind,e.text("oid")?).map_err(external_error)?;
                    entries.push((e.text("name")?.to_owned(),value));
                }
                let id=self.pin_external_refs(f.text("branch")?,f.id("expected")?,&entries,
                    f.text("message")?,limits.max_edits,
                    limits.context.max_logical_payload_bytes.min(limits.context.max_key_bytes)).map_err(external_error)?;
                acknowledgement(id,max)
            }
            "external_ref"=>{
                f.allow(&["op","at","name"])?;
                let at=f.id("at")?;
                let name=f.text("name")?;
                let value=self.external_ref(at,name).map_err(external_error)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                w.raw(",\"reference\":")?;
                if let Some(value)=value{
                    w.raw("{\"name\":")?;w.string(name)?;
                    w.raw(",\"storage\":")?;w.string(value.storage())?;
                    w.raw(",\"identity\":")?;w.string(value.identity().as_str())?;
                    w.raw(",\"kind\":")?;w.string(value.kind().as_str())?;
                    w.raw(",\"oid\":")?;w.string(value.oid())?;
                    w.raw(",\"availability\":\"unchecked\"}")?;
                }else{w.raw("null")?;}
                w.raw("}")?;Ok(w.out)
            }
            "work_state_write"=>{
                f.allow(&["op","branch","expected","work","slot","actor","encoding","payload","evidence"])?;
                let branch=f.text("branch")?;
                let expected=f.id("expected")?;
                self.check_head(branch,expected)?;
                let work=WorkIdentity::new(f.text("work")?).map_err(work_error)?;
                let slot=work_slot(f.text("slot")?)?;
                let count=match slot{WorkSlot::Normative|WorkSlot::Observed=>0,
                    WorkSlot::Judgment=>2,WorkSlot::Verification=>3};
                if count>limits.context.max_edges||limits.max_edits<2{
                    return Err(MemoryJsonError::Limit("work state edits or edges"));
                }
                let evidence=array(f.required("evidence")?,(limits.context.max_edges-count).min(128))?
                    .iter().map(revision).collect::<Result<Vec<_>>>()?;
                let value=payload(&f,limits.context.max_logical_payload_bytes.min(1024*1024))?;
                let edits=self.prepare_work_state(expected,WorkStateWrite{
                    work:&work,slot,actor:f.text("actor")?,value:&value,evidence:&evidence,
                },limits.context.knowledge).map_err(work_error)?;
                let mut key_bytes=0usize;let mut value_bytes=0usize;
                for e in &edits{
                    key_bytes=key_bytes.saturating_add(e.key().name.len());
                    if let Edit::Put(_,b)=e{value_bytes=value_bytes.saturating_add(b.len());}
                }
                if key_bytes>limits.context.max_key_bytes||value_bytes>limits.context.max_logical_payload_bytes{
                    return Err(MemoryJsonError::Limit("work state edit bytes"));
                }
                let id=self.commit(branch,expected,edits,"work state")?;
                acknowledgement(id,max)
            }
            "work_state_read"=>{
                f.allow(&["op","at","work","include_payload"])?;
                let at=f.id("at")?;
                let work=WorkIdentity::new(f.text("work")?).map_err(work_error)?;
                let include=match f.optional("include_payload"){
                    None=>false,
                    Some(n) if matches!(&n.kind,Kind::Bool)=>n.raw(input)=="true",
                    _=>return Err(MemoryJsonError::Invalid("include_payload boolean")),
                };
                let view=self.read_work_state(at,&work,limits.context.knowledge).map_err(work_error)?;
                if view.entries.len()>limits.context.max_objects{
                    return Err(MemoryJsonError::Limit("work state objects"));
                }
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                w.raw(",\"work\":")?;w.string(work.as_str())?;
                w.raw(",\"entries\":[")?;
                let mut value_bytes=0usize;
                let mut key_bytes=0usize;
                for (i,e) in view.entries.iter().enumerate(){
                    key_bytes=key_bytes.saturating_add(e.revision.key.name.len());
                    if key_bytes>limits.context.max_key_bytes{return Err(MemoryJsonError::Limit("work state key bytes"));}
                    if i>0{w.raw(",")?;}
                    w.raw("{\"slot\":")?;w.string(work_slot_name(e.slot))?;
                    w.raw(",\"actor\":")?;w.string(e.actor)?;
                    w.raw(",\"revision\":")?;w.revision(&e.revision)?;
                    w.raw(",\"review\":")?;w.string(match e.review{
                        ReviewState::Untracked=>"untracked",ReviewState::Current=>"current",
                        ReviewState::NeedsReview=>"needs_review",ReviewState::DeclaredRefuted=>"declared_refuted",
                        ReviewState::Missing=>"missing",
                    })?;
                    w.raw(",\"value_bytes\":")?;w.raw(&e.value.len().to_string())?;
                    if include{
                        value_bytes=value_bytes.saturating_add(e.value.len());
                        if value_bytes>limits.context.max_logical_payload_bytes{
                            return Err(MemoryJsonError::Limit("work state payload bytes"));
                        }
                        if let Ok(value)=std::str::from_utf8(e.value){
                            w.raw(",\"encoding\":\"utf8\",\"payload\":")?;w.string(value)?;
                        }else{
                            w.raw(",\"encoding\":\"hex\",\"payload\":")?;w.hex(e.value)?;
                        }
                    }
                    w.raw("}")?;
                }
                w.raw("]}")?;
                Ok(w.out)
            }
            "remember"=>{
                f.allow(&["op","branch","expected","message","edits"])?;
                let branch=f.text("branch")?;let expected=f.id("expected")?;
                let edits=edits(f.required("edits")?,limits)?;
                let id=self.commit(branch,expected,edits,f.text("message")?)?;
                acknowledgement(id,max)
            }
            "merge"=>{
                f.allow(&["op","branch","expected","source","message"])?;
                let id=self.merge_knowledge_checked(f.text("branch")?,f.id("expected")?,f.id("source")?,
                    f.text("message")?,limits.context.knowledge)?;
                acknowledgement(id,max)
            }
            "plan_cognitive_context"=>{
                f.allow(&["op","at","profile","candidates","known","budget"])?;
                let (caps,candidates)=cognitive_request(&f,limits)?;
                let at=f.id("at")?;
                let known=inventory(&f,caps.plan.context)?;
                let compiled=self.plan_cognitive_context(at,f.text("profile")?,&candidates,&known,caps)
                    .map_err(cognitive_error)?;
                let mut w=Writer::new(max);
                write_cognitive(&mut w,&compiled,caps.max_expanded_payload_bytes)?;
                w.raw("}")?;Ok(w.out)
            }
            "plan_context"=>{
                f.allow(&["op","at","roots","optional","known","policy","budget","certificate","previous"])?;
                let mut context=limits.context;
                if let Some(n)=f.optional("budget"){
                    let b=Fields::parse(n)?;
                    b.allow(&["objects","edges","key_bytes","logical_payload_bytes","transfer_bytes"])?;
                    for (field,cap) in [
                        ("objects",&mut context.max_objects),("edges",&mut context.max_edges),
                        ("key_bytes",&mut context.max_key_bytes),
                        ("logical_payload_bytes",&mut context.max_logical_payload_bytes),
                        ("transfer_bytes",&mut context.max_transfer_bytes)]{
                        if let Some(value)=b.optional(field){
                            let value=commit_id(text(value)?)?.0;
                            *cap=(*cap).min(value);
                        }
                    }
                }
                let d=ContextPlanLimits::default();
                let l=ContextPlanLimits{context,max_candidates:d.max_candidates.min(limits.max_edits),..d};
                let mut optional=Vec::new();
                for n in array(f.required("optional")?,l.max_candidates)?{
                    let c=Fields::parse(n)?;c.allow(&["key","priority"])?;
                    let raw=c.text("priority")?;
                    if raw.is_empty()||!raw.bytes().all(|b|b.is_ascii_digit()){
                        return Err(MemoryJsonError::Invalid("candidate priority"));
                    }
                    let priority=raw.parse::<u64>().map_err(|_|MemoryJsonError::Invalid("candidate priority"))?;
                    optional.push(ContextCandidate{key:key(c.required("key")?)?,priority});
                }
                let at=f.id("at")?;let roots=roots(&f,context)?;let known=inventory(&f,context)?;
                let policy=policy(&f)?;
                let plan=if let Some(value)=f.optional("certificate"){
                    let c=ReviewCertificateLimits::default();
                    let c=ReviewCertificateLimits{max_bytes:c.max_bytes.min(limits.max_request_bytes/2),..c};
                    let bytes=unhex(text(value)?,c.max_bytes)?;
                    let index=self.review_from_certificate(at,&bytes,ReviewLimits{
                        knowledge:context.knowledge,impact:impact_limits(limits),..ReviewLimits::default()},c)?;
                    self.plan_context_indexed(at,&roots,&optional,&known,policy,l,&index)?
                }else{self.plan_context(at,&roots,&optional,&known,policy,l)?};
                let p=&plan.package;let mut w=Writer::new(max);
                w.manifest_header(p.manifest())?;
                if let Some(n)=f.optional("previous"){
                    let previous=Fields::parse(n)?;
                    previous.allow(&["at","roots","manifest"])?;
                    // Old scope is governed by the server's caps, not by
                    // the newly tightened selection budget.
                    let mut old_limits=limits.context;
                    old_limits.max_transfer_bytes=old_limits.max_logical_payload_bytes;
                    let previous_roots=array(previous.required("roots")?,old_limits.max_objects)?
                        .iter().map(key).collect::<Result<Vec<_>>>()?;
                    let old=self.recall_context(previous.id("at")?,&previous_roots,&BTreeSet::new(),
                        ContextPolicy::Diagnostic,old_limits)?;
                    let expected=digest(previous.text("manifest")?)?;
                    if old.manifest().fingerprint()!=expected{
                        return Err(ContextError::StaleManifest{expected,actual:old.manifest().fingerprint()}.into());
                    }
                    let delta=old.manifest().delta(p.manifest());
                    w.raw(",\"base\":")?;w.hex(&expected)?;
                    w.raw(",\"changed\":")?;w.entries(&delta.changed)?;
                    w.raw(",\"removed\":")?;w.keys(&delta.removed)?;
                    w.raw(",\"roots_changed\":")?;w.raw(if delta.roots_changed{"true"}else{"false"})?;
                }else{
                    w.raw(",\"entries\":")?;w.entries(p.manifest().entries())?;
                }
                w.raw(",\"payloads\":")?;w.payloads(p)?;w.transfer_stats(p)?;
                w.raw(",\"decisions\":[")?;
                for (i,d) in plan.decisions.iter().enumerate(){
                    if i>0{w.raw(",")?;}
                    w.raw("{\"key\":")?;w.key(&d.key)?;
                    w.raw(",\"priority\":")?;w.string(&d.priority.to_string())?;
                    w.raw(&format!(r#","marginal_objects":{},"marginal_logical_bytes":{},"marginal_transfer_bytes":{},"omission":"#,
                        d.marginal_objects,d.marginal_logical_bytes,d.marginal_transfer_bytes))?;
                    match &d.omission{
                        None=>w.raw("null")?,
                        Some(ContextOmission::Budget(label))=>{
                            w.raw("{\"type\":\"budget\",\"limit\":")?;w.string(label)?;w.raw("}")?;
                        }
                        Some(ContextOmission::Review{key,state})=>{
                            w.raw("{\"type\":\"review\",\"key\":")?;w.key(key)?;
                            w.raw(",\"state\":")?;
                            w.string(match state{
                                ReviewState::Untracked=>"untracked",ReviewState::Current=>"current",
                                ReviewState::NeedsReview=>"needs_review",ReviewState::DeclaredRefuted=>"declared_refuted",
                                ReviewState::Missing=>"missing",
                            })?;w.raw("}")?;
                        }
                    }
                    w.raw("}")?;
                }
                let s=plan.stats;
                w.raw(&format!(r#"],"plan_stats":{{"work_objects":{},"work_edges":{},"work_bytes":{},"expanded_payload_bytes":{},"distinct_payload_bytes":{},"inventory_saved_bytes":{},"alias_saved_bytes":{},"metadata_and_key_bytes":{}}}}}"#,
                    s.work_objects,s.work_edges,s.work_bytes,s.expanded_payload_bytes,s.distinct_payload_bytes,
                    s.inventory_saved_bytes,s.alias_saved_bytes,s.metadata_and_key_bytes))?;
                Ok(w.out)
            }
            "recall"|"verify"=>{
                if op=="recall"{f.allow(&["op","at","roots","known","policy"])?;}
                else{f.allow(&["op","at","roots"])?;}
                let mut context=limits.context;
                // Verification returns the manifest only, so no transmission
                // cap applies to payloads that are never written to JSON.
                if op=="verify"{context.max_transfer_bytes=context.max_logical_payload_bytes;}
                let p=self.recall_context(f.id("at")?,&roots(&f,context)?,
                    &inventory(&f,context)?,if op=="verify"{ContextPolicy::Diagnostic}else{policy(&f)?},context)?;
                let mut w=Writer::new(max);
                w.manifest_header(p.manifest())?;
                w.raw(",\"entries\":")?;w.entries(p.manifest().entries())?;
                if op=="recall"{w.raw(",\"payloads\":")?;w.payloads(&p)?;w.transfer_stats(&p)?;}
                w.raw("}")?;Ok(w.out)
            }
            "expand"=>{
                f.allow(&["op","at","key","digest"])?;
                let at=f.id("at")?;let k=key(f.required("key")?)?;
                let bytes=self.get(at,&k)?.ok_or_else(||MemoryJsonError::Knowledge(KnowledgeError::MissingObject(k)))?;
                if bytes.len()>limits.context.max_logical_payload_bytes||bytes.len()>limits.context.max_transfer_bytes{
                    return Err(MemoryJsonError::Limit("payload bytes"));
                }
                let actual=Self::payload_digest(bytes);
                if digest(f.text("digest")?)?!=actual{return Err(MemoryJsonError::Invalid("revision mismatch"));}
                let mut w=Writer::new(max);w.raw("{\"ok\":true,\"content\":")?;
                w.payload(&actual,bytes)?;w.raw("}")?;Ok(w.out)
            }
            "delta"=>{
                f.allow(&["op","before","after","roots","previous_roots","known","policy"])?;
                let context=limits.context;let current_roots=roots(&f,context)?;
                let previous_roots=match f.optional("previous_roots"){
                    Some(n)=>array(n,context.max_objects)?.iter().map(key).collect::<Result<Vec<_>>>()?,
                    None=>current_roots.clone(),
                };
                let mut old_limits=context;old_limits.max_transfer_bytes=old_limits.max_logical_payload_bytes;
                let old=self.recall_context(f.id("before")?,&previous_roots,&BTreeSet::new(),
                    ContextPolicy::Diagnostic,old_limits)?;
                let next=self.recall_context(f.id("after")?,&current_roots,&inventory(&f,context)?,
                    policy(&f)?,context)?;
                let delta=old.manifest().delta(next.manifest());
                let mut w=Writer::new(max);w.manifest_header(next.manifest())?;
                w.raw(",\"base\":")?;w.hex(&old.manifest().fingerprint())?;
                w.raw(",\"changed\":")?;w.entries(&delta.changed)?;
                w.raw(",\"removed\":")?;w.keys(&delta.removed)?;
                w.raw(",\"roots_changed\":")?;w.raw(if delta.roots_changed{"true"}else{"false"})?;
                w.raw(",\"payloads\":")?;w.payloads(&next)?;w.transfer_stats(&next)?;
                w.raw("}")?;Ok(w.out)
            }
            "normalize_gf2"=>{
                f.allow(&["op","at","input"])?;
                let at=f.id("at")?;
                let input=revision(f.required("input")?)?;
                let normal=self.normalize_gf2(at,&input,reason_limits(limits))?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                w.raw(",\"input\":")?;w.revision(&input)?;
                w.raw(",\"semantic_digest\":")?;w.hex(&normal.semantic_digest())?;
                w.raw(",\"normal\":{\"width\":")?;w.string(&normal.width().to_string())?;
                w.raw(",\"rows\":[")?;
                for(i,row)in normal.rows().iter().enumerate(){if i>0{w.raw(",")?;}w.string(&row.to_string())?;}
                w.raw("]}}")?;Ok(w.out)
            }
            "reason_cache_stats"=>{
                f.allow(&["op"])?;
                let stats=self.reason_cache_stats().ok_or(MemoryJsonError::Invalid("cache unavailable"))?;
                let mut w=Writer::new(max);
                w.raw(&format!(r#"{{"ok":true,"hits":"{}","misses":"{}","evictions":"{}","skipped":"{}","entries":"{}","result_bytes":"{}","normal_hits":"{}","normal_misses":"{}","normal_entries":"{}","normal_bytes":"{}"}}"#,
                    stats.hits,stats.misses,stats.evictions,stats.skipped,stats.entries,stats.result_bytes,
                    stats.normal_hits,stats.normal_misses,stats.normal_entries,stats.normal_bytes))?;
                Ok(w.out)
            }
            "reason_graph"=>{
                f.allow(&["op","at","graph"])?;
                let l=graph_limits(limits);
                let graph=graph_request(f.required("graph")?,input,l)?;
                let receipt=self.reason_graph(f.id("at")?,&graph,l)?;
                graph_response(&receipt,None,max)
            }
            "reason_graph_refresh"=>{
                f.allow(&["op","before","after","graph"])?;
                let l=graph_limits(limits);
                let graph=graph_request(f.required("graph")?,input,l)?;
                let before=f.id("before")?;let after=f.id("after")?;
                let (next,changes)=self.rebind_graph(before,after,&graph,l)?;
                let receipt=self.reason_graph(after,&next,l)?;
                graph_response(&receipt,Some(&changes),max)
            }
            "graph_cache_stats"=>{
                f.allow(&["op"])?;
                let stats=self.graph_cache_stats().ok_or(MemoryJsonError::Invalid("cache unavailable"))?;
                let mut w=Writer::new(max);
                w.raw(&format!(r#"{{"ok":true,"hits":"{}","misses":"{}","evictions":"{}","skipped":"{}","entries":"{}","bytes":"{}"}}"#,
                    stats.hits,stats.misses,stats.evictions,stats.skipped,stats.entries,stats.bytes))?;
                Ok(w.out)
            }
            "put_factor"=>{
                f.allow(&["op","branch","expected","key","factor"])?;
                if limits.max_edits<1||max<256{return Err(MemoryJsonError::Limit("factor write reservation"));}
                let at=f.id("expected")?;let k=key(f.required("key")?)?;
                self.check_head(f.text("branch")?,at)?;
                if k.name.starts_with("mvc:")||!matches!(k.kind,ObjectKind::Source|ObjectKind::State|ObjectKind::Fact){
                    return Err(MemoryJsonError::Invalid("public factor source key"));
                }
                // Refuse to overwrite declared derived factors through
                // the typed source writer; raw remember remains explicit.
                for mode in [0,1]{
                    if self.get(at,&knowledge::metadata_key(mode,&k))?.is_some(){
                        return Err(MemoryJsonError::FactorGraph(FactorGraphError::Conflict(k)));
                    }
                }
                let l=factor_limits(limits);
                let value=factor_value(f.required("factor")?,l)?;
                let payload=crate::dependency::encode_factor_payload(&value).map_err(FactorGraphError::from)?;
                if payload.len()>l.max_result_bytes{return Err(MemoryJsonError::Limit("factor payload bytes"));}
                let digest=Self::payload_digest(&payload);
                let at=if self.get(at,&k)?==Some(payload.as_slice()){at}
                    else{self.commit(f.text("branch")?,at,vec![Edit::Put(k,payload)],"put native factor")?};
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                w.raw(",\"digest\":")?;w.hex(&digest)?;w.raw("}")?;Ok(w.out)
            }
            "read_factor"=>{
                f.allow(&["op","at","key"])?;
                let at=f.id("at")?;let k=key(f.required("key")?)?;let l=factor_limits(limits);
                let bytes=self.get(at,&k)?.ok_or(MemoryJsonError::Invalid("missing factor"))?;
                if bytes.len()>l.max_result_bytes{return Err(MemoryJsonError::Limit("factor payload bytes"));}
                let value=crate::dependency::decode_factor_payload(bytes).map_err(FactorGraphError::from)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                w.raw(",\"digest\":")?;w.hex(&Self::payload_digest(bytes))?;
                w.raw(",\"scope\":[")?;
                for (i,v) in value.scope().iter().enumerate(){if i>0{w.raw(",")?;}w.string(&v.to_string())?;}
                w.raw("],\"rows\":[")?;
                for (i,(row,weight)) in value.rows().iter().enumerate(){
                    if i>0{w.raw(",")?;}w.raw("{\"key\":[")?;
                    for (j,k) in row.iter().enumerate(){if j>0{w.raw(",")?;}w.string(&k.to_string())?;}
                    w.raw("],\"weight\":")?;w.string(&weight.to_string())?;w.raw("}")?;
                }
                w.raw("]}")?;Ok(w.out)
            }
            "materialize_factor_graph"=>{
                f.allow(&["op","branch","expected","output","graph"])?;
                if limits.max_edits<5||max<2048{return Err(MemoryJsonError::Limit("factor graph publication reservation"));}
                let l=factor_limits(limits);
                let graph=factor_recipe(f.required("graph")?,l)?;
                let r=self.materialize_factor_graph(f.text("branch")?,f.id("expected")?,&graph,key(f.required("output")?)?,l)?;
                factor_reply(&r,max)
            }
            "refresh_factor_graph"=>{
                f.allow(&["op","branch","expected","baseline","output"])?;
                if limits.max_edits<5||max<2048{return Err(MemoryJsonError::Limit("factor graph publication reservation"));}
                let r=self.refresh_factor_graph(f.text("branch")?,f.id("expected")?,f.id("baseline")?,
                    &key(f.required("output")?)?,factor_limits(limits))?;
                factor_reply(&r,max)
            }
            "verify_factor_graph"=>{
                f.allow(&["op","at","output"])?;
                let r=self.verify_factor_graph(f.id("at")?,&key(f.required("output")?)?,factor_limits(limits))?;
                factor_reply(&r,max)
            }
            "materialize_graph"=>{
                f.allow(&["op","branch","expected","graph"])?;
                if max<512{return Err(MemoryJsonError::Limit("materialization response reservation"));}
                if limits.max_edits<3{return Err(MemoryJsonError::Limit("materialization edits"));}
                let l=graph_limits(limits);
                let graph=graph_request(f.required("graph")?,input,l)?;
                let receipt=self.materialize_graph(f.text("branch")?,f.id("expected")?,&graph,l)?;
                let a=&receipt.artifact;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&a.at.0.to_string())?;
                w.raw(",\"status\":")?;w.string(match receipt.status{
                    MaterializationStatus::Computed=>"computed",
                    MaterializationStatus::ReusedAfterEvaluation=>"reused_after_evaluation",
                })?;
                w.raw(",\"recipe_digest\":")?;w.hex(&a.recipe_digest)?;
                w.raw(",\"result\":")?;w.revision(&a.result)?;
                w.raw(",\"value_bytes\":")?;w.raw(&a.payload.len().to_string())?;
                w.raw("}")?;Ok(w.out)
            }
            "lookup_materialized_graph"=>{
                f.allow(&["op","at","graph","include_payload"])?;
                let l=graph_limits(limits);
                let graph=graph_request(f.required("graph")?,input,l)?;
                let include=match f.optional("include_payload"){
                    None=>false,
                    Some(n) if matches!(&n.kind,Kind::Bool)=>n.raw(input)=="true",
                    _=>return Err(MemoryJsonError::Invalid("include_payload boolean")),
                };
                let at=f.id("at")?;
                let found=self.lookup_materialized_graph(at,&graph,l)?;
                let mut w=Writer::new(max);
                w.raw("{\"ok\":true,\"commit\":")?;w.string(&at.0.to_string())?;
                if let Some(a)=found{
                    w.raw(",\"found\":true,\"assurance\":\"freshness_only\"")?;
                    w.raw(",\"recipe_digest\":")?;w.hex(&a.recipe_digest)?;
                    w.raw(",\"result\":")?;w.revision(&a.result)?;
                    w.raw(",\"value_bytes\":")?;w.raw(&a.payload.len().to_string())?;
                    if include{
                        if a.payload.len()>limits.context.max_transfer_bytes{
                            return Err(MemoryJsonError::Limit("materialized transfer bytes"));
                        }
                        w.raw(",\"content\":")?;w.payload(&a.result.digest,&a.payload)?;
                    }
                }else{w.raw(",\"found\":false")?;}
                w.raw("}")?;Ok(w.out)
            }
            "reason_graph_store"=>{
                f.allow(&["op","branch","expected","graph","output","message"])?;
                let l=graph_limits(limits);
                let graph=graph_request(f.required("graph")?,input,l)?;
                let id=self.reason_graph_commit(f.text("branch")?,f.id("expected")?,&graph,
                    key(f.required("output")?)?,f.text("message")?,l)?;
                acknowledgement(id,max)
            }
            "verify_graph"=>{
                f.allow(&["op","at","output"])?;
                let reproduced=self.verify_stored_graph(f.id("at")?,&key(f.required("output")?)?,graph_limits(limits))?;
                let mut w=Writer::new(max);w.raw("{\"ok\":true,\"reproduced\":")?;
                w.raw(if reproduced{"true"}else{"false"})?;w.raw("}")?;Ok(w.out)
            }
            "reason"=>{
                f.allow(&["op","at","operation","inputs"])?;
                let result=self.reason(f.id("at")?,reason_op(f.text("operation")?)?,&reason_inputs(&f)?,reason_limits(limits))?;
                reason_response(&result,max)
            }
            "reason_store"=>{
                f.allow(&["op","branch","expected","operation","inputs","output","message"])?;
                let result=self.reason_commit(f.text("branch")?,f.id("expected")?,reason_op(f.text("operation")?)?,
                    &reason_inputs(&f)?,key(f.required("output")?)?,f.text("message")?,reason_limits(limits))?;
                acknowledgement(result,max)
            }
            "verify_reason"=>{
                f.allow(&["op","at","output"])?;
                let verified=self.verify_stored_reason(f.id("at")?,&key(f.required("output")?)?,reason_limits(limits))?;
                let mut w=Writer::new(max);w.raw("{\"ok\":true,\"reproduced\":")?;
                w.raw(if verified{"true"}else{"false"})?;w.raw("}")?;Ok(w.out)
            }
            _=>Err(MemoryJsonError::Invalid("operation")),
        }
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn run(s:&mut VersionStore,input:&str)->String{
        let output=s.execute_memory_json(input,MemoryJsonLimits::default()).unwrap();
        assert!(json::parse(&output).is_ok());output
    }
    #[test]
    fn planned_context_delta_checks_previous_manifest_and_omits_unchanged_entries(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"base","edits":[{"action":"put","key":{"kind":"fact","name":"a"},"encoding":"utf8","payload":"one"},{"action":"put","key":{"kind":"fact","name":"b"},"encoding":"utf8","payload":"two"}]}"#);
        let before=run(&mut s,r#"{"op":"plan_context","at":"1","roots":[{"kind":"fact","name":"a"},{"kind":"fact","name":"b"}],"optional":[]}"#);
        let parsed=json::parse(&before).unwrap();let f=Fields::parse(&parsed).unwrap();
        let fingerprint=f.text("manifest").unwrap();
        let mut w=Writer::new(100);w.hex(&VersionStore::payload_digest(b"two")).unwrap();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"1","message":"update","edits":[{"action":"put","key":{"kind":"fact","name":"a"},"encoding":"utf8","payload":"new"}]}"#);
        let q=format!(r#"{{"op":"plan_context","at":"2","roots":[{{"kind":"fact","name":"a"}},{{"kind":"fact","name":"b"}}],"optional":[],"known":[{}],"previous":{{"at":"1","roots":[{{"kind":"fact","name":"a"}},{{"kind":"fact","name":"b"}}],"manifest":"{}"}}}}"#,w.out,fingerprint);
        let response=run(&mut s,&q);
        let parsed=json::parse(&response).unwrap();let f=Fields::parse(&parsed).unwrap();
        assert!(f.optional("entries").is_none());
        assert_eq!(array(f.required("changed").unwrap(),10).unwrap().len(),1);
        assert!(response.contains(r#""transfer_payload_bytes":3"#));
        let bad=q.replace(fingerprint,&"00".repeat(32));
        assert!(matches!(s.execute_memory_json(&bad,MemoryJsonLimits::default()),
            Err(MemoryJsonError::Context(ContextError::StaleManifest{..}))));
    }

    #[test]
    fn context_plan_reports_exact_optional_omissions_and_inventory_savings(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"base","edits":[{"action":"put","key":{"kind":"fact","name":"a"},"encoding":"utf8","payload":"one"},{"action":"put","key":{"kind":"fact","name":"b"},"encoding":"utf8","payload":"one"},{"action":"put","key":{"kind":"fact","name":"c"},"encoding":"utf8","payload":"larger"}]}"#);
        let q=r#"{"op":"plan_context","at":"1","roots":[{"kind":"fact","name":"a"}],"optional":[{"key":{"kind":"fact","name":"c"},"priority":"9"},{"key":{"kind":"fact","name":"b"},"priority":"1"}],"budget":{"logical_payload_bytes":"3"}}"#;
        let reply=run(&mut s,q);
        assert!(reply.contains(r#""alias_saved_bytes":3"#));
        assert!(reply.contains(r#""omission":{"type":"budget","limit":"logical payload bytes"}"#));
        assert!(reply.contains(r#""marginal_objects":1,"marginal_logical_bytes":0,"marginal_transfer_bytes":0,"omission":null"#));
        let parsed=json::parse(&reply).unwrap();let f=Fields::parse(&parsed).unwrap();
        assert_eq!(array(f.required("roots").unwrap(),10).unwrap().len(),2);
        let certificate=run(&mut s,r#"{"op":"review_certificate","at":"1"}"#);
        let parsed=json::parse(&certificate).unwrap();let f=Fields::parse(&parsed).unwrap();
        let indexed=format!("{},\"certificate\":\"{}\"}}",&q[..q.len()-1],f.text("certificate").unwrap());
        assert_eq!(run(&mut s,&indexed),reply);
    }

    #[test]
    fn remember_recall_expand_and_inventory(){
        let mut s=VersionStore::new();
        let reply=run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"fact","edits":[{"action":"put","key":{"kind":"fact","name":"a"},"encoding":"utf8","payload":"hello\n世界"}]}"#);
        assert_eq!(reply,r#"{"ok":true,"commit":"1"}"#);
        let reply=run(&mut s,r#"{"op":"recall","at":"1","roots":[{"kind":"fact","name":"a"}]}"#);
        assert!(reply.contains(r#""payload":"hello\n世界""#));
        let id=s.revision(CommitId(1),&ObjectKey::new(ObjectKind::Fact,"a")).unwrap().digest;
        let mut w=Writer::new(100);w.hex(&id).unwrap();
        let reply=run(&mut s,&format!(r#"{{"op":"expand","at":"1","key":{{"kind":"fact","name":"a"}},"digest":{}}}"#,w.out));
        assert!(reply.contains(r#""encoding":"utf8""#));
        let reply=run(&mut s,&format!(r#"{{"op":"recall","at":"1","roots":[{{"kind":"fact","name":"a"}}],"known":[{}]}}"#,w.out));
        assert!(reply.contains(r#""payloads":[],"logical_payload_bytes":12,"transfer_payload_bytes":0"#));
    }
    #[test]
    fn identify_and_atomic_revision_pinning(){
        let mut s=VersionStore::new();
        let reply=run(&mut s,r#"{"op":"identify","encoding":"utf8","payload":"premise"}"#);
        let id=VersionStore::payload_digest(b"premise");
        let mut w=Writer::new(100);w.hex(&id).unwrap();
        assert_eq!(reply,format!(r#"{{"ok":true,"digest":{}}}"#,w.out));
        let target=VersionStore::payload_digest(b"result");
        let mut t=Writer::new(100);t.hex(&target).unwrap();
        let request=format!(r#"{{"op":"remember","branch":"main","expected":"0","message":"atomic","edits":[{{"action":"put","key":{{"kind":"fact","name":"a"}},"encoding":"utf8","payload":"premise"}},{{"action":"put","key":{{"kind":"theorem","name":"b"}},"encoding":"utf8","payload":"result"}},{{"action":"derive","target":{{"key":{{"kind":"theorem","name":"b"}},"digest":{}}},"premises":[{{"key":{{"kind":"fact","name":"a"}},"digest":{}}}]}}]}}"#,t.out,w.out);
        run(&mut s,&request);
        let response=run(&mut s,r#"{"op":"verify","at":"1","roots":[{"kind":"theorem","name":"b"}]}"#);
        assert!(response.contains(r#""state":"current""#));
        assert!(!response.contains("needs_review"));
        assert_eq!(s.commit_count(),2);
    }
    #[test]
    fn strict_schema_stale_and_mutation_budget(){
        let mut s=VersionStore::new();
        for input in [
            r#"{"op":"head","branch":"main","branch":"main"}"#,
            r#"{"op":"head","branch":"main","extra":0}"#,
            r#"{"op":"remember","branch":"main","expected":"00","message":"","edits":[]}"#,
            r#"{"op":"remember","branch":"main","expected":"0","message":"","edits":[{"action":"put","key":{"kind":"relation","name":"mvc:knowledge:v1:bad"},"encoding":"utf8","payload":"x"}]}"#,
        ]{assert!(s.execute_memory_json(input,MemoryJsonLimits::default()).is_err());}
        let input=r#"{"op":"remember","branch":"main","expected":"0","message":"","edits":[]}"#;
        let limits=MemoryJsonLimits{max_response_bytes:1,..MemoryJsonLimits::default()};
        assert!(s.execute_memory_json(input,limits).is_err());
        assert_eq!(s.commit_count(),1);
        run(&mut s,input);
        assert_eq!(s.execute_memory_json(input,MemoryJsonLimits::default()).unwrap_err().code(),"stale_head");
        assert_eq!(s.commit_count(),2);
    }
    #[test]
    fn verify_and_delta_preserve_review_status(){
        let mut s=VersionStore::new();
        let a=ObjectKey::new(ObjectKind::Fact,"a");
        let b=ObjectKey::new(ObjectKind::Theorem,"b");
        let base=s.commit("main",s.genesis(),vec![Edit::Put(a.clone(),b"a".to_vec()),
            Edit::Put(b.clone(),b"b".to_vec())],"base").unwrap();
        let d=s.derivation_edit(base,&b,&[a.clone()]).unwrap();
        let old=s.commit("main",base,vec![d],"derive").unwrap();
        s.commit("main",old,vec![Edit::Put(a,b"x".to_vec())],"change").unwrap();
        let verify=run(&mut s,r#"{"op":"verify","at":"3","roots":[{"kind":"theorem","name":"b"}]}"#);
        assert!(verify.contains("needs_review"));assert!(!verify.contains(r#""payloads""#));
        let delta=run(&mut s,r#"{"op":"delta","before":"2","after":"3","roots":[{"kind":"theorem","name":"b"}],"policy":"diagnostic"}"#);
        assert!(delta.contains(r#""changed":["#));assert!(delta.contains("needs_review"));
        assert!(s.execute_memory_json(r#"{"op":"recall","at":"3","roots":[{"kind":"theorem","name":"b"}]}"#,MemoryJsonLimits::default()).is_err());
    }
    #[test]
    fn exact_reason_json_and_persistent_replay(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"vectors","edits":[{"action":"put","key":{"kind":"state","name":"x"},"encoding":"i64_vector","payload":["2","-3","4"]}]}"#);
        let x=ObjectKey::new(ObjectKind::State,"x");
        let r=s.revision(CommitId(1),&x).unwrap();let mut w=Writer::new(100);w.hex(&r.digest).unwrap();
        let input=format!(r#"{{"key":{{"kind":"state","name":"x"}},"digest":{}}}"#,w.out);
        let q=format!(r#"{{"op":"reason","at":"1","operation":"dot","inputs":[{0},{0}]}}"#,input);
        let reply=run(&mut s,&q);
        assert!(reply.contains(r#""value":{"type":"i128","data":"29"}"#));
        let q=format!(r#"{{"op":"reason_store","branch":"main","expected":"1","operation":"sum","inputs":[{}],"output":{{"kind":"state","name":"sum"}},"message":"derive"}}"#,input);
        let limits=MemoryJsonLimits{max_response_bytes:1,..MemoryJsonLimits::default()};
        assert!(s.execute_memory_json(&q,limits).is_err());assert_eq!(s.commit_count(),2);
        run(&mut s,&q);
        assert_eq!(run(&mut s,r#"{"op":"verify_reason","at":"2","output":{"kind":"state","name":"sum"}}"#),
            r#"{"ok":true,"reproduced":true}"#);
        assert!(s.execute_memory_json(&q,MemoryJsonLimits::default()).is_err());
    }
    #[test]
    fn reason_cache_stats_json(){
        let mut s=VersionStore::new();
        assert_eq!(run(&mut s,r#"{"op":"reason_cache_stats"}"#),
            r#"{"ok":true,"hits":"0","misses":"0","evictions":"0","skipped":"0","entries":"0","result_bytes":"0","normal_hits":"0","normal_misses":"0","normal_entries":"0","normal_bytes":"0"}"#);
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"vectors","edits":[{"action":"put","key":{"kind":"state","name":"x"},"encoding":"i64_vector","payload":["2","3"]}]}"#);
        let x=ObjectKey::new(ObjectKind::State,"x");
        let r=s.revision(CommitId(1),&x).unwrap();let mut w=Writer::new(100);w.hex(&r.digest).unwrap();
        let q=format!(r#"{{"op":"reason","at":"1","operation":"sum","inputs":[{{"key":{{"kind":"state","name":"x"}},"digest":{}}}]}}"#,w.out);
        run(&mut s,&q);run(&mut s,&q);
        assert!(run(&mut s,r#"{"op":"reason_cache_stats"}"#).contains(r#""hits":"1","misses":"1""#));
    }

    #[test]
    fn expression_graph_json_and_stored_replay(){
        let mut s=VersionStore::new();
        let graph=r#"{"nodes":[{"type":"integer","value":"7"},{"type":"integer","value":"2"},{"type":"apply","operation":"integer_add","operands":["0","1"]},{"type":"apply","operation":"integer_add","operands":["1","0"]},{"type":"apply","operation":"integer_multiply","operands":["2","3"]}],"outputs":["4"]}"#;
        let q=format!(r#"{{"op":"reason_graph","at":"0","graph":{}}}"#,graph);
        let answer=run(&mut s,&q);
        assert!(answer.contains(r#""reused_nodes":1"#));
        assert!(answer.contains(r#""executed_operations":2"#));
        let q=format!(r#"{{"op":"reason_graph_store","branch":"main","expected":"0","graph":{},"output":{{"kind":"state","name":"result"}},"message":"graph"}}"#,graph);
        assert!(s.execute_memory_json(&q,MemoryJsonLimits{max_response_bytes:1,..MemoryJsonLimits::default()}).is_err());
        assert_eq!(s.commit_count(),1);
        run(&mut s,&q);
        assert_eq!(run(&mut s,r#"{"op":"verify_graph","at":"1","output":{"kind":"state","name":"result"}}"#),
            r#"{"ok":true,"reproduced":true}"#);
        assert_eq!(s.get(CommitId(1),&ObjectKey::new(ObjectKind::State,"result")).unwrap(),
            Some(ReasonValue::Integer(81).to_payload().as_slice()));
        let b=run(&mut s,r#"{"op":"reason_graph","at":"0","graph":{"nodes":[{"type":"boolean","value":true},{"type":"apply","operation":"boolean_not","operands":["0"]}],"outputs":["1"]}}"#);
        assert!(b.contains(r#""executed_operations":1"#));
    }

    #[test]
    fn portable_review_certificate_json_is_checked_before_advancing(){
        let mut s=VersionStore::new();
        let k=|name:&str|ObjectKey::new(ObjectKind::State,name);
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("x"),b"x".to_vec()),
            Edit::Put(k("y"),b"y".to_vec())],"base").unwrap();
        let edge=s.derivation_edit(a,&k("y"),&[k("x")]).unwrap();
        let b=s.commit("main",a,vec![edge],"derive").unwrap();
        let c=s.commit("main",b,vec![Edit::Put(k("x"),b"new".to_vec())],"change").unwrap();
        let q=format!(r#"{{"op":"review_certificate","at":"{}"}}"#,b.0);
        let response=run(&mut s,&q);
        let parsed=json::parse(&response).unwrap();let f=Fields::parse(&parsed).unwrap();
        let certificate=f.text("certificate").unwrap();
        let request=format!(r#"{{"op":"knowledge_review_delta","before":"{}","after":"{}","certificate":"{}"}}"#,b.0,c.0,certificate);
        let full=format!(r#"{{"op":"knowledge_review_delta","before":"{}","after":"{}"}}"#,b.0,c.0);
        assert_eq!(run(&mut s,&request),run(&mut s,&full));
        let bad=format!(r#"{{"op":"knowledge_review_delta","before":"{}","after":"{}","certificate":"{}"}}"#,a.0,c.0,certificate);
        assert!(matches!(s.execute_memory_json(&bad,MemoryJsonLimits::default()),
            Err(MemoryJsonError::ReviewCertificate(ReviewCertificateError::SnapshotMismatch))));
        assert_eq!(s.commit_count(),4);
    }

    #[test]
    fn incremental_review_json_reports_changed_freshness(){
        let mut s=VersionStore::new();
        let k=|name:&str|ObjectKey::new(ObjectKind::State,name);
        let a=s.commit("main",s.genesis(),vec![Edit::Put(k("x"),b"x".to_vec()),
            Edit::Put(k("y"),b"y".to_vec()),Edit::Put(k("untouched"),b"u".to_vec())],"base").unwrap();
        let edge=s.derivation_edit(a,&k("y"),&[k("x")]).unwrap();
        let b=s.commit("main",a,vec![edge],"derive").unwrap();
        let c=s.commit("main",b,vec![Edit::Put(k("x"),b"new".to_vec())],"change").unwrap();
        let q=format!(r#"{{"op":"knowledge_review_delta","before":"{}","after":"{}"}}"#,b.0,c.0);
        let response=run(&mut s,&q);
        assert!(response.contains(r#""clear":false"#));
        assert!(response.contains(r#""before":"current","after":"needs_review""#));
        assert!(response.contains(r#""rechecked_keys":2,"reused_keys":1"#));
        assert!(!response.contains("untouched"));
    }

    #[test]
    fn incremental_impact_and_graph_refresh_json(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"base","edits":[{"action":"put","key":{"kind":"state","name":"x"},"encoding":"i64_vector","payload":["1","2"]}]}"#);
        let x=ObjectKey::new(ObjectKind::State,"x");
        let revision=s.revision(CommitId(1),&x).unwrap();
        let mut w=Writer::new(1024);w.revision(&revision).unwrap();
        let command=format!(r#"{{"op":"reason_graph_store","branch":"main","expected":"1","graph":{{"nodes":[{{"type":"input","revision":{}}},{{"type":"apply","operation":"sum","operands":["0"]}}],"outputs":["1"]}},"output":{{"kind":"state","name":"sum"}},"message":"derive"}}"#,w.out);
        run(&mut s,&command);
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"2","message":"change","edits":[{"action":"put","key":{"kind":"state","name":"x"},"encoding":"i64_vector","payload":["4","5"]}]}"#);
        let impact=run(&mut s,r#"{"op":"knowledge_impact","before":"2","after":"3"}"#);
        assert!(impact.contains(r#""decoded_records":0"#));assert!(impact.contains(r#""name":"sum""#));
        let refresh=r#"{"op":"refresh_graphs","branch":"main","expected":"3","baseline":"2","allowed":[{"kind":"state","name":"sum"}]}"#;
        assert!(s.execute_memory_json(refresh,MemoryJsonLimits{max_response_bytes:1,..MemoryJsonLimits::default()}).is_err());
        assert_eq!(s.commit_count(),4);
        assert_eq!(run(&mut s,refresh),r#"{"ok":true,"commit":"4"}"#);
        let result=ObjectKey::new(ObjectKind::State,"sum");
        assert_eq!(s.get(CommitId(4),&result).unwrap(),Some(ReasonValue::Integer(9).to_payload().as_slice()));
        assert!(s.verify_stored_graph(CommitId(4),&result,GraphLimits::default()).unwrap());
    }

    #[test]
    fn gf2_merge_json_and_portable_index_resolution(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"base","edits":[{"action":"put","key":{"kind":"state","name":"m"},"encoding":"gf2_rows","payload":{"width":"3","rows":["1"]}}]}"#);
        run(&mut s,r#"{"op":"branch","name":"agent","at":"1"}"#);
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"1","message":"target","edits":[{"action":"put","key":{"kind":"state","name":"m"},"encoding":"gf2_rows","payload":{"width":"3","rows":["1","2","3"]}}]}"#);
        run(&mut s,r#"{"op":"remember","branch":"agent","expected":"1","message":"source","edits":[{"action":"put","key":{"kind":"state","name":"m"},"encoding":"gf2_rows","payload":{"width":"3","rows":["3","1"]}}]}"#);
        let q=r#"{"op":"merge_gf2","branch":"main","expected":"2","source":"3","message":"merge","allowed":[{"kind":"state","name":"m"}]}"#;
        assert!(s.execute_memory_json(q,MemoryJsonLimits{max_response_bytes:1,..MemoryJsonLimits::default()}).is_err());
        assert_eq!(s.commit_count(),4);
        assert_eq!(run(&mut s,q),r#"{"ok":true,"commit":"4"}"#);
        let d=s.commit_digest(CommitId(4)).unwrap();
        let mut w=Writer::new(100);w.hex(&d).unwrap();
        let query=format!(r#"{{"op":"replica_resolve","digest":{}}}"#,w.out);
        assert_eq!(run(&mut s,&query),r#"{"ok":true,"commit":"4"}"#);
        assert!(run(&mut s,r#"{"op":"replica_index_stats"}"#).contains(r#""commits":"5""#));
    }

    #[test]
    fn replica_json_incremental_roundtrip_and_atomic_import(){
        let mut a=VersionStore::new();let mut b=VersionStore::new();
        run(&mut a,r#"{"op":"remember","branch":"main","expected":"0","message":"base","edits":[{"action":"put","key":{"kind":"fact","name":"a"},"encoding":"utf8","payload":"one"}]}"#);
        let inventory=run(&mut b,r#"{"op":"replica_inventory"}"#);
        let parsed=json::parse(&inventory).unwrap();let fields=Fields::parse(&parsed).unwrap();
        let known=fields.required("inventory").unwrap().raw(&inventory);
        let request=format!(r#"{{"op":"replica_export","at":"1","known":{}}}"#,known);
        let reply=run(&mut a,&request);
        let parsed=json::parse(&reply).unwrap();let fields=Fields::parse(&parsed).unwrap();
        let tip=fields.text("tip").unwrap();let bundle=fields.text("bundle").unwrap();
        let command=format!(r#"{{"op":"replica_import","branch":"main","expected":"0","trusted_tip":"{}","bundle":"{}"}}"#,tip,bundle);
        assert!(b.execute_memory_json(&command,MemoryJsonLimits{max_response_bytes:1,..MemoryJsonLimits::default()}).is_err());
        assert_eq!(b.commit_count(),1);
        assert_eq!(run(&mut b,&command),r#"{"ok":true,"commit":"1"}"#);
        assert_eq!(b.commit_digest(CommitId(1)).unwrap(),a.commit_digest(CommitId(1)).unwrap());
        assert!(b.execute_memory_json(&command,MemoryJsonLimits::default()).is_err());
        assert_eq!(b.commit_count(),2);
    }

    #[test]
    fn merkle_json_roundtrip_and_payload_integrity(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"base","edits":[{"action":"put","key":{"kind":"fact","name":"a"},"encoding":"utf8","payload":"one"},{"action":"put","key":{"kind":"fact","name":"b"},"encoding":"hex","payload":"ff00"}]}"#);
        let at=CommitId(1);let root=s.snapshot_digest(at).unwrap();
        let limits=MemoryJsonLimits::default();let sync=MerkleSyncLimits::default();
        let mut cache=MerkleNodeCache::default();
        loop{
            let requests=cache.frontier(root,sync).unwrap();
            if requests.is_empty(){break;}
            for request in requests{
                let path:String=request.path.iter().map(|r|if *r{'1'}else{'0'}).collect();
                let mut w=Writer::new(100);w.hex(&request.expected).unwrap();
                let query=format!(r#"{{"op":"merkle_page","at":"1","path":"{}","expected":{}}}"#,path,w.out);
                let reply=run(&mut s,&query);
                cache.admit_json(root,&request,&reply,limits,sync).unwrap();
            }
        }
        let key=ObjectKey::new(ObjectKind::Fact,"b");
        let MerkleLookup::Found(revision)=cache.lookup(root,&key,sync).unwrap()else{panic!("missing key");};
        let mut w=Writer::new(1000);w.revision(&revision).unwrap();
        let query=format!(r#"{{"op":"merkle_payload","at":"1","revision":{}}}"#,w.out);
        let reply=run(&mut s,&query);
        assert_eq!(decode_merkle_payload_json(&reply,revision.digest,limits).unwrap(),vec![255,0]);
        assert!(decode_merkle_payload_json(&reply.replace("ff00","fe00"),revision.digest,limits).is_err());
        assert_eq!(cache.materialize(root,sync).unwrap().len(),2);
    }

    #[test]
    fn snapshot_identity_and_structural_diff_json(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"base","edits":[{"action":"put","key":{"kind":"fact","name":"a"},"encoding":"utf8","payload":"one"},{"action":"put","key":{"kind":"fact","name":"b"},"encoding":"utf8","payload":"two"}]}"#);
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"1","message":"edit","edits":[{"action":"put","key":{"kind":"fact","name":"a"},"encoding":"utf8","payload":"three"}]}"#);
        let identity=run(&mut s,r#"{"op":"snapshot_identity","at":"2"}"#);
        assert!(identity.contains(r#""objects":2,"nodes":3"#));
        let diff=run(&mut s,r#"{"op":"snapshot_diff","before":"1","after":"2"}"#);
        assert!(diff.contains(r#""skipped_entries":1"#));
        assert!(diff.contains(r#""name":"a""#));
        assert!(!diff.contains(r#""name":"b""#));
        assert!(run(&mut s,r#"{"op":"snapshot_diff","before":"2","after":"2"}"#).contains(r#""changes":[]"#));
    }

    #[test]
    fn graph_json_refresh_and_cross_request_reuse(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"inputs","edits":[{"action":"put","key":{"kind":"state","name":"x"},"encoding":"i64_vector","payload":["2","3"]}]}"#);
        let x=ObjectKey::new(ObjectKind::State,"x");
        let revision=s.revision(CommitId(1),&x).unwrap();
        let mut w=Writer::new(1000);w.revision(&revision).unwrap();
        let graph=format!(r#"{{"nodes":[{{"type":"input","revision":{}}},{{"type":"apply","operation":"sum","operands":["0"]}},{{"type":"integer","value":"7"}},{{"type":"integer","value":"2"}},{{"type":"apply","operation":"integer_add","operands":["2","3"]}},{{"type":"apply","operation":"integer_multiply","operands":["1","4"]}}],"outputs":["5"]}}"#,w.out);
        let request=format!(r#"{{"op":"reason_graph","at":"1","graph":{}}}"#,graph);
        assert!(run(&mut s,&request).contains(r#""executed_operations":3"#));
        assert!(run(&mut s,&request).contains(r#""cache_hits":3"#));
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"1","message":"changed","edits":[{"action":"put","key":{"kind":"state","name":"x"},"encoding":"i64_vector","payload":["2","4"]}]}"#);
        let refresh=format!(r#"{{"op":"reason_graph_refresh","before":"1","after":"2","graph":{}}}"#,graph);
        let reply=run(&mut s,&refresh);
        assert!(reply.contains(r#""cache_hits":1"#));assert!(reply.contains(r#""executed_operations":2"#));
        assert!(reply.contains(r#""rebindings":[{"node":"0","before":"#));
        assert!(run(&mut s,r#"{"op":"graph_cache_stats"}"#).contains(r#""hits":"4""#));
    }

    #[test]
    fn gf2_normal_json_keeps_original_revision(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"gf2","edits":[{"action":"put","key":{"kind":"state","name":"m"},"encoding":"gf2_rows","payload":{"width":"3","rows":["3","2","1"]}}]}"#);
        let m=ObjectKey::new(ObjectKind::State,"m");
        let r=s.revision(CommitId(1),&m).unwrap();let mut w=Writer::new(100);w.hex(&r.digest).unwrap();
        let q=format!(r#"{{"op":"normalize_gf2","at":"1","input":{{"key":{{"kind":"state","name":"m"}},"digest":{}}}}}"#,w.out);
        let answer=run(&mut s,&q);
        assert!(answer.contains(r#""normal":{"width":"3","rows":["1","2"]}"#));
        assert!(answer.contains(r#""semantic_digest":"#));
        assert_eq!(s.revision(CommitId(1),&m).unwrap(),r);
        assert_eq!(s.commit_count(),2);
    }

    #[test]
    fn explicit_gf2_json_matrix(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"gf2","edits":[{"action":"put","key":{"kind":"state","name":"m"},"encoding":"gf2_rows","payload":{"width":"3","rows":["1","2","3"]}}]}"#);
        let m=ObjectKey::new(ObjectKind::State,"m");
        let r=s.revision(CommitId(1),&m).unwrap();let mut w=Writer::new(100);w.hex(&r.digest).unwrap();
        let q=format!(r#"{{"op":"reason","at":"1","operation":"gf2_rank","inputs":[{{"key":{{"kind":"state","name":"m"}},"digest":{}}}]}}"#,w.out);
        assert!(run(&mut s,&q).contains(r#""value":{"type":"i128","data":"2"}"#));
        assert!(s.execute_memory_json(r#"{"op":"identify","encoding":"gf2_rows","payload":{"width":"2","rows":["4"]}}"#,MemoryJsonLimits::default()).is_err());
    }

    #[test]
    fn binary_and_output_bounds(){
        let mut s=VersionStore::new();
        run(&mut s,r#"{"op":"remember","branch":"main","expected":"0","message":"","edits":[{"action":"put","key":{"kind":"fact","name":"bin"},"encoding":"hex","payload":"ff0080"}]}"#);
        let q=r#"{"op":"recall","at":"1","roots":[{"kind":"fact","name":"bin"}]}"#;
        assert!(run(&mut s,q).contains(r#""encoding":"hex","payload":"ff0080""#));
        let limits=MemoryJsonLimits{max_response_bytes:20,..MemoryJsonLimits::default()};
        assert!(matches!(s.execute_memory_json(q,limits),Err(MemoryJsonError::Limit(_))));
        assert_eq!(s.commit_count(),2);
    }
}

#[cfg(test)]
mod work_state_protocol_tests{
    use super::*;
    #[test]
    fn bounded_state_transport_is_metadata_first(){
        let mut s=VersionStore::new();
        let write=r#"{"op":"work_state_write","branch":"main","expected":"0","work":"job:1","slot":"normative","actor":"owner","encoding":"utf8","payload":"spec","evidence":[]}"#;
        let tight=MemoryJsonLimits{max_response_bytes:10,..MemoryJsonLimits::default()};
        assert!(matches!(s.execute_memory_json(write,tight),Err(MemoryJsonError::Limit(_))));
        assert_eq!(s.commit_count(),1);
        let tight=MemoryJsonLimits{max_edits:1,..MemoryJsonLimits::default()};
        assert!(matches!(s.execute_memory_json(write,tight),Err(MemoryJsonError::Limit(_))));
        assert_eq!(s.commit_count(),1);
        let limits=MemoryJsonLimits::default();
        assert!(s.execute_memory_json(write,limits).is_ok());
        let meta=s.execute_memory_json(r#"{"op":"work_state_read","at":"1","work":"job:1"}"#,limits).unwrap();
        assert!(meta.contains(r#""slot":"normative""#));
        assert!(meta.contains(r#""review":"current""#));
        assert!(!meta.contains(r#""payload":"spec""#));
        let full=s.execute_memory_json(r#"{"op":"work_state_read","at":"1","work":"job:1","include_payload":true}"#,limits).unwrap();
        assert!(full.contains(r#""payload":"spec""#));
        assert!(matches!(s.execute_memory_json(write,limits),Err(MemoryJsonError::Version(VersionError::StaleHead{..}))));
        assert_eq!(s.commit_count(),2);
    }
}

#[cfg(test)]
mod cognitive_protocol_tests{
    use super::*;
    #[test]
    fn exact_cognitive_receipt_and_capacity(){
        let mut s=VersionStore::new();
        let k=ObjectKey::new(ObjectKind::Fact,"constraint");
        let at=s.commit("main",s.genesis(),vec![Edit::Put(k.clone(),b"keep".to_vec())],"base").unwrap();
        let r=s.revision(at,&k).unwrap();
        let mut w=Writer::new(1024);
        w.revision(&r).unwrap();
        let request=format!(r#"{{"op":"plan_cognitive_context","at":"1","profile":"small-worker","candidates":[{{"revision":{},"criticality":"C0","relevance":"0"}}],"budget":{{"expanded_payload_bytes":"4"}}}}"#,w.out);
        let reply=s.execute_memory_json(&request,MemoryJsonLimits::default()).unwrap();
        assert!(reply.contains(r#""fidelity":"exact_revision_retention""#));
        assert!(reply.contains(r#""expanded_payload_bytes":4"#));
        assert!(reply.contains(r#""disposition":"root""#));
        let tight=request.replace(r#""expanded_payload_bytes":"4""#,r#""expanded_payload_bytes":"3""#);
        assert!(s.execute_memory_json(&tight,MemoryJsonLimits::default()).is_err());
        assert_eq!(s.commit_count(),2);
    }
}

#[cfg(test)]
mod materialized_protocol_tests{
    use super::*;
    #[test]
    fn persistent_graph_transport_reserves_ack_and_reads_without_execution(){
        let mut s=VersionStore::new();
        let graph=r#"{"nodes":[{"type":"integer","value":"6"},{"type":"integer","value":"7"},{"type":"apply","operation":"integer_multiply","operands":["0","1"]}],"outputs":["2"]}"#;
        let req=format!(r#"{{"op":"materialize_graph","branch":"main","expected":"0","graph":{graph}}}"#);
        let tight=MemoryJsonLimits{max_response_bytes:511,..MemoryJsonLimits::default()};
        assert!(matches!(s.execute_memory_json(&req,tight),Err(MemoryJsonError::Limit(_))));
        assert_eq!(s.commit_count(),1);
        let limits=MemoryJsonLimits::default();
        assert!(s.execute_memory_json(&req,limits).unwrap().contains(r#""status":"computed""#));
        let query=format!(r#"{{"op":"lookup_materialized_graph","at":"1","graph":{graph}}}"#);
        let before=s.graph_cache_stats().unwrap();
        let read=s.execute_memory_json(&query,limits).unwrap();
        assert!(read.contains(r#""assurance":"freshness_only""#));
        assert!(!read.contains(r#""content":"#));
        assert_eq!(s.graph_cache_stats().unwrap(),before);
        let again=req.replace(r#""expected":"0""#,r#""expected":"1""#);
        assert!(s.execute_memory_json(&again,limits).unwrap().contains(r#""status":"reused_after_evaluation""#));
        assert_eq!(s.commit_count(),2);
    }
}

#[cfg(test)]
mod demand_protocol_tests{
    use super::*;
    #[test]
    fn demand_plan_and_atomic_write_transport(){
        let mut s=VersionStore::new();
        let k=ObjectKey::new(ObjectKind::State,"x");
        let at=s.commit("main",s.genesis(),vec![Edit::Put(k.clone(),ReasonValue::Integer(3).to_payload())],"input").unwrap();
        let graph=ReasonGraph{nodes:vec![GraphNode::Input(s.revision(at,&k).unwrap()),GraphNode::Integer(2),
            GraphNode::Apply{operation:GraphOp::IntegerAdd,operands:vec![0,1]}],outputs:vec![2]};
        let y=ObjectKey::new(ObjectKind::State,"y");
        let b=s.reason_graph_commit("main",at,&graph,y.clone(),"result",GraphLimits::default()).unwrap();
        let c=s.commit("main",b,vec![Edit::Put(k,ReasonValue::Integer(8).to_payload())],"change").unwrap();
        let plan=r#"{"op":"plan_demanded_graphs","at":"3","baseline":"2","requested":[{"kind":"state","name":"y"}],"allowed":[{"kind":"state","name":"y"}]}"#;
        let l=MemoryJsonLimits::default();
        assert!(s.execute_memory_json(plan,l).unwrap().contains(r#""dependency_graphs":[{"kind":"state","name":"y"}]"#));
        assert_eq!(s.head("main").unwrap(),c);
        let write=r#"{"op":"refresh_demanded_graphs","branch":"main","expected":"3","baseline":"2","requested":[{"kind":"state","name":"y"}],"allowed":[{"kind":"state","name":"y"}]}"#;
        assert!(s.execute_memory_json(write,MemoryJsonLimits{max_response_bytes:10,..l}).is_err());
        assert_eq!(s.head("main").unwrap(),c);
        assert!(s.execute_memory_json(write,l).is_ok());
        let head=s.head("main").unwrap();
        assert_eq!(s.get(head,&y).unwrap(),Some(ReasonValue::Integer(10).to_payload().as_slice()));
    }
}

#[cfg(test)]
mod association_protocol_tests{
    use super::*;
    #[test]
    fn versioned_association_roundtrip(){
        let mut s=VersionStore::new();
        let a=ObjectKey::new(ObjectKind::Fact,"a");
        let b=ObjectKey::new(ObjectKind::Fact,"b");
        let at=s.commit("main",s.genesis(),vec![Edit::Put(a.clone(),vec![1]),Edit::Put(b.clone(),vec![2])],"facts").unwrap();
        let mut aw=Writer::new(1024);aw.revision(&s.revision(at,&a).unwrap()).unwrap();
        let mut bw=Writer::new(1024);bw.revision(&s.revision(at,&b).unwrap()).unwrap();
        let req=format!(r#"{{"op":"associate_knowledge","branch":"main","expected":"1","source":{},"target":{},"label":"related"}}"#,aw.out,bw.out);
        let l=MemoryJsonLimits::default();
        assert!(s.execute_memory_json(&req,MemoryJsonLimits{max_response_bytes:10,..l}).is_err());
        assert_eq!(s.head("main").unwrap(),at);
        assert!(s.execute_memory_json(&req,l).unwrap().contains(r#""created":true"#));
        let query=r#"{"op":"recall_associations","at":"2","seed":{"kind":"fact","name":"a"},"direction":"outgoing","depth":"1","limit":"10"}"#;
        let reply=s.execute_memory_json(query,l).unwrap();
        assert!(reply.contains(r#""distance":1"#));
        assert!(reply.contains(r#""label":"related""#));
        assert!(reply.contains(r#""assurance":"declared_associations_only""#));
        let head=s.head("main").unwrap();
        s.commit("main",head,vec![Edit::Put(b,vec![3])],"change").unwrap();
        let reply=s.execute_memory_json(&query.replace(r#""at":"2""#,r#""at":"3""#),l).unwrap();
        assert!(reply.contains(r#""hits":[]"#));
        assert!(reply.contains(r#""inactive":1"#));
    }
}

#[cfg(test)]
mod knowledge_search_protocol_tests{
    use super::*;
    #[test]
    fn search_returns_revision_handles_and_typed_filters(){
        let mut s=VersionStore::new();
        let k=ObjectKey::new(ObjectKind::Fact,"example");
        let p=ObjectKey::new(ObjectKind::Procedure,"example");
        let at=s.commit("main",s.genesis(),vec![Edit::Put(k,b"needle haystack".to_vec()),
            Edit::Put(p,b"needle haystack".to_vec())],"facts").unwrap();
        let req=r#"{"op":"search_knowledge","at":"1","text":"NEEDLE haystack","matching":"all","kind":"fact","limit":"10"}"#;
        let reply=s.execute_memory_json(req,MemoryJsonLimits::default()).unwrap();
        assert!(reply.contains(r#""matched_terms":2"#));
        assert!(reply.contains(r#""kind":"fact""#));
        assert!(!reply.contains(r#""kind":"procedure""#));
        assert!(!reply.contains("payload"));
        assert_eq!(s.head("main").unwrap(),at);
    }
}

#[cfg(test)]
mod search_compile_protocol_tests{
    use super::*;
    #[test]
    fn search_compile_retains_required_nonmatch_and_folds_optional(){
        let mut s=VersionStore::new();
        let k=ObjectKey::new(ObjectKind::Constraint,"rule");
        let a=ObjectKey::new(ObjectKind::Fact,"a");
        let b=ObjectKey::new(ObjectKind::Fact,"b");
        let at=s.commit("main",s.genesis(),vec![Edit::Put(k.clone(),b"must".to_vec()),
            Edit::Put(a,b"needle".to_vec()),Edit::Put(b,b"needle".to_vec())],"facts").unwrap();
        let mut w=Writer::new(1024);
        w.revision(&s.revision(at,&k).unwrap()).unwrap();
        let req=format!(r#"{{"op":"compile_search_context","at":"1","text":"needle","limit":"10","profile":"worker","candidates":[{{"revision":{},"criticality":"C0","relevance":"0"}}],"budget":{{"expanded_payload_bytes":"10"}}}}"#,w.out);
        let l=MemoryJsonLimits::default();
        let reply=s.execute_memory_json(&req,l).unwrap();
        assert!(reply.contains(r#""fidelity":"exact_revision_retention""#));
        assert!(reply.contains(r#""expanded_payload_bytes":10"#));
        assert!(reply.contains(r#""disposition":"deferred""#));
        assert!(reply.contains(r#""criticality":"C0""#));
        assert!(reply.contains(r#""retrieval":{"assurance":"lexical_and_declared_associations""#));
        let tight=req.replace(r#""expanded_payload_bytes":"10""#,r#""expanded_payload_bytes":"3""#);
        assert!(s.execute_memory_json(&tight,l).is_err());
        assert_eq!(s.head("main").unwrap(),at);
    }
}

#[cfg(test)]
mod knowledge_sql_protocol_tests{
    use super::*;
    #[test]
    fn read_only_sql_transport_and_exact_payload_opt_in(){
        let mut s=VersionStore::new();
        let k=ObjectKey::new(ObjectKind::Fact,"example");
        let at=s.commit("main",s.genesis(),vec![Edit::Put(k,vec![0,255,1])],"facts").unwrap();
        let l=MemoryJsonLimits::default();
        let req=r#"{"op":"knowledge_sql","at":"1","sql":"SELECT object_name, payload_bytes, payload FROM knowledge_objects"}"#;
        let r=s.execute_memory_json(req,l).unwrap();
        assert!(r.contains(r#""rows":[["example",{"integer":"3"},null]]"#));
        let req=r#"{"op":"knowledge_sql","at":"1","sql":"SELECT payload FROM knowledge_objects","include_payload":true}"#;
        assert!(s.execute_memory_json(req,l).unwrap().contains(r#""hex":"00ff01""#));
        let req=r#"{"op":"knowledge_sql","at":"1","sql":"DELETE FROM knowledge_objects"}"#;
        assert!(s.execute_memory_json(req,l).is_err());
        let req=r#"{"op":"knowledge_sql","at":"1","sql":"SELECT object_name FROM knowledge_objects","budget":{"projection_rows":"1"}}"#;
        assert!(s.execute_memory_json(req,l).is_err());
        assert_eq!(s.head("main").unwrap(),at);
    }
}

#[cfg(test)]
mod typed_sql_json_tests{
    use super::*;
    use crate::database::Value;
    #[test]
    fn exact_typed_transport_and_list_nulls(){
        let mut w=Writer::new(1024);
        write_knowledge_sql_value(&mut w,&Value::BigIntList(Arc::from([Some(i64::MAX),None,Some(i64::MIN)]))).unwrap();
        assert_eq!(w.out,r#"{"bigint_list":["9223372036854775807",null,"-9223372036854775808"]}"#);
        let mut w=Writer::new(1024);
        write_knowledge_sql_value(&mut w,&Value::Uuid(0)).unwrap();
        assert_eq!(w.out,r#"{"uuid":"00000000-0000-0000-0000-000000000000"}"#);
        let mut w=Writer::new(8);
        assert!(write_knowledge_sql_value(&mut w,&Value::Blob(Arc::from([1u8,2,3]))).is_err());
    }
}


#[cfg(all(test,unix))]
mod observation_block_codec_tests{
    use super::*;
    use crate::database::{ResultSet,Value};
    use crate::database::storage::PairedBlockPins;
    #[test]
    fn block_observation_rejects_tampered_root_and_reads_legacy_scope(){
        let snapshot=[1u8;32];
        let result=ResultSet::Rows{columns:vec!["x".into()],rows:vec![vec![Value::Integer(7)]]};
        let selected=BTreeSet::from(["x".to_owned()]);
        let pins=PairedBlockPins{schema:[2;32],blocks:vec![[3;32],[4;32]]};
        let tables=BTreeMap::from([("t".to_owned(),pins.root())]);
        let sql="SELECT x FROM t ORDER BY x";
        let bytes=encode_sql_observation(sql,&snapshot,Some(&tables),Some(&selected),Some(&pins),&result,8192).unwrap();
        let decoded=decode_sql_observation(&bytes).unwrap();
        assert_eq!(decoded,(snapshot,sql.to_owned(),Some(tables.clone()),Some(selected.clone()),Some(pins)));
        let broken=String::from_utf8(bytes).unwrap().replace(&"03".repeat(32),&"05".repeat(32));
        assert!(decode_sql_observation(broken.as_bytes()).is_err());
        let legacy=encode_sql_observation(sql,&snapshot,Some(&tables),Some(&selected),None,&result,8192).unwrap();
        let decoded=decode_sql_observation(&legacy).unwrap();
        assert_eq!(decoded.4,None);
        assert_eq!(encode_sql_observation(sql,&decoded.0,decoded.2.as_ref(),decoded.3.as_ref(),
            decoded.4.as_ref(),&result,8192).unwrap(),legacy);
    }
}

#[cfg(test)]
mod external_reference_protocol_tests{
    use super::*;
    #[test]
    fn agent_pin_read_and_reserve_response(){
        let mut s=VersionStore::new();
        let request=format!(r#"{{"op":"pin_external_refs","branch":"main","expected":"0","message":"pin","entries":[{{"name":"project/code","storage":"git/project","identity":"git-sha1","kind":"commit","oid":"{}"}}]}}"#,"a".repeat(40));
        let mut limits=MemoryJsonLimits::default();limits.max_response_bytes=1;
        assert!(s.execute_memory_json(&request,limits).is_err());
        assert_eq!(s.head("main").unwrap(),s.genesis());
        let limits=MemoryJsonLimits::default();
        assert!(s.execute_memory_json(&request,limits).unwrap().contains("\"commit\":\"1\""));
        let response=s.execute_memory_json(r#"{"op":"external_ref","at":"1","name":"project/code"}"#,limits).unwrap();
        assert!(response.contains("\"availability\":\"unchecked\""));
        assert!(response.contains(&"a".repeat(40)));
        assert!(s.execute_memory_json(r#"{"op":"external_ref","at":"0","name":"project/code"}"#,limits).unwrap().contains("\"reference\":null"));
        assert!(s.execute_memory_json(&request,limits).is_err());
    }
}
