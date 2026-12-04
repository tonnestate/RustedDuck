//! Exact, bounded operations on version-pinned knowledge objects.
//! Computation establishes the specified algebraic result only. It does
//! not establish that the input facts are true or solve arbitrary proofs.

use super::*;
use crate::gf2::{BinaryBasis, Gf2Error};
use super::reason_cache::{CacheKey,ReasonCache};

const GF2_MAGIC: &[u8;8]=b"RDGF2M01";
const SCALAR_MAGIC: &[u8;8]=b"RDI12801";
const BOOL_MAGIC: &[u8;8]=b"RDBOOL01";

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ReasonOp {
    Sum, Dot, Add, Equal, Gf2Rank, Gf2Intersection, Gf2SpanEqual,
}
impl ReasonOp {
    pub fn name(self)->&'static str {
        match self {
            Self::Sum=>"sum", Self::Dot=>"dot", Self::Add=>"add", Self::Equal=>"equal",
            Self::Gf2Rank=>"gf2_rank", Self::Gf2Intersection=>"gf2_intersection",
            Self::Gf2SpanEqual=>"gf2_span_equal",
        }
    }
    pub(super) fn arity(self)->usize{
        match self {Self::Sum|Self::Gf2Rank=>1,_=>2}
    }
}
#[derive(Clone, Copy, Debug)]
pub struct ReasonLimits {
    pub max_input_bytes:usize,
    pub max_output_bytes:usize,
    pub max_lanes:usize,
    pub knowledge:KnowledgeLimits,
}
impl Default for ReasonLimits {
    fn default()->Self{
        Self{max_input_bytes:16*1024*1024,max_output_bytes:16*1024*1024,
            max_lanes:1_000_000,knowledge:KnowledgeLimits::default()}
    }
}
#[derive(Debug)]
pub enum ReasonError {
    Version(VersionError),
    Knowledge(KnowledgeError),
    Invalid(&'static str),
    Limit(&'static str),
    StaleRevision(ObjectKey),
    ReviewRequired(ObjectKey,ReviewState),
    OutputExists(ObjectKey),
    Overflow,
    Gf2(Gf2Error),
}
impl From<VersionError> for ReasonError{
    fn from(e:VersionError)->Self{Self::Version(e)}
}
impl From<KnowledgeError> for ReasonError{
    fn from(e:KnowledgeError)->Self{Self::Knowledge(e)}
}
impl From<Gf2Error> for ReasonError{
    fn from(e:Gf2Error)->Self{Self::Gf2(e)}
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReasonValue {
    Integer(i128),
    Boolean(bool),
    Vector(Vec<i64>),
}
impl ReasonValue {
    /// Canonical lossless payload, using the existing vector archive codec.
    pub fn to_payload(&self)->Vec<u8>{
        match self{
            Self::Integer(v)=>{let mut b=SCALAR_MAGIC.to_vec();b.extend_from_slice(&v.to_le_bytes());b}
            Self::Boolean(v)=>{let mut b=BOOL_MAGIC.to_vec();b.push(u8::from(*v));b}
            Self::Vector(v)=>encode_i64_vector(v),
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReasonReceipt {
    pub at:CommitId,
    pub operation:ReasonOp,
    pub inputs:Vec<Revision>,
    pub value:ReasonValue,
}
impl ReasonReceipt {
    pub fn digest(&self)->VersionDigest{VersionStore::payload_digest(&self.value.to_payload())}
}

fn validate_rows(width:usize,rows:&[u128])->Result<(),ReasonError>{
    if width>128{return Err(ReasonError::Invalid("GF2 width"));}
    if width<128&&rows.iter().any(|r|*r>>width!=0){
        return Err(ReasonError::Invalid("GF2 row outside width"));
    }
    Ok(())
}
/// Canonical GF(2) matrix: magic, width u64, row count u64, LE u128 rows.
/// Width is explicit, never inferred from ordinary numeric data.
pub fn encode_gf2_rows(width:usize,rows:&[u128])->Result<Vec<u8>,ReasonError>{
    validate_rows(width,rows)?;
    let len=rows.len().checked_mul(16).and_then(|n|n.checked_add(24))
        .ok_or(ReasonError::Overflow)?;
    let mut out=Vec::with_capacity(len);
    out.extend_from_slice(GF2_MAGIC);
    out.extend_from_slice(&(width as u64).to_le_bytes());
    out.extend_from_slice(&(rows.len() as u64).to_le_bytes());
    for r in rows{out.extend_from_slice(&r.to_le_bytes());}
    Ok(out)
}
pub fn decode_gf2_rows(bytes:&[u8],max_rows:usize)->Result<(usize,Vec<u128>),ReasonError>{
    if bytes.get(..8)!=Some(GF2_MAGIC.as_slice())||bytes.len()<24{
        return Err(ReasonError::Invalid("GF2 matrix format"));
    }
    let width=usize::try_from(u64::from_le_bytes(bytes[8..16].try_into().expect("width")))
        .map_err(|_|ReasonError::Invalid("GF2 width"))?;
    let n=usize::try_from(u64::from_le_bytes(bytes[16..24].try_into().expect("count")))
        .map_err(|_|ReasonError::Limit("GF2 rows"))?;
    if n>max_rows{return Err(ReasonError::Limit("GF2 rows"));}
    if n.checked_mul(16).and_then(|n|n.checked_add(24))!=Some(bytes.len()){
        return Err(ReasonError::Invalid("GF2 matrix length"));
    }
    let rows:Vec<_>=bytes[24..].chunks_exact(16).map(|p|
        u128::from_le_bytes(p.try_into().expect("row"))).collect();
    validate_rows(width,&rows)?;
    Ok((width,rows))
}
fn vector(bytes:&[u8],max:usize)->Result<Vec<i64>,ReasonError>{
    let v=super::codec::Vector::parse(bytes).ok_or(ReasonError::Invalid("i64 vector"))?;
    if v.len()>max{return Err(ReasonError::Limit("vector lanes"));}
    decode_i64_vector(bytes).ok_or(ReasonError::Invalid("i64 vector"))
}
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<(),ReasonError>{
    *total=total.checked_add(n).ok_or(ReasonError::Limit(label))?;
    if *total>max{return Err(ReasonError::Limit(label));}
    Ok(())
}
pub(super) fn calculate(op:ReasonOp,inputs:&[&[u8]],limits:ReasonLimits)->Result<ReasonValue,ReasonError>{
    if inputs.len()!=op.arity(){return Err(ReasonError::Invalid("operation arity"));}
    let v=match op{
        ReasonOp::Equal=>ReasonValue::Boolean(inputs[0]==inputs[1]),
        ReasonOp::Sum=>{
            let a=vector(inputs[0],limits.max_lanes)?;
            let sum=a.into_iter().try_fold(0i128,|acc,v|
                acc.checked_add(i128::from(v)).ok_or(ReasonError::Overflow))?;
            ReasonValue::Integer(sum)
        }
        ReasonOp::Dot|ReasonOp::Add=>{
            let a=vector(inputs[0],limits.max_lanes)?;
            let b=vector(inputs[1],limits.max_lanes)?;
            if a.len()!=b.len(){return Err(ReasonError::Invalid("vector shape"));}
            if op==ReasonOp::Dot{
                let sum=a.into_iter().zip(b).try_fold(0i128,|acc,(a,b)|
                    acc.checked_add(i128::from(a)*i128::from(b)).ok_or(ReasonError::Overflow))?;
                ReasonValue::Integer(sum)
            }else{
                let bytes=super::codec::encoded_len(a.len()).ok_or(ReasonError::Overflow)?;
                if bytes>limits.max_output_bytes{return Err(ReasonError::Limit("output bytes"));}
                let c=a.into_iter().zip(b).map(|(a,b)|a.checked_add(b)
                    .ok_or(ReasonError::Overflow)).collect::<Result<Vec<_>,_>>()?;
                ReasonValue::Vector(c)
            }
        }
        ReasonOp::Gf2Rank|ReasonOp::Gf2Intersection|ReasonOp::Gf2SpanEqual=>{
            let (width,a)=decode_gf2_rows(inputs[0],limits.max_lanes)?;
            if op==ReasonOp::Gf2Rank{
                ReasonValue::Integer(BinaryBasis::from_rows(width,&a)?.rank() as i128)
            }else{
                let (w,b)=decode_gf2_rows(inputs[1],limits.max_lanes)?;
                if width!=w{return Err(ReasonError::Invalid("GF2 width mismatch"));}
                let left=BinaryBasis::from_rows(width,&a)?;
                let right=BinaryBasis::from_rows(width,&b)?;
                let mut union=left.clone();
                for row in right.vectors(){union.insert(row)?;}
                let intersection=left.rank()+right.rank()-union.rank();
                if op==ReasonOp::Gf2Intersection{ReasonValue::Integer(intersection as i128)}
                else{ReasonValue::Boolean(intersection==left.rank()&&intersection==right.rank())}
            }
        }
    };
    let size=value_size(&v)?;
    if size>limits.max_output_bytes{return Err(ReasonError::Limit("output bytes"));}
    Ok(v)
}

fn value_size(value:&ReasonValue)->Result<usize,ReasonError>{
    match value{
        ReasonValue::Integer(_)=>Ok(24),
        ReasonValue::Boolean(_)=>Ok(9),
        ReasonValue::Vector(v)=>super::codec::encoded_len(v.len()).ok_or(ReasonError::Overflow),
    }
}

/// All inputs passed calculate successfully. Extract only the admitted
/// dimensions, so cache hits cannot bypass a later tighter lane limit.
pub(super) fn admitted_lanes(op:ReasonOp,inputs:&[&[u8]])->usize{
    match op{
        ReasonOp::Equal=>0,
        ReasonOp::Sum|ReasonOp::Dot|ReasonOp::Add=>inputs.iter()
            .map(|p|super::codec::Vector::parse(p).expect("validated vector").len()).max().unwrap_or(0),
        ReasonOp::Gf2Rank|ReasonOp::Gf2Intersection|ReasonOp::Gf2SpanEqual=>inputs.iter()
            .map(|p|(p.len()-24)/16).max().unwrap_or(0),
    }
}

const RECIPE_MAGIC:&[u8;8]=b"RDREAS01";
fn recipe_key(output:&ObjectKey)->ObjectKey{
    ObjectKey::new(ObjectKind::Procedure,format!("mvc:reason:v1:{}",output.name))
}
pub(super) fn op_tag(op:ReasonOp)->u8{
    match op{
        ReasonOp::Sum=>0,ReasonOp::Dot=>1,ReasonOp::Add=>2,ReasonOp::Equal=>3,
        ReasonOp::Gf2Rank=>4,ReasonOp::Gf2Intersection=>5,ReasonOp::Gf2SpanEqual=>6,
    }
}
pub(super) fn op_from_tag(tag:u8)->Result<ReasonOp,ReasonError>{
    Ok(match tag{
        0=>ReasonOp::Sum,1=>ReasonOp::Dot,2=>ReasonOp::Add,3=>ReasonOp::Equal,
        4=>ReasonOp::Gf2Rank,5=>ReasonOp::Gf2Intersection,6=>ReasonOp::Gf2SpanEqual,
        _=>return Err(ReasonError::Invalid("recipe operation")),
    })
}
pub(super) fn key_tag(k:ObjectKind)->u8{
    match k{
        ObjectKind::Fact=>0,ObjectKind::Rule=>1,ObjectKind::Theorem=>2,
        ObjectKind::Proof=>3,ObjectKind::Witness=>4,ObjectKind::Constraint=>5,
        ObjectKind::Procedure=>6,ObjectKind::State=>7,ObjectKind::Obligation=>8,
        ObjectKind::Source=>9,ObjectKind::Relation=>10,
    }
}
pub(super) fn key_kind(tag:u8)->Result<ObjectKind,ReasonError>{
    Ok(match tag{
        0=>ObjectKind::Fact,1=>ObjectKind::Rule,2=>ObjectKind::Theorem,
        3=>ObjectKind::Proof,4=>ObjectKind::Witness,5=>ObjectKind::Constraint,
        6=>ObjectKind::Procedure,7=>ObjectKind::State,8=>ObjectKind::Obligation,
        9=>ObjectKind::Source,10=>ObjectKind::Relation,
        _=>return Err(ReasonError::Invalid("recipe object kind")),
    })
}
fn encode_recipe(op:ReasonOp,inputs:&[Revision])->Result<Vec<u8>,ReasonError>{
    if inputs.len()!=op.arity(){return Err(ReasonError::Invalid("recipe arity"));}
    let mut out=RECIPE_MAGIC.to_vec();out.push(op_tag(op));
    for r in inputs{
        knowledge::check_key(&r.key)?;
        out.push(key_tag(r.key.kind));
        out.extend_from_slice(&(r.key.name.len() as u32).to_le_bytes());
        out.extend_from_slice(r.key.name.as_bytes());out.extend_from_slice(&r.digest);
    }
    Ok(out)
}
pub(super) fn take<'a>(rest:&mut &'a [u8],n:usize)->Result<&'a [u8],ReasonError>{
    if n>rest.len(){return Err(ReasonError::Invalid("truncated recipe"));}
    let (a,b)=rest.split_at(n);*rest=b;Ok(a)
}
fn decode_recipe(mut bytes:&[u8])->Result<(ReasonOp,Vec<Revision>),ReasonError>{
    if take(&mut bytes,8)?!=RECIPE_MAGIC{return Err(ReasonError::Invalid("recipe format"));}
    let op=op_from_tag(take(&mut bytes,1)?[0])?;
    let mut inputs=Vec::with_capacity(op.arity());
    for _ in 0..op.arity(){
        let kind=key_kind(take(&mut bytes,1)?[0])?;
        let n=u32::from_le_bytes(take(&mut bytes,4)?.try_into().expect("length")) as usize;
        if n>64*1024{return Err(ReasonError::Limit("recipe key bytes"));}
        let name=std::str::from_utf8(take(&mut bytes,n)?)
            .map_err(|_|ReasonError::Invalid("recipe UTF-8"))?;
        let key=ObjectKey::new(kind,name);knowledge::check_key(&key)?;
        let digest=take(&mut bytes,32)?.try_into().expect("digest");
        inputs.push(Revision{key,digest});
    }
    if !bytes.is_empty(){return Err(ReasonError::Invalid("trailing recipe bytes"));}
    Ok((op,inputs))
}

impl VersionStore{
    /// Evaluate only exact current revisions at an immutable snapshot.
    /// Untracked input facts are admitted, never declared mathematically true.
    pub fn reason(&self,at:CommitId,op:ReasonOp,inputs:&[Revision],limits:ReasonLimits)
        ->Result<ReasonReceipt,ReasonError>{
        self.reason_impl(at,op,inputs,limits,true)
    }

    /// Explicit cold execution for independent replay and measurement.
    pub fn reason_uncached(&self,at:CommitId,op:ReasonOp,inputs:&[Revision],limits:ReasonLimits)
        ->Result<ReasonReceipt,ReasonError>{
        self.reason_impl(at,op,inputs,limits,false)
    }

    pub fn reason_cache_stats(&self)->Option<ReasonCacheStats>{
        self.reason_cache.lock().ok().map(|cache|cache.stats())
    }

    /// Clear cached results and counters; zero entry/byte budget disables admission.
    pub fn reset_reason_cache(&mut self,limits:ReasonCacheLimits){
        self.reason_cache=std::sync::Mutex::new(ReasonCache::new(limits));
    }

    fn reason_impl(&self,at:CommitId,op:ReasonOp,inputs:&[Revision],limits:ReasonLimits,use_cache:bool)
        ->Result<ReasonReceipt,ReasonError>{
        if inputs.len()!=op.arity(){return Err(ReasonError::Invalid("operation arity"));}
        let audit=self.audit_knowledge(at,limits.knowledge)?;
        let snapshot=self.get_commit(at)?.snapshot();
        let mut bytes=Vec::with_capacity(inputs.len());
        let mut ids=Vec::with_capacity(inputs.len());
        let mut total=0usize;
        for r in inputs{
            knowledge::check_key(&r.key)?;
            let state=audit.states.get(&r.key).copied().unwrap_or(ReviewState::Missing);
            if !matches!(state,ReviewState::Current|ReviewState::Untracked){
                return Err(ReasonError::ReviewRequired(r.key.clone(),state));
            }
            let id=*snapshot.get(&r.key).ok_or_else(||ReasonError::StaleRevision(r.key.clone()))?;
            let p=self.content(id).expect("snapshot content reference");
            charge(&mut total,p.len(),limits.max_input_bytes,"input bytes")?;
            if self.content_digest(id)!=Some(r.digest){return Err(ReasonError::StaleRevision(r.key.clone()));}
            ids.push(id);
            bytes.push(p);
        }
        // Validate the actual raw input lane count before any semantic
        // lookup: equivalent matrices may have different numbers of rows.
        // On this path only the three row-space invariant operations use
        // canonical forms. The explicit cold replay remains independent.
        if use_cache && matches!(op,ReasonOp::Gf2Rank|ReasonOp::Gf2Intersection|ReasonOp::Gf2SpanEqual){
            let mut spaces=Vec::with_capacity(ids.len());
            for (&id,&payload) in ids.iter().zip(&bytes){
                let n=payload.len().checked_sub(24).ok_or(ReasonError::Invalid("GF2 matrix length"))?/16;
                if n>limits.max_lanes{return Err(ReasonError::Limit("GF2 rows"));}
                let cached=self.reason_cache.lock().ok().and_then(|mut cache|cache.normal(id));
                let normal=match cached{
                    Some(value)=>value,
                    None=>{
                        let value=Arc::new(Gf2NormalForm::from_payload(payload,limits.max_lanes)?);
                        if let Ok(mut cache)=self.reason_cache.lock(){cache.insert_normal(id,Arc::clone(&value));}
                        value
                    }
                };
                spaces.push(normal);
            }
            if spaces.len()==2&&spaces[0].width()!=spaces[1].width(){
                return Err(ReasonError::Invalid("GF2 width mismatch"));
            }
            let key=CacheKey::spaces(op,spaces.clone());
            if let Ok(mut cache)=self.reason_cache.lock(){
                if let Some(value)=cache.get(&key,limits)?{
                    return Ok(ReasonReceipt{at,operation:op,inputs:inputs.to_vec(),value});
                }
            }
            let value=match op{
                ReasonOp::Gf2Rank=>ReasonValue::Integer(spaces[0].rank() as i128),
                ReasonOp::Gf2SpanEqual=>ReasonValue::Boolean(spaces[0]==spaces[1]),
                ReasonOp::Gf2Intersection=>ReasonValue::Integer(spaces[0].intersection_dimension(&spaces[1])? as i128),
                _=>unreachable!("row-space invariant operation"),
            };
            let size=value_size(&value)?;
            if size>limits.max_output_bytes{return Err(ReasonError::Limit("output bytes"));}
            // The original lane count was checked for this request. A
            // semantic result has no representation-dependent lane count.
            if let Ok(mut cache)=self.reason_cache.lock(){cache.insert(key,&value,0,size);}
            return Ok(ReasonReceipt{at,operation:op,inputs:inputs.to_vec(),value});
        }
        let cache_key=CacheKey::new(op,ids);
        if use_cache{
            if let Ok(mut cache)=self.reason_cache.lock(){
                if let Some(value)=cache.get(&cache_key,limits)?{
                    return Ok(ReasonReceipt{at,operation:op,inputs:inputs.to_vec(),value});
                }
            }
        }
        // No cache lock is held during arithmetic. Concurrent identical
        // readers may compute twice, but never publish different values.
        let value=calculate(op,&bytes,limits)?;
        if use_cache{
            let lanes=admitted_lanes(op,&bytes);
            let size=value_size(&value)?;
            if let Ok(mut cache)=self.reason_cache.lock(){
                cache.insert(cache_key,&value,lanes,size);
            }
        }
        Ok(ReasonReceipt{at,operation:op,inputs:inputs.to_vec(),value})
    }

    /// Recompute an explicit receipt from its original immutable inputs.
    pub fn verify_reason(&self,receipt:&ReasonReceipt,limits:ReasonLimits)->Result<bool,ReasonError>{
        let replay=self.reason_uncached(receipt.at,receipt.operation,&receipt.inputs,limits)?;
        Ok(replay.value==receipt.value)
    }

    /// Store a computed state and revision-pinned derivation in one commit.
    /// Only fresh output keys are accepted: overwriting a premise or creating
    /// a cycle through an already referenced missing key is rejected.
    pub fn reason_commit(&mut self,branch:&str,expected:CommitId,op:ReasonOp,
        inputs:&[Revision],output:ObjectKey,message:impl Into<String>,limits:ReasonLimits)
        ->Result<CommitId,ReasonError>{
        self.check_head(branch,expected)?;
        knowledge::check_key(&output)?;
        if output.kind!=ObjectKind::State{return Err(ReasonError::Invalid("output kind must be state"));}
        let audit=self.audit_knowledge(expected,limits.knowledge)?;
        if audit.states.contains_key(&output){return Err(ReasonError::OutputExists(output));}
        let recipe=recipe_key(&output);
        knowledge::check_key(&recipe)?;
        if audit.states.contains_key(&recipe){return Err(ReasonError::OutputExists(recipe));}
        let result=self.reason(expected,op,inputs,limits)?;
        let bytes=result.value.to_payload();
        let target=Revision::from_payload(output.clone(),&bytes)?;
        let recipe_bytes=encode_recipe(op,inputs)?;
        if recipe_bytes.len()>limits.max_output_bytes{
            return Err(ReasonError::Limit("recipe bytes"));
        }
        let recipe_revision=Revision::from_payload(recipe.clone(),&recipe_bytes)?;
        let mut premises=inputs.to_vec();
        premises.push(recipe_revision);
        // Ordered operands are preserved in ReasonReceipt, but dependency
        // metadata is a set. Dot(x,x) has only one prerequisite.
        premises.sort_by(|a,b|a.key.cmp(&b.key));
        premises.dedup_by(|a,b|a.key==b.key);
        let edge=Derivation{target,premises}.into_edit()?;
        Ok(self.commit(branch,expected,vec![Edit::Put(output,bytes),Edit::Put(recipe,recipe_bytes),edge],message)?)
    }

    /// Replay the stored ordered recipe against the selected historical
    /// snapshot and compare the exact result. A forged recipe is not proof
    /// of authorship, but it must reproduce the selected result.
    pub fn verify_stored_reason(&self,at:CommitId,output:&ObjectKey,limits:ReasonLimits)
        ->Result<bool,ReasonError>{
        knowledge::check_key(output)?;
        if output.kind!=ObjectKind::State{return Err(ReasonError::Invalid("output kind must be state"));}
        let audit=self.audit_knowledge(at,limits.knowledge)?;
        let recipe=recipe_key(output);knowledge::check_key(&recipe)?;
        for key in [output,&recipe]{
            let state=audit.states.get(key).copied().unwrap_or(ReviewState::Missing);
            if !matches!(state,ReviewState::Current|ReviewState::Untracked){
                return Err(ReasonError::ReviewRequired(key.clone(),state));
            }
        }
        let recipe_bytes=self.get(at,&recipe)?.ok_or(ReasonError::Invalid("missing recipe"))?;
        if recipe_bytes.len()>limits.max_input_bytes{return Err(ReasonError::Limit("recipe bytes"));}
        let (op,inputs)=decode_recipe(recipe_bytes)?;
        let result=self.reason_uncached(at,op,&inputs,limits)?;
        let stored=self.get(at,output)?.ok_or(ReasonError::Invalid("missing result"))?;
        if stored.len()>limits.max_output_bytes{return Err(ReasonError::Limit("output bytes"));}
        Ok(stored==result.value.to_payload().as_slice())
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn k(name:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,name)}
    fn put(name:&str,v:&[i64])->Edit{Edit::Put(k(name),encode_i64_vector(v))}
    #[test]
    fn exact_arithmetic_and_replay(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![put("a",&[2,-3,4]),put("b",&[5,6,-1])],"vectors").unwrap();
        let ar=s.revision(a,&k("a")).unwrap();let br=s.revision(a,&k("b")).unwrap();
        let limits=ReasonLimits::default();
        assert_eq!(s.reason(a,ReasonOp::Sum,&[ar.clone()],limits).unwrap().value,ReasonValue::Integer(3));
        let mut r=s.reason(a,ReasonOp::Dot,&[ar.clone(),br.clone()],limits).unwrap();
        assert_eq!(r.value,ReasonValue::Integer(-12));assert!(s.verify_reason(&r,limits).unwrap());
        r.value=ReasonValue::Integer(0);assert!(!s.verify_reason(&r,limits).unwrap());
        assert_eq!(s.reason(a,ReasonOp::Add,&[ar,br],limits).unwrap().value,ReasonValue::Vector(vec![7,3,3]));
    }
    #[test]
    fn gf2_rank_intersection_and_span(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![
            Edit::Put(k("a"),encode_gf2_rows(3,&[1,2,3]).unwrap()),
            Edit::Put(k("b"),encode_gf2_rows(3,&[2,4]).unwrap()),
            Edit::Put(k("c"),encode_gf2_rows(3,&[3,1]).unwrap())],"matrices").unwrap();
        let x=s.revision(a,&k("a")).unwrap();let y=s.revision(a,&k("b")).unwrap();let z=s.revision(a,&k("c")).unwrap();
        let l=ReasonLimits::default();
        assert_eq!(s.reason(a,ReasonOp::Gf2Rank,&[x.clone()],l).unwrap().value,ReasonValue::Integer(2));
        assert_eq!(s.reason(a,ReasonOp::Gf2Intersection,&[x.clone(),y.clone()],l).unwrap().value,ReasonValue::Integer(1));
        assert_eq!(s.reason(a,ReasonOp::Gf2SpanEqual,&[x.clone(),y],l).unwrap().value,ReasonValue::Boolean(false));
        assert_eq!(s.reason(a,ReasonOp::Gf2SpanEqual,&[x,z],l).unwrap().value,ReasonValue::Boolean(true));
        assert!(encode_gf2_rows(2,&[4]).is_err());assert!(encode_gf2_rows(129,&[]).is_err());
        assert!(decode_gf2_rows(&encode_gf2_rows(2,&[1,2]).unwrap(),1).is_err());
    }
    #[test]
    fn row_space_reuse_preserves_revisions_and_raw_limits(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![
            Edit::Put(k("a"),encode_gf2_rows(3,&[1,2,3,0]).unwrap()),
            Edit::Put(k("b"),encode_gf2_rows(3,&[3,1]).unwrap()),
            Edit::Put(k("c"),encode_gf2_rows(3,&[4,1]).unwrap()),
            Edit::Put(k("w"),encode_gf2_rows(4,&[1,2]).unwrap()),
        ],"spaces").unwrap();
        let x=s.revision(a,&k("a")).unwrap();let y=s.revision(a,&k("b")).unwrap();
        let z=s.revision(a,&k("c")).unwrap();let w=s.revision(a,&k("w")).unwrap();
        let l=ReasonLimits::default();
        assert_ne!(x.digest,y.digest);
        let first=s.reason(a,ReasonOp::Gf2Intersection,&[x.clone(),z.clone()],l).unwrap();
        let second=s.reason(a,ReasonOp::Gf2Intersection,&[z.clone(),y.clone()],l).unwrap();
        assert_eq!(first.value,ReasonValue::Integer(1));assert_eq!(first.value,second.value);
        assert_eq!(second.inputs,vec![z.clone(),y.clone()]);
        assert_eq!(s.reason_cache_stats().unwrap().hits,1);
        assert_eq!(s.reason_cache_stats().unwrap().normal_hits,1);
        assert!(s.verify_reason(&second,l).unwrap());
        assert_eq!(s.reason(a,ReasonOp::Gf2Intersection,&[z.clone(),y.clone()],ReasonLimits{max_lanes:2,..l}).unwrap().value,first.value);
        assert!(matches!(s.reason(a,ReasonOp::Gf2Intersection,&[x.clone(),z.clone()],ReasonLimits{max_lanes:2,..l}),Err(ReasonError::Limit(_))));
        assert!(s.reason(a,ReasonOp::Gf2Intersection,&[y.clone(),w],l).is_err());
        assert_eq!(s.reason(a,ReasonOp::Equal,&[x.clone(),y.clone()],l).unwrap().value,ReasonValue::Boolean(false));
        assert_eq!(s.reason(a,ReasonOp::Gf2SpanEqual,&[x,y],l).unwrap().value,ReasonValue::Boolean(true));
    }

    #[test]
    fn commit_result_and_propagate_input_change(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![put("a",&[2,3])],"input").unwrap();
        let r=s.revision(a,&k("a")).unwrap();let l=ReasonLimits::default();
        let b=s.reason_commit("main",a,ReasonOp::Dot,&[r.clone(),r.clone()],k("answer"),"compute",l).unwrap();
        assert_eq!(s.get(b,&k("answer")).unwrap(),Some(ReasonValue::Integer(13).to_payload().as_slice()));
        assert_eq!(s.audit_knowledge(b,l.knowledge).unwrap().states[&k("answer")],ReviewState::Current);
        assert!(s.verify_stored_reason(b,&k("answer"),l).unwrap());
        let archived=s.to_compact_archive().unwrap();
        let reopened=VersionStore::from_archive(&archived,ArchiveLimits::default()).unwrap();
        assert!(reopened.verify_stored_reason(b,&k("answer"),l).unwrap());
        assert!(matches!(s.reason_commit("main",b,ReasonOp::Sum,&[r.clone()],k("a"),"overwrite",l),Err(ReasonError::OutputExists(_))));
        let c=s.commit("main",b,vec![put("a",&[2,4])],"change").unwrap();
        assert_eq!(s.audit_knowledge(c,l.knowledge).unwrap().states[&k("answer")],ReviewState::NeedsReview);
        assert!(matches!(s.reason(c,ReasonOp::Sum,&[r],l),Err(ReasonError::StaleRevision(_))));
        assert_eq!(s.commit_count(),4);
    }
    #[test]
    fn exact_reuse_across_keys_commits_branches_and_operand_order(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![put("a",&[2,3]),put("alias",&[2,3]),put("b",&[5,7])],"base").unwrap();
        s.create_branch("agent",a).unwrap();
        let l=ReasonLimits::default();
        let x=s.revision(a,&k("a")).unwrap();let y=s.revision(a,&k("b")).unwrap();
        let first=s.reason(a,ReasonOp::Dot,&[x.clone(),y.clone()],l).unwrap();
        assert_eq!(first.value,ReasonValue::Integer(31));
        let b=s.commit("agent",a,vec![put("unrelated",&[10])],"other").unwrap();
        let z=s.revision(b,&k("alias")).unwrap();
        let second=s.reason(b,ReasonOp::Dot,&[y.clone(),z.clone()],l).unwrap();
        assert_eq!(second.value,first.value);assert_eq!(second.inputs,vec![y,z]);
        let stats=s.reason_cache_stats().unwrap();
        assert_eq!(stats.hits,1);assert_eq!(stats.misses,1);
        assert!(s.verify_reason(&second,l).unwrap());
        assert_eq!(s.reason_cache_stats().unwrap(),stats);
        let reopened=VersionStore::from_archive(&s.to_archive().unwrap(),ArchiveLimits::default()).unwrap();
        assert_eq!(reopened.reason_cache_stats().unwrap(),ReasonCacheStats::default());
    }

    #[test]
    fn cache_does_not_bypass_freshness_or_stricter_limits(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![put("a",&[2,3]),put("evidence",&[9])],"base").unwrap();
        let x=s.revision(a,&k("a")).unwrap();let l=ReasonLimits::default();
        s.reason(a,ReasonOp::Sum,&[x.clone()],l).unwrap();
        for limits in [
            ReasonLimits{max_lanes:1,..l},
            ReasonLimits{max_output_bytes:23,..l},
            ReasonLimits{max_input_bytes:1,..l},
        ]{assert!(matches!(s.reason(a,ReasonOp::Sum,&[x.clone()],limits),Err(ReasonError::Limit(_))));}
        let refutation=s.refutation_edit(a,&k("a"),&k("evidence")).unwrap();
        let b=s.commit("main",a,vec![refutation],"refute").unwrap();
        assert!(matches!(s.reason(b,ReasonOp::Sum,&[x.clone()],l),Err(ReasonError::ReviewRequired(..))));
        assert_eq!(s.reason_cache_stats().unwrap().hits,0);
        let c=s.commit("main",b,vec![Refutation::removal(&k("a")),put("a",&[2,4])],"change").unwrap();
        assert!(matches!(s.reason(c,ReasonOp::Sum,&[x],l),Err(ReasonError::StaleRevision(_))));
        let fresh=s.revision(c,&k("a")).unwrap();
        assert_eq!(s.reason(c,ReasonOp::Sum,&[fresh],l).unwrap().value,ReasonValue::Integer(6));
        assert_eq!(s.reason_cache_stats().unwrap().misses,2);
        s.reset_reason_cache(ReasonCacheLimits{max_entries:0,max_result_bytes:0});
        let fresh=s.revision(c,&k("a")).unwrap();
        s.reason(c,ReasonOp::Sum,&[fresh],l).unwrap();
        assert_eq!(s.reason_cache_stats().unwrap().entries,0);
        assert_eq!(s.reason_cache_stats().unwrap().skipped,1);
    }

    #[test]
    fn budgets_overflow_shape_and_stale_fail_closed(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![put("a",&[i64::MAX,i64::MAX,i64::MAX]),put("b",&[1])],"input").unwrap();
        let x=s.revision(a,&k("a")).unwrap();let y=s.revision(a,&k("b")).unwrap();
        let l=ReasonLimits::default();
        assert!(matches!(s.reason(a,ReasonOp::Dot,&[x.clone(),x.clone()],l),Err(ReasonError::Overflow)));
        assert!(matches!(s.reason(a,ReasonOp::Add,&[x.clone(),x.clone()],l),Err(ReasonError::Overflow)));
        assert!(s.reason(a,ReasonOp::Add,&[x.clone(),y],l).is_err());
        for limited in [
            ReasonLimits{max_lanes:1,..l},ReasonLimits{max_input_bytes:1,..l},ReasonLimits{max_output_bytes:1,..l},
        ]{assert!(matches!(s.reason(a,ReasonOp::Sum,&[x.clone()],limited),Err(ReasonError::Limit(_))));}
        assert!(s.reason_commit("main",a,ReasonOp::Dot,&[x.clone(),x],k("bad"),"overflow",l).is_err());
        assert_eq!(s.head("main").unwrap(),a);assert_eq!(s.commit_count(),2);
    }
}
