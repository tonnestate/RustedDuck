//! Exact, bounded operations on version-pinned knowledge objects.
//! Computation establishes the specified algebraic result only. It does
//! not establish that the input facts are true or solve arbitrary proofs.

use super::*;
use crate::gf2::{self, BinaryBasis, Gf2Error};

const GF2_MAGIC: &[u8;8]=b"RDGF2M01";
const SCALAR_MAGIC: &[u8;8]=b"RDI12801";
const BOOL_MAGIC: &[u8;8]=b"RDBOOL01";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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
    fn arity(self)->usize{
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
fn calculate(op:ReasonOp,inputs:&[&[u8]],limits:ReasonLimits)->Result<ReasonValue,ReasonError>{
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
    let size=match &v{
        ReasonValue::Integer(_)=>24,ReasonValue::Boolean(_)=>9,
        ReasonValue::Vector(v)=>super::codec::encoded_len(v.len()).ok_or(ReasonError::Overflow)?,
    };
    if size>limits.max_output_bytes{return Err(ReasonError::Limit("output bytes"));}
    Ok(v)
}

impl VersionStore{
    /// Evaluate only exact current revisions at an immutable snapshot.
    /// Untracked input facts are admitted, never declared mathematically true.
    pub fn reason(&self,at:CommitId,op:ReasonOp,inputs:&[Revision],limits:ReasonLimits)
        ->Result<ReasonReceipt,ReasonError>{
        if inputs.len()!=op.arity(){return Err(ReasonError::Invalid("operation arity"));}
        let audit=self.audit_knowledge(at,limits.knowledge)?;
        let mut bytes=Vec::with_capacity(inputs.len());
        let mut total=0usize;
        for r in inputs{
            knowledge::check_key(&r.key)?;
            let state=audit.states.get(&r.key).copied().unwrap_or(ReviewState::Missing);
            if !matches!(state,ReviewState::Current|ReviewState::Untracked){
                return Err(ReasonError::ReviewRequired(r.key.clone(),state));
            }
            let p=self.get(at,&r.key)?.ok_or_else(||ReasonError::StaleRevision(r.key.clone()))?;
            charge(&mut total,p.len(),limits.max_input_bytes,"input bytes")?;
            if Self::payload_digest(p)!=r.digest{return Err(ReasonError::StaleRevision(r.key.clone()));}
            bytes.push(p);
        }
        let value=calculate(op,&bytes,limits)?;
        Ok(ReasonReceipt{at,operation:op,inputs:inputs.to_vec(),value})
    }

    /// Recompute an explicit receipt from its original immutable inputs.
    pub fn verify_reason(&self,receipt:&ReasonReceipt,limits:ReasonLimits)->Result<bool,ReasonError>{
        let replay=self.reason(receipt.at,receipt.operation,&receipt.inputs,limits)?;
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
        let result=self.reason(expected,op,inputs,limits)?;
        let bytes=result.value.to_payload();
        let target=Revision::from_payload(output.clone(),&bytes)?;
        let mut premises=inputs.to_vec();
        // Ordered operands are preserved in ReasonReceipt, but dependency
        // metadata is a set. Dot(x,x) has only one prerequisite.
        premises.sort_by(|a,b|a.key.cmp(&b.key));
        premises.dedup_by(|a,b|a.key==b.key);
        let edge=Derivation{target,premises}.into_edit()?;
        Ok(self.commit(branch,expected,vec![Edit::Put(output,bytes),edge],message)?)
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
    fn commit_result_and_propagate_input_change(){
        let mut s=VersionStore::new();let root=s.genesis();
        let a=s.commit("main",root,vec![put("a",&[2,3])],"input").unwrap();
        let r=s.revision(a,&k("a")).unwrap();let l=ReasonLimits::default();
        let b=s.reason_commit("main",a,ReasonOp::Dot,&[r.clone(),r.clone()],k("answer"),"compute",l).unwrap();
        assert_eq!(s.get(b,&k("answer")).unwrap(),Some(ReasonValue::Integer(13).to_payload().as_slice()));
        assert_eq!(s.audit_knowledge(b,l.knowledge).unwrap().states[&k("answer")],ReviewState::Current);
        assert!(matches!(s.reason_commit("main",b,ReasonOp::Sum,&[r.clone()],k("a"),"overwrite",l),Err(ReasonError::OutputExists(_))));
        let c=s.commit("main",b,vec![put("a",&[2,4])],"change").unwrap();
        assert_eq!(s.audit_knowledge(c,l.knowledge).unwrap().states[&k("answer")],ReviewState::NeedsReview);
        assert!(matches!(s.reason(c,ReasonOp::Sum,&[r],l),Err(ReasonError::StaleRevision(_))));
        assert_eq!(s.commit_count(),4);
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
