//! Canonical reduced row spaces for explicitly typed GF(2) matrices.
//! The width is part of the mathematical identity. Zero rows, duplicate
//! rows, row permutations and invertible row operations do not change it.
//! Original payloads and revision identities remain untouched.
use super::*;
use crate::gf2::BinaryBasis;

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
pub struct Gf2NormalForm {
    width:usize,
    rows:Vec<u128>,
}
impl Gf2NormalForm {
    pub fn from_rows(width:usize,rows:&[u128])->Result<Self,ReasonError>{
        let basis=BinaryBasis::from_rows(width,rows)?;
        let mut rows=basis.vectors();
        // BinaryBasis returns ascending highest-pivot order. Clear each
        // lower pivot from every higher row. Lower rows already have all
        // earlier pivots cleared and cannot change a higher leading pivot.
        for i in 0..rows.len(){
            let lower=rows[i];
            let pivot=127-lower.leading_zeros();
            for higher in &mut rows[i+1..]{
                if (*higher>>pivot)&1!=0{*higher^=lower;}
            }
        }
        Ok(Self{width,rows})
    }
    pub fn from_payload(bytes:&[u8],max_rows:usize)->Result<Self,ReasonError>{
        let (width,rows)=decode_gf2_rows(bytes,max_rows)?;
        Self::from_rows(width,&rows)
    }
    pub fn width(&self)->usize{self.width}
    pub fn rows(&self)->&[u128]{&self.rows}
    pub fn rank(&self)->usize{self.rows.len()}
    pub fn to_payload(&self)->Vec<u8>{
        encode_gf2_rows(self.width,&self.rows).expect("validated canonical row space")
    }
    /// Exact semantic key for this specific row-space equivalence relation.
    /// The digest is useful for transfer, but local equality compares the
    /// entire canonical basis. It is not the original payload digest.
    pub fn semantic_digest(&self)->VersionDigest{
        use sha2::{Digest,Sha256};
        let mut h=Sha256::new();
        h.update(b"RustedDuck/MVC/gf2-row-space/v1\0");
        h.update(self.to_payload());
        h.finalize().into()
    }
    pub fn intersection_dimension(&self,other:&Self)->Result<usize,ReasonError>{
        if self.width!=other.width{return Err(ReasonError::Invalid("GF2 width mismatch"));}
        let mut union=BinaryBasis::from_rows(self.width,&self.rows)?;
        for &row in &other.rows{union.insert(row)?;}
        Ok(self.rank()+other.rank()-union.rank())
    }
    /// Membership by exact elimination against the canonical pivots.
    pub fn contains(&self,mut row:u128)->Result<bool,ReasonError>{
        if self.width<128&&row>>self.width!=0{return Err(ReasonError::Invalid("GF2 row outside width"));}
        for &basis in self.rows.iter().rev(){
            let pivot=127-basis.leading_zeros();
            if (row>>pivot)&1!=0{row^=basis;}
        }
        Ok(row==0)
    }
    pub fn is_subspace_of(&self,other:&Self)->Result<bool,ReasonError>{
        if self.width!=other.width{return Err(ReasonError::Invalid("GF2 width mismatch"));}
        for &row in &self.rows{if !other.contains(row)?{return Ok(false);}}
        Ok(true)
    }
    /// Canonical sum of the two row spaces.
    pub fn sum_space(&self,other:&Self)->Result<Self,ReasonError>{
        if self.width!=other.width{return Err(ReasonError::Invalid("GF2 width mismatch"));}
        let mut rows=self.rows.clone();rows.extend_from_slice(&other.rows);
        Self::from_rows(self.width,&rows)
    }
    /// Nullspace of the row matrix with the standard binary dot product.
    /// Each free coordinate determines one basis vector, since reduced
    /// pivot columns are unit columns.
    pub fn orthogonal(&self)->Result<Self,ReasonError>{
        let mut pivots=0u128;
        for &row in &self.rows{pivots|=1u128<<(127-row.leading_zeros());}
        let mut rows=Vec::with_capacity(self.width-self.rank());
        for i in 0..self.width{
            let free=1u128<<i;
            if pivots&free!=0{continue;}
            let mut row=free;
            for &basis in &self.rows{
                if basis&free!=0{row|=1u128<<(127-basis.leading_zeros());}
            }
            rows.push(row);
        }
        Self::from_rows(self.width,&rows)
    }
    /// (U intersection V) = (U^perp + V^perp)^perp.
    pub fn intersection_space(&self,other:&Self)->Result<Self,ReasonError>{
        self.orthogonal()?.sum_space(&other.orthogonal()?)?.orthogonal()
    }
    pub(super) fn encoded_size(&self)->usize{24+16*self.rank()}
}

impl VersionStore {
    /// Retrieve a canonical row space for an exact, currently admissible
    /// historical revision. This does not rewrite the original object.
    pub fn normalize_gf2(&self,at:CommitId,input:&Revision,limits:ReasonLimits)
        ->Result<Gf2NormalForm,ReasonError>{
        knowledge::check_key(&input.key)?;
        let audit=self.audit_knowledge(at,limits.knowledge)?;
        let state=audit.states.get(&input.key).copied().unwrap_or(ReviewState::Missing);
        if !matches!(state,ReviewState::Current|ReviewState::Untracked){
            return Err(ReasonError::ReviewRequired(input.key.clone(),state));
        }
        let id=*self.get_commit(at)?.snapshot().get(&input.key)
            .ok_or_else(||ReasonError::StaleRevision(input.key.clone()))?;
        let bytes=self.content(id).expect("snapshot content reference");
        if bytes.len()>limits.max_input_bytes{return Err(ReasonError::Limit("input bytes"));}
        if self.content_digest(id)!=Some(input.digest){
            return Err(ReasonError::StaleRevision(input.key.clone()));
        }
        let n=bytes.len().checked_sub(24).ok_or(ReasonError::Invalid("GF2 matrix length"))?/16;
        if n>limits.max_lanes{return Err(ReasonError::Limit("GF2 rows"));}
        let cached=self.reason_cache.lock().ok().and_then(|mut cache|cache.normal(id));
        let form=match cached{
            Some(value)=>value,
            None=>{
                let value=Arc::new(Gf2NormalForm::from_payload(bytes,limits.max_lanes)?);
                if let Ok(mut cache)=self.reason_cache.lock(){cache.insert_normal(id,Arc::clone(&value));}
                value
            }
        };
        if form.encoded_size()>limits.max_output_bytes{return Err(ReasonError::Limit("output bytes"));}
        Ok(form.as_ref().clone())
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn span(rows:&[u128])->u16{
        let mut set=1u16;
        for &row in rows{
            let previous=set;
            for x in 0..8{
                if previous&(1<<x)!=0{set|=1<<(x^row as usize);}
            }
        }
        set
    }
    #[test]
    fn exhaustive_three_bit_row_space_quotient(){
        let mut classes=BTreeMap::<u16,Gf2NormalForm>::new();
        let mut inverse=BTreeMap::<Gf2NormalForm,u16>::new();
        for a in 0..8{
            for b in 0..8{
                for c in 0..8{
                    let rows=[a,b,c];
                    let space=span(&rows);
                    let normal=Gf2NormalForm::from_rows(3,&rows).unwrap();
                    assert_eq!(span(normal.rows()),space);
                    assert_eq!(Gf2NormalForm::from_rows(3,normal.rows()).unwrap(),normal);
                    if let Some(old)=classes.insert(space,normal.clone()){assert_eq!(old,normal);}
                    if let Some(old)=inverse.insert(normal,space){assert_eq!(old,space);}
                }
            }
        }
        assert_eq!(classes.len(),16);
        for (a,x) in &classes{
            for (b,y) in &classes{
                let size=(a&b).count_ones();
                assert_eq!(x.intersection_dimension(y).unwrap(),size.trailing_zeros() as usize);
                assert_eq!(span(x.intersection_space(y).unwrap().rows()),a&b);
                assert_eq!(x.is_subspace_of(y).unwrap(),a&b==*a);
                let mut sum=0u16;
                for i in 0..8{for j in 0..8{
                    if a&(1<<i)!=0&&b&(1<<j)!=0{sum|=1<<(i^j);}
                }}
                assert_eq!(span(x.sum_space(y).unwrap().rows()),sum);
                let mut orth=0u16;
                for i in 0u32..8{
                    if (0u32..8).all(|j|a&(1<<j)==0||(i&j).count_ones()%2==0){
                        orth|=1<<i;
                    }
                    assert_eq!(x.contains(i as u128).unwrap(),a&(1<<i)!=0);
                }
                assert_eq!(span(x.orthogonal().unwrap().rows()),orth);
                assert_eq!(x.orthogonal().unwrap().orthogonal().unwrap(),*x);
            }
        }
    }
    #[test]
    fn normalize_checks_revision_and_limits(){
        let mut s=VersionStore::new();let root=s.genesis();
        let k=ObjectKey::new(ObjectKind::State,"matrix");
        let a=s.commit("main",root,vec![Edit::Put(k.clone(),encode_gf2_rows(3,&[1,2,3]).unwrap())],"input").unwrap();
        let r=s.revision(a,&k).unwrap();let l=ReasonLimits::default();
        let form=s.normalize_gf2(a,&r,l).unwrap();
        assert_eq!(form.rows(),&[1,2]);
        assert_eq!(s.normalize_gf2(a,&r,l).unwrap(),form);
        assert!(matches!(s.normalize_gf2(a,&r,ReasonLimits{max_lanes:2,..l}),Err(ReasonError::Limit(_))));
        assert!(matches!(s.normalize_gf2(a,&r,ReasonLimits{max_output_bytes:55,..l}),Err(ReasonError::Limit(_))));
        let b=s.commit("main",a,vec![Edit::Put(k,encode_gf2_rows(3,&[2,1]).unwrap())],"equivalent").unwrap();
        assert!(matches!(s.normalize_gf2(b,&r,l),Err(ReasonError::StaleRevision(_))));
    }
    #[test]
    fn width_and_high_bit_are_part_of_identity(){
        let a=Gf2NormalForm::from_rows(128,&[1u128<<127,1,(1u128<<127)|1]).unwrap();
        let b=Gf2NormalForm::from_rows(128,&[1,(1u128<<127)|1]).unwrap();
        assert_eq!(a,b);assert_eq!(a.rows(),&[1,1u128<<127]);
        assert_eq!(a.semantic_digest(),b.semantic_digest());
        let x=Gf2NormalForm::from_rows(0,&[]).unwrap();
        let y=Gf2NormalForm::from_rows(1,&[0]).unwrap();
        assert_ne!(x,y);assert_ne!(x.semantic_digest(),y.semantic_digest());
        assert!(x.intersection_dimension(&y).is_err());
        assert!(Gf2NormalForm::from_rows(0,&[1]).is_err());
    }
}
