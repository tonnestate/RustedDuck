//! Opt-in mathematical conflict resolution for explicitly designated
//! GF(2) row-space states. Raw bytes, revisions and parent history remain
//! distinct. This is not a general semantic merge or proof validator.
use super::*;

#[derive(Clone,Copy,Debug)]
pub struct Gf2MergeLimits{
    pub max_allowed_keys:usize,
    pub max_input_bytes:usize,
    pub max_rows:usize,
    pub knowledge:KnowledgeLimits,
}
impl Default for Gf2MergeLimits{
    fn default()->Self{
        Self{max_allowed_keys:4096,max_input_bytes:32*1024*1024,max_rows:1_000_000,
            knowledge:KnowledgeLimits::default()}
    }
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct Gf2Resolution{
    pub key:ObjectKey,
    pub target:VersionDigest,
    pub source:VersionDigest,
    pub semantic:VersionDigest,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct Gf2MergeReceipt{
    pub commit:CommitId,
    pub resolutions:Vec<Gf2Resolution>,
}
#[derive(Debug)]
pub enum Gf2MergeError{
    Version(VersionError),
    Knowledge(KnowledgeError),
    Reason(ReasonError),
    ReviewRequired(KnowledgeAudit),
    Invalid(&'static str),
    Limit(&'static str),
}
impl From<VersionError> for Gf2MergeError{
    fn from(e:VersionError)->Self{Self::Version(e)}
}
impl From<KnowledgeError> for Gf2MergeError{
    fn from(e:KnowledgeError)->Self{Self::Knowledge(e)}
}
impl From<ReasonError> for Gf2MergeError{
    fn from(e:ReasonError)->Self{Self::Reason(e)}
}

impl VersionStore{
    /// Resolve only explicitly allowed conflicting State objects whose
    /// two tagged matrices represent the identical GF(2) row space.
    /// Preserve target bytes, retain both parents and audit the candidate.
    /// A dependent revision pinned to the source bytes may still block
    /// the merge; no semantic proof or metadata pin is silently rewritten.
    pub fn merge_gf2_checked(&mut self,branch:&str,expected:CommitId,source:CommitId,
        allowed:&BTreeSet<ObjectKey>,message:impl Into<String>,limits:Gf2MergeLimits)
        ->Result<Gf2MergeReceipt,Gf2MergeError>{
        self.check_head(branch,expected)?;
        if allowed.len()>limits.max_allowed_keys{return Err(Gf2MergeError::Limit("allowed keys"));}
        for key in allowed{
            knowledge::check_key(key)?;
            if key.kind!=ObjectKind::State{return Err(Gf2MergeError::Invalid("GF2 state key required"));}
        }
        let base=self.merge_base(expected,source)?;
        let mut resolutions=Vec::new();
        let plan=if base==source{MergePlan::Existing(expected)}
        else if base==expected{MergePlan::Existing(source)}
        else{
            let target=&self.get_commit(expected)?.snapshot;
            let mut merged=Arc::clone(target);
            let mut conflicts=Vec::new();
            let mut bytes=0usize;
            for change in self.diff(base,source)?{
                let b=change.before;let t=target.get(&change.key).copied();let s=change.after;
                if t==s{continue;}
                if t!=b{
                    if let (Some(t),Some(s))=(t,s){
                        if allowed.contains(&change.key){
                            let left=self.content(t).expect("target content");
                            let right=self.content(s).expect("source content");
                            bytes=bytes.checked_add(left.len()).and_then(|n|n.checked_add(right.len()))
                                .ok_or(Gf2MergeError::Limit("GF2 input bytes"))?;
                            if bytes>limits.max_input_bytes{return Err(Gf2MergeError::Limit("GF2 input bytes"));}
                            let x=Gf2NormalForm::from_payload(left,limits.max_rows)?;
                            let y=Gf2NormalForm::from_payload(right,limits.max_rows)?;
                            if x==y{
                                resolutions.push(Gf2Resolution{key:change.key,
                                    target:self.content_digest(t).expect("target digest"),
                                    source:self.content_digest(s).expect("source digest"),
                                    semantic:x.semantic_digest()});
                                continue;
                            }
                        }
                    }
                    conflicts.push(Conflict{key:change.key,base:b,target:t,source:s});
                    continue;
                }
                match s{
                    Some(id)=>{
                        let digest=self.content_digest(id).expect("snapshot content");
                        Arc::make_mut(&mut merged).insert(change.key,id,digest);
                    }
                    None=>{Arc::make_mut(&mut merged).remove(&change.key);}
                }
            }
            if !conflicts.is_empty(){return Err(VersionError::MergeConflict(conflicts).into());}
            MergePlan::New(merged)
        };
        let audit=match &plan{
            MergePlan::Existing(id)=>self.audit_knowledge(*id,limits.knowledge)?,
            MergePlan::New(snapshot)=>self.audit_snapshot(snapshot.as_ref(),limits.knowledge)?,
        };
        if !audit.is_clear(){return Err(Gf2MergeError::ReviewRequired(audit));}
        let commit=self.apply_merge(branch,expected,source,message.into(),plan);
        Ok(Gf2MergeReceipt{commit,resolutions})
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,s)}
    fn matrix(rows:&[u128])->Edit{Edit::Put(k("m"),encode_gf2_rows(3,rows).unwrap())}
    fn fixture()->(VersionStore,CommitId,CommitId){
        let mut s=VersionStore::new();let g=s.genesis();
        let a=s.commit("main",g,vec![matrix(&[1])],"base").unwrap();
        s.create_branch("agent",a).unwrap();
        let b=s.commit("main",a,vec![matrix(&[1,2,3])],"target").unwrap();
        let c=s.commit("agent",a,vec![matrix(&[3,1])],"source").unwrap();
        (s,b,c)
    }
    #[test]
    fn exact_opt_in_row_space_merge_retains_original_revisions(){
        let(mut s,b,c)=fixture();let l=Gf2MergeLimits::default();
        assert!(matches!(s.merge_gf2_checked("main",b,c,&BTreeSet::new(),"blocked",l),
            Err(Gf2MergeError::Version(VersionError::MergeConflict(_)))));
        let allowed=BTreeSet::from([k("m")]);
        let result=s.merge_gf2_checked("main",b,c,&allowed,"equivalent spaces",l).unwrap();
        assert_eq!(result.resolutions.len(),1);
        assert_ne!(result.resolutions[0].target,result.resolutions[0].source);
        assert_eq!(s.get(result.commit,&k("m")).unwrap(),s.get(b,&k("m")).unwrap());
        assert_eq!(s.get_commit(result.commit).unwrap().parents(),&[b,c]);
        assert_eq!(s.snapshot_digest(result.commit).unwrap(),s.snapshot_digest(b).unwrap());
        assert_ne!(s.commit_digest(result.commit).unwrap(),s.commit_digest(b).unwrap());
    }
    #[test]
    fn exact_dependency_pins_are_not_rewritten(){
        let(mut s,b,c)=fixture();let l=Gf2MergeLimits::default();
        let result=k("answer");
        let d=s.commit("agent",c,vec![Edit::Put(result.clone(),b"source answer".to_vec())],"result").unwrap();
        let edit=s.derivation_edit(d,&result,&[k("m")]).unwrap();
        let e=s.commit("agent",d,vec![edit],"pin source").unwrap();
        let count=s.commit_count();
        assert!(matches!(s.merge_gf2_checked("main",b,e,&BTreeSet::from([k("m")]),"blocked",l),
            Err(Gf2MergeError::ReviewRequired(_))));
        assert_eq!(s.head("main").unwrap(),b);assert_eq!(s.commit_count(),count);
    }
    #[test]
    fn unequal_spaces_deletions_and_limits_fail_closed(){
        let(mut s,b,c)=fixture();let l=Gf2MergeLimits::default();let allowed=BTreeSet::from([k("m")]);
        assert!(matches!(s.merge_gf2_checked("main",b,c,&allowed,"budget",Gf2MergeLimits{max_input_bytes:1,..l}),
            Err(Gf2MergeError::Limit(_))));
        let d=s.commit("agent",c,vec![matrix(&[1,4])],"different").unwrap();
        assert!(matches!(s.merge_gf2_checked("main",b,d,&allowed,"blocked",l),
            Err(Gf2MergeError::Version(VersionError::MergeConflict(_)))));
        let e=s.commit("agent",d,vec![Edit::Remove(k("m"))],"delete").unwrap();
        assert!(matches!(s.merge_gf2_checked("main",b,e,&allowed,"blocked",l),
            Err(Gf2MergeError::Version(VersionError::MergeConflict(_)))));
        assert_eq!(s.head("main").unwrap(),b);
    }
}
