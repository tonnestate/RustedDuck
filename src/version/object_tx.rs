//! Optimistic transactions over one branch with explicit point reads,
//! read-your-writes, and optional whole-snapshot predicate protection.
//! Exact bytes (including absence) are the validation authority. Concurrent
//! preparation is independent; publication still requires exclusive access.
use super::*;

#[derive(Clone,Copy,Debug)]
pub struct ObjectTxLimits{
    pub max_keys:usize,
    pub max_key_bytes:usize,
    pub max_write_bytes:usize,
    pub max_message_bytes:usize,
    pub max_validation_bytes:usize,
}
impl Default for ObjectTxLimits{
    fn default()->Self{
        Self{max_keys:4096,max_key_bytes:8*1024*1024,max_write_bytes:32*1024*1024,
            max_message_bytes:64*1024,max_validation_bytes:128*1024*1024}
    }
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ObjectTxConflict{
    pub key:ObjectKey,
    pub read:bool,
    pub write:bool,
    pub expected:Option<VersionDigest>,
    pub actual:Option<VersionDigest>,
}
#[derive(Debug)]
pub enum ObjectTxError{
    Version(VersionError),
    Invalid(&'static str),
    Limit(&'static str),
    ForeignSnapshot,
    PredicateChanged,
    PrefixChanged{kind:ObjectKind,prefix:String},
    Conflicts(Vec<ObjectTxConflict>),
}
impl From<VersionError> for ObjectTxError{fn from(e:VersionError)->Self{Self::Version(e)}}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ObjectTxReceipt{
    pub base:CommitId,
    pub parent:CommitId,
    pub commit:CommitId,
    pub validated_keys:usize,
    pub rebased:bool,
}
fn charge(total:&mut usize,n:usize,max:usize,label:&'static str)->Result<(),ObjectTxError>{
    let next=total.checked_add(n).ok_or(ObjectTxError::Limit(label))?;
    if next>max{return Err(ObjectTxError::Limit(label));}
    *total=next;Ok(())
}

/// Prepared outside the writer lock. The transaction can be moved to
/// another thread. Its private base view cannot be replaced by the caller.
#[derive(Debug)]
pub struct ObjectTransaction{
    branch:String,
    base:ReadView,
    reads:BTreeSet<ObjectKey>,
    writes:BTreeMap<ObjectKey,Option<Vec<u8>>>,
    observed:BTreeSet<ObjectKey>,
    key_bytes:usize,
    write_bytes:usize,
    predicate:bool,
    prefixes:BTreeSet<(ObjectKind,String)>,
    limits:ObjectTxLimits,
}
impl ObjectTransaction{
    pub fn new(branch:impl Into<String>,base:ReadView,limits:ObjectTxLimits)->Result<Self,ObjectTxError>{
        let branch=branch.into();
        if branch.trim().is_empty(){return Err(ObjectTxError::Invalid("branch name"));}
        if branch.len()>limits.max_key_bytes{return Err(ObjectTxError::Limit("branch bytes"));}
        Ok(Self{branch,base,reads:BTreeSet::new(),writes:BTreeMap::new(),observed:BTreeSet::new(),
            key_bytes:0,write_bytes:0,predicate:false,prefixes:BTreeSet::new(),limits})
    }
    pub fn branch(&self)->&str{&self.branch}
    pub fn base(&self)->CommitId{self.base.at()}
    fn observe(&mut self,key:&ObjectKey)->Result<(),ObjectTxError>{
        if key.name.trim().is_empty(){return Err(ObjectTxError::Invalid("object key"));}
        if !self.observed.contains(key){
            if self.observed.len().saturating_add(self.prefixes.len())>=self.limits.max_keys{return Err(ObjectTxError::Limit("transaction keys"));}
            charge(&mut self.key_bytes,key.name.len(),self.limits.max_key_bytes,"transaction key bytes")?;
            self.observed.insert(key.clone());
        }
        Ok(())
    }
    /// Point reads track absent values as well as present ones.
    pub fn get(&mut self,key:&ObjectKey)->Result<Option<&[u8]>,ObjectTxError>{
        self.observe(key)?;self.reads.insert(key.clone());
        Ok(match self.writes.get(key){Some(value)=>value.as_deref(),None=>self.base.get(key)})
    }
    /// Blind writes still validate the original value at commit time.
    pub fn put(&mut self,key:ObjectKey,value:Vec<u8>)->Result<(),ObjectTxError>{
        let previous=self.writes.get(&key).and_then(|v|v.as_ref()).map_or(0,Vec::len);
        let mut bytes=self.write_bytes-previous;
        charge(&mut bytes,value.len(),self.limits.max_write_bytes,"transaction write bytes")?;
        self.observe(&key)?;self.writes.insert(key,Some(value));self.write_bytes=bytes;Ok(())
    }
    pub fn remove(&mut self,key:ObjectKey)->Result<(),ObjectTxError>{
        self.observe(&key)?;
        if let Some(Some(old))=self.writes.insert(key,None){self.write_bytes-=old.len();}
        Ok(())
    }
    /// Explicitly guard all predicates over the base snapshot. This is
    /// conservative: any change in the final branch snapshot is a conflict.
    /// The caller must use it for scans, counts and untracked dependencies.
    pub fn guard_snapshot(&mut self){self.predicate=true;}
    /// Enumerate keys after staged writes and automatically guard against
    /// phantoms. The returned list is limited independently of point reads.
    pub fn keys(&mut self,max:usize)->Result<Vec<ObjectKey>,ObjectTxError>{
        self.predicate=true;
        let mut keys=BTreeSet::new();let mut bytes=0;
        // Insert only visible keys so a staged deletion cannot enlarge
        // the transient index. Fail before exceeding either cap.
        for key in self.base.keys(){
            if matches!(self.writes.get(key),Some(None)){continue;}
            if keys.len()>=max.min(self.limits.max_keys){return Err(ObjectTxError::Limit("scan keys"));}
            charge(&mut bytes,key.name.len(),self.limits.max_key_bytes,"scan key bytes")?;
            keys.insert(key.clone());
        }
        for (key,value) in &self.writes{
            if value.is_some()&&!keys.contains(key){
                if keys.len()>=max.min(self.limits.max_keys){return Err(ObjectTxError::Limit("scan keys"));}
                charge(&mut bytes,key.name.len(),self.limits.max_key_bytes,"scan key bytes")?;
                keys.insert(key.clone());
            }
        }
        Ok(keys.into_iter().collect())
    }

    /// Typed prefix scan, including staged edits. The complete matching
    /// range (keys and exact values) is validated at publication.
    /// This protects absence and phantoms without guarding unrelated keys.
    pub fn keys_with_prefix(&mut self,kind:ObjectKind,prefix:&str,max:usize)
        ->Result<Vec<ObjectKey>,ObjectTxError>{
        if prefix.len()>self.limits.max_key_bytes{return Err(ObjectTxError::Limit("prefix bytes"));}
        let matches=|key:&ObjectKey|key.kind==kind&&key.name.starts_with(prefix);
        let mut keys=BTreeSet::new();let mut bytes=0;
        for key in self.base.keys().filter(|key|matches(key)){
            if matches!(self.writes.get(key),Some(None)){continue;}
            if keys.len()>=max.min(self.limits.max_keys){return Err(ObjectTxError::Limit("scan keys"));}
            charge(&mut bytes,key.name.len(),self.limits.max_key_bytes,"scan key bytes")?;
            keys.insert(key.clone());
        }
        for (key,value) in &self.writes{
            if matches(key)&&value.is_some()&&!keys.contains(key){
                if keys.len()>=max.min(self.limits.max_keys){return Err(ObjectTxError::Limit("scan keys"));}
                charge(&mut bytes,key.name.len(),self.limits.max_key_bytes,"scan key bytes")?;
                keys.insert(key.clone());
            }
        }
        let guard=(kind,prefix.to_owned());
        if !self.prefixes.contains(&guard){
            if self.observed.len().saturating_add(self.prefixes.len())>=self.limits.max_keys{
                return Err(ObjectTxError::Limit("transaction predicates"));
            }
            charge(&mut self.key_bytes,prefix.len(),self.limits.max_key_bytes,"transaction key bytes")?;
            self.prefixes.insert(guard);
        }
        Ok(keys.into_iter().collect())
    }

    /// Validate the detached base and touched values against the current
    /// branch head. The same bytes restored after intermediate revisions
    /// are acceptable for state-value semantics, not event-sensitive reads.
    pub(super) fn prepare(&self,store:&VersionStore,mut cap:ObjectTxLimits)
        ->Result<(CommitId,Vec<Edit>),ObjectTxError>{
        let current=store.head(&self.branch)?;
        cap.max_validation_bytes=cap.max_validation_bytes.min(self.limits.max_validation_bytes);
        if self.observed.len().saturating_add(self.prefixes.len())>cap.max_keys||self.key_bytes>cap.max_key_bytes||
            self.write_bytes>cap.max_write_bytes||self.branch.len()>cap.max_key_bytes{
            return Err(ObjectTxError::Limit("transaction admission"));
        }
        // Check the actual base snapshot, not only its digest or local ID.
        // This rejects accidentally crossing stores with unrelated history.
        // Exact full comparison is needed only for a separately built view.
        let original=store.get_commit(self.base.at())?.snapshot();
        if original.len()!=self.base.len()||original.merkle_digest()!=self.base.digest(){
            return Err(ObjectTxError::ForeignSnapshot);
        }
        if !self.base.matches_store_snapshot(store,self.base.at(),cap.max_validation_bytes)?{
            return Err(ObjectTxError::ForeignSnapshot);
        }
        if self.predicate&&!self.base.matches_store_snapshot(store,current,cap.max_validation_bytes)?{
            return Err(ObjectTxError::PredicateChanged);
        }
        let mut conflicts=Vec::new();let mut bytes=0;
        if current!=self.base.at()&&!self.prefixes.is_empty(){
            // The exact structural diff skips shared Merkle subtrees.
            // Compare matching changed keys against the base view rather
            // than treating a global head change as a phantom.
            let (changes,_)=store.diff_with_stats(self.base.at(),current)?;
            for change in changes{
                for (kind,prefix) in &self.prefixes{
                    charge(&mut bytes,change.key.name.len(),cap.max_validation_bytes,"predicate validation bytes")?;
                    if change.key.kind==*kind&&change.key.name.starts_with(prefix.as_str()){
                        return Err(ObjectTxError::PrefixChanged{kind:*kind,prefix:prefix.clone()});
                    }
                }
            }
        }
        for key in &self.observed{
            let expected=self.base.get(key);let actual=store.get(current,key)?;
            charge(&mut bytes,expected.map_or(0,<[u8]>::len),cap.max_validation_bytes,"validation bytes")?;
            charge(&mut bytes,actual.map_or(0,<[u8]>::len),cap.max_validation_bytes,"validation bytes")?;
            if expected!=actual{
                conflicts.push(ObjectTxConflict{key:key.clone(),read:self.reads.contains(key),
                    write:self.writes.contains_key(key),
                    expected:expected.map(VersionStore::payload_digest),
                    actual:actual.map(VersionStore::payload_digest)});
            }
        }
        if !conflicts.is_empty(){return Err(ObjectTxError::Conflicts(conflicts));}
        let mut edits=Vec::new();
        for (key,value) in &self.writes{
            if value.as_deref()==self.base.get(key){continue;}
            edits.push(match value{
                Some(bytes)=>Edit::Put(key.clone(),bytes.clone()),
                None=>Edit::Remove(key.clone()),
            });
        }
        Ok((current,edits))
    }
}
impl VersionStore{
    pub fn begin_object_transaction(&self,branch:&str,view:ReadViewLimits,limits:ObjectTxLimits)
        ->Result<ObjectTransaction,ObjectTxError>{
        let at=self.head(branch)?;
        let base=self.read_view(at,view).map_err(|e|match e{
            ReadViewError::Version(e)=>ObjectTxError::Version(e),
            ReadViewError::Limit(label)=>ObjectTxError::Limit(label),
        })?;
        ObjectTransaction::new(branch,base,limits)
    }
    /// Serialize only the validation and publication, not preparation.
    /// Read-only or net-no-op transactions do not create empty commits.
    pub fn commit_object_transaction(&mut self,tx:ObjectTransaction,message:impl Into<String>,cap:ObjectTxLimits)
        ->Result<ObjectTxReceipt,ObjectTxError>{
        let message=message.into();
        if message.len()>cap.max_message_bytes.min(tx.limits.max_message_bytes){
            return Err(ObjectTxError::Limit("message bytes"));
        }
        let (parent,edits)=tx.prepare(self,cap)?;
        let commit=if edits.is_empty(){parent}else{self.commit(&tx.branch,parent,edits,message)?};
        Ok(ObjectTxReceipt{base:tx.base(),parent,commit,validated_keys:tx.observed.len(),rebased:tx.base()!=parent})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::Fact,s)}
    fn begin(s:&VersionStore)->ObjectTransaction{
        s.begin_object_transaction("main",ReadViewLimits::default(),ObjectTxLimits::default()).unwrap()
    }
    #[test]
    fn disjoint_writers_rebase_without_lost_updates(){
        let mut s=VersionStore::new();let l=ObjectTxLimits::default();
        let mut a=begin(&s);let mut b=begin(&s);
        a.put(k("a"),b"one".to_vec()).unwrap();b.put(k("b"),b"two".to_vec()).unwrap();
        let first=s.commit_object_transaction(a,"a",l).unwrap();
        let second=s.commit_object_transaction(b,"b",l).unwrap();
        assert!(!first.rebased);assert!(second.rebased);assert_eq!(second.parent,first.commit);
        assert_eq!(s.get(second.commit,&k("a")).unwrap(),Some(&b"one"[..]));
        assert_eq!(s.get(second.commit,&k("b")).unwrap(),Some(&b"two"[..]));
    }
    #[test]
    fn point_reads_absence_and_blind_writes_detect_conflicts(){
        let mut s=VersionStore::new();let l=ObjectTxLimits::default();
        let mut a=begin(&s);let mut b=begin(&s);let mut c=begin(&s);
        assert_eq!(b.get(&k("x")).unwrap(),None);
        b.put(k("y"),b"derived".to_vec()).unwrap();
        c.put(k("x"),b"other".to_vec()).unwrap();
        a.put(k("x"),b"new".to_vec()).unwrap();
        s.commit_object_transaction(a,"new",l).unwrap();
        match s.commit_object_transaction(b,"stale",l).unwrap_err(){
            ObjectTxError::Conflicts(v)=>{assert_eq!(v.len(),1);assert!(v[0].read);assert!(!v[0].write);}
            _=>panic!("expected read conflict"),
        }
        match s.commit_object_transaction(c,"stale",l).unwrap_err(){
            ObjectTxError::Conflicts(v)=>{assert!(!v[0].read);assert!(v[0].write);}
            _=>panic!("expected write conflict"),
        }
        assert_eq!(s.commit_count(),2);
    }
    #[test]
    fn scans_guard_phantoms_and_read_own_writes(){
        let mut s=VersionStore::new();let l=ObjectTxLimits::default();
        let mut a=begin(&s);let mut b=begin(&s);
        a.put(k("temporary"),b"v".to_vec()).unwrap();
        assert_eq!(a.get(&k("temporary")).unwrap(),Some(&b"v"[..]));
        assert_eq!(a.keys(1).unwrap(),vec![k("temporary")]);
        a.remove(k("temporary")).unwrap();assert_eq!(a.get(&k("temporary")).unwrap(),None);
        b.put(k("phantom"),b"v".to_vec()).unwrap();
        s.commit_object_transaction(b,"phantom",l).unwrap();
        assert!(matches!(s.commit_object_transaction(a,"scan",l),Err(ObjectTxError::PredicateChanged)));
        let mut a=begin(&s);a.remove(k("missing")).unwrap();
        let r=s.commit_object_transaction(a,"noop",l).unwrap();
        assert_eq!(r.commit,r.parent);assert_eq!(s.commit_count(),2);
    }
    #[test]
    fn typed_prefix_guards_rebase_unrelated_updates_and_detect_phantoms(){
        let mut s=VersionStore::new();let l=ObjectTxLimits::default();
        let mut initial=begin(&s);
        initial.put(k("research/a"),b"one".to_vec()).unwrap();
        s.commit_object_transaction(initial,"seed",l).unwrap();
        let mut reader=begin(&s);let mut writer=begin(&s);
        assert_eq!(reader.keys_with_prefix(ObjectKind::Fact,"research/",4).unwrap(),vec![k("research/a")]);
        reader.put(k("summary"),b"result".to_vec()).unwrap();
        writer.put(k("other/a"),b"other".to_vec()).unwrap();
        s.commit_object_transaction(writer,"unrelated",l).unwrap();
        assert!(s.commit_object_transaction(reader,"summary",l).unwrap().rebased);
        let mut reader=begin(&s);let mut writer=begin(&s);
        reader.keys_with_prefix(ObjectKind::Fact,"research/",4).unwrap();
        writer.put(k("research/b"),b"new".to_vec()).unwrap();
        s.commit_object_transaction(writer,"phantom",l).unwrap();
        assert!(matches!(s.commit_object_transaction(reader,"blocked",l),Err(ObjectTxError::PrefixChanged{..})));
    }
    #[test]
    fn foreign_base_and_resource_limits_fail_without_publication(){
        let mut a=VersionStore::new();let mut b=VersionStore::new();
        a.commit("main",a.genesis(),vec![Edit::Put(k("x"),b"a".to_vec())],"a").unwrap();
        b.commit("main",b.genesis(),vec![Edit::Put(k("x"),b"b".to_vec())],"b").unwrap();
        let mut tx=begin(&a);tx.put(k("y"),b"new".to_vec()).unwrap();
        assert!(matches!(b.commit_object_transaction(tx,"foreign",ObjectTxLimits::default()),Err(ObjectTxError::ForeignSnapshot)));
        let mut tx=begin(&b);tx.put(k("y"),b"new".to_vec()).unwrap();
        assert!(matches!(b.commit_object_transaction(tx,"budget",ObjectTxLimits{max_write_bytes:1,..ObjectTxLimits::default()}),Err(ObjectTxError::Limit(_))));
        assert_eq!(b.commit_count(),2);
    }
}
