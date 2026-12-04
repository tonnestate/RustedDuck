//! Portable checked witnesses for a snapshot's review fixed points.
//!
//! The certificate contains two ranks per vertex, in canonical key order.
//! A finite cycle rank proves Kahn elimination; a residual vertex must
//! have a residual predecessor. A finite blocker rank proves reachability
//! from a direct blocker; closure and strictly decreasing predecessor
//! ranks prove both directions of the least-fixed-point characterization.
//! No saved state, issue list, decoded declaration or local ID is trusted.
use super::*;
use sha2::{Digest,Sha256};

const MAGIC:&[u8;8]=b"RDRVW001";
const HEADER:usize=48;
const FOOTER:usize=32;
const NONE:u32=u32::MAX;

#[derive(Clone,Copy,Debug)]
pub struct ReviewCertificateLimits{
    pub max_bytes:usize,
    /// Sum of visited edges, with parallel declarations counted separately.
    pub max_edge_visits:usize,
}
impl Default for ReviewCertificateLimits{
    fn default()->Self{Self{max_bytes:16*1024*1024,max_edge_visits:8_000_000}}
}
#[derive(Debug)]
pub enum ReviewCertificateError{
    Impact(ImpactError),
    Invalid(&'static str),
    Limit(&'static str),
    SnapshotMismatch,
}
impl From<ImpactError> for ReviewCertificateError{
    fn from(e:ImpactError)->Self{Self::Impact(e)}
}
impl From<VersionError> for ReviewCertificateError{
    fn from(e:VersionError)->Self{Self::Impact(e.into())}
}
type Result<T>=std::result::Result<T,ReviewCertificateError>;

fn checksum(bytes:&[u8])->VersionDigest{
    let mut h=Sha256::new();h.update(b"RustedDuck/MVC/review-certificate/v1\0");h.update(bytes);
    h.finalize().into()
}
fn size(n:usize,l:ReviewCertificateLimits)->Result<usize>{
    if n>=NONE as usize{return Err(ReviewCertificateError::Limit("rank range"));}
    let n=n.checked_mul(8).and_then(|n|n.checked_add(HEADER+FOOTER))
        .ok_or(ReviewCertificateError::Limit("certificate bytes"))?;
    if n>l.max_bytes{return Err(ReviewCertificateError::Limit("certificate bytes"));}
    Ok(n)
}
fn visit(work:&mut usize,n:usize,l:ReviewCertificateLimits)->Result<()>{
    *work=work.checked_add(n).ok_or(ReviewCertificateError::Limit("certificate edge visits"))?;
    if *work>l.max_edge_visits{return Err(ReviewCertificateError::Limit("certificate edge visits"));}
    Ok(())
}
#[derive(Clone,Copy,Debug)]
struct Ranks{cycle:u32,block:u32}
impl Default for Ranks{
    fn default()->Self{Self{cycle:NONE,block:NONE}}
}
fn parse(input:&[u8],root:VersionDigest,l:ReviewCertificateLimits,max_objects:usize)
    ->Result<&[u8]>{
    if input.len()>l.max_bytes{return Err(ReviewCertificateError::Limit("certificate bytes"));}
    if input.len()<HEADER+FOOTER||&input[..8]!=MAGIC{
        return Err(ReviewCertificateError::Invalid("certificate format"));
    }
    let count=usize::try_from(u64::from_le_bytes(input[40..48].try_into().expect("count width")))
        .map_err(|_|ReviewCertificateError::Limit("certificate count"))?;
    if count>max_objects{return Err(ReviewCertificateError::Limit("certificate vertices"));}
    if size(count,l)?!=input.len(){return Err(ReviewCertificateError::Invalid("certificate length"));}
    let end=input.len()-FOOTER;
    if checksum(&input[..end]).as_slice()!=&input[end..]{
        return Err(ReviewCertificateError::Invalid("certificate checksum"));
    }
    if input[8..40]!=root{return Err(ReviewCertificateError::SnapshotMismatch);}
    Ok(&input[HEADER..end])
}
fn read_ranks(bytes:&[u8],n:usize)->Result<Ranks>{
    let cycle=u32::from_le_bytes(bytes[..4].try_into().expect("rank width"));
    let block=u32::from_le_bytes(bytes[4..].try_into().expect("rank width"));
    if [cycle,block].into_iter().any(|r|r!=NONE&&r as usize>=n){
        return Err(ReviewCertificateError::Invalid("rank out of range"));
    }
    Ok(Ranks{cycle,block})
}
fn graph_keys(index:&KnowledgeIndex,max:usize)->Result<BTreeSet<ObjectKey>>{
    let mut keys=BTreeSet::new();
    let mut add=|key:&ObjectKey|->Result<()>{
        if !keys.contains(key){
            if keys.len()>=max{return Err(ReviewCertificateError::Limit("review vertices"));}
            keys.insert(key.clone());
        }
        Ok(())
    };
    for key in index.snapshot.keys().filter(|k|!knowledge::is_metadata(k)){add(key)?;}
    for record in index.records.values(){
        add(&record.target)?;
        for input in &record.inputs{add(input)?;}
    }
    Ok(keys)
}

impl ReviewIndex{
    /// Produce a compact witness from this exact historical review.
    /// The result is a cache artifact, not proof of mathematical truth.
    /// The verifier reconstructs declarations from the receiving snapshot.
    pub fn to_certificate(&self,store:&VersionStore,l:ReviewCertificateLimits)->Result<Vec<u8>>{
        self.check_at(store,self.at())?;
        let n=self.states.len();let bytes=size(n,l)?;
        let mut ranks:BTreeMap<_,_>=self.states.keys().map(|k|(k.clone(),Ranks::default())).collect();
        let mut indegree:BTreeMap<_,usize>=self.states.keys().map(|k|(k.clone(),0)).collect();
        let mut work=0;
        for record in self.index.records.values(){
            visit(&mut work,record.inputs.len(),l)?;
            *indegree.get_mut(&record.target).ok_or(ReviewCertificateError::Invalid("index target"))?+=record.inputs.len();
        }
        let mut queue:VecDeque<_>=indegree.iter().filter(|(_,n)|**n==0).map(|(k,_)|k.clone()).collect();
        let mut ordinal=0u32;
        while let Some(key)=queue.pop_front(){
            ranks.get_mut(&key).expect("registered vertex").cycle=ordinal;ordinal+=1;
            if let Some(children)=self.index.reverse.get(&key){
                for (child,count) in children{
                    visit(&mut work,*count,l)?;
                    let degree=indegree.get_mut(child).ok_or(ReviewCertificateError::Invalid("index child"))?;
                    *degree=degree.checked_sub(*count).ok_or(ReviewCertificateError::Invalid("index indegree"))?;
                    if *degree==0{queue.push_back(child.clone());}
                }
            }
        }
        for (key,rank) in &ranks{
            if (rank.cycle==NONE)!=cycle(self.issues.get(key)){
                return Err(ReviewCertificateError::Invalid("inconsistent cycle review"));
            }
        }
        // Every direct issue is a blocking seed, as is a missing vertex.
        // FIFO discovery assigns strictly increasing distances to seeds.
        let mut queue=VecDeque::new();
        for (key,rank) in &mut ranks{
            if self.states[key]==ReviewState::Missing||!self.issues(key).is_empty(){
                rank.block=0;queue.push_back(key.clone());
            }
        }
        while let Some(key)=queue.pop_front(){
            let distance=ranks[&key].block;
            if let Some(children)=self.index.reverse.get(&key){
                for (child,count) in children{
                    visit(&mut work,*count,l)?;
                    let rank=ranks.get_mut(child).expect("registered vertex");
                    if rank.block==NONE{rank.block=distance+1;queue.push_back(child.clone());}
                }
            }
        }
        let mut out=Vec::with_capacity(bytes);
        out.extend_from_slice(MAGIC);out.extend_from_slice(&self.index.snapshot.merkle_digest());
        out.extend_from_slice(&(n as u64).to_le_bytes());
        for (key,rank) in ranks{
            if (rank.block!=NONE)!=blocked(self.states[&key]){
                return Err(ReviewCertificateError::Invalid("inconsistent blocker review"));
            }
            out.extend_from_slice(&rank.cycle.to_le_bytes());out.extend_from_slice(&rank.block.to_le_bytes());
        }
        let digest=checksum(&out);out.extend_from_slice(&digest);Ok(out)
    }
}

struct WitnessNode{
    local:Local,
    rank:Ranks,
    residual_predecessor:bool,
    blocker_predecessor:bool,
    seed:bool,
}
impl VersionStore{
    /// Verify a portable review witness without rerunning Kahn elimination
    /// or downstream invalidation. Still enumerates the actual graph,
    /// decodes its metadata, checks every relevant revision pin and
    /// verifies both fixed-point certificates. No externally supplied
    /// state or adjacency record becomes authoritative.
    pub fn review_from_certificate(&self,at:CommitId,input:&[u8],mut limits:ReviewLimits,
        cert:ReviewCertificateLimits)->Result<ReviewIndex>{
        let root=self.snapshot_digest(at)?;
        let k=limits.knowledge;
        let ranks=parse(input,root,cert,k.max_objects)?;
        limits.impact.max_objects=limits.impact.max_objects.min(k.max_objects);
        limits.impact.max_edges=limits.impact.max_edges.min(k.max_edges);
        limits.impact.max_metadata_bytes=limits.impact.max_metadata_bytes.min(k.max_metadata_bytes);
        let index=self.knowledge_index(at,limits.impact)?;
        let keys=graph_keys(&index,k.max_objects)?;
        if keys.len()!=ranks.len()/8{return Err(ReviewCertificateError::Invalid("vertex count"));}
        let n=keys.len();let snapshot=&index.snapshot;
        let mut nodes=BTreeMap::<ObjectKey,WitnessNode>::new();
        let mut seen=BTreeSet::new();let mut stats=ReviewStats::default();
        for (key,raw) in keys.into_iter().zip(ranks.chunks_exact(8)){
            let rank=read_ranks(raw,n)?;
            let d=index.records.get(&knowledge::metadata_key(0,&key));
            let r=index.records.get(&knowledge::metadata_key(1,&key));
            let mut local=direct_review(self,snapshot,&key,snapshot.contains_key(&key),d,r,
                &mut seen,&mut stats,limits)?;
            if rank.cycle==NONE{
                mark(&mut local.state);local.issues.push(ReviewIssue::CycleBlocked(key.clone()));
            }
            let seed=blocked(local.state);
            if seed!=(rank.block==0){
                return Err(ReviewCertificateError::Invalid("blocker seed"));
            }
            nodes.insert(key,WitnessNode{local,rank,residual_predecessor:false,blocker_predecessor:false,seed});
        }
        let mut work=0;
        for (from,children) in &index.reverse{
            let parent=nodes.get(from).ok_or(ReviewCertificateError::Invalid("source vertex"))?.rank;
            for (to,count) in children{
                visit(&mut work,*count,cert)?;
                let child=nodes.get_mut(to).ok_or(ReviewCertificateError::Invalid("target vertex"))?;
                if child.rank.cycle!=NONE{
                    if parent.cycle==NONE||parent.cycle>=child.rank.cycle{
                        return Err(ReviewCertificateError::Invalid("cycle elimination rank"));
                    }
                }else if parent.cycle==NONE{
                    child.residual_predecessor=true;
                }
                if parent.block!=NONE{
                    if child.rank.block==NONE{return Err(ReviewCertificateError::Invalid("blocker closure"));}
                    if parent.block<child.rank.block{child.blocker_predecessor=true;}
                }
            }
        }
        let mut states=BTreeMap::new();let mut issues=BTreeMap::new();let mut blockers=0usize;
        let mut pins_by_target=BTreeMap::new();let mut pin_counts=BTreeMap::<ContentId,usize>::new();
        for (key,mut node) in nodes{
            if node.rank.cycle==NONE&&!node.residual_predecessor{
                return Err(ReviewCertificateError::Invalid("unsupported cycle residual"));
            }
            if node.rank.block!=NONE{
                if !node.seed&&!node.blocker_predecessor{
                    return Err(ReviewCertificateError::Invalid("unsupported blocker rank"));
                }
                mark(&mut node.local.state);blockers+=1;
            }
            states.insert(key.clone(),node.local.state);
            if !node.local.issues.is_empty(){issues.insert(key.clone(),node.local.issues);}
            if !node.local.pins.is_empty(){
                for id in &node.local.pins{*pin_counts.entry(*id).or_default()+=1;}
                pins_by_target.insert(key,node.local.pins);
            }
        }
        Ok(ReviewIndex{index,states,issues,blocked:blockers,pins_by_target,pin_counts,
            logical_revision_bytes:stats.revision_bytes,limits})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn k(s:&str)->ObjectKey{ObjectKey::new(ObjectKind::State,s)}
    fn fixture()->(VersionStore,CommitId){
        let mut s=VersionStore::new();let g=s.genesis();
        let a=s.commit("main",g,["a","b","c","d","e","f","g"].into_iter().map(|n|Edit::Put(k(n),n.as_bytes().to_vec())).collect(),"base").unwrap();
        let edits=vec![
            s.derivation_edit(a,&k("a"),&[k("b")]).unwrap(),
            s.derivation_edit(a,&k("b"),&[k("a")]).unwrap(),
            s.derivation_edit(a,&k("c"),&[k("b")]).unwrap(),
            s.derivation_edit(a,&k("e"),&[k("d")]).unwrap(),
            s.refutation_edit(a,&k("d"),&k("f")).unwrap(),
            s.derivation_edit(a,&k("g"),&[]).unwrap(),
        ];
        let b=s.commit("main",a,edits,"graph").unwrap();(s,b)
    }
    fn verify(s:&VersionStore,at:CommitId,input:&[u8])->Result<ReviewIndex>{
        s.review_from_certificate(at,input,ReviewLimits::default(),ReviewCertificateLimits::default())
    }
    fn rewrite_rank(input:&[u8],index:usize,offset:usize,rank:u32)->Vec<u8>{
        let mut bytes=input.to_vec();let start=HEADER+index*8+offset;
        bytes[start..start+4].copy_from_slice(&rank.to_le_bytes());
        let end=bytes.len()-FOOTER;let h=checksum(&bytes[..end]);bytes[end..].copy_from_slice(&h);bytes
    }
    #[test]
    fn portable_certificate_restores_exact_states_issues_and_incremental_counts(){
        let (mut s,b)=fixture();let l=ReviewLimits::default();let c=ReviewCertificateLimits::default();
        let index=s.review_index(b,l).unwrap();let cert=index.to_certificate(&s,c).unwrap();
        assert_eq!(cert.len(),HEADER+7*8+FOOTER);
        let reopened=VersionStore::from_archive(&s.to_structural_archive().unwrap(),ArchiveLimits::default()).unwrap();
        let restored=verify(&reopened,b,&cert).unwrap();
        assert_eq!(restored.states(),index.states());
        assert_eq!(restored.logical_revision_bytes(),index.logical_revision_bytes());
        assert_eq!(restored.all_issues().collect::<Vec<_>>(),index.all_issues().collect::<Vec<_>>());
        let mut restored=verify(&s,b,&cert).unwrap();
        let a=s.commit("main",b,vec![Derivation::removal(&k("a")),Refutation::removal(&k("d"))],"repair").unwrap();
        restored.advance(&s,a).unwrap();
        assert_eq!(restored.states(),&s.audit_knowledge(a,l.knowledge).unwrap().states);
        assert!(restored.is_clear());
        assert!(verify(&s,a,&cert).is_err());
    }
    #[test]
    fn forged_ranks_rejected_even_with_recomputed_checksum(){
        let (s,b)=fixture();let cert=s.review_index(b,ReviewLimits::default()).unwrap()
            .to_certificate(&s,ReviewCertificateLimits::default()).unwrap();
        // a,b,c residual; d directly refuted; e blocked by d; f,g clear.
        assert!(verify(&s,b,&rewrite_rank(&cert,0,0,0)).is_err());
        assert!(verify(&s,b,&rewrite_rank(&cert,6,0,NONE)).is_err());
        assert!(verify(&s,b,&rewrite_rank(&cert,4,4,NONE)).is_err());
        assert!(verify(&s,b,&rewrite_rank(&cert,5,4,1)).is_err());
        assert!(verify(&s,b,&rewrite_rank(&cert,3,4,2)).is_err());
        let mut bad=cert.clone();bad[HEADER]^=1;assert!(verify(&s,b,&bad).is_err());
        for n in [0,1,HEADER,cert.len()-1]{assert!(verify(&s,b,&cert[..n]).is_err());}
        assert!(s.review_from_certificate(b,&cert,ReviewLimits::default(),
            ReviewCertificateLimits{max_edge_visits:0,..ReviewCertificateLimits::default()}).is_err());
    }
    #[test]
    fn certificate_is_independent_of_local_commit_and_content_ids(){
        let (source,at)=fixture();
        let l=ReviewLimits::default();let c=ReviewCertificateLimits::default();
        let cert=source.review_index(at,l).unwrap().to_certificate(&source,c).unwrap();
        let mut target=VersionStore::new();
        target.commit("main",target.genesis(),vec![Edit::Put(k("local"),b"unrelated".to_vec())],"local").unwrap();
        let r=ReplicaLimits::default();
        let bundle=source.export_replica(at,&target.replica_inventory(r).unwrap(),r).unwrap();
        let tip=bundle.tip;
        let imported=target.import_replica("remote",None,tip,bundle,r).unwrap();
        assert_ne!(at,imported);
        assert_eq!(source.snapshot_digest(at).unwrap(),target.snapshot_digest(imported).unwrap());
        let index=verify(&target,imported,&cert).unwrap();
        assert_eq!(index.states(),&source.audit_knowledge(at,l.knowledge).unwrap().states);
        assert_eq!(index.to_certificate(&target,c).unwrap(),cert);
    }

    #[test]
    fn all_three_vertex_dependency_topologies_match_full_audit(){
        // Includes self loops, multiple cyclic components, empty premises,
        // disconnected nodes and cycle descendants; stale targets vary.
        let l=ReviewLimits::default();let c=ReviewCertificateLimits::default();
        let keys=[k("a"),k("b"),k("c")];
        for mask in 0..512usize{
            let mut s=VersionStore::new();
            let a=s.commit("main",s.genesis(),keys.iter().map(|key|Edit::Put(key.clone(),key.name.as_bytes().to_vec())).collect(),"base").unwrap();
            let mut edits=Vec::new();
            for v in 0..3{
                let target=if mask&(1<<(v*3+v))!=0{
                    Revision::from_payload(keys[v].clone(),b"older").unwrap()
                }else{s.revision(a,&keys[v]).unwrap()};
                let premises=(0..3).filter(|u|mask&(1<<(u*3+v))!=0)
                    .map(|u|s.revision(a,&keys[u]).unwrap()).collect();
                edits.push(Derivation{target,premises}.into_edit().unwrap());
            }
            if mask&1!=0{edits.push(s.refutation_edit(a,&keys[1],&keys[2]).unwrap());}
            let b=s.commit("main",a,edits,"graph").unwrap();
            let expected=s.audit_knowledge(b,l.knowledge).unwrap();
            let original=s.review_index(b,l).unwrap();
            let cert=original.to_certificate(&s,c).unwrap();
            let restored=verify(&s,b,&cert).unwrap();
            assert_eq!(restored.states(),&expected.states,"topology {mask}");
            assert_eq!(restored.all_issues().collect::<Vec<_>>(),original.all_issues().collect::<Vec<_>>(),"topology {mask}");
        }
    }

    #[test]
    fn empty_snapshot_and_global_admission_limits(){
        let (s,b)=fixture();let c=ReviewCertificateLimits::default();let l=ReviewLimits::default();
        let g=s.genesis();
        let cert=s.review_index(g,l).unwrap().to_certificate(&s,c).unwrap();
        assert!(verify(&s,g,&cert).unwrap().is_clear());
        let cert=s.review_index(b,l).unwrap().to_certificate(&s,c).unwrap();
        let tight=ReviewLimits{knowledge:KnowledgeLimits{max_hashed_payload_bytes:1,..l.knowledge},..l};
        assert!(s.review_from_certificate(b,&cert,tight,c).is_err());
        assert!(s.review_from_certificate(b,&cert,l,ReviewCertificateLimits{max_bytes:80,..c}).is_err());
    }
}
