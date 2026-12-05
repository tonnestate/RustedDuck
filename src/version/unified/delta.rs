//! Immutable, bounded MVC delta chains inside unified generations.
//! HEAD authenticates the manifest checksum; each part is individually
//! content-checked. Files are hard-linked, not copied or appended in place.
use super::*;
use crate::version::persistence::{encode_paired_delta,PairedDeltaBudget};
use crate::version::transaction::Savepoint;

const MAGIC:&[u8;8]=b"RDPMVC01";
pub(super) const MAX_SEGMENTS:usize=256;
const MAX_MANIFEST:usize=16+40*(MAX_SEGMENTS+1);
const BASE:&str="knowledge.base.mvc";
const MAIN:&str="knowledge.mvc";
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub(super) struct Part{pub(super) bytes:u64,pub(super) digest:VersionDigest}
#[derive(Clone,Debug)]
pub(super) struct Layout{pub(super) base:Part,pub(super) deltas:Vec<Part>,pub(super) manifest:bool}
fn segment(i:usize)->String{format!("knowledge.delta.{i:04}")}
fn read_part(b:&[u8])->Part{
    Part{bytes:u64::from_le_bytes(b[..8].try_into().unwrap()),digest:b[8..40].try_into().unwrap()}
}
fn decode(bytes:&[u8],magic:&[u8;8])->Result<Layout>{
    if bytes.len()<56||&bytes[..8]!=magic{return Err(UnifiedError::Invalid("knowledge manifest"));}
    let n=usize::try_from(u64::from_le_bytes(bytes[8..16].try_into().unwrap()))
        .map_err(|_|UnifiedError::Limit("delta segments"))?;
    if n==0||n>MAX_SEGMENTS||bytes.len()!=16+40*(n+1){
        return Err(UnifiedError::Invalid("knowledge manifest length"));
    }
    let base=read_part(&bytes[16..56]);
    let deltas=bytes[56..].chunks_exact(40).map(read_part).collect();
    Ok(Layout{base,deltas,manifest:true})
}
impl Layout{
    fn encode(&self)->Vec<u8>{self.encode_with_magic(MAGIC)}
    pub(super) fn encode_with_magic(&self,magic:&[u8;8])->Vec<u8>{
        let mut b=magic.to_vec();b.extend_from_slice(&(self.deltas.len() as u64).to_le_bytes());
        for p in std::iter::once(&self.base).chain(&self.deltas){
            b.extend_from_slice(&p.bytes.to_le_bytes());b.extend_from_slice(&p.digest);
        }
        b
    }
    fn base_name(&self)->&'static str{if self.manifest{BASE}else{MAIN}}
    fn names(&self)->Vec<String>{
        let mut names=vec![MAIN.to_owned()];
        if self.manifest{
            names.push(BASE.to_owned());
            names.extend((0..self.deltas.len()).map(segment));
        }
        names
    }
    pub(super) fn delta_bytes(&self)->Result<u64>{
        self.deltas.iter().try_fold(0u64,|n,p|n.checked_add(p.bytes).ok_or(UnifiedError::Limit("delta bytes")))
    }
}
fn read_manifest(path:&Path)->Result<Option<Layout>>{read_manifest_with_magic(path,MAGIC)}
pub(super) fn read_manifest_with_magic(path:&Path,expected_magic:&[u8;8])->Result<Option<Layout>>{
    let mut f=File::open(path)?;
    let mut magic=[0;8];f.read_exact(&mut magic)?;
    if &magic!=expected_magic{return Ok(None);}
    let mut bytes=magic.to_vec();
    f.take((MAX_MANIFEST-8+1) as u64).read_to_end(&mut bytes)?;
    Ok(Some(decode(&bytes,expected_magic)?))
}
pub(super) fn names(dir:&Path)->Result<Vec<String>>{
    Ok(match read_manifest(&dir.join(MAIN))?{
        Some(layout)=>layout.names(),None=>vec![MAIN.to_owned()],
    })
}
pub(super) fn verify_part(dir:&Path,name:&str,p:Part,max:u64)->Result<()>{
    if hash_file(&dir.join(name),max)?!=(p.bytes,p.digest){
        return Err(UnifiedError::Invalid("knowledge part digest mismatch"));
    }
    Ok(())
}
fn inspect(dir:&Path,head:Head,l:UnifiedLimits)->Result<Layout>{
    let main=Part{bytes:head.archive_bytes,digest:head.archive_digest};
    verify_part(dir,MAIN,main,l.archive.max_file_bytes as u64)?;
    let layout=read_manifest(&dir.join(MAIN))?.unwrap_or(Layout{base:main,deltas:Vec::new(),manifest:false});
    if layout.manifest{
        if layout.deltas.len()>l.max_delta_segments||layout.delta_bytes()?>l.max_delta_bytes as u64{
            return Err(UnifiedError::Limit("knowledge delta chain"));
        }
        verify_part(dir,BASE,layout.base,l.archive.max_file_bytes as u64)?;
        for (i,p) in layout.deltas.iter().enumerate(){
            verify_part(dir,&segment(i),*p,l.max_delta_segment_bytes as u64)?;
        }
    }
    Ok(layout)
}
fn delta_error(e:DurableVersionError)->UnifiedError{
    match e{
        DurableVersionError::Limit(s)=>UnifiedError::Limit(s),
        DurableVersionError::Archive(e)=>UnifiedError::Archive(e),
        _=>UnifiedError::Invalid("physical knowledge delta"),
    }
}
pub(super) fn load(root:&Path,head:Head,l:UnifiedLimits)->Result<VersionStore>{
    let dir=directory(root,&head.revision.generation);
    let layout=inspect(&dir,head,l)?;
    let mut store=VersionStore::load_archive(dir.join(layout.base_name()),l.archive)?;
    if !layout.deltas.is_empty(){
        let mut budget=PairedDeltaBudget::new(&store,l.archive).map_err(delta_error)?;
        for (i,p) in layout.deltas.iter().enumerate(){
            let mut bytes=Vec::new();
            File::open(dir.join(segment(i)))?.take(p.bytes.saturating_add(1)).read_to_end(&mut bytes)?;
            if bytes.len() as u64!=p.bytes||sha(&bytes)!=p.digest{
                return Err(UnifiedError::Invalid("knowledge delta changed"));
            }
            budget.apply(&mut store,&bytes,l.archive,l.max_delta_segment_bytes).map_err(delta_error)?;
        }
    }
    Ok(store)
}
pub(super) fn validate(root:&Path,head:Head,l:UnifiedLimits)->Result<()>{
    inspect(&directory(root,&head.revision.generation),head,l).map(|_|())
}
pub(super) fn write_file(dir:&Path,name:&str,bytes:&[u8])->Result<Part>{
    let mut f=OpenOptions::new().write(true).create_new(true).mode(0o600).open(dir.join(name))?;
    f.write_all(bytes)?;f.sync_all()?;
    Ok(Part{bytes:bytes.len() as u64,digest:sha(bytes)})
}
fn link(old:&Path,source:&str,dir:&Path,target:&str,p:Part,stats:&mut UnifiedWriteStats)->Result<()>{
    fs::hard_link(old.join(source),dir.join(target))?;
    stats.knowledge_reused_bytes=stats.knowledge_reused_bytes.checked_add(p.bytes)
        .ok_or(UnifiedError::Limit("knowledge reused bytes"))?;
    Ok(())
}
fn full(dir:&Path,store:&VersionStore,l:UnifiedLimits,stats:&mut UnifiedWriteStats)->Result<Part>{
    let archive=store.to_structural_archive()?;
    if archive.len()>l.archive.max_file_bytes{return Err(UnifiedError::Limit("knowledge archive bytes"));}
    drop(VersionStore::from_archive(&archive,l.archive)?);
    let part=write_file(dir,MAIN,&archive)?;
    stats.knowledge_written_bytes=part.bytes;Ok(part)
}
// A changed store has an exact savepoint from the already verified prior
// generation. Admission uses the same conservative budget as the MVC WAL.
// If a delta is too large, compact to a full native archive instead.
pub(super) fn publish(root:&Path,dir:&Path,previous:Option<Head>,store:Option<&VersionStore>,
    point:Option<&Savepoint>,l:UnifiedLimits,stats:&mut UnifiedWriteStats)->Result<(u64,VersionDigest)>{
    let part=match (previous,store){
        (None,Some(store))=>full(dir,store,l,stats)?,
        (Some(old),None)=>{
            let old_dir=directory(root,&old.revision.generation);
            let layout=inspect(&old_dir,old,l)?;
            for name in layout.names(){
                let p=if name==MAIN{Part{bytes:old.archive_bytes,digest:old.archive_digest}}
                    else if name==BASE{layout.base}
                    else{let index=name.strip_prefix("knowledge.delta.").unwrap().parse::<usize>().unwrap();layout.deltas[index]};
                link(&old_dir,&name,dir,&name,p,stats)?;
            }
            Part{bytes:old.archive_bytes,digest:old.archive_digest}
        }
        (Some(old),Some(store))=>{
            let old_dir=directory(root,&old.revision.generation);
            let mut layout=inspect(&old_dir,old,l)?;
            let point=point.ok_or(UnifiedError::Invalid("missing knowledge savepoint"))?;
            let max=l.max_delta_segment_bytes.min(l.max_delta_bytes.saturating_sub(
                usize::try_from(layout.delta_bytes()?).map_err(|_|UnifiedError::Limit("delta bytes"))?));
            let manifest_size=16+40*(layout.deltas.len()+2);
            let body=if layout.deltas.len()<l.max_delta_segments.min(MAX_SEGMENTS)&&max>0&&manifest_size<=l.archive.max_file_bytes{
                match encode_paired_delta(store,point,l.archive,max){
                    Ok(bytes)=>Some(bytes),
                    Err(DurableVersionError::Limit(_))|Err(DurableVersionError::Archive(ArchiveError::Limit(_)))=>None,
                    Err(e)=>return Err(delta_error(e)),
                }
            }else{None};
            if let Some(body)=body{
                link(&old_dir,layout.base_name(),dir,BASE,layout.base,stats)?;
                for (i,p) in layout.deltas.iter().enumerate(){
                    let name=segment(i);link(&old_dir,&name,dir,&name,*p,stats)?;
                }
                let fresh=write_file(dir,&segment(layout.deltas.len()),&body)?;
                layout.deltas.push(fresh);layout.manifest=true;
                let manifest=write_file(dir,MAIN,&layout.encode())?;
                stats.knowledge_written_bytes=fresh.bytes.checked_add(manifest.bytes)
                    .ok_or(UnifiedError::Limit("knowledge written bytes"))?;
                manifest
            }else{full(dir,store,l,stats)?}
        }
        _=>return Err(UnifiedError::Invalid("missing initial knowledge archive")),
    };
    Ok((part.bytes,part.digest))
}
