//! Bounded immutable SQL journal segments under the shared HEAD.
//! Reuses the native journal replay decoder and shared manifest codec.
//! Query-derived mutations use a full checkpoint, never SELECT replay.
use super::*;
use super::delta::{Part,Layout,MAX_SEGMENTS,read_manifest_with_magic,verify_part,write_file};

const MAGIC:&[u8;8]=b"RDPSQL01";
const MAIN:&str="sql.rdb";
const BASE:&str="sql.base.rdb";
fn segment(i:usize)->String{format!("sql.delta.{i:04}")}
fn base_name(layout:&Layout)->&'static str{if layout.manifest{BASE}else{MAIN}}
fn layout_names(layout:&Layout)->Vec<String>{
    let mut names=vec![MAIN.to_owned()];
    if layout.manifest{
        names.push(BASE.to_owned());
        names.extend((0..layout.deltas.len()).map(segment));
    }
    names
}
pub(super) fn names(dir:&Path)->Result<Vec<String>>{
    Ok(match read_manifest_with_magic(&dir.join(MAIN),MAGIC)?{
        Some(l)=>layout_names(&l),None=>vec![MAIN.to_owned()],
    })
}
fn inspect(dir:&Path,head:Head,l:UnifiedLimits)->Result<Layout>{
    let main=Part{bytes:head.sql_bytes,digest:head.sql_digest};
    verify_part(dir,MAIN,main,l.max_sql_file_bytes)?;
    let layout=read_manifest_with_magic(&dir.join(MAIN),MAGIC)?
        .unwrap_or(Layout{base:main,deltas:Vec::new(),manifest:false});
    if layout.manifest{
        if layout.deltas.len()>l.max_sql_delta_segments||layout.delta_bytes()?>l.max_sql_delta_bytes as u64{
            return Err(UnifiedError::Limit("SQL delta chain"));
        }
        verify_part(dir,BASE,layout.base,l.max_sql_file_bytes)?;
        for (i,p) in layout.deltas.iter().enumerate(){
            verify_part(dir,&segment(i),*p,l.max_sql_delta_segment_bytes as u64)?;
        }
    }
    Ok(layout)
}
pub(super) fn validate(root:&Path,head:Head,l:UnifiedLimits)->Result<()>{
    inspect(&directory(root,&head.revision.generation),head,l).map(|_|())
}
fn replay(db:&mut Database,mut body:&[u8])->Result<()>{
    if body.is_empty(){return Err(UnifiedError::Invalid("empty SQL delta"));}
    while !body.is_empty(){
        if body.len()<4{return Err(UnifiedError::Invalid("SQL delta record length"));}
        let n=u32::from_le_bytes(body[..4].try_into().unwrap()) as usize;
        body=&body[4..];
        if n==0||n>body.len(){return Err(UnifiedError::Invalid("SQL delta record shape"));}
        db.replay_paired_sql(&body[..n])?;
        body=&body[n..];
    }
    Ok(())
}
pub(super) fn load(root:&Path,head:Head,l:UnifiedLimits)->Result<Database>{
    let dir=directory(root,&head.revision.generation);
    let layout=inspect(&dir,head,l)?;
    let mut db=Database::open(dir.join(base_name(&layout)),l.sql)?;
    for (i,p) in layout.deltas.iter().enumerate(){
        let mut bytes=Vec::new();
        File::open(dir.join(segment(i)))?.take(p.bytes.saturating_add(1)).read_to_end(&mut bytes)?;
        if bytes.len() as u64!=p.bytes||sha(&bytes)!=p.digest{
            return Err(UnifiedError::Invalid("SQL delta changed"));
        }
        replay(&mut db,&bytes)?;
    }
    Ok(db)
}
/// Capture one native journal body per command, bounded before copying.
/// None permanently selects the full-checkpoint fallback for this batch.
pub(super) fn capture(body:&mut Option<Vec<u8>>,record:Option<Vec<u8>>,max:usize){
    let Some(record)=record else{*body=None;return;};
    if record.is_empty(){return;}
    let Some(out)=body.as_mut()else{return;};
    if record.len()>u32::MAX as usize||
        out.len().checked_add(4).and_then(|n|n.checked_add(record.len())).map_or(true,|n|n>max){
        *body=None;return;
    }
    out.extend_from_slice(&(record.len() as u32).to_le_bytes());
    out.extend_from_slice(&record);
}
fn link(old:&Path,source:&str,dir:&Path,target:&str,p:Part,stats:&mut UnifiedWriteStats)->Result<()>{
    fs::hard_link(old.join(source),dir.join(target))?;
    stats.sql_reused_bytes=stats.sql_reused_bytes.checked_add(p.bytes)
        .ok_or(UnifiedError::Limit("SQL reused bytes"))?;
    Ok(())
}
fn full(dir:&Path,db:&Database,l:UnifiedLimits,stats:&mut UnifiedWriteStats)->Result<Part>{
    let path=dir.join(MAIN);
    db.checkpoint(&path)?;
    let (bytes,digest)=hash_file(&path,l.max_sql_file_bytes)?;
    drop(Database::open(path,l.sql)?);
    stats.sql_written_bytes=bytes;Ok(Part{bytes,digest})
}
pub(super) fn publish(root:&Path,dir:&Path,previous:Option<Head>,db:Option<&Database>,
    body:Option<&[u8]>,l:UnifiedLimits,stats:&mut UnifiedWriteStats)->Result<(u64,VersionDigest)>{
    let part=match (previous,db){
        (None,Some(db))=>full(dir,db,l,stats)?,
        (Some(old),None)=>{
            let old_dir=directory(root,&old.revision.generation);
            let layout=inspect(&old_dir,old,l)?;
            let main=Part{bytes:old.sql_bytes,digest:old.sql_digest};
            link(&old_dir,MAIN,dir,MAIN,main,stats)?;
            if layout.manifest{
                link(&old_dir,BASE,dir,BASE,layout.base,stats)?;
                for (i,p) in layout.deltas.iter().enumerate(){
                    let name=segment(i);link(&old_dir,&name,dir,&name,*p,stats)?;
                }
            }
            main
        }
        (Some(old),Some(db))=>{
            let old_dir=directory(root,&old.revision.generation);
            let mut layout=inspect(&old_dir,old,l)?;
            let remaining=(l.max_sql_delta_bytes as u64).saturating_sub(layout.delta_bytes()?);
            let max=l.max_sql_delta_segment_bytes.min(usize::try_from(remaining).unwrap_or(usize::MAX));
            let manifest_size=16+40*(layout.deltas.len()+2);
            if let Some(body)=body.filter(|b|!b.is_empty()&&b.len()<=max&&
                layout.deltas.len()<l.max_sql_delta_segments.min(MAX_SEGMENTS)&&manifest_size as u64<=l.max_sql_file_bytes){
                link(&old_dir,base_name(&layout),dir,BASE,layout.base,stats)?;
                for (i,p) in layout.deltas.iter().enumerate(){
                    let name=segment(i);link(&old_dir,&name,dir,&name,*p,stats)?;
                }
                let fresh=write_file(dir,&segment(layout.deltas.len()),body)?;
                layout.deltas.push(fresh);layout.manifest=true;
                let manifest=write_file(dir,MAIN,&layout.encode_with_magic(MAGIC))?;
                stats.sql_written_bytes=fresh.bytes.checked_add(manifest.bytes)
                    .ok_or(UnifiedError::Limit("SQL written bytes"))?;
                manifest
            }else{full(dir,db,l,stats)?}
        }
        _=>return Err(UnifiedError::Invalid("missing initial SQL checkpoint")),
    };
    Ok((part.bytes,part.digest))
}
