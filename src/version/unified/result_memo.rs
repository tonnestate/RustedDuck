//! Best-effort persistent native partial results. The authoritative pair
//! is always verified independently. Every reused partial is additionally
//! checked against the current query, schema and position-bound block pin.
use super::*;
use crate::database::knowledge_view::PairedResultMemo;

// Bump the format epoch whenever eligible query or fingerprint semantics
// change incompatibly. Do not silently restore a different executor epoch.
const MAGIC:&[u8;8]=b"RDRES002";
const NAME:&str="result.memo";
const TEMP:&str=".result.memo.tmp";
const MAX_PAYLOAD:usize=16*1024*1024;
const HEADER:usize=88;
const TRAILER:usize=32;
const MAX_FILE:usize=HEADER+MAX_PAYLOAD+TRAILER;
type Binding=(u64,VersionDigest);
fn binding(head:Head)->Binding{(head.sql_bytes,head.sql_digest)}
fn header(head:Head,l:Limits)->[u8;HEADER]{
    let mut bytes=[0u8;HEADER];
    bytes[..8].copy_from_slice(MAGIC);
    bytes[8..16].copy_from_slice(&head.sql_bytes.to_le_bytes());
    bytes[16..48].copy_from_slice(&head.sql_digest);
    for (i,n) in [l.max_result_rows,l.max_groups,l.max_factor_rows,l.max_table_rows,l.max_tables].into_iter().enumerate(){
        bytes[48+8*i..56+8*i].copy_from_slice(&(n as u64).to_le_bytes());
    }
    bytes
}
fn decode(head:Head,l:Limits,bytes:&[u8])->io::Result<PairedResultMemo>{
    let invalid=||io::Error::new(io::ErrorKind::InvalidData,"result memo checksum or binding");
    if bytes.len()<HEADER+4+TRAILER||bytes.len()>MAX_FILE||
        bytes[..HEADER]!=header(head,l){return Err(invalid());}
    let end=bytes.len()-TRAILER;
    if sha(&bytes[..end]).as_slice()!=&bytes[end..]{return Err(invalid());}
    PairedResultMemo::decode_memo(&bytes[HEADER..end])
}
fn read(root:&Path,head:Head,l:Limits)->io::Result<PairedResultMemo>{
    let path=root.join(NAME);let meta=fs::symlink_metadata(&path)?;
    if !meta.is_file()||meta.len()>MAX_FILE as u64{
        return Err(io::Error::new(io::ErrorKind::InvalidData,"result memo file"));
    }
    let mut bytes=Vec::new();
    File::open(path)?.take((MAX_FILE+1) as u64).read_to_end(&mut bytes)?;
    if bytes.len() as u64!=meta.len(){return Err(io::Error::other("result memo changed"));}
    decode(head,l,&bytes)
}
fn write(root:&Path,head:Head,l:Limits,memo:&PairedResultMemo)->io::Result<()>{
    let payload=memo.encode_memo()?;
    if payload.len()>MAX_PAYLOAD{return Err(io::Error::other("result memo size"));}
    let prefix=header(head,l);
    let mut hash=Sha256::new();hash.update(prefix);hash.update(&payload);
    let digest=hash.finalize();
    let temp=root.join(TEMP);
    match fs::remove_file(&temp){
        Ok(())=>{},
        Err(e) if e.kind()==io::ErrorKind::NotFound=>{},
        Err(e)=>return Err(e),
    }
    let mut file=OpenOptions::new().write(true).create_new(true).mode(0o600).open(&temp)?;
    let result=(||->io::Result<()>{
        file.write_all(&prefix)?;file.write_all(&payload)?;file.write_all(&digest)?;
        file.sync_all()?;drop(file);fs::rename(&temp,root.join(NAME))?;
        File::open(root)?.sync_all()?;Ok(())
    })();
    if result.is_err(){let _=fs::remove_file(&temp);}
    result
}
#[derive(Default)]
pub(super) struct PersistentResults{
    pub(super) memo:PairedResultMemo,
    bound:Option<Binding>,
}
impl PersistentResults{
    pub(super) fn restore(root:&Path,head:Head,l:Limits)->Self{
        match read(root,head,l){
            Ok(memo) if !memo.is_empty()=>Self{memo,bound:Some(binding(head))},
            _=>Self::default(),
        }
    }
    pub(super) fn persisted(&self,head:Head)->bool{
        !self.memo.is_empty()&&self.bound==Some(binding(head))
    }
    /// Explicit purge of the derived cache. Do not treat an advisory
    /// write failure as proof that an old file was removed.
    pub(super) fn clear(&mut self,root:&Path)->io::Result<()>{
        for name in [NAME,TEMP]{
            match fs::remove_file(root.join(name)){
                Ok(())=>{},
                Err(e) if e.kind()==io::ErrorKind::NotFound=>{},
                Err(e)=>return Err(e),
            }
        }
        *self=Self::default();
        File::open(root)?.sync_all()
    }
    pub(super) fn replace(&mut self,root:&Path,head:Head,l:Limits,next:PairedResultMemo){
        if self.persisted(head)&&self.memo.same_entries(&next){return;}
        self.memo=next;
        if self.memo.is_empty(){
            // No empty sidecar write, and no removal of a directory or
            // unrelated authoritative generation.
            let _=fs::remove_file(root.join(NAME));self.bound=None;
        }else{
            self.bound=if write(root,head,l,&self.memo).is_ok(){Some(binding(head))}else{None};
        }
    }
}
