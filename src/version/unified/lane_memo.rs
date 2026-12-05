//! Optional derived-cache persistence. Only authoritative SQL files
//! and HEAD determine the actual database state. A memo is never replayed
//! as a mutation, and cache I/O failure cannot fail a published commit.
use super::*;
use crate::database::storage::PairedLaneMemo;

const MAGIC:&[u8;8]=b"RDLANE01";
const NAME:&str="lane.memo";
const TEMP:&str=".lane.memo.tmp";
const MAX_PAYLOAD:usize=32*1024*1024;
const HEADER:usize=48;
const TRAILER:usize=32;
const MAX_FILE:usize=HEADER+MAX_PAYLOAD+TRAILER;

fn encode(head:Head,memo:&PairedLaneMemo)->io::Result<Vec<u8>>{
    let payload=memo.encode_memo()?;
    if payload.len()>MAX_PAYLOAD{return Err(io::Error::other("lane memo payload limit"));}
    let mut bytes=Vec::with_capacity(HEADER+payload.len()+TRAILER);
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&head.sql_bytes.to_le_bytes());
    bytes.extend_from_slice(&head.sql_digest);
    bytes.extend_from_slice(&payload);
    let digest=sha(&bytes);
    bytes.extend_from_slice(&digest);Ok(bytes)
}
fn decode(head:Head,bytes:&[u8])->io::Result<PairedLaneMemo>{
    let invalid=||io::Error::new(io::ErrorKind::InvalidData,"lane memo binding or checksum");
    if bytes.len()<HEADER+4+TRAILER||bytes.len()>MAX_FILE||
        &bytes[..8]!=MAGIC||
        bytes[8..16]!=head.sql_bytes.to_le_bytes()||
        bytes[16..48]!=head.sql_digest{
        return Err(invalid());
    }
    let end=bytes.len()-TRAILER;
    if sha(&bytes[..end]).as_slice()!=&bytes[end..]{return Err(invalid());}
    PairedLaneMemo::decode_memo(&bytes[HEADER..end])
}
fn read(root:&Path,head:Head)->io::Result<PairedLaneMemo>{
    let path=root.join(NAME);
    let meta=fs::symlink_metadata(&path)?;
    if !meta.is_file()||meta.len()>MAX_FILE as u64{
        return Err(io::Error::new(io::ErrorKind::InvalidData,"lane memo file"));
    }
    let mut bytes=Vec::new();
    File::open(path)?.take((MAX_FILE+1) as u64).read_to_end(&mut bytes)?;
    if bytes.len() as u64!=meta.len(){return Err(io::Error::other("lane memo changed"));}
    decode(head,&bytes)
}
fn write(root:&Path,head:Head,memo:&PairedLaneMemo)->io::Result<()>{
    let bytes=encode(head,memo)?;
    let temp=root.join(TEMP);
    // Single owner holds owner.lock. Remove only the fixed cache staging
    // pathname, never a generation directory or an authoritative file.
    match fs::remove_file(&temp){
        Ok(())=>{},
        Err(e) if e.kind()==io::ErrorKind::NotFound=>{},
        Err(e)=>return Err(e),
    }
    let mut f=OpenOptions::new().write(true).create_new(true).mode(0o600).open(&temp)?;
    let result=(||->io::Result<()>{
        f.write_all(&bytes)?;f.sync_all()?;drop(f);
        fs::rename(&temp,root.join(NAME))?;
        File::open(root)?.sync_all()?;Ok(())
    })();
    if result.is_err(){let _=fs::remove_file(&temp);}
    result
}

/// This memo is advisory under the same trusted-private-directory model
/// as HEAD. Checksums detect corruption, not a malicious writer who can
/// replace files and recompute checksums.
#[derive(Default)]
pub(super) struct PersistentMemo{
    pub(super) memo:PairedLaneMemo,
    pub(super) persisted:bool,
}
impl PersistentMemo{
    /// Called only after the authoritative pair has been verified.
    pub(super) fn restore(root:&Path,head:Head)->Self{
        match read(root,head){
            Ok(memo)=>Self{memo,persisted:true},
            Err(_)=>Self::default(),
        }
    }
    fn persist(&mut self,root:&Path,head:Head){
        if self.memo.is_empty(){
            // An empty memo needs no durable bytes. A stale sidecar,
            // if removal fails, is either still valid or rejected by binding.
            let _=fs::remove_file(root.join(NAME));
            self.persisted=false;
        }else{
            self.persisted=write(root,head,&self.memo).is_ok();
        }
    }
    pub(super) fn replace(&mut self,root:&Path,head:Head,next:PairedLaneMemo){
        if self.persisted&&self.memo==next{return;}
        self.memo=next;
        self.persist(root,head);
    }
    pub(super) fn advance(&mut self,root:&Path,head:Head,tables:Option<&BTreeSet<String>>){
        self.memo.invalidate(tables);
        // Called only after durable HEAD publication. A crash before
        // rebinding leaves the old sidecar unusable for the new SQL state.
        self.persist(root,head);
    }
}
