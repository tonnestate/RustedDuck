//! Append-only compressed data pages and atomic catalog manifests.
//! Published pages are immutable. An old manifest never references an
//! interrupted append; WAL replay reconstructs the uncommitted delta.
use super::*;

const STORE_MAGIC:&[u8;8]=b"RDPAGE01";
const HEADER:u64=32;
const MAX_STORE:u64=256*1024*1024;

pub(super) fn page_path(path:&Path)->PathBuf {
    let mut name=path.as_os_str().to_os_string();name.push(".pages");PathBuf::from(name)
}
fn store_header(id:[u8;16])->[u8;32] {
    let mut h=[0;32];h[..8].copy_from_slice(STORE_MAGIC);
    h[8..24].copy_from_slice(&id);
    let digest=hash(OFFSET,&h[..24]);h[24..].copy_from_slice(&digest.to_le_bytes());h
}
fn validate_store(file:&mut File,id:[u8;16])->io::Result<u64>{
    let metadata=file.metadata()?;
    if !metadata.is_file() || metadata.len()<HEADER || metadata.len()>MAX_STORE {
        return Err(invalid("invalid page store size"));
    }
    file.seek(SeekFrom::Start(0))?;
    let mut h=[0;32];file.read_exact(&mut h)?;
    if h!=store_header(id){return Err(invalid("page store identity mismatch"));}
    Ok(metadata.len())
}

/// A checksummed manifest contains only schemas, row counts, exact
/// column ranges and independent page descriptors. Payload checksums
/// are verified by DiskBlocks on access, not by scanning every page
/// during open. Exclusive ownership and immutable committed bytes
/// remain requirements.
pub(super) fn read(path:&Path,file:File,limits:Limits)
    ->Result<(Database,SnapshotMeta,u64),DatabaseError>
{
    let size=file.metadata()?.len();
    let mut d=Decoder::new(BufReader::new(file),size)?;
    let mut magic=[0;8];d.get(&mut magic)?;
    if &magic!=PAGED_MAGIC{return Err(invalid("not a page manifest").into());}
    let mut id=[0;16];d.get(&mut id)?;
    let meta=SnapshotMeta{id,sequence:d.u64()?};
    let committed=d.u64()?;
    let mut store=File::open(page_path(path))?;
    let length=validate_store(&mut store,id)?;
    if committed<HEADER || committed>length {
        return Err(invalid("page store shorter than committed extent").into());
    }
    let store=Arc::new(Mutex::new(store));
    let tables=d.count(limits.max_tables)?;
    let mut catalog=BTreeMap::new();
    let mut remaining=MAX_CELLS;
    let mut extents=Vec::<(u64,u64)>::new();
    for _ in 0..tables {
        let name=d.name()?;
        if catalog.contains_key(&name){return Err(invalid("duplicate table").into());}
        let width=d.count(256)?;
        if width==0{return Err(invalid("empty schema").into());}
        let mut names=Vec::with_capacity(width);
        let mut unique=BTreeSet::new();
        for _ in 0..width {
            let c=d.name()?;
            if !unique.insert(c.clone()){return Err(invalid("duplicate column").into());}
            names.push(c);
        }
        let rows=d.count(limits.max_table_rows)?;
        charge_cells(&mut remaining,rows,width)?;
        let mut ranges=Vec::with_capacity(width);
        for _ in 0..width {
            let r=match d.u8()? {
                0=>None,
                1=>{
                    let lo=d.i64()?;let hi=d.i64()?;
                    if lo>hi || rows==0{return Err(invalid("invalid column range").into());}
                    Some((lo,hi))
                }
                _=>return Err(invalid("invalid range tag").into()),
            };
            ranges.push(r);
        }
        let count=d.count(rows)?;
        let mut pages=Vec::new();let mut observed=0usize;
        for _ in 0..count {
            let offset=d.u64()?;let length=d.u64()?;let hash_after=d.u64()?;
            let n=d.count(BLOCK_ROWS.min(rows-observed))?;
            let end=offset.checked_add(length).ok_or_else(||invalid("page extent overflow"))?;
            if n==0 || offset<HEADER || length<8+width as u64 || end>committed {
                return Err(invalid("invalid page extent").into());
            }
            observed+=n;extents.push((offset,end));
            pages.push(Page{offset,length,hash_before:OFFSET,hash_after,rows:n});
        }
        if observed!=rows{return Err(invalid("manifest row count mismatch").into());}
        let table=Table::from_disk(width,DiskBlocks(Arc::new(Directory{
            file:store.clone(),pages,ranges,rows,store:Some(id),
        })));
        catalog.insert(name,Entry{names,table,rows});
    }
    d.finish()?;
    extents.sort_unstable();
    if extents.windows(2).any(|p|p[0].1>p[1].0) {
        return Err(invalid("overlapping live page extents").into());
    }
    Ok((Database{catalog,limits},meta,committed))
}

fn append_page(file:&mut File,end:&mut u64,block:&PredicateBlock,width:usize)
    ->Result<Page,DatabaseError>
{
    let n=block.row_count();
    if n==0 || n>BLOCK_ROWS || block.column_count()!=width {
        return Err(invalid("invalid block shape").into());
    }
    let mut bytes=Vec::new();
    let digest;
    {
        let mut e=Encoder::new(&mut bytes);
        e.count(n)?;
        for i in 0..width {write_column(&mut e,block.column(i).expect("bound column"))?;}
        digest=e.hash;
        // The digest is stored in the manifest, not in the page payload.
    }
    let length=bytes.len() as u64;
    let next=end.checked_add(length).ok_or_else(||invalid("page extent overflow"))?;
    if next>MAX_STORE{return Err(invalid("page store full; compaction required").into());}
    file.write_all(&bytes)?;
    let page=Page{offset:*end,length,hash_before:OFFSET,hash_after:digest,rows:n};
    *end=next;Ok(page)
}

struct TableMeta<'a>{
    name:&'a str,entry:&'a Entry,pages:Vec<Page>,
}
/// Migrate V2 on the first checkpoint; later checkpoints append only
/// resident blocks. Existing referenced extents are reused verbatim.
/// A failed checkpoint must be followed by recovery, not another write
/// through a potentially stale session.
pub(in crate::database) fn checkpoint(db:&Database,path:&Path,meta:SnapshotMeta)
    ->Result<(),DatabaseError>
{
    let mut current=File::open(path)?;
    let mut magic=[0;8];current.read_exact(&mut magic)?;
    current.seek(SeekFrom::Start(0))?;
    let pages_path=page_path(path);
    let committed=if &magic==PAGED_MAGIC {
        let (_,previous,end)=read(path,current,db.limits)?;
        if previous.id!=meta.id || previous.sequence>meta.sequence {
            return Err(invalid("checkpoint identity or sequence mismatch").into());
        }
        end
    }else if &magic==JOURNALED_MAGIC {
        // No V2 manifest references the page store. A matching existing
        // file may be an abandoned first migration; a foreign one is
        // never overwritten.
        if pages_path.try_exists()? {
            let mut f=File::open(&pages_path)?;
            validate_store(&mut f,meta.id)?;
        } else {
            atomic_write(&pages_path,|mut f|{f.write_all(&store_header(meta.id))?;Ok(())})?;
        }
        HEADER
    }else{return Err(invalid("unsupported durable checkpoint base").into());};
    let mut store=OpenOptions::new().read(true).write(true).open(&pages_path)?;
    let length=validate_store(&mut store,meta.id)?;
    if length<committed{return Err(invalid("truncated committed page store").into());}
    // Discard only the uncommitted suffix. Never overwrite an extent
    // referenced by the currently published manifest.
    if length>committed{store.set_len(committed)?;}
    store.seek(SeekFrom::Start(committed))?;
    let mut end=committed;
    let mut tables=Vec::with_capacity(db.catalog.len());
    let mut remaining=MAX_CELLS;
    for (name,entry) in &db.catalog {
        let width=entry.names.len();
        charge_cells(&mut remaining,entry.rows,width)?;
        let mut pages=Vec::new();
        if let Some(base)=entry.table.disk_blocks() {
            if base.0.store==Some(meta.id) {
                for &page in &base.0.pages {
                    if page.hash_before!=OFFSET || page.offset<HEADER ||
                        page.offset.checked_add(page.length).map_or(true,|n|n>committed)
                    {return Err(invalid("stale page reference").into());}
                    pages.push(page);
                }
            }
        }
        // On V2 migration no old page reference is reusable. Read each
        // legacy block once, then use its exact compressed encoding.
        for i in pages.len()..entry.table.block_count() {
            let block=entry.table.block_at(i)?;
            pages.push(append_page(&mut store,&mut end,&block,width)?);
        }
        let observed=pages.iter().try_fold(0usize,|n,p|n.checked_add(p.rows))
            .ok_or_else(||invalid("row count overflow"))?;
        if observed!=entry.rows{return Err(invalid("checkpoint row count mismatch").into());}
        tables.push(TableMeta{name,entry,pages});
    }
    // Data first, metadata second, WAL rotation last (by caller).
    store.sync_all()?;
    atomic_write(path,|file|{
        let mut e=Encoder::new(BufWriter::new(file));
        e.put(PAGED_MAGIC)?;e.put(&meta.id)?;e.u64(meta.sequence)?;e.u64(end)?;
        e.count(tables.len())?;
        for t in &tables {
            e.name(t.name)?;e.count(t.entry.names.len())?;
            for c in &t.entry.names{e.name(c)?;}
            e.count(t.entry.rows)?;
            for i in 0..t.entry.names.len() {
                if let Some((lo,hi))=t.entry.table.column_range(i){
                    e.u8(1)?;e.i64(lo)?;e.i64(hi)?;
                }else{e.u8(0)?;}
            }
            e.count(t.pages.len())?;
            for page in &t.pages {
                e.u64(page.offset)?;e.u64(page.length)?;e.u64(page.hash_after)?;e.count(page.rows)?;
            }
        }
        e.finish()?;Ok(())
    })
}
