//! Append-only compressed data pages and atomic catalog manifests.
//! Published pages are immutable. An old manifest never references an
//! interrupted append; WAL replay reconstructs the uncommitted delta.
use super::*;

const STORE_MAGIC:&[u8;8]=b"RDPAGE01";
const HEADER:u64=32;
const MAX_STORE:u64=256*1024*1024;

// Slot numbers alternate and may be reused while a transaction still
// pins an older inode. Reusing an extent requires exact file identity.
#[cfg(unix)]
fn same_inode(pinned:&Arc<Mutex<File>>,current:&File)->io::Result<bool>{
    use std::os::unix::fs::MetadataExt;
    let a=pinned.lock().map_err(|_|invalid("snapshot file lock poisoned"))?.metadata()?;
    let b=current.metadata()?;
    Ok(a.dev()==b.dev()&&a.ino()==b.ino())
}
#[cfg(not(unix))]
fn same_inode(_pinned:&Arc<Mutex<File>>,_current:&File)->io::Result<bool>{Ok(false)}

#[derive(Debug)]
struct PageStoreLimit;
impl std::fmt::Display for PageStoreLimit{
    fn fmt(&self,f:&mut std::fmt::Formatter<'_>)->std::fmt::Result{
        f.write_str("page store full; compaction required")
    }
}
impl std::error::Error for PageStoreLimit{}
pub(in crate::database) fn page_store_full(err:&DatabaseError)->bool{
    matches!(err,DatabaseError::Io(e) if e.get_ref().is_some_and(|inner|inner.is::<PageStoreLimit>()))
}

fn page_path(path:&Path,slot:u8)->PathBuf {
    let mut name=path.as_os_str().to_os_string();
    name.push(if slot==0 {".pages"}else{".pages.alt"});
    PathBuf::from(name)
}
fn sync_parent(path:&Path)->io::Result<()> {
    let parent=path.parent().filter(|p|!p.as_os_str().is_empty()).unwrap_or_else(||Path::new("."));
    File::open(parent)?.sync_all()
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
    ->Result<(Database,SnapshotMeta,u64,u8),DatabaseError>
{
    read_manifest(path,file,limits,true)
}

// A checkpoint inspecting the previous manifest does not use its
// derived index access paths. Parse and checksum the trailer, but do
// not re-admit its supports just to obtain the old extent and slot.
fn read_manifest(path:&Path,file:File,limits:Limits,admit_indexes:bool)
    ->Result<(Database,SnapshotMeta,u64,u8),DatabaseError>
{
    let size=file.metadata()?.len();
    let mut d=Decoder::new(BufReader::new(file),size)?;
    let mut magic=[0;8];d.get(&mut magic)?;
    let physical_indexes=&magic==PHYSICAL_INDEX_MANIFEST;
    let scoped=&magic==SCHEMA_MANIFEST||physical_indexes;
    if scoped{magic=*TYPE_MANIFEST;}
    if &magic!=PAGED_MAGIC && &magic!=GENERATION_MAGIC && &magic!=INDEXED_MAGIC && &magic!=CORRELATED_MAGIC && &magic!=ADAPTIVE_MAGIC && &magic!=RESIDUAL_MAGIC && &magic!=TYPED_MAGIC && &magic!=DEFAULT_MANIFEST && &magic!=CONSTRAINT_MANIFEST && &magic!=CHECK_MANIFEST && &magic!=KEY_MANIFEST && &magic!=FK_MANIFEST && &magic!=TYPE_MANIFEST{
        return Err(invalid("not a page manifest").into());
    }
    let mut id=[0;16];d.get(&mut id)?;
    let meta=SnapshotMeta{id,sequence:d.u64()?};
    let committed=d.u64()?;
    let slot=if &magic==GENERATION_MAGIC || &magic==INDEXED_MAGIC || &magic==CORRELATED_MAGIC || &magic==ADAPTIVE_MAGIC || &magic==RESIDUAL_MAGIC || &magic==TYPED_MAGIC || &magic==DEFAULT_MANIFEST || &magic==CONSTRAINT_MANIFEST || &magic==CHECK_MANIFEST || &magic==KEY_MANIFEST || &magic==FK_MANIFEST || &magic==TYPE_MANIFEST {d.u8()?}else{0};
    if slot>1{return Err(invalid("invalid page store slot").into());}
    let mut store=File::open(page_path(path,slot))?;
    let length=validate_store(&mut store,id)?;
    if committed<HEADER || committed>length {
        return Err(invalid("page store shorter than committed extent").into());
    }
    let store=Arc::new(Mutex::new(store));
    let type_aliases=if &magic==TYPE_MANIFEST{read_type_aliases(&mut d)?}else{BTreeMap::new()};
    let schemas=if scoped{read_schemas(&mut d)?}else{BTreeSet::new()};
    let tables=d.count(limits.max_tables)?;
    let mut catalog=BTreeMap::new();
    let mut remaining=MAX_CELLS;
    let mut extents=Vec::<(u64,u64)>::new();
    for _ in 0..tables {
        let name=d.object_name()?;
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
        let types=read_types(&mut d,width,&magic==TYPED_MAGIC||&magic==DEFAULT_MANIFEST||&magic==CONSTRAINT_MANIFEST||&magic==CHECK_MANIFEST||&magic==KEY_MANIFEST||&magic==FK_MANIFEST || &magic==TYPE_MANIFEST)?;
        let dictionary=read_dictionary(&mut d,&types)?;
        let has_foreign=&magic==FK_MANIFEST || &magic==TYPE_MANIFEST;
        let has_keys=has_foreign||&magic==KEY_MANIFEST;
        let has_checks=has_keys||&magic==CHECK_MANIFEST;
        let has_constraints=has_checks||&magic==CONSTRAINT_MANIFEST;
        let defaults=read_defaults(&mut d,&types,&dictionary,&magic==DEFAULT_MANIFEST||has_constraints)?;
        let not_null=read_not_null(&mut d,types.len(),has_constraints)?;
        let checks=read_checks(&mut d,has_checks)?;
        let keys=read_keys(&mut d,&not_null,has_keys)?;
        let foreign=read_foreign(&mut d,has_foreign)?;
        let programs=super::super::compile_checks(&checks,&names,&types,&dictionary,None)?;
        let lane_types=crate::wide::lane_types(&types);let width=lane_types.len();
        if width>256{return Err(invalid("physical schema width limit").into());}
        let rows=d.count(limits.max_table_rows)?;
        charge_cells(&mut remaining,rows,width)?;
        let mut ranges=Vec::with_capacity(width);
        for t in &lane_types {
            let r=match d.u8()? {
                0=>None,
                1=>{
                    let lo=d.i64()?;let hi=d.i64()?;
                    if lo>hi || rows==0{return Err(invalid("invalid column range").into());}
                    Some((lo,hi))
                }
                _=>return Err(invalid("invalid range tag").into()),
            };
            if !crate::text::valid_range(*t,r,dictionary.count_for(*t)){return Err(invalid("catalog range outside logical type").into());}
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
            let summary=if &magic==INDEXED_MAGIC || &magic==CORRELATED_MAGIC || &magic==ADAPTIVE_MAGIC || &magic==RESIDUAL_MAGIC || &magic==TYPED_MAGIC || &magic==DEFAULT_MANIFEST || &magic==CONSTRAINT_MANIFEST || &magic==CHECK_MANIFEST || &magic==KEY_MANIFEST || &magic==FK_MANIFEST || &magic==TYPE_MANIFEST{
                read_summary(&mut d,width,n,&magic==CORRELATED_MAGIC || &magic==ADAPTIVE_MAGIC || &magic==RESIDUAL_MAGIC || &magic==TYPED_MAGIC || &magic==DEFAULT_MANIFEST || &magic==CONSTRAINT_MANIFEST || &magic==CHECK_MANIFEST || &magic==KEY_MANIFEST || &magic==FK_MANIFEST || &magic==TYPE_MANIFEST)?
            }else{None};
            pages.push(Page{offset,length,hash_before:OFFSET,hash_after,rows:n,summary});
        }
        if observed!=rows{return Err(invalid("manifest row count mismatch").into());}
        let table=Table::from_disk(width,DiskBlocks(Arc::new(Directory{
            file:store.clone(),pages,ranges,rows,store:Some((id,slot)),types:Arc::from(types.clone()),text_count:dictionary.len(),dictionary:dictionary.clone(),
        })));
        // Validate constrained pages against their actual decoded
        // masks, including pages without a summary, before admission.
        // One decoded pass for both kinds of constraint. Do not
        // trust a summary from a not-yet-admitted disk payload.
        let required=super::super::required_lanes(&types,&not_null);
        if !required.is_empty()||!programs.is_empty(){
            for id in 0..table.block_count(){
                let crate::query::BlockRef::Owned(mut block)=table.block_at(id)?else{
                    return Err(invalid("expected owned decoded manifest block").into());
                };
                if required.iter().any(|&i|!block.column(i).is_some_and(super::super::all_valid)){
                    return Err(invalid("manifest NOT NULL violation").into());
                }
                super::super::validate_check_block(&programs,&mut block)?;
            }
        }
        super::super::validate_keys(&table,&[],&types,&keys,None)?;
        catalog.insert(name,Entry{names,types,table,rows,dictionary,defaults,not_null,checks,keys,foreign});
    }
    let physical=if physical_indexes{read_physical_indexes(&mut d,&catalog)?}else{Vec::new()};
    d.finish()?;
    if admit_indexes{
        for (name,records) in physical{
            catalog.get(&name).ok_or_else(||invalid("unknown physical index table"))?
                .table.install_index_supports(records)?;
        }
    }
    extents.sort_unstable();
    if extents.windows(2).any(|p|p[0].1>p[1].0) {
        return Err(invalid("overlapping live page extents").into());
    }
    validate_object_schemas(&catalog,&type_aliases,&schemas)?;
    super::super::foreign::validate_catalog(&catalog)?;
    Ok((Database{catalog,type_aliases,schemas,limits,transaction:None,random_state:crate::database::RandomState::default(),main_scope_active:false},meta,committed,slot))
}

// The physical index trailer has its own global admission budget;
// reject amplified counts before allocation. Each key must be a
// declared index prefix in the very same catalog generation.
fn read_physical_indexes<R:Read>(d:&mut Decoder<R>,catalog:&BTreeMap<String,Entry>)
    ->Result<Vec<(String,Vec<crate::query::PersistedIndex>)>,DatabaseError>{
    let n=d.count(catalog.len())?;let mut tables=Vec::with_capacity(n);
    let mut budget=crate::query::MAX_PERSISTED_INDEX_BYTES;let mut seen=BTreeSet::new();
    for _ in 0..n{
        let name=d.object_name()?;
        if !seen.insert(name.clone()){return Err(invalid("duplicate physical index table").into());}
        let entry=catalog.get(&name).ok_or_else(||invalid("unknown physical index table"))?;
        let count=d.count(2)?;
        if count==0{return Err(invalid("empty physical index table").into());}
        budget=budget.checked_sub(16usize.saturating_add(name.len())).ok_or_else(||invalid("physical index byte budget"))?;
        let mut records=Vec::with_capacity(count);
        for _ in 0..count{
            let width=d.count(4)?;
            if width==0{return Err(invalid("empty physical index key").into());}
            let lanes=(0..width).map(|_|d.count(entry.table.column_count().saturating_sub(1))).collect::<io::Result<Vec<_>>>()?;
            if !entry.keys.iter().any(|key|key.expressions.is_none()&&super::super::key_lanes(&entry.types,key).starts_with(&lanes)){
                return Err(invalid("physical index key not declared").into());
            }
            let blocks=d.count(entry.table.block_count())?;
            if blocks!=entry.table.block_count(){return Err(invalid("physical index block count").into());}
            budget=budget.checked_sub(16usize.saturating_add(width*8).saturating_add(blocks.saturating_mul(8)))
                .ok_or_else(||invalid("physical index byte budget"))?;
            let mut supports=Vec::with_capacity(blocks);
            for id in 0..blocks{
                let rows=entry.table.disk_blocks().and_then(|disk|disk.page_rows(id))
                    .ok_or_else(||invalid("missing physical index page"))?;
                let count=d.count(rows)?;
                let bytes=count.checked_mul(width).and_then(|n|n.checked_mul(8)).ok_or_else(||invalid("physical index size overflow"))?;
                budget=budget.checked_sub(bytes).ok_or_else(||invalid("physical index byte budget"))?;
                if bytes as u64>d.remaining{return Err(invalid("truncated physical index").into());}
                let tuples=(0..count).map(|_|(0..width).map(|_|d.i64()).collect::<io::Result<Vec<_>>>())
                    .collect::<io::Result<Vec<_>>>()?;
                supports.push(Arc::from(tuples));
            }
            records.push(crate::query::PersistedIndex{lanes,supports});
        }
        tables.push((name,records));
    }
    Ok(tables)
}

fn write_physical_indexes<W:Write>(e:&mut Encoder<W>,tables:&[TableMeta<'_>])->Result<(),DatabaseError>{
    // Write after all ordinary table metadata, so optional support can
    // never consume bytes needed by the primary durable manifest.
    let available=(MAX_BYTES-8).saturating_sub(e.bytes).saturating_sub(8);
    let mut budget=crate::query::MAX_PERSISTED_INDEX_BYTES.min(available as usize);
    let mut indexed=Vec::new();
    for table in tables{
        let overhead=16usize.saturating_add(table.name.len());
        if overhead>budget{continue;}
        let keys=table.entry.keys.iter().filter(|key|key.index_name.is_some()&&key.expressions.is_none())
            .map(|key|super::super::key_lanes(&table.entry.types,key)).collect::<Vec<_>>();
        if keys.is_empty(){continue;}
        let mut remaining=budget-overhead;
        let records=table.entry.table.export_index_supports(&keys,&mut remaining)?;
        if !records.is_empty(){budget=remaining;indexed.push((table.name,records));}
    }
    e.count(indexed.len())?;
    for (name,records) in indexed{
        e.object_name(name)?;e.count(records.len())?;
        for record in records{
            e.count(record.lanes.len())?;
            for lane in record.lanes{e.count(lane)?;}
            e.count(record.supports.len())?;
            for tuples in record.supports{
                e.count(tuples.len())?;
                for tuple in tuples.iter(){for &value in tuple{e.i64(value)?;}}
            }
        }
    }
    Ok(())
}

fn read_summary<R:Read>(d:&mut Decoder<R>,width:usize,rows:usize,oriented:bool)
    ->io::Result<Option<Arc<[ColumnSummary]>>>
{
    match d.u8()? {
        0=>Ok(None),
        1 if rows>=16=>{
            let mut out=Vec::with_capacity(width);
            for _ in 0..width {
                let tag=d.u8()?;
                let summary=match tag {
                    0=>ColumnSummary{range:None,has_null:true,stride:None,descending:None},
                    1..=5=>{
                        if tag>3 && !oriented{return Err(invalid("unexpected oriented summary").into());}
                        let lo=d.i64()?;let hi=d.i64()?;
                        if lo>hi{return Err(invalid("invalid page index interval"));}
                        let stride=if tag>=3{
                            let s=d.u64()?;
                            if s==0 || s>(1u64<<63) || (tag==4 && s>i64::MAX as u64) ||
                                lo as i128+(s as i128)*(rows as i128-1)!=hi as i128 {
                                return Err(invalid("invalid affine page index"));
                            }
                            Some(s)
                        }else{None};
                        ColumnSummary{range:Some((lo,hi)),has_null:tag==2,stride,
                            descending:match tag{4=>Some(false),5=>Some(true),_=>None}}
                    }
                    _=>return Err(invalid("invalid page index tag")),
                };
                out.push(summary);
            }
            Ok(Some(out.into()))
        }
        _=>Err(invalid("invalid page summary flag")),
    }
}
fn write_summary<W:Write>(e:&mut Encoder<W>,summary:Option<&[ColumnSummary]>)->io::Result<()>{
    let Some(summary)=summary else{return e.u8(0);};
    e.u8(1)?;
    for s in summary {
        if let Some((lo,hi))=s.range{
            e.u8(if s.stride.is_some(){
                match s.descending{Some(false)=>4,Some(true)=>5,None=>3}
            }else if s.has_null{2}else{1})?;
            e.i64(lo)?;e.i64(hi)?;
            if let Some(stride)=s.stride{e.u64(stride)?;}
        }else{e.u8(0)?;}
    }
    Ok(())
}

fn append_page(file:&mut impl Write,end:&mut u64,block:&PredicateBlock,width:usize)
    ->Result<Page,DatabaseError>
{
    let n=block.row_count();
    if n==0 || n>BLOCK_ROWS || block.column_count()!=width {
        return Err(invalid("invalid block shape").into());
    }
    // Derive summaries from the actual serialized representations.
    let columns:Vec<_>=(0..width).map(|i|
        crate::representation::prepare(block.column(i).expect("bound column"))).collect();
    let block=PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?;
    let mut bytes=Vec::new();
    let digest;
    {
        let mut e=Encoder::new(&mut bytes);
        e.count(n)?;
        residual::write_block(&mut e,&block)?;
        digest=e.hash;
        // The digest is stored in the manifest, not in the page payload.
    }
    let length=bytes.len() as u64;
    let next=end.checked_add(length).ok_or_else(||invalid("page extent overflow"))?;
    if next>MAX_STORE{return Err(io::Error::other(PageStoreLimit).into());}
    file.write_all(&bytes)?;
    let page=Page{offset:*end,length,hash_before:OFFSET,hash_after:digest,rows:n,summary:summarize(&block)};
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
    // Resolve any previously visible but uncertain manifest rename
    // before modifying a file which an older manifest could reference.
    sync_parent(path)?;
    let (committed,slot)=if &magic==PAGED_MAGIC || &magic==GENERATION_MAGIC || &magic==INDEXED_MAGIC || &magic==CORRELATED_MAGIC || &magic==ADAPTIVE_MAGIC || &magic==RESIDUAL_MAGIC || &magic==TYPED_MAGIC || &magic==DEFAULT_MANIFEST || &magic==CONSTRAINT_MANIFEST || &magic==CHECK_MANIFEST || &magic==KEY_MANIFEST || &magic==FK_MANIFEST || &magic==TYPE_MANIFEST || &magic==SCHEMA_MANIFEST || &magic==PHYSICAL_INDEX_MANIFEST {
        let (_,previous,end,slot)=read_manifest(path,current,db.limits,false)?;
        if previous.id!=meta.id || previous.sequence>meta.sequence {
            return Err(invalid("checkpoint identity or sequence mismatch").into());
        }
        (end,slot)
    }else if &magic==JOURNALED_MAGIC || &magic==TYPED_JOURNALED || &magic==DEFAULT_JOURNALED || &magic==CONSTRAINT_JOURNALED || &magic==CHECK_JOURNALED || &magic==KEY_JOURNALED || &magic==FK_JOURNALED || &magic==TYPE_JOURNALED || &magic==SCHEMA_JOURNALED {
        let pages_path=page_path(path,0);
        // No V2 manifest references the page store. A matching existing
        // file may be an abandoned first migration; a foreign one is
        // never overwritten.
        if pages_path.try_exists()? {
            let mut f=File::open(&pages_path)?;
            validate_store(&mut f,meta.id)?;
        } else {
            atomic_write(&pages_path,|mut f|{f.write_all(&store_header(meta.id))?;Ok(())})?;
        }
        (HEADER,0)
    }else{return Err(invalid("unsupported durable checkpoint base").into());};
    let pages_path=page_path(path,slot);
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
        let width=entry.table.column_count();
        charge_cells(&mut remaining,entry.rows,width)?;
        let mut pages=Vec::new();
        if let Some(base)=entry.table.disk_blocks() {
            if base.0.store==Some((meta.id,slot)) && same_inode(&base.0.file,&store)? {
                for page in &base.0.pages {
                    if page.hash_before!=OFFSET || page.offset<HEADER ||
                        page.offset.checked_add(page.length).map_or(true,|n|n>committed)
                    {return Err(invalid("stale page reference").into());}
                    pages.push(page.clone());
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
    publish_manifest(path,meta,end,slot,&tables,&db.type_aliases,&db.schemas)
}

fn publish_manifest(path:&Path,meta:SnapshotMeta,end:u64,slot:u8,tables:&[TableMeta<'_>],aliases:&BTreeMap<String,LogicalType>,schemas:&BTreeSet<String>)
    ->Result<(),DatabaseError>
{
    atomic_write(path,|file|{
        let mut e=Encoder::new(BufWriter::new(file));
        let physical_indexes=tables.iter().any(|table|table.entry.keys.iter().any(|key|key.index_name.is_some()));
        let scoped=physical_indexes||!schemas.is_empty();
        let named=scoped||!aliases.is_empty();
        let foreign=named||tables.iter().any(|t|!t.entry.foreign.is_empty());
        let keys=foreign||tables.iter().any(|t|!t.entry.keys.is_empty());
        let checks=keys||tables.iter().any(|t|!t.entry.checks.is_empty());
        let constraints=checks||tables.iter().any(|t|t.entry.not_null.iter().any(|&v|v));
        let defaults=constraints||tables.iter().any(|t|t.entry.defaults.iter().any(Option::is_some));
        e.put(if physical_indexes{PHYSICAL_INDEX_MANIFEST}else if scoped{SCHEMA_MANIFEST}else if named{TYPE_MANIFEST}else if foreign{FK_MANIFEST}else if keys{KEY_MANIFEST}else if checks{CHECK_MANIFEST}else if constraints{CONSTRAINT_MANIFEST}else if defaults{DEFAULT_MANIFEST}else{TYPED_MAGIC})?;e.put(&meta.id)?;e.u64(meta.sequence)?;e.u64(end)?;e.u8(slot)?;
        if named{write_type_aliases(&mut e,aliases)?;}
        if scoped{write_schemas(&mut e,schemas)?;}
        e.count(tables.len())?;
        for t in tables {
            e.object_name(t.name)?;e.count(t.entry.names.len())?;
            for c in &t.entry.names{e.name(c)?;}
            for &ty in &t.entry.types{write_type(&mut e,ty)?;}
            write_dictionary(&mut e,t.entry)?;
            if defaults{write_defaults(&mut e,t.entry)?;}
            if constraints{write_not_null(&mut e,t.entry)?;}
            if checks{write_checks(&mut e,t.entry)?;}
            if keys{write_keys(&mut e,t.entry)?;}
            if foreign{write_foreign(&mut e,t.entry)?;}
            e.count(t.entry.rows)?;
            for i in 0..t.entry.table.column_count() {
                if let Some((lo,hi))=t.entry.table.column_range(i){
                    e.u8(1)?;e.i64(lo)?;e.i64(hi)?;
                }else{e.u8(0)?;}
            }
            e.count(t.pages.len())?;
            for page in &t.pages {
                e.u64(page.offset)?;e.u64(page.length)?;e.u64(page.hash_after)?;e.count(page.rows)?;
                write_summary(&mut e,page.summary.as_deref())?;
            }
        }
        if physical_indexes{write_physical_indexes(&mut e,tables)?;}
        e.finish()?;Ok(())
    })
}

/// Copy a live independently checksummed compressed payload without
/// re-encoding. An invalid source aborts publication of the new store.
fn copy_page(source:&DiskBlocks,page:Page,dest:&mut impl Write,end:&mut u64)
    ->Result<Page,DatabaseError>
{
    let next=end.checked_add(page.length).ok_or_else(||invalid("page extent overflow"))?;
    if next>MAX_STORE || page.hash_before!=OFFSET {
        return Err(invalid("invalid compacted page extent").into());
    }
    let mut file=source.0.file.lock().map_err(|_|invalid("snapshot file lock poisoned"))?;
    file.seek(SeekFrom::Start(page.offset))?;
    let mut remaining=page.length;
    let mut buffer=[0u8;32*1024];
    let mut digest=OFFSET;
    while remaining!=0 {
        let n=remaining.min(buffer.len() as u64) as usize;
        file.read_exact(&mut buffer[..n])?;
        digest=hash(digest,&buffer[..n]);
        dest.write_all(&buffer[..n])?;
        remaining-=n as u64;
    }
    if digest!=page.hash_after{return Err(invalid("compaction source page checksum mismatch").into());}
    let result=Page{offset:*end,..page};
    *end=next;Ok(result)
}

/// Compact live pages plus resident delta into the inactive store.
/// Publish that store, then the new manifest, then remove the old
/// store. Caller rotates the WAL only after the new catalog reopens.
/// A crash can leave an inactive store, but it never becomes a source
/// of rows unless selected by a checksummed manifest.
pub(in crate::database) fn compact(db:&Database,path:&Path,meta:SnapshotMeta)
    ->Result<(),DatabaseError>
{
    sync_parent(path)?;
    let mut current=File::open(path)?;
    let mut magic=[0;8];current.read_exact(&mut magic)?;
    current.seek(SeekFrom::Start(0))?;
    let (active,committed)=if &magic==PAGED_MAGIC || &magic==GENERATION_MAGIC || &magic==INDEXED_MAGIC || &magic==CORRELATED_MAGIC || &magic==ADAPTIVE_MAGIC || &magic==RESIDUAL_MAGIC || &magic==TYPED_MAGIC || &magic==DEFAULT_MANIFEST || &magic==CONSTRAINT_MANIFEST || &magic==CHECK_MANIFEST || &magic==KEY_MANIFEST || &magic==FK_MANIFEST || &magic==TYPE_MANIFEST || &magic==SCHEMA_MANIFEST || &magic==PHYSICAL_INDEX_MANIFEST {
        let (_,previous,end,slot)=read_manifest(path,current,db.limits,false)?;
        if previous.id!=meta.id || previous.sequence>meta.sequence {
            return Err(invalid("compaction identity or sequence mismatch").into());
        }
        (Some(slot),end)
    }else if &magic==JOURNALED_MAGIC || &magic==TYPED_JOURNALED || &magic==DEFAULT_JOURNALED || &magic==CONSTRAINT_JOURNALED || &magic==CHECK_JOURNALED || &magic==KEY_JOURNALED || &magic==FK_JOURNALED || &magic==TYPE_JOURNALED || &magic==SCHEMA_JOURNALED{
        (None,HEADER)
    }else{return Err(invalid("unsupported durable compaction base").into());};
    let active_file=active.map(|slot|File::open(page_path(path,slot))).transpose()?;
    let target=active.map_or(0,|slot|1-slot);
    let target_path=page_path(path,target);
    // Do not overwrite an unrelated file. A matching inactive store
    // may remain after an interrupted earlier compaction.
    if target_path.try_exists()? {
        validate_store(&mut File::open(&target_path)?,meta.id)?;
    }
    let mut tables=Vec::with_capacity(db.catalog.len());
    let mut end=HEADER;
    let mut remaining=MAX_CELLS;
    atomic_write(&target_path,|file|{
        let mut dest=BufWriter::new(file);
        dest.write_all(&store_header(meta.id))?;
        for (name,entry) in &db.catalog {
            let width=entry.table.column_count();
            charge_cells(&mut remaining,entry.rows,width)?;
            let mut pages=Vec::new();
            if let Some(source)=entry.table.disk_blocks(){
                if active.is_some_and(|slot|source.0.store==Some((meta.id,slot))) &&
                    match &active_file{Some(file)=>same_inode(&source.0.file,file)?,None=>false} {
                    for (i,page) in source.0.pages.iter().enumerate() {
                        if page.offset<HEADER ||
                            page.offset.checked_add(page.length).map_or(true,|n|n>committed)
                        {return Err(invalid("stale compaction source").into());}
                        let mut page=page.clone();
                        // Upgrade legacy metadata only during explicit
                        // compaction, not every ordinary checkpoint.
                        if page.rows>=16 && page.summary.as_ref().map_or(true,|s|
                            s.iter().any(|c|c.stride.is_some() && c.descending.is_none()))
                        {
                            page.summary=summarize(&source.read(i)?);
                        }
                        pages.push(copy_page(source,page,&mut dest,&mut end)?);
                    }
                }
            }
            for i in pages.len()..entry.table.block_count() {
                let block=entry.table.block_at(i)?;
                pages.push(append_page(&mut dest,&mut end,&block,width)?);
            }
            let observed=pages.iter().try_fold(0usize,|n,p|n.checked_add(p.rows))
                .ok_or_else(||invalid("row count overflow"))?;
            if observed!=entry.rows{return Err(invalid("compaction row count mismatch").into());}
            tables.push(TableMeta{name,entry,pages});
        }
        dest.flush()?;Ok(())
    })?;
    publish_manifest(path,meta,end,target,&tables,&db.type_aliases,&db.schemas)?;
    // The new manifest and target have both been synced. The old file
    // can now be unlinked; old pinned handles remain valid on Unix
    // until the caller drops the previous in-memory catalog.
    if let Some(slot)=active {
        let old=page_path(path,slot);
        fs::remove_file(old)?;
        sync_parent(path)?;
    }
    Ok(())
}
