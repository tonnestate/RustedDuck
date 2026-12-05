//! Bounded physical SQL commit records. The record contains the final
//! catalog effects and an ordered block plan, not SQL statements.
//! A reused block names its ordinal in the immediately preceding
//! committed table; newly encoded blocks use the native column codec.
//! Dictionary suffixes preserve physical coordinates across recovery.
use super::*;

pub(in crate::database) const MAGIC:&[u8;8]=b"\0RDMVC03";
const LEGACY_MAGIC:&[u8;8]=b"\0RDMVC02";
pub(in crate::database) fn is_record(bytes:&[u8])->bool{bytes.starts_with(MAGIC)||bytes.starts_with(LEGACY_MAGIC)}
pub(in crate::database) const MAX_RECORD:usize=32*1024*1024;

struct Bounded{bytes:Vec<u8>,limit:usize,overflow:bool}
impl Write for Bounded{
    fn write(&mut self,bytes:&[u8])->io::Result<usize>{
        if bytes.len()>self.limit.saturating_sub(self.bytes.len()){
            self.overflow=true;return Err(io::Error::other("MVCC physical WAL record budget"));
        }
        self.bytes.extend_from_slice(bytes);Ok(bytes.len())
    }
    fn flush(&mut self)->io::Result<()>{Ok(())}
}

fn dictionary_prefix(old:&Dictionary,new:&Dictionary)->bool{
    new.values().starts_with(old.values())&&new.blob_values().starts_with(old.blob_values())
}
fn compatible(old:&Entry,new:&Entry)->bool{
    old.types==new.types&&dictionary_prefix(&old.dictionary,&new.dictionary)
}
fn write_suffix<W:Write>(e:&mut Encoder<W>,old:Option<&Dictionary>,new:&Dictionary)
    ->io::Result<()>{
    let text=old.map_or(0,Dictionary::len);let binary=old.map_or(0,Dictionary::blob_len);
    e.count(text)?;e.count(binary)?;
    e.count(new.len()-text)?;
    for v in &new.values()[text..]{e.count(v.len())?;e.put(v.as_bytes())?;}
    e.count(new.blob_len()-binary)?;
    for v in &new.blob_values()[binary..]{e.count(v.len())?;e.put(v.as_ref())?;}
    Ok(())
}
fn read_suffix<R:Read>(d:&mut Decoder<R>,old:Option<&Dictionary>)->io::Result<Dictionary>{
    let mut dict=old.cloned().unwrap_or_default();
    if d.count(crate::text::MAX_ENTRIES)?!=dict.len()||
        d.count(crate::text::MAX_ENTRIES)?!=dict.blob_len(){
        return Err(invalid("MVCC dictionary base mismatch"));
    }
    let text=d.count(crate::text::MAX_ENTRIES-dict.len())?;
    for _ in 0..text{
        let n=d.count(crate::text::MAX_BYTES)?;
        if n as u64>d.remaining{return Err(invalid("truncated MVCC text dictionary"));}
        let mut bytes=vec![0;n];d.get(&mut bytes)?;
        let value=std::str::from_utf8(&bytes).map_err(|_|invalid("MVCC dictionary UTF-8"))?;
        let expected=dict.len() as i64;
        if dict.intern(value).map_err(|_|invalid("MVCC dictionary limit"))?!=expected{
            return Err(invalid("duplicate MVCC dictionary suffix value"));
        }
    }
    let binary=d.count(crate::text::MAX_ENTRIES-dict.blob_len())?;
    for _ in 0..binary{
        let n=d.count(crate::text::MAX_BYTES)?;
        if n as u64>d.remaining{return Err(invalid("truncated MVCC binary dictionary"));}
        let mut bytes=vec![0;n];d.get(&mut bytes)?;
        let expected=dict.blob_len() as i64;
        if dict.intern_blob(&bytes).map_err(|_|invalid("MVCC binary dictionary limit"))?!=expected{
            return Err(invalid("duplicate MVCC binary dictionary suffix value"));
        }
    }
    Ok(dict)
}
fn page_key(p:&Page)->(u64,u64,u64,u64,usize){
    (p.offset,p.length,p.hash_before,p.hash_after,p.rows)
}
fn same_block(a:&PredicateBlock,b:&PredicateBlock)->bool{
    a.row_count()==b.row_count()&&a.column_count()==b.column_count()&&
        (0..a.column_count()).all(|i|a.column(i).expect("bound column")
            .same_immutable_encoding(b.column(i).expect("bound column")))
}
fn write_table<W:Write>(e:&mut Encoder<W>,old:Option<&Entry>,new:&Entry)
    ->Result<(),DatabaseError>{
    e.count(new.names.len())?;
    for name in &new.names{e.name(name)?;}
    for &ty in &new.types{write_type(e,ty)?;}
    let base=old.filter(|old|compatible(old,new));
    e.u8(u8::from(base.is_some()))?;
    write_suffix(e,base.map(|v|&v.dictionary),&new.dictionary)?;
    write_defaults(e,new)?;write_not_null(e,new)?;write_checks(e,new)?;
    write_keys(e,new)?;write_foreign(e,new)?;
    e.count(new.rows)?;e.count(new.table.block_count())?;
    let old_disk=base.and_then(|v|v.table.disk_blocks());
    let new_disk=new.table.disk_blocks();
    // Offset equality is a sufficient certificate only within the
    // same immutable inode handle. Never rely on a hash alone.
    let pages=match (old_disk,new_disk){
        (Some(a),Some(b)) if Arc::ptr_eq(&a.0.file,&b.0.file)=>
            a.0.pages.iter().enumerate().map(|(i,p)|(page_key(p),i)).collect::<BTreeMap<_,_>>(),
        _=>BTreeMap::new(),
    };
    let mut used=BTreeSet::new();let mut observed=0usize;
    for id in 0..new.table.block_count(){
        let reuse=if id<new.table.disk_count(){
            new_disk.and_then(|v|v.0.pages.get(id))
                .and_then(|p|pages.get(&page_key(p))).copied()
        }else if let Some(old)=base{
            let resident=id-new.table.disk_count();
            // The common case is a shared resident prefix. A mutation
            // may also have moved a disk page into the resident prefix.
            let block=&new.table.blocks[resident];
            [Some(resident),id.checked_sub(old.table.disk_count())].into_iter()
                .flatten().find(|&i|old.table.blocks.get(i).is_some_and(|b|same_block(b,block)))
                .map(|i|old.table.disk_count()+i)
        }else{None};
        let reuse=reuse.filter(|id|used.insert(*id));
        if let Some(previous)=reuse{
            e.u8(0)?;e.count(previous)?;
            let n=if id<new.table.disk_count(){
                new_disk.and_then(|d|d.page_rows(id)).ok_or_else(||invalid("missing MVCC page"))?
            }else{new.table.blocks[id-new.table.disk_count()].row_count()};
            observed=observed.checked_add(n).ok_or_else(||invalid("MVCC row count overflow"))?;
        }else{
            let block=new.table.block_at(id)?;
            let n=block.row_count();
            if n==0||n>BLOCK_ROWS||block.column_count()!=new.table.column_count(){
                return Err(invalid("invalid MVCC block shape").into());
            }
            e.u8(1)?;e.count(n)?;
            for i in 0..block.column_count(){write_column(e,block.column(i).expect("bound column"),true)?;}
            observed=observed.checked_add(n).ok_or_else(||invalid("MVCC row count overflow"))?;
        }
    }
    if observed!=new.rows{return Err(invalid("MVCC row count mismatch").into());}
    Ok(())
}

pub(in crate::database) fn encode(old:&Database,new:&Database,names:&BTreeSet<String>,limit:usize)
    ->Result<Option<Vec<u8>>,DatabaseError>{
    let mut remaining=MAX_CELLS;
    if new.catalog.len()>new.limits.max_tables{return Err(invalid("MVCC catalog limit").into());}
    for entry in new.catalog.values(){
        if entry.rows>new.limits.max_table_rows{return Err(invalid("MVCC table row limit").into());}
        charge_cells(&mut remaining,entry.rows,entry.table.column_count())?;
    }
    // A create/drop pair can leave a name absent in both snapshots.
    let names=names.iter().filter(|name|old.catalog.contains_key(*name)||new.catalog.contains_key(*name))
        .collect::<Vec<_>>();
    let mut sink=Bounded{bytes:Vec::new(),limit:limit.min(MAX_RECORD),overflow:false};
    let result=(||->Result<(),DatabaseError>{
        let mut e=Encoder::new(&mut sink);
        e.put(MAGIC)?;
        write_type_aliases(&mut e,&new.type_aliases)?;
        write_schemas(&mut e,&new.schemas)?;
        e.count(names.len())?;
        for name in names{
            e.object_name(name)?;
            if let Some(entry)=new.catalog.get(name){
                e.u8(1)?;write_table(&mut e,old.catalog.get(name),entry)?;
            }else{e.u8(0)?;}
        }
        e.finish()?;Ok(())
    })();
    if sink.overflow{return Ok(None);}
    result?;Ok(Some(sink.bytes))
}

fn read_table<R:Read>(d:&mut Decoder<R>,old:Option<&Entry>,limits:Limits,remaining:&mut usize)
    ->Result<Entry,DatabaseError>{
    let logical=d.count(256)?;
    if logical==0{return Err(invalid("empty MVCC table schema").into());}
    let mut names=Vec::with_capacity(logical);let mut unique=BTreeSet::new();
    for _ in 0..logical{
        let name=d.name()?;
        if !unique.insert(name.clone()){return Err(invalid("duplicate MVCC column").into());}
        names.push(name);
    }
    let types=read_types(d,logical,true)?;
    let base=match d.u8()?{
        0=>None,
        1=>Some(old.filter(|old|old.types==types).ok_or_else(||invalid("MVCC table base mismatch"))?),
        _=>return Err(invalid("invalid MVCC table base tag").into()),
    };
    let dictionary=read_suffix(d,base.map(|v|&v.dictionary))?;
    let defaults=read_defaults(d,&types,&dictionary,true)?;
    let not_null=read_not_null(d,logical,true)?;
    let checks=read_checks(d,true)?;
    let keys=read_keys(d,&not_null,true)?;
    let foreign=read_foreign(d,true)?;
    let programs=super::super::compile_checks(&checks,&names,&types,&dictionary,None)?;
    let required=super::super::required_lanes(&types,&not_null);
    let lane_types=crate::wide::lane_types(&types);let width=lane_types.len();
    if width>256{return Err(invalid("MVCC physical schema width limit").into());}
    let rows=d.count(limits.max_table_rows)?;
    let count=d.count(rows)?;
    // Charge the shared record budget before allocating or decoding any
    // block payload. Per-table limits alone permit aggregate amplification.
    charge_cells(remaining,rows,width)?;
    let mut resident=Vec::new();let mut kept=Vec::new();
    let mut ranges=vec![None::<(i64,i64)>;width];let mut used=BTreeSet::new();
    let mut observed=0usize;let mut resident_started=false;
    for _ in 0..count{
        let (n,columns,previous)=match d.u8()?{
            0=>{
                let old=base.ok_or_else(||invalid("MVCC block reference without base"))?;
                let id=d.count(old.table.block_count().saturating_sub(1))?;
                if !used.insert(id){return Err(invalid("duplicate MVCC block reference").into());}
                let block=old.table.block_at(id)?;
                let columns=(0..width).map(|i|block.column(i).expect("matching schema").clone()).collect::<Vec<_>>();
                (block.row_count(),columns,Some(id))
            }
            1=>{
                let n=d.count(BLOCK_ROWS.min(rows-observed))?;
                if n==0{return Err(invalid("empty MVCC block").into());}
                let columns=(0..width).map(|_|read_column(d,n)).collect::<Result<Vec<_>,_>>()?;
                (n,columns,None)
            }
            _=>return Err(invalid("invalid MVCC block tag").into()),
        };
        if n==0||n>BLOCK_ROWS||n>rows-observed{return Err(invalid("invalid MVCC block row count").into());}
        observed+=n;
        if columns.iter().zip(&lane_types).any(|(c,&ty)|
            !crate::text::valid_range(ty,c.range(),dictionary.count_for(ty)))||
            !validate_blob_keys(&types,&columns,&dictionary)||
            !crate::wide::validate_pairs(&types,&columns){
            return Err(invalid("MVCC value outside logical domain").into());
        }
        if required.iter().any(|&i|!super::super::all_valid(&columns[i])){
            return Err(invalid("MVCC NOT NULL violation").into());
        }
        let mut block=PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?;
        super::super::validate_check_block(&programs,&mut block)?;
        // Preserve the maximal increasing disk prefix. Once a resident
        // block appears, later references are materialized to retain the
        // exact ordered block plan required by subsequent WAL records.
        let disk_id=previous.filter(|&id|!resident_started&&
            base.is_some_and(|old|id<old.table.disk_count())&&
            kept.last().map_or(true,|&last|last<id));
        if let Some(id)=disk_id{
            kept.push(id);
            for (i,r) in ranges.iter_mut().enumerate(){
                if let Some((lo,hi))=block.column(i).expect("bound lane").range(){
                    *r=Some(r.map_or((lo,hi),|(a,b)|(a.min(lo),b.max(hi))));
                }
            }
        }else{resident_started=true;resident.push(block);}
    }
    if observed!=rows{return Err(invalid("MVCC table row count mismatch").into());}
    let disk=if kept.is_empty(){None}else{
        Some(base.and_then(|old|old.table.disk_blocks()).ok_or_else(||invalid("missing MVCC page base"))?
            .subset(&kept,ranges)?)
    };
    let mut table=Table::with_base(width,disk,resident)?;
    if let Some(old)=base{table.inherit_index_cache(&old.table);}
    super::super::validate_keys(&table,&[],&types,&keys,None)?;
    Ok(Entry{names,types,table,rows,dictionary,defaults,not_null,checks,keys,foreign})
}

/// Decode and validate the entire record before publication. In
/// particular, combined foreign keys are checked after all table edits.
pub(in crate::database) fn apply(db:&mut Database,bytes:&[u8])->Result<(),DatabaseError>{
    apply_with_budget(db,bytes,MAX_CELLS)
}
fn apply_with_budget(db:&mut Database,bytes:&[u8],budget:usize)->Result<(),DatabaseError>{
    if bytes.len()>MAX_RECORD{return Err(invalid("MVCC record limit").into());}
    let mut d=Decoder::new(bytes,bytes.len() as u64)?;
    let mut magic=[0;8];d.get(&mut magic)?;
    if !is_record(&magic){return Err(invalid("MVCC record magic").into());}
    let aliases=read_type_aliases(&mut d)?;
    let schemas=if &magic==MAGIC{read_schemas(&mut d)?}else{db.schemas.clone()};
    // A commit can replace all max_tables old names with new names.
    let n=d.count(db.limits.max_tables.saturating_mul(2))?;
    let mut edits=BTreeMap::new();let mut remaining=budget;
    for _ in 0..n{
        let name=d.object_name()?;
        if edits.contains_key(&name){return Err(invalid("duplicate MVCC table edit").into());}
        let entry=match d.u8()?{
            0=>{
                if !db.catalog.contains_key(&name){return Err(invalid("MVCC drop missing table").into());}
                None
            }
            1=>{
                let entry=read_table(&mut d,db.catalog.get(&name),db.limits,&mut remaining)?;
                Some(entry)
            }
            _=>return Err(invalid("invalid MVCC table edit tag").into()),
        };
        edits.insert(name,entry);
    }
    d.finish()?;
    let mut count=edits.values().filter(|e|e.is_some()).count();
    for (name,entry) in &db.catalog{
        if !edits.contains_key(name){
            charge_cells(&mut remaining,entry.rows,entry.table.column_count())?;
            count=count.checked_add(1).ok_or_else(||invalid("MVCC table count overflow"))?;
        }
    }
    if count>db.limits.max_tables{return Err(invalid("MVCC catalog limit").into());}
    let mut backup=BTreeMap::new();
    for (name,entry) in edits{
        let previous=match entry{Some(entry)=>db.catalog.insert(name.clone(),entry),
            None=>db.catalog.remove(&name)};
        backup.insert(name,previous);
    }
    let validation=validate_object_schemas(&db.catalog,&aliases,&schemas)
        .map_err(DatabaseError::from)
        .and_then(|_|super::super::foreign::validate_catalog(&db.catalog));
    if let Err(e)=validation{
        for (name,entry) in backup{
            match entry{Some(entry)=>{db.catalog.insert(name,entry);},None=>{db.catalog.remove(&name);}}
        }
        return Err(e);
    }
    db.type_aliases=aliases;db.schemas=schemas;Ok(())
}

#[cfg(test)]
mod tests{
    use super::*;
    use super::super::super::{Value,ResultSet};
    #[test]
    fn physical_record_reuses_blocks_and_dictionary_suffix(){
        let mut base=Database::default();
        base.execute("CREATE TABLE t (x BIGINT, s VARCHAR)").unwrap();
        base.execute("INSERT INTO t VALUES (1,'old'),(2,'old')").unwrap();
        let mut new=super::super::super::mvcc::snapshot(&base).unwrap();
        new.execute("INSERT INTO t VALUES (3,'new')").unwrap();
        let names=BTreeSet::from(["t".to_owned()]);
        let bytes=encode(&base,&new,&names,MAX_RECORD).unwrap().unwrap();
        assert!(encode(&base,&new,&names,8).unwrap().is_none());
        for len in 0..bytes.len(){
            let mut probe=super::super::super::mvcc::snapshot(&base).unwrap();
            assert!(apply(&mut probe,&bytes[..len]).is_err());
        }
        apply(&mut base,&bytes).unwrap();
        assert_eq!(base.execute("SELECT x,s FROM t ORDER BY x").unwrap(),
            new.execute("SELECT x,s FROM t ORDER BY x").unwrap());
    }
    #[test]
    fn aggregate_record_budget_is_charged_before_decoding_each_table(){
        let mut base=Database::default();
        base.execute("CREATE TABLE a(x BIGINT)").unwrap();
        base.execute("CREATE TABLE b(x BIGINT)").unwrap();
        let mut new=super::super::super::mvcc::snapshot(&base).unwrap();
        new.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        new.execute("INSERT INTO b VALUES (3),(4)").unwrap();
        let bytes=encode(&base,&new,&BTreeSet::from(["a".to_owned(),"b".to_owned()]),MAX_RECORD).unwrap().unwrap();
        assert!(apply_with_budget(&mut base,&bytes,3).is_err());
        assert_eq!(base.catalog["a"].rows,0);assert_eq!(base.catalog["b"].rows,0);
        apply_with_budget(&mut base,&bytes,4).unwrap();
        assert_eq!(base.catalog["a"].rows,2);assert_eq!(base.catalog["b"].rows,2);
    }
    #[test]
    fn unchanged_tables_share_the_same_recovery_budget(){
        let mut base=Database::default();
        base.execute("CREATE TABLE a(x BIGINT)").unwrap();
        base.execute("CREATE TABLE b(x BIGINT)").unwrap();
        base.execute("INSERT INTO b VALUES (1),(2)").unwrap();
        let mut new=super::super::super::mvcc::snapshot(&base).unwrap();
        new.execute("INSERT INTO a VALUES (3),(4)").unwrap();
        let bytes=encode(&base,&new,&BTreeSet::from(["a".to_owned()]),MAX_RECORD).unwrap().unwrap();
        assert!(apply_with_budget(&mut base,&bytes,3).is_err());
        assert_eq!(base.catalog["a"].rows,0);assert_eq!(base.catalog["b"].rows,2);
        apply_with_budget(&mut base,&bytes,4).unwrap();
        assert_eq!(base.catalog["a"].rows,2);
    }
    #[test]
    fn physical_record_rejects_bad_checksum_without_publication(){
        let mut base=Database::default();base.execute("CREATE TABLE t (x BIGINT)").unwrap();
        let mut new=super::super::super::mvcc::snapshot(&base).unwrap();
        new.execute("INSERT INTO t VALUES (7)").unwrap();
        let mut bytes=encode(&base,&new,&BTreeSet::from(["t".to_owned()]),MAX_RECORD).unwrap().unwrap();
        let i=bytes.len()-1;bytes[i]^=1;
        assert!(apply(&mut base,&bytes).is_err());
        let ResultSet::Rows{rows,..}=base.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(0)]]);
    }
}
