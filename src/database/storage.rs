//! Versioned native columnar snapshots for the embedded SQL catalog.
//! Snapshot payloads are independent of journal records. V2 stores a
//! database identity and the last incorporated journal sequence.
use super::{cache_limit,Database,DatabaseError,Entry,Limits,LogicalType,Dictionary};
use crate::predicate::{Column,ColumnSummary,PredicateBlock};
use crate::query::{QueryError,Table,BLOCK_ROWS};
use std::collections::{BTreeMap,BTreeSet};
use std::fs::{self,File,OpenOptions};
use std::io::{self,BufReader,BufWriter,Read,Write,Seek,SeekFrom};
use std::sync::{Arc,Mutex};
use std::path::{Path,PathBuf};
use std::sync::atomic::{AtomicU64,Ordering};

const MAGIC:&[u8;8]=b"RDUCK001";
const JOURNALED_MAGIC:&[u8;8]=b"RDUCK002";
const PAGED_MAGIC:&[u8;8]=b"RDUCK003";
const GENERATION_MAGIC:&[u8;8]=b"RDUCK004";
const INDEXED_MAGIC:&[u8;8]=b"RDUCK005";
const CORRELATED_MAGIC:&[u8;8]=b"RDUCK006";
const ADAPTIVE_MAGIC:&[u8;8]=b"RDUCK007";
const RESIDUAL_MAGIC:&[u8;8]=b"RDUCK008";
const TYPED_MAGIC:&[u8;8]=b"RDUCK009";
const TYPED_SNAPSHOT:&[u8;8]=b"RDUCK010";
const TYPED_JOURNALED:&[u8;8]=b"RDUCK011";
const DEFAULT_MANIFEST:&[u8;8]=b"RDUCK012";
const DEFAULT_SNAPSHOT:&[u8;8]=b"RDUCK013";
const DEFAULT_JOURNALED:&[u8;8]=b"RDUCK014";
const CONSTRAINT_MANIFEST:&[u8;8]=b"RDUCK015";
const CONSTRAINT_SNAPSHOT:&[u8;8]=b"RDUCK016";
const CONSTRAINT_JOURNALED:&[u8;8]=b"RDUCK017";
const CHECK_MANIFEST:&[u8;8]=b"RDUCK018";
const CHECK_SNAPSHOT:&[u8;8]=b"RDUCK019";
const CHECK_JOURNALED:&[u8;8]=b"RDUCK020";
const KEY_MANIFEST:&[u8;8]=b"RDUCK021";
const KEY_SNAPSHOT:&[u8;8]=b"RDUCK022";
const KEY_JOURNALED:&[u8;8]=b"RDUCK023";
const FK_MANIFEST:&[u8;8]=b"RDUCK024";
const FK_SNAPSHOT:&[u8;8]=b"RDUCK025";
const FK_JOURNALED:&[u8;8]=b"RDUCK026";
const TYPE_MANIFEST:&[u8;8]=b"RDUCK027";
const TYPE_SNAPSHOT:&[u8;8]=b"RDUCK028";
const TYPE_JOURNALED:&[u8;8]=b"RDUCK029";
const SCHEMA_MANIFEST:&[u8;8]=b"RDUCK030";
const PHYSICAL_INDEX_MANIFEST:&[u8;8]=b"RDUCK033";
const SCHEMA_SNAPSHOT:&[u8;8]=b"RDUCK031";
const SCHEMA_JOURNALED:&[u8;8]=b"RDUCK032";
mod residual;
mod incremental;
pub(super) mod mvcc_wal;
pub(super) use incremental::{checkpoint as incremental_checkpoint,compact as compact_pages,page_store_full};
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(super) struct SnapshotMeta {pub id:[u8;16],pub sequence:u64}
const MAX_BYTES:u64=256*1024*1024;
const MAX_CELLS:usize=16*1024*1024;
const MAX_NAME:usize=1_048_576;
pub(super) const OFFSET:u64=0xcbf29ce484222325;
const PRIME:u64=0x100000001b3;
static TEMP_ID:AtomicU64=AtomicU64::new(0);

pub(super) fn invalid(message:&str)->io::Error {io::Error::new(io::ErrorKind::InvalidData,message)}
pub(super) fn hash(mut h:u64,bytes:&[u8])->u64 {
    for &b in bytes {h=(h^u64::from(b)).wrapping_mul(PRIME);}
    h
}
struct Encoder<W>{inner:W,hash:u64,bytes:u64}
impl<W:Write> Encoder<W>{
    fn new(inner:W)->Self{Self{inner,hash:OFFSET,bytes:0}}
    fn put(&mut self,bytes:&[u8])->io::Result<()>{
        let n=self.bytes.checked_add(bytes.len() as u64).ok_or_else(||invalid("size overflow"))?;
        if n>MAX_BYTES-8{return Err(invalid("snapshot byte limit"));}
        self.inner.write_all(bytes)?;self.hash=hash(self.hash,bytes);self.bytes=n;Ok(())
    }
    fn u8(&mut self,v:u8)->io::Result<()>{self.put(&[v])}
    fn u16(&mut self,v:u16)->io::Result<()>{self.put(&v.to_le_bytes())}
    fn u64(&mut self,v:u64)->io::Result<()>{self.put(&v.to_le_bytes())}
    fn i64(&mut self,v:i64)->io::Result<()>{self.put(&v.to_le_bytes())}
    fn count(&mut self,n:usize)->io::Result<()>{self.u64(u64::try_from(n).map_err(|_|invalid("count overflow"))?)}
    fn name(&mut self,s:&str)->io::Result<()>{
        if !identifier(s){return Err(invalid("invalid catalog identifier"));}
        self.count(s.len())?;self.put(s.as_bytes())
    }
    fn object_name(&mut self,s:&str)->io::Result<()>{
        if s.len()>MAX_NAME||crate::sql::object_parts(s).is_none(){return Err(invalid("invalid persistent object key"));}
        self.count(s.len())?;self.put(s.as_bytes())
    }
    fn finish(mut self)->io::Result<()>{self.inner.write_all(&self.hash.to_le_bytes())?;self.inner.flush()}
}
struct Decoder<R>{inner:R,hash:u64,remaining:u64}
impl<R:Read> Decoder<R>{
    fn new(inner:R,size:u64)->io::Result<Self>{
        if size<16||size>MAX_BYTES{return Err(invalid("snapshot size"));}
        Ok(Self{inner,hash:OFFSET,remaining:size-8})
    }
    fn get(&mut self,bytes:&mut [u8])->io::Result<()>{
        self.remaining=self.remaining.checked_sub(bytes.len() as u64).ok_or_else(||invalid("truncated snapshot"))?;
        self.inner.read_exact(bytes)?;self.hash=hash(self.hash,bytes);Ok(())
    }
    fn u8(&mut self)->io::Result<u8>{let mut a=[0;1];self.get(&mut a)?;Ok(a[0])}
    fn u16(&mut self)->io::Result<u16>{let mut a=[0;2];self.get(&mut a)?;Ok(u16::from_le_bytes(a))}
    fn u64(&mut self)->io::Result<u64>{let mut a=[0;8];self.get(&mut a)?;Ok(u64::from_le_bytes(a))}
    fn i64(&mut self)->io::Result<i64>{let mut a=[0;8];self.get(&mut a)?;Ok(i64::from_le_bytes(a))}
    fn count(&mut self,max:usize)->io::Result<usize>{
        let n=usize::try_from(self.u64()?).map_err(|_|invalid("count overflow"))?;
        if n>max{return Err(invalid("snapshot count limit"));}Ok(n)
    }
    fn raw_name(&mut self)->io::Result<String>{
        let n=self.count(MAX_NAME)?;
        if n as u64>self.remaining{return Err(invalid("truncated name"));}
        let mut b=vec![0;n];self.get(&mut b)?;
        String::from_utf8(b).map_err(|_|invalid("invalid identifier UTF-8"))
    }
    fn name(&mut self)->io::Result<String>{
        let s=self.raw_name()?;
        if !identifier(&s){return Err(invalid("invalid catalog identifier"));}Ok(s)
    }
    fn object_name(&mut self)->io::Result<String>{
        let s=self.raw_name()?;
        if crate::sql::object_parts(&s).is_none(){return Err(invalid("invalid persistent object key"));}Ok(s)
    }
    fn finish(mut self)->io::Result<()>{
        if self.remaining!=0{return Err(invalid("unexpected snapshot payload"));}
        let mut digest=[0;8];self.inner.read_exact(&mut digest)?;
        if u64::from_le_bytes(digest)!=self.hash{return Err(invalid("snapshot checksum mismatch"));}
        let mut extra=[0;1];
        if self.inner.read(&mut extra)?!=0{return Err(invalid("trailing snapshot bytes"));}
        Ok(())
    }
}
fn identifier(s:&str)->bool{
    s.len()<=MAX_NAME&&crate::sql::catalog_identifier(s)
}
fn write_schemas<W:Write>(e:&mut Encoder<W>,schemas:&BTreeSet<String>)->io::Result<()>{
    if schemas.len()>1024{return Err(invalid("schema limit"));}
    e.count(schemas.len())?;
    for name in schemas{
        if !crate::sql::schema_name_valid(name){return Err(invalid("invalid schema name"));}
        e.name(name)?;
    }
    Ok(())
}
fn read_schemas<R:Read>(d:&mut Decoder<R>)->io::Result<BTreeSet<String>>{
    let n=d.count(1024)?;let mut schemas=BTreeSet::new();
    for _ in 0..n{
        let name=d.name()?;
        if !crate::sql::schema_name_valid(&name)||!schemas.insert(name){return Err(invalid("invalid or duplicate schema"));}
    }
    Ok(schemas)
}
fn validate_object_schemas(catalog:&BTreeMap<String,Entry>,aliases:&BTreeMap<String,LogicalType>,schemas:&BTreeSet<String>)->io::Result<()>{
    for name in catalog.keys().chain(aliases.keys()){
        let (schema,_)=crate::sql::object_parts(name).ok_or_else(||invalid("invalid object name"))?;
        if schema!="main"&&!schemas.contains(schema){return Err(invalid("object references unknown schema"));}
    }
    Ok(())
}
fn valid(words:Option<&[u64]>,i:usize)->bool{
    words.map_or(true,|w|w[i/64]&(1u64<<(i%64))!=0)
}
fn write_valid<W:Write>(e:&mut Encoder<W>,c:&Column)->io::Result<()>{
    if let Some(words)=c.validity_words(){
        e.u8(1)?;
        for &w in words{e.u64(w)?;}
    }else{e.u8(0)?;}
    Ok(())
}
fn read_valid<R:Read>(d:&mut Decoder<R>,n:usize)->io::Result<Option<Vec<u64>>>{
    match d.u8()?{
        0=>Ok(None),
        1=>{
            let count=n/64+usize::from(n%64!=0);
            let mut words=Vec::with_capacity(count);
            for _ in 0..count{words.push(d.u64()?);}
            if n%64!=0&&words.last().is_some_and(|&w|w>>(n%64)!=0){
                return Err(invalid("nonzero validity padding"));
            }
            Ok(Some(words))
        }
        _=>Err(invalid("invalid validity flag")),
    }
}

/// Each block is independently encoded: null, constant, affine,
/// compact dictionary, or raw signed i64. NULL payloads are normalized.
fn write_column<W:Write>(e:&mut Encoder<W>,c:&Column,quadratic:bool)->io::Result<()>{
    let Some((lo,hi))=c.range() else{return e.u8(0);};
    if lo==hi{e.u8(1)?;e.i64(lo)?;return write_valid(e,c);}
    if let Some((base,step))=c.affine_parameters(){
        e.u8(2)?;e.i64(base)?;return e.i64(step);
    }
    if quadratic{
        if let Some((a,b,d))=c.quadratic_parameters(){
            e.u8(5)?;e.i64(a)?;e.i64(b)?;return e.i64(d);
        }
    }
    if let Some((dict,codes))=c.dictionary_parts(){
        // A selected vector can reference a large parent dictionary.
        // Persist only referenced valid entries, never the whole parent.
        let mut remap=BTreeMap::<u16,u16>::new();
        let mut values=Vec::new();
        let mut packed=Vec::with_capacity(c.len());
        for (i,&code) in codes.iter().enumerate(){
            if !valid(c.validity_words(),i){packed.push(0);continue;}
            let next=u16::try_from(values.len()).map_err(|_|invalid("dictionary size"))?;
            let id=*remap.entry(code).or_insert_with(||{values.push(dict[usize::from(code)]);next});
            packed.push(id);
        }
        e.u8(3)?;e.count(values.len())?;write_valid(e,c)?;
        for value in values{e.i64(value)?;}
        for code in packed{e.u16(code)?;}
        return Ok(());
    }
    e.u8(4)?;write_valid(e,c)?;
    if let Some(values)=c.flat_values(){
        for (i,&v) in values.iter().enumerate(){e.i64(if valid(c.validity_words(),i){v}else{0})?;}
    }else{
        for i in 0..c.len(){e.i64(c.get(i).unwrap_or(0))?;}
    }
    Ok(())
}
fn read_column<R:Read>(d:&mut Decoder<R>,n:usize)->Result<Column,DatabaseError>{
    let tag=d.u8()?;
    read_column_tag(d,n,tag)
}
fn read_column_tag<R:Read>(d:&mut Decoder<R>,n:usize,tag:u8)->Result<Column,DatabaseError>{
    Ok(match tag{
        0=>Column::constant(None,n),
        1=>{
            let v=d.i64()?;let mask=read_valid(d,n)?;
            if mask.is_none(){Column::constant(Some(v),n)}
            else{Column::from_nullable((0..n).map(|i|valid(mask.as_deref(),i).then_some(v)).collect())}
        }
        2=>{
            let a=d.i64()?;let b=d.i64()?;
            Column::affine(a,b,n).map_err(QueryError::from)?
        }
        3=>{
            let count=d.count(n)?;
            if count==0{return Err(invalid("empty dictionary").into());}
            let mask=read_valid(d,n)?;
            let mut values=Vec::with_capacity(count);
            for _ in 0..count{values.push(d.i64()?);}
            let mut codes=Vec::with_capacity(n);
            for i in 0..n{
                let code=d.u16()?;
                if valid(mask.as_deref(),i){
                    if usize::from(code)>=count{return Err(invalid("dictionary code out of range").into());}
                    codes.push(Some(code));
                }else{codes.push(None);}
            }
            Column::dictionary(values,codes).map_err(QueryError::from)?
        }
        4=>{
            let mask=read_valid(d,n)?;
            if mask.is_none(){
                let mut values=Vec::with_capacity(n);for _ in 0..n{values.push(d.i64()?);}
                Column::from_values(values)
            }else{
                let mut values=Vec::with_capacity(n);
                for i in 0..n{let v=d.i64()?;values.push(valid(mask.as_deref(),i).then_some(v));}
                Column::from_nullable(values)
            }
        }
        5=>{
            let a=d.i64()?;let b=d.i64()?;let c=d.i64()?;
            Column::quadratic(a,b,c,n).map_err(QueryError::from)?
        }
        _=>return Err(invalid("unknown column encoding").into()),
    })
}
fn charge_cells(remaining:&mut usize,rows:usize,width:usize)->io::Result<()>{
    let n=rows.checked_mul(width).ok_or_else(||invalid("cell count overflow"))?;
    *remaining=remaining.checked_sub(n).ok_or_else(||invalid("snapshot logical cell limit"))?;
    Ok(())
}
#[derive(Clone)]
struct Page {offset:u64,length:u64,hash_before:u64,hash_after:u64,rows:usize,
    summary:Option<Arc<[ColumnSummary]>>,
}
// Avoid per-column metadata amplification for very small row groups.
fn summarize(block:&PredicateBlock)->Option<Arc<[ColumnSummary]>> {
    if block.row_count()<16{return None;}
    Some((0..block.column_count()).map(|i|
        ColumnSummary::from_column(block.column(i).expect("bound column")))
        .collect::<Vec<_>>().into())
}
struct Directory {
    file:Arc<Mutex<File>>,pages:Vec<Page>,ranges:Vec<Option<(i64,i64)>>,rows:usize,
    store:Option<([u8;16],u8)>,types:Arc<[LogicalType]>,text_count:usize,dictionary:Dictionary,
}
/// Share a validated directory and pin the immutable snapshot inode.
#[derive(Clone)]
pub(crate) struct DiskBlocks(Arc<Directory>);
impl DiskBlocks {
    pub(crate) fn len(&self)->usize {self.0.pages.len()}
    pub(crate) fn same_directory(&self,other:&Self)->bool{Arc::ptr_eq(&self.0,&other.0)}
    // A shared inode handle and exact immutable extents certify equal
    // decoded physical coordinates even when DROP/UPDATE reorders pages.
    pub(crate) fn matching_page_ordinals(&self,old:&Self)->Vec<Option<usize>>{
        if !Arc::ptr_eq(&self.0.file,&old.0.file){return Vec::new();}
        let key=|p:&Page|(p.offset,p.length,p.hash_before,p.hash_after,p.rows);
        let positions=old.0.pages.iter().enumerate().map(|(i,p)|(key(p),i)).collect::<BTreeMap<_,_>>();
        self.0.pages.iter().map(|p|positions.get(&key(p)).copied()).collect()
    }
    /// Keep a certified subset of existing physical page references.
    /// The caller accumulates ranges from the retained decoded blocks
    /// while evaluating the mutation, before publishing any changes.
    pub(crate) fn subset(&self,ids:&[usize],ranges:Vec<Option<(i64,i64)>>)
        ->Result<Self,QueryError>
    {
        if ranges.len()!=self.0.ranges.len() || ids.windows(2).any(|p|p[0]>=p[1]) {
            return Err(QueryError::InvalidBindings);
        }
        let mut pages=Vec::with_capacity(ids.len());let mut rows=0usize;
        for &id in ids {
            let page=self.0.pages.get(id).ok_or(QueryError::InvalidBindings)?.clone();
            rows=rows.checked_add(page.rows).ok_or(QueryError::Overflow)?;
            pages.push(page);
        }
        Ok(Self(Arc::new(Directory{file:self.0.file.clone(),pages,ranges,rows,store:self.0.store,types:self.0.types.clone(),text_count:self.0.text_count,dictionary:self.0.dictionary.clone()})))
    }
    pub(crate) fn summary(&self,id:usize)->Option<&[ColumnSummary]> {
        self.0.pages.get(id)?.summary.as_deref()
    }
    pub(crate) fn page_rows(&self,id:usize)->Option<usize>{self.0.pages.get(id).map(|p|p.rows)}
    pub(crate) fn rows(&self)->usize {self.0.rows}
    pub(crate) fn range(&self,col:usize)->Option<(i64,i64)> {
        self.0.ranges.get(col).copied().flatten()
    }
    pub(crate) fn load(&self,id:usize)->Result<PredicateBlock,QueryError> {
        self.read(id).map_err(|e|QueryError::Storage(format!("{e:?}")))
    }
    fn read(&self,id:usize)->Result<PredicateBlock,DatabaseError> {
        let page=self.0.pages.get(id).ok_or_else(||invalid("invalid page index"))?;
        let mut file=self.0.file.lock().map_err(|_|invalid("snapshot file lock poisoned"))?;
        file.seek(SeekFrom::Start(page.offset))?;
        let mut d=Decoder{inner:BufReader::new(&mut *file),hash:page.hash_before,remaining:page.length};
        let n=d.count(BLOCK_ROWS)?;
        if n!=page.rows{return Err(invalid("page row count changed").into());}
        let mut columns=Vec::with_capacity(self.0.ranges.len());
        let mut depths=Vec::with_capacity(self.0.ranges.len());
        for _ in &self.0.ranges{
            let tag=d.u8()?;
            let (column,depth)=if matches!(tag,6|7){
                residual::read(&mut d,n,tag,&columns,&depths)?
            }else{(read_column_tag(&mut d,n,tag)?,0)};
            columns.push(column);depths.push(depth);
        }
        if d.remaining!=0 || d.hash!=page.hash_after {
            return Err(invalid("snapshot page checksum mismatch").into());
        }
        let lane_types=crate::wide::lane_types(&self.0.types);
        if !validate_blob_keys(&self.0.types,&columns,&self.0.dictionary)||!crate::wide::validate_pairs(&self.0.types,&columns) || columns.iter().zip(&lane_types).any(|(c,t)|!crate::text::valid_range(*t,c.range(),self.0.dictionary.count_for(*t))){
            return Err(invalid("page value outside logical type").into());
        }
        if let Some(summary)=&page.summary{
            if columns.len()!=summary.len() || columns.iter().zip(summary.iter())
                .any(|(c,s)|!s.agrees_with(ColumnSummary::from_column(c))){
                return Err(invalid("page index metadata mismatch").into());
            }
        }
        Ok(PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?)
    }
}
fn read_types<R:Read>(d:&mut Decoder<R>,width:usize,typed:bool)->io::Result<Vec<LogicalType>>{
    if !typed{return Ok(vec![LogicalType::BigInt;width]);}
    (0..width).map(|_|{
        let tag=d.u8()?;
        if tag==25{return Err(invalid("legacy hexadecimal BLOB snapshot requires logical export and reimport"));}
        if tag==43{
            let size=d.count(crate::nested::MAX_CATALOG_SCHEMA_BYTES)?;
            if size as u64>d.remaining{return Err(invalid("truncated nested schema"));}
            let mut bytes=vec![0;size];d.get(&mut bytes)?;
            let schema=crate::nested::NestedType::decode_schema(&bytes).map_err(|_|invalid("invalid nested schema"))?;
            return crate::nested::intern_catalog_schema(&schema).map_err(|_|invalid("nested schema limit"));
        }
        if tag==40{
            let k=u16::from_be_bytes([d.u8()?,d.u8()?]);let v=u16::from_be_bytes([d.u8()?,d.u8()?]);
            let t=LogicalType::Map(k,v);
            if t.map_children().is_none(){return Err(invalid("invalid MAP child type"));}
            return Ok(t);
        }
        if tag==37||tag==38{
            let width=d.u8()?;let scale=d.u8()?;
            let ty=crate::numeric::DecimalType::new(width,scale).map_err(|_|invalid("invalid DECIMAL sequence parameters"))?;
            if tag==37{return Ok(LogicalType::DecimalList(ty));}
            let n=d.u64()?;
            if n==0||n>crate::list::MAX_ELEMENTS as u64{return Err(invalid("invalid ARRAY dimension"));}
            return Ok(LogicalType::DecimalArray(ty,n as u32));
        }
        if matches!(tag,28|30|32|34|36|42){
            let n=d.u64()?;
            if n==0||n>crate::list::MAX_ELEMENTS as u64{return Err(invalid("invalid ARRAY dimension"));}
            return Ok(match tag{30=>LogicalType::TextArray(n as u32),32=>LogicalType::BoolArray(n as u32),34=>LogicalType::FloatArray(n as u32),36=>LogicalType::DoubleArray(n as u32),42=>LogicalType::UBigIntArray(n as u32),_=>LogicalType::BigIntArray(n as u32)});
        }
        if tag==14{
            let width=d.u8()?;let scale=d.u8()?;
            return crate::numeric::DecimalType::new(width,scale).map(LogicalType::Decimal)
                .map_err(|_|invalid("invalid DECIMAL type parameters"));
        }
        LogicalType::from_tag(tag).ok_or_else(||invalid("invalid logical type tag"))
    }).collect()
}
fn write_type<W:Write>(e:&mut Encoder<W>,ty:LogicalType)->io::Result<()>{
    e.u8(ty.tag())?;
    if let LogicalType::Nested(bytes)=ty{
        crate::nested::catalog_schema(ty).map_err(|_|invalid("invalid nested schema"))?;
        e.count(bytes.len())?;e.put(bytes)?;return Ok(());
    }
    if let LogicalType::Map(k,v)=ty{
        if ty.map_children().is_none(){return Err(invalid("invalid MAP child type"));}
        for b in k.to_be_bytes().into_iter().chain(v.to_be_bytes()){e.u8(b)?;}
        return Ok(());
    }
    if let Some(d)=match ty{LogicalType::Decimal(d)=>Some(d),_=>ty.decimal_element()}{e.u8(d.width())?;e.u8(d.scale())?;}
    if let Some(n)=ty.array_length(){if n==0||n as usize>crate::list::MAX_ELEMENTS{return Err(invalid("invalid ARRAY dimension"));}e.u64(u64::from(n))?;}
    Ok(())
}
fn write_dictionary<W:Write>(e:&mut Encoder<W>,entry:&Entry)->io::Result<()>{
    if entry.types.contains(&LogicalType::Varchar){
        e.count(entry.dictionary.len())?;
        for s in entry.dictionary.values(){e.count(s.len())?;e.put(s.as_bytes())?;}
    }
    if entry.types.iter().any(|t|matches!(t,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_))){write_binary_dictionary(e,&entry.dictionary)?;}
    Ok(())
}
fn read_dictionary<R:Read>(d:&mut Decoder<R>,types:&[LogicalType])->io::Result<Dictionary>{
    let mut dictionary=Dictionary::default();
    if types.contains(&LogicalType::Varchar){
        let n=d.count(crate::text::MAX_ENTRIES)?;
        let mut remaining=crate::text::MAX_BYTES;
        for i in 0..n{
            let size=d.count(remaining)?;remaining-=size;
            if size as u64>d.remaining{return Err(invalid("truncated text dictionary"));}
            let mut bytes=vec![0;size];d.get(&mut bytes)?;
            let s=String::from_utf8(bytes).map_err(|_|invalid("invalid dictionary UTF-8"))?;
            if dictionary.intern(&s).map_err(|_|invalid("dictionary limit"))? != i as i64{
                return Err(invalid("duplicate text dictionary value"));
            }
        }
    }
    if types.iter().any(|t|matches!(t,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_))){read_binary_dictionary(d,&mut dictionary)?;}
    Ok(dictionary)
}
// Front-code consecutive binary dictionary entries only when the
// certified shared prefix saves more bytes than its length field.
// IDs and reconstructed raw values remain unchanged.
const BINARY_PREFIX_FLAG:u64=1u64<<63;
fn write_binary_dictionary<W:Write>(e:&mut Encoder<W>,dictionary:&Dictionary)->io::Result<()>{
    e.count(dictionary.blob_len())?;
    let mut previous:&[u8]=&[];
    for bytes in dictionary.blob_values(){
        let prefix=previous.iter().zip(bytes.iter()).take_while(|(a,b)|a==b).count();
        if prefix>8{
            e.u64(BINARY_PREFIX_FLAG|bytes.len() as u64)?;
            e.count(prefix)?;e.put(&bytes[prefix..])?;
        }else{e.count(bytes.len())?;e.put(bytes)?;}
        previous=bytes;
    }
    Ok(())
}
fn read_binary_dictionary<R:Read>(d:&mut Decoder<R>,dictionary:&mut Dictionary)->io::Result<()>{
    let n=d.count(crate::text::MAX_ENTRIES)?;
    let mut remaining=crate::text::MAX_BYTES;
    for id in 0..n{
        let record=d.u64()?;
        let size=usize::try_from(record&!BINARY_PREFIX_FLAG).map_err(|_|invalid("binary size overflow"))?;
        if size>remaining{return Err(invalid("binary dictionary byte limit"));}
        remaining-=size;
        let mut bytes=Vec::with_capacity(size);
        if record&BINARY_PREFIX_FLAG!=0{
            let prefix=d.count(size)?;
            let previous=id.checked_sub(1).and_then(|i|dictionary.get_blob(i as i64)).ok_or_else(||invalid("missing binary prefix base"))?;
            if prefix<=8||prefix>previous.len(){return Err(invalid("invalid binary prefix certificate"));}
            bytes.extend_from_slice(&previous[..prefix]);
        }
        let suffix=size-bytes.len();
        if suffix as u64>d.remaining{return Err(invalid("truncated binary dictionary"));}
        let offset=bytes.len();bytes.resize(size,0);d.get(&mut bytes[offset..])?;
        if dictionary.intern_blob(&bytes).map_err(|_|invalid("binary dictionary limit"))?!=id as i64{
            return Err(invalid("duplicate binary dictionary value"));
        }
    }
    Ok(())
}
// Defaults are native physical coordinates with the same dictionary
// and logical type certificate as data pages. No page codec changes.
fn validate_blob_keys(types:&[LogicalType],columns:&[crate::predicate::Column],dictionary:&Dictionary)->bool{
    for (i,t) in types.iter().enumerate(){
        if !matches!(t,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)){continue;}
        let Some(c)=columns.get(crate::wide::start(types,i))else{return false;};
        let mut checked=std::collections::BTreeSet::new();
        for row in 0..c.len(){
            if let Some(id)=c.get(row){
                if checked.insert(id)&&!dictionary.get_blob(id).is_some_and(|b|crate::list::valid_binary_for(*t,b)){return false;}
            }
        }
    }
    true
}
fn validate_defaults(types:&[LogicalType],dictionary:&Dictionary,defaults:&[Option<i64>])->io::Result<()>{
    let lanes=crate::wide::lane_types(types);
    if lanes.len()!=defaults.len()||lanes.iter().zip(defaults).any(|(&t,&v)|
        !crate::text::valid_range(t,v.map(|x|(x,x)),dictionary.count_for(t))||
        (t.is_float()&&v.is_some_and(|x|!crate::numeric::canonical_key(t,x)))||
        (matches!(t,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_))&&v.is_some_and(|x|!dictionary.get_blob(x).is_some_and(|b|crate::list::valid_binary_for(t,b))))){
        return Err(invalid("default outside logical domain"));
    }
    let mut start=0;
    for t in types{
        if t.is_wide(){
            if defaults[start].is_some()!=defaults[start+1].is_some(){return Err(invalid("wide default NULL mismatch"));}
            if let LogicalType::Decimal(d)=*t{
                if defaults[start].is_some_and(|h|crate::numeric::decode_decimal(d,h,defaults[start+1]).is_none()){
                    return Err(invalid("DECIMAL default outside precision"));
                }
            }
            start+=2;
        }else{start+=1;}
    }
    Ok(())
}
fn write_defaults<W:Write>(e:&mut Encoder<W>,entry:&Entry)->io::Result<()>{
    validate_defaults(&entry.types,&entry.dictionary,&entry.defaults)?;
    for v in &entry.defaults{
        if let Some(v)=v{e.u8(1)?;e.i64(*v)?;}else{e.u8(0)?;}
    }
    Ok(())
}
fn read_defaults<R:Read>(d:&mut Decoder<R>,types:&[LogicalType],dictionary:&Dictionary,enabled:bool)
    ->io::Result<Vec<Option<i64>>>
{
    let width=crate::wide::width(types);
    if width>256{return Err(invalid("default schema width limit"));}
    if !enabled{return Ok(vec![None;width]);}
    let mut defaults=Vec::with_capacity(width);
    for _ in 0..width{
        defaults.push(match d.u8()?{0=>None,1=>Some(d.i64()?),_=>return Err(invalid("invalid default tag"))});
    }
    validate_defaults(types,dictionary,&defaults)?;
    Ok(defaults)
}
fn write_not_null<W:Write>(e:&mut Encoder<W>,entry:&Entry)->io::Result<()>{
    if entry.not_null.len()!=entry.types.len(){return Err(invalid("invalid NOT NULL schema"));}
    for &flag in &entry.not_null{e.u8(u8::from(flag))?;}
    Ok(())
}
fn read_not_null<R:Read>(d:&mut Decoder<R>,width:usize,enabled:bool)->io::Result<Vec<bool>>{
    if !enabled{return Ok(vec![false;width]);}
    (0..width).map(|_|match d.u8()?{0=>Ok(false),1=>Ok(true),_=>Err(invalid("invalid NOT NULL tag"))}).collect()
}
fn write_checks<W:Write>(e:&mut Encoder<W>,entry:&Entry)->io::Result<()>{
    if entry.checks.len()>crate::sql::MAX_CHECKS{return Err(invalid("CHECK count limit"));}
    e.count(entry.checks.len())?;
    for s in &entry.checks{
        if s.len()>crate::sql::MAX_CHECK_BYTES{return Err(invalid("CHECK expression length limit"));}
        e.count(s.len())?;e.put(s.as_bytes())?;
    }
    Ok(())
}
fn read_checks<R:Read>(d:&mut Decoder<R>,enabled:bool)->io::Result<Vec<String>>{
    if !enabled{return Ok(Vec::new());}
    let count=d.count(crate::sql::MAX_CHECKS)?;
    let mut checks=Vec::with_capacity(count);
    for _ in 0..count{
        let n=d.count(crate::sql::MAX_CHECK_BYTES)?;
        if n as u64>d.remaining{return Err(invalid("truncated CHECK expression"));}
        let mut bytes=vec![0;n];d.get(&mut bytes)?;
        checks.push(String::from_utf8(bytes).map_err(|_|invalid("invalid CHECK UTF-8"))?);
    }
    Ok(checks)
}
fn write_keys<W:Write>(e:&mut Encoder<W>,entry:&Entry)->Result<(),DatabaseError>{
    super::validate_key_schema(&entry.keys,entry.types.len(),&entry.not_null)?;
    e.count(entry.keys.len())?;
    for key in &entry.keys{
        let tag=u8::from(key.primary)|(u8::from(key.deferred)<<1)|
            (u8::from(key.index_name.is_some())<<2)|(u8::from(!key.unique)<<3)|(u8::from(key.expressions.is_some())<<4);
        e.u8(tag)?;e.count(key.columns.len())?;
        for &i in &key.columns{e.count(i)?;}
        if let Some(name)=&key.index_name{e.name(name)?;}
        if let Some(expressions)=&key.expressions{
            e.count(expressions.len())?;
            for source in expressions{e.count(source.len())?;e.put(source.as_bytes())?;}
        }
    }
    Ok(())
}
fn read_keys<R:Read>(d:&mut Decoder<R>,flags:&[bool],enabled:bool)->Result<Vec<super::KeyConstraint>,DatabaseError>{
    if !enabled{return Ok(Vec::new());}
    let count=d.count(crate::sql::MAX_KEYS)?;
    let mut keys=Vec::with_capacity(count);
    for _ in 0..count{
        // Tags 0 and 1 retain the exact legacy encoding; tags 2 and
        // 3 add deferred UNIQUE/PRIMARY KEY without layout changes.
        let tag=d.u8()?;
        if !matches!(tag,0..=4|12|20|28){return Err(invalid("invalid key tag").into());}
        let primary=tag&1!=0;let deferred=tag&2!=0;let unique=tag&8==0;
        let n=d.count(if tag&16!=0{256}else{crate::sql::MAX_KEY_COLUMNS})?;
        let columns=(0..n).map(|_|d.count(flags.len().saturating_sub(1))).collect::<io::Result<Vec<_>>>()?;
        let index_name=if tag&4!=0{Some(d.name()?)}else{None};
        let expressions=if tag&16!=0{
            let n=d.count(crate::sql::MAX_KEY_COLUMNS)?;
            let mut expressions=Vec::with_capacity(n);
            for _ in 0..n{
                let len=d.count(crate::sql::MAX_CHECK_BYTES)?;
                if len as u64>d.remaining{return Err(invalid("truncated index expression").into());}
                let mut bytes=vec![0;len];d.get(&mut bytes)?;
                expressions.push(String::from_utf8(bytes).map_err(|_|invalid("invalid index expression UTF-8"))?);
            }
            Some(expressions)
        }else{None};
        keys.push(super::KeyConstraint{columns,primary,deferred,index_name,unique,expressions});
    }
    super::validate_key_schema(&keys,flags.len(),flags)?;
    Ok(keys)
}
fn write_foreign<W:Write>(e:&mut Encoder<W>,entry:&Entry)->Result<(),DatabaseError>{
    if entry.foreign.len()>crate::sql::MAX_KEYS{return Err(invalid("foreign key count limit").into());}
    e.count(entry.foreign.len())?;
    for f in &entry.foreign{
        e.object_name(&f.parent)?;e.count(f.columns.len())?;
        for c in &f.columns{e.name(c)?;}
        for c in &f.referenced{e.name(c)?;}
    }
    Ok(())
}
fn read_foreign<R:Read>(d:&mut Decoder<R>,enabled:bool)->Result<Vec<crate::sql::ForeignSpec>,DatabaseError>{
    if !enabled{return Ok(Vec::new());}
    let count=d.count(crate::sql::MAX_KEYS)?;
    let mut out=Vec::new();
    for _ in 0..count{
        let parent=d.object_name()?;let width=d.count(crate::sql::MAX_KEY_COLUMNS)?;
        let columns=(0..width).map(|_|d.name()).collect::<io::Result<Vec<_>>>()?;
        let referenced=(0..width).map(|_|d.name()).collect::<io::Result<Vec<_>>>()?;
        out.push(crate::sql::ForeignSpec{columns,parent,referenced});
    }
    Ok(out)
}
fn encode<W:Write>(db:&Database,output:W,meta:Option<SnapshotMeta>)->Result<(),DatabaseError>{
    encode_selected(db,output,meta,None)
}
// A selected table uses the same canonical bytes and global named-type
// definitions, but flags are determined only by the selected catalog.
// Unrelated table metadata cannot alter its fingerprint.
fn encode_selected<W:Write>(db:&Database,output:W,meta:Option<SnapshotMeta>,table:Option<&str>)->Result<(),DatabaseError>{
    let entries=||db.catalog.iter().filter(|(name,_)|table.map_or(true,|t|name.as_str()==t));
    let mut e=Encoder::new(output);
    let scoped=!db.schemas.is_empty();
    let named=scoped||!db.type_aliases.is_empty();
    let foreign=named||entries().any(|(_,e)|!e.foreign.is_empty());
    let keys=foreign||entries().any(|(_,e)|!e.keys.is_empty());
    let checks=keys||entries().any(|(_,e)|!e.checks.is_empty());
    let constraints=checks||entries().any(|(_,e)|e.not_null.iter().any(|&v|v));
    let defaults=constraints||entries().any(|(_,e)|e.defaults.iter().any(Option::is_some));
    let typed=defaults||entries().any(|(_,e)|e.types.iter().any(|t|*t!=LogicalType::BigInt));
    if let Some(meta)=meta {
        e.put(if scoped{SCHEMA_JOURNALED}else if named{TYPE_JOURNALED}else if foreign{FK_JOURNALED}else if keys{KEY_JOURNALED}else if checks{CHECK_JOURNALED}else if constraints{CONSTRAINT_JOURNALED}else if defaults{DEFAULT_JOURNALED}else if typed{TYPED_JOURNALED}else{JOURNALED_MAGIC})?;e.put(&meta.id)?;e.u64(meta.sequence)?;
    }else{e.put(if scoped{SCHEMA_SNAPSHOT}else if named{TYPE_SNAPSHOT}else if foreign{FK_SNAPSHOT}else if keys{KEY_SNAPSHOT}else if checks{CHECK_SNAPSHOT}else if constraints{CONSTRAINT_SNAPSHOT}else if defaults{DEFAULT_SNAPSHOT}else if typed{TYPED_SNAPSHOT}else{MAGIC})?;}
    if named{write_type_aliases(&mut e,&db.type_aliases)?;}
    if scoped{write_schemas(&mut e,&db.schemas)?;}
    e.count(entries().count())?;
    let mut remaining=MAX_CELLS;
    for (name,entry) in entries(){
        charge_cells(&mut remaining,entry.rows,entry.table.column_count())?;
        e.object_name(name)?;e.count(entry.names.len())?;
        for c in &entry.names{e.name(c)?;}
        if typed{for &t in &entry.types{write_type(&mut e,t)?;}}
        write_dictionary(&mut e,entry)?;
        if defaults{write_defaults(&mut e,entry)?;}
        if constraints{write_not_null(&mut e,entry)?;}
        if checks{write_checks(&mut e,entry)?;}
        if keys{write_keys(&mut e,entry)?;}
        if foreign{write_foreign(&mut e,entry)?;}
        e.count(entry.rows)?;e.count(entry.table.block_count())?;
        let mut observed=0usize;
        for id in 0..entry.table.block_count(){
            let block=entry.table.block_at(id)?;
            let n=block.row_count();
            if n==0||n>BLOCK_ROWS||block.column_count()!=entry.table.column_count(){
                return Err(invalid("invalid block shape").into());
            }
            observed=observed.checked_add(n).ok_or_else(||invalid("row count overflow"))?;
            e.count(n)?;
            for i in 0..block.column_count(){write_column(&mut e,block.column(i).expect("bound column"),false)?;}
        }
        if observed!=entry.rows{return Err(invalid("catalog row count mismatch").into());}
    }
    e.finish()?;
    Ok(())
}
// Compare staged SQL and replayed SQL using the existing canonical snapshot
// encoder, without writing another full checkpoint to disk.
impl Database{
    pub(crate) fn paired_snapshot_digest(&self,max:u64)->Result<[u8;32],DatabaseError>{
        Ok(self.paired_catalog_digest(None,max)?.0)
    }
    /// Return None for a missing base table. Report actual encoded bytes
    /// so callers can share one total work budget across table digests.
    pub(crate) fn paired_table_digest(&self,name:&str,max:u64)->Result<Option<([u8;32],u64)>,DatabaseError>{
        if !self.catalog.contains_key(name){return Ok(None);}
        self.paired_catalog_digest(Some(name),max).map(Some)
    }
    fn paired_catalog_digest(&self,table:Option<&str>,max:u64)->Result<([u8;32],u64),DatabaseError>{
        paired_digest(max,|sink|encode_selected(self,sink,None,table))
    }
    /// Fingerprint one ordered set of logical BIGINT lanes and the entire
    /// table schema. Row count, block boundaries and validity bits are
    /// included. Other column values are deliberately excluded.
    pub(crate) fn paired_column_digest(&self,name:&str,columns:&BTreeSet<String>,max:u64)
        ->Result<Option<([u8;32],u64)>,DatabaseError>{
        let Some(entry)=self.catalog.get(name)else{return Ok(None);};
        if columns.is_empty()||entry.types.iter().any(|t|*t!=LogicalType::BigInt)||
            !entry.keys.is_empty()||!entry.checks.is_empty()||!entry.foreign.is_empty(){
            return Ok(None);
        }
        let mut lanes=Vec::with_capacity(columns.len());
        for column in columns{
            let mut found=entry.names.iter().enumerate().filter(|(_,n)|*n==column);
            let Some((i,_))=found.next()else{return Ok(None);};
            if found.next().is_some(){return Ok(None);}
            lanes.push(i);
        }
        paired_digest(max,|sink|{
            let mut e=Encoder::new(sink);
            e.put(b"RDCOLP01")?;
            write_type_aliases(&mut e,&self.type_aliases)?;
            e.object_name(name)?;
            e.count(entry.names.len())?;
            for (n,t) in entry.names.iter().zip(&entry.types){
                e.name(n)?;write_type(&mut e,*t)?;
            }
            write_defaults(&mut e,entry)?;
            write_not_null(&mut e,entry)?;
            e.count(lanes.len())?;
            for &lane in &lanes{e.count(lane)?;}
            e.count(entry.rows)?;e.count(entry.table.block_count())?;
            let mut observed=0usize;
            for id in 0..entry.table.block_count(){
                let block=entry.table.block_at(id)?;
                let n=block.row_count();
                if n==0||n>BLOCK_ROWS||block.column_count()!=entry.names.len(){
                    return Err(invalid("invalid column scope block").into());
                }
                observed=observed.checked_add(n).ok_or_else(||invalid("row count overflow"))?;
                e.count(n)?;
                for &lane in &lanes{write_column(&mut e,block.column(lane).expect("bound column"),false)?;}
            }
            if observed!=entry.rows{return Err(invalid("column scope row count mismatch").into());}
            e.finish()?;Ok(())
        }).map(Some)
    }
}

struct PairedDigestSink{hash:sha2::Sha256,bytes:u64,max:u64}
impl Write for PairedDigestSink{
    fn write(&mut self,bytes:&[u8])->io::Result<usize>{
        use sha2::Digest;
        let n=self.bytes.checked_add(bytes.len() as u64).ok_or_else(||invalid("paired snapshot bytes"))?;
        if n>self.max{return Err(invalid("paired snapshot byte limit"));}
        self.hash.update(bytes);self.bytes=n;Ok(bytes.len())
    }
    fn flush(&mut self)->io::Result<()>{Ok(())}
}
fn paired_digest(max:u64,encode:impl FnOnce(&mut PairedDigestSink)->Result<(),DatabaseError>)
    ->Result<([u8;32],u64),DatabaseError>{
    use sha2::Digest;
    let mut sink=PairedDigestSink{hash:sha2::Sha256::new(),bytes:0,max};
    encode(&mut sink)?;
    Ok((sink.hash.finalize().into(),sink.bytes))

}

// V4 evidence fingerprints. The cache is tied to one immutable Database
// borrow: cached lanes cannot accidentally survive a SQL mutation.
#[derive(Clone,Debug,Eq,PartialEq)]
pub(crate) struct PairedBlockPins{
    pub(crate) schema:[u8;32],
    pub(crate) blocks:Vec<[u8;32]>,
}
impl PairedBlockPins{
    pub(crate) fn root(&self)->[u8;32]{
        use sha2::{Digest,Sha256};
        let mut h=Sha256::new();
        h.update(b"RDBLOCKS1");h.update(self.schema);
        h.update((self.blocks.len() as u64).to_le_bytes());
        for block in &self.blocks{h.update(block);}
        h.finalize().into()
    }
}
pub(crate) const MAX_PAIRED_BLOCK_PINS:usize=4096;
const MAX_PAIRED_CACHE_BYTES:usize=32*1024*1024;
/// Derived lane cache. The unified coordinator alone binds it to a
/// verified SQL generation. The codec is bounded and deterministic.
#[derive(Clone,Default,PartialEq,Eq)]
pub(crate) struct PairedLaneMemo{
    lanes:BTreeMap<(String,String),Arc<Vec<Option<[u8;32]>>>>,
}
impl PairedLaneMemo{

    pub(crate) fn is_empty(&self)->bool{self.lanes.is_empty()}
    /// Persist only the ordered keys and native lane digests. The caller
    /// provides the independently checked generation envelope.
    pub(crate) fn encode_memo(&self)->io::Result<Vec<u8>>{
        let mut bytes=Vec::new();
        let count=u32::try_from(self.lanes.len()).map_err(|_|invalid("lane memo count"))?;
        // Reserved count marker distinguishes sparse payloads from V1.
        bytes.extend_from_slice(&u32::MAX.to_le_bytes());
        bytes.extend_from_slice(&count.to_le_bytes());
        let mut retained=0usize;
        for ((table,column),pins) in &self.lanes{
            if !identifier(table)||!identifier(column)||pins.len()>MAX_PAIRED_BLOCK_PINS{
                return Err(invalid("lane memo key or pins"));
            }
            let charge=table.len().checked_add(column.len()).and_then(|n|n.checked_add(96))
                .and_then(|n|n.checked_add(pins.len().checked_mul(33)?))
                .ok_or_else(||invalid("lane memo bytes"))?;
            retained=retained.checked_add(charge).ok_or_else(||invalid("lane memo bytes"))?;
            if retained>MAX_PAIRED_CACHE_BYTES{return Err(invalid("lane memo limit"));}
            for name in [table,column]{
                bytes.extend_from_slice(&u32::try_from(name.len()).map_err(|_|invalid("lane memo name"))?.to_le_bytes());
                bytes.extend_from_slice(name.as_bytes());
            }
            bytes.extend_from_slice(&(pins.len() as u32).to_le_bytes());
            for pin in pins.iter(){
                match pin{
                    Some(digest)=>{bytes.push(1);bytes.extend_from_slice(digest);}
                    None=>bytes.push(0),
                }
            }
        }
        Ok(bytes)
    }
    pub(crate) fn decode_memo(mut bytes:&[u8])->io::Result<Self>{
        if bytes.len()>MAX_PAIRED_CACHE_BYTES{return Err(invalid("lane memo file limit"));}
        fn take<'a>(input:&mut &'a [u8],n:usize)->io::Result<&'a [u8]>{
            if n>input.len(){return Err(invalid("truncated lane memo"));}
            let (head,rest)=input.split_at(n);*input=rest;Ok(head)
        }
        fn number(input:&mut &[u8])->io::Result<usize>{
            Ok(u32::from_le_bytes(take(input,4)?.try_into().unwrap()) as usize)
        }
        fn name<'a>(input:&mut &'a [u8])->io::Result<&'a str>{
            let n=number(input)?;
            let s=std::str::from_utf8(take(input,n)?).map_err(|_|invalid("lane memo UTF-8"))?;
            if !identifier(s){return Err(invalid("lane memo name"));}
            Ok(s)
        }
        let marker=number(&mut bytes)?;
        let sparse=marker==u32::MAX as usize;
        let count=if sparse{number(&mut bytes)?}else{marker};
        if count>MAX_PAIRED_CACHE_BYTES/96{return Err(invalid("lane memo entry limit"));}
        let mut lanes=BTreeMap::new();let mut retained=0usize;
        for _ in 0..count{
            let table=name(&mut bytes)?;let column=name(&mut bytes)?;
            let n=number(&mut bytes)?;
            if n>MAX_PAIRED_BLOCK_PINS{return Err(invalid("lane memo block limit"));}
            retained=retained.checked_add(table.len()+column.len()+96+n*33)
                .ok_or_else(||invalid("lane memo size"))?;
            if retained>MAX_PAIRED_CACHE_BYTES{return Err(invalid("lane memo limit"));}
            let key=(table.to_owned(),column.to_owned());
            if lanes.last_key_value().is_some_and(|(previous,_)|previous>=&key){
                return Err(invalid("noncanonical or duplicate lane memo key"));
            }
            let mut pins=Vec::with_capacity(n);
            for _ in 0..n{
                let tag=if sparse{take(&mut bytes,1)?[0]}else{1};
                pins.push(match tag{
                    0=>None,
                    1=>Some(<[u8;32]>::try_from(take(&mut bytes,32)?).unwrap()),
                    _=>return Err(invalid("invalid lane memo pin tag")),
                });
            }
            lanes.insert(key,Arc::new(pins));
        }
        if !bytes.is_empty(){return Err(invalid("trailing lane memo bytes"));}
        Ok(Self{lanes})
    }
    pub(crate) fn invalidate(&mut self,tables:Option<&BTreeSet<String>>){
        match tables{
            Some(tables)=>self.lanes.retain(|(table,_),_|!tables.contains(table)),
            None=>self.lanes.clear(),
        }
    }
}
/// A bounded pre-mutation view. Resident blocks share immutable columns;
/// disk blocks share their validated file directory. No row payload is copied.
pub(crate) struct PairedMutationBefore{
    table:Table,
    names:Vec<String>,
}
impl PairedLaneMemo{
    pub(crate) fn prepare_table(&self,db:&Database,name:&str)->Option<PairedMutationBefore>{
        if !self.lanes.keys().any(|(table,_)|table==name){return None;}
        let entry=db.catalog.get(name)?;
        if entry.types.iter().any(|t|*t!=LogicalType::BigInt)||
            !entry.keys.is_empty()||!entry.checks.is_empty()||!entry.foreign.is_empty()||
            entry.table.block_count()>MAX_PAIRED_BLOCK_PINS||
            entry.table.blocks.len().checked_mul(entry.names.len())?>32768{
            return None;
        }
        Some(PairedMutationBefore{table:entry.table.query_view(cache_limit()).ok()?,names:entry.names.clone()})
    }
    /// Preserve a pin only when the old and new block at the same ordinal
    /// are provably identical native encoding inputs. A moved disk page
    /// cannot keep an ordinal-bound digest. Unknown shapes evict the table.
    pub(crate) fn advance_table(&mut self,db:&Database,name:&str,before:Option<PairedMutationBefore>){
        let Some((before,entry))=before.zip(db.catalog.get(name))else{
            self.lanes.retain(|(table,_),_|table!=name);return;
        };
        let next=&entry.table;
        if before.names!=entry.names||entry.types.iter().any(|t|*t!=LogicalType::BigInt)||
            !entry.keys.is_empty()||!entry.checks.is_empty()||!entry.foreign.is_empty()||
            next.block_count()>MAX_PAIRED_BLOCK_PINS{
            self.lanes.retain(|(table,_),_|table!=name);return;
        }
        let old=&before.table;
        let old_count=old.block_count();
        let new_count=next.block_count();
        let overlap=old_count.min(new_count);
        let old_disk=old.disk_count();let new_disk=next.disk_count();
        let mut disk_same=vec![false;overlap.min(old_disk).min(new_disk)];
        if let (Some(a),Some(b))=(old.disk_blocks(),next.disk_blocks()){
            // Same shared file handle and exact page metadata, not merely
            // an equal non-cryptographic checksum or a reused inode number.
            if Arc::ptr_eq(&a.0.file,&b.0.file)&&a.0.types==b.0.types{
                for (id,same) in disk_same.iter_mut().enumerate(){
                    let x=&a.0.pages[id];let y=&b.0.pages[id];
                    *same=x.offset==y.offset&&x.length==y.length&&x.rows==y.rows&&
                        x.hash_before==y.hash_before&&x.hash_after==y.hash_after;
                }
            }
        }
        self.lanes.retain(|(table,column),pins|{
            if table!=name{return true;}
            let Some(lane)=entry.names.iter().position(|n|n==column)else{return false;};
            if pins.len()!=old_count{return false;}
            let mut retained=Vec::with_capacity(new_count);
            for id in 0..new_count{
                let unchanged=id<overlap&&(disk_same.get(id).copied().unwrap_or(false)||
                    (id>=old_disk&&id>=new_disk&&{
                        let a=&old.blocks[id-old_disk];let b=&next.blocks[id-new_disk];
                        a.row_count()==b.row_count()&&a.column(lane).zip(b.column(lane))
                            .is_some_and(|(x,y)|x.same_immutable_encoding(y))
                    }));
                retained.push(if unchanged{pins[id]}else{None});
            }
            if retained.iter().all(Option::is_none){return false;}
            *pins=Arc::new(retained);true
        });
        // Insertions can enlarge retained sparse vectors. Keep the global
        // advisory memo within its original logical allocation bound.
        let mut used=0usize;
        self.lanes.retain(|(table,column),pins|{
            let n=table.len().saturating_add(column.len()).saturating_add(96)
                .saturating_add(pins.len().saturating_mul(33));
            if n>MAX_PAIRED_CACHE_BYTES.saturating_sub(used){return false;}
            used+=n;true
        });
    }
}

pub(crate) struct PairedBlockCache<'a>{
    db:&'a Database,
    lanes:BTreeMap<(String,String),Arc<Vec<[u8;32]>>>,
    warm:Option<&'a PairedLaneMemo>,
    schemas:BTreeMap<(String,BTreeSet<String>),[u8;32]>,
    retained:usize,
    pub(crate) bytes:u64,
    pub(crate) lane_blocks:usize,
    pub(crate) reused_lane_blocks:usize,
    pub(crate) warm_lane_blocks:usize,
}
impl<'a> PairedBlockCache<'a>{
    pub(crate) fn new(db:&'a Database)->Self{
        Self{db,lanes:BTreeMap::new(),warm:None,schemas:BTreeMap::new(),retained:0,bytes:0,
            lane_blocks:0,reused_lane_blocks:0,warm_lane_blocks:0}
    }
    pub(crate) fn with_warm(db:&'a Database,warm:&'a PairedLaneMemo)->Self{
        let mut cache=Self::new(db);cache.warm=Some(warm);cache
    }
    pub(crate) fn into_memo(self)->PairedLaneMemo{
        PairedLaneMemo{lanes:self.lanes.into_iter().map(|(key,pins)|{
            (key,Arc::new(pins.iter().copied().map(Some).collect()))
        }).collect()}
    }
    fn retain(&mut self,n:usize)->Result<(),DatabaseError>{
        let next=self.retained.checked_add(n).ok_or_else(||invalid("block fingerprint cache size"))?;
        if next>MAX_PAIRED_CACHE_BYTES{return Err(invalid("block fingerprint cache limit").into());}
        self.retained=next;Ok(())
    }
    fn spend(&mut self,n:u64,limit:u64)->Result<(),DatabaseError>{
        let next=self.bytes.checked_add(n).ok_or_else(||invalid("block fingerprint bytes"))?;
        if next>limit{return Err(invalid("block fingerprint byte limit").into());}
        self.bytes=next;Ok(())
    }
    pub(crate) fn fingerprint(&mut self,name:&str,columns:&BTreeSet<String>,limit:u64)
        ->Result<Option<PairedBlockPins>,DatabaseError>{
        use sha2::{Digest,Sha256};
        let db=self.db;
        let Some(entry)=db.catalog.get(name)else{return Ok(None);};
        let blocks=entry.table.block_count();
        if columns.is_empty()||columns.len()>4096||blocks>MAX_PAIRED_BLOCK_PINS||
            entry.types.iter().any(|t|*t!=LogicalType::BigInt)||
            !entry.keys.is_empty()||!entry.checks.is_empty()||!entry.foreign.is_empty(){
            return Ok(None);
        }
        let mut lanes=Vec::with_capacity(columns.len());
        for column in columns{
            let mut found=entry.names.iter().enumerate().filter(|(_,n)|*n==column);
            let Some((i,_))=found.next()else{return Ok(None);};
            if found.next().is_some(){return Ok(None);}
            lanes.push((column,i));
        }
        let schema_key=(name.to_owned(),columns.clone());
        let schema=if let Some(digest)=self.schemas.get(&schema_key){*digest}else{
            let (digest,bytes)=paired_digest(limit.saturating_sub(self.bytes),|sink|{
                let mut e=Encoder::new(sink);
                e.put(b"RDBSCM01")?;write_type_aliases(&mut e,&db.type_aliases)?;
                e.object_name(name)?;e.count(entry.names.len())?;
                for (n,t) in entry.names.iter().zip(&entry.types){
                    e.name(n)?;write_type(&mut e,*t)?;
                }
                write_defaults(&mut e,entry)?;write_not_null(&mut e,entry)?;
                e.count(lanes.len())?;for (_,i) in &lanes{e.count(*i)?;}
                e.count(entry.rows)?;e.count(blocks)?;e.finish()?;Ok(())
            })?;
            self.spend(bytes,limit)?;
            self.retain(name.len().saturating_add(columns.iter().map(|s|s.len().saturating_add(32)).sum::<usize>()).saturating_add(96))?;
            self.schemas.insert(schema_key,digest);digest
        };
        // One streaming native encoding per distinct (table,column,block).
        // Cache only digests, not decompressed vectors or query results.
        for (column,lane) in &lanes{
            let key=(name.to_owned(),(*column).clone());
            if self.lanes.contains_key(&key){
                self.reused_lane_blocks=self.reused_lane_blocks.saturating_add(blocks);continue;
            }
            self.retain(blocks.saturating_mul(33).saturating_add(name.len()).saturating_add(column.len()).saturating_add(96))?;
            let warm=self.warm.and_then(|m|m.lanes.get(&key)).filter(|p|p.len()==blocks);
            if let Some(pins)=warm.filter(|p|p.iter().all(Option::is_some)){
                self.lanes.insert(key,Arc::new(pins.iter().map(|p|p.expect("complete pins")).collect()));
                self.warm_lane_blocks=self.warm_lane_blocks.saturating_add(blocks);
                continue;
            }
            let mut pins=Vec::with_capacity(blocks);let mut observed=0usize;
            for id in 0..blocks{
                if let Some(digest)=warm.and_then(|p|p[id]){
                    // Row shape is available without loading a disk block.
                    let n=if id<entry.table.disk_count(){
                        entry.table.disk_blocks().and_then(|d|d.page_rows(id))
                    }else{entry.table.blocks.get(id-entry.table.disk_count()).map(|b|b.row_count())}
                        .ok_or_else(||invalid("cached block row count"))?;
                    if n==0||n>BLOCK_ROWS{return Err(invalid("cached block shape").into());}
                    observed=observed.checked_add(n).ok_or_else(||invalid("row count overflow"))?;
                    pins.push(digest);self.warm_lane_blocks=self.warm_lane_blocks.saturating_add(1);continue;
                }
                let block=entry.table.block_at(id)?;
                let n=block.row_count();
                if n==0||n>BLOCK_ROWS||block.column_count()!=entry.names.len(){
                    return Err(invalid("invalid fingerprint block shape").into());
                }
                observed=observed.checked_add(n).ok_or_else(||invalid("row count overflow"))?;
                let (digest,bytes)=paired_digest(limit.saturating_sub(self.bytes),|sink|{
                    let mut e=Encoder::new(sink);
                    e.put(b"RDBLAN01")?;e.count(id)?;e.count(n)?;
                    write_column(&mut e,block.column(*lane).expect("bound column"),false)?;
                    e.finish()?;Ok(())
                })?;
                self.spend(bytes,limit)?;
                pins.push(digest);self.lane_blocks=self.lane_blocks.saturating_add(1);
            }
            if observed!=entry.rows{return Err(invalid("block fingerprint row count mismatch").into());}
            self.lanes.insert(key,Arc::new(pins));
        }
        // Each ordered scope block is composed from the already hashed lanes.
        // Include position, count, and domain separation; schema pins bind
        // the lane names, types and ordering separately.
        let mut pins=Vec::with_capacity(blocks);
        let work=(blocks as u64).checked_mul(24u64.saturating_add(32u64.saturating_mul(lanes.len() as u64)))
            .ok_or_else(||invalid("block composition bytes"))?;
        self.spend(work,limit)?;
        let cached=lanes.iter().map(|(column,_)|{
            self.lanes.get(&(name.to_owned(),(*column).clone())).expect("cached lane")
        }).collect::<Vec<_>>();
        for id in 0..blocks{
            let mut h=Sha256::new();
            h.update(b"RDBSCP01");h.update((id as u64).to_le_bytes());h.update((lanes.len() as u64).to_le_bytes());
            for lane in &cached{h.update(lane[id]);}
            pins.push(h.finalize().into());
        }
        Ok(Some(PairedBlockPins{schema,blocks:pins}))
    }
}

fn decode<R:Read>(reader:R,size:u64,limits:Limits,file:Arc<Mutex<File>>)->Result<(Database,Option<SnapshotMeta>),DatabaseError>{
    let mut d=Decoder::new(reader,size)?;
    let mut magic=[0;8];d.get(&mut magic)?;
    let scoped=&magic==SCHEMA_SNAPSHOT||&magic==SCHEMA_JOURNALED;
    if &magic==SCHEMA_SNAPSHOT{magic=*TYPE_SNAPSHOT;}else if &magic==SCHEMA_JOURNALED{magic=*TYPE_JOURNALED;}
    let named=&magic==TYPE_SNAPSHOT||&magic==TYPE_JOURNALED;
    let has_foreign=named||&magic==FK_SNAPSHOT||&magic==FK_JOURNALED;
    let has_keys=has_foreign||&magic==KEY_SNAPSHOT||&magic==KEY_JOURNALED;
    let has_checks=has_keys||&magic==CHECK_SNAPSHOT||&magic==CHECK_JOURNALED;
    let has_constraints=has_checks||&magic==CONSTRAINT_SNAPSHOT||&magic==CONSTRAINT_JOURNALED;
    let has_defaults=has_constraints||&magic==DEFAULT_SNAPSHOT||&magic==DEFAULT_JOURNALED;
    let typed=has_defaults||&magic==TYPED_SNAPSHOT || &magic==TYPED_JOURNALED;
    let meta=if &magic==MAGIC || &magic==TYPED_SNAPSHOT||&magic==DEFAULT_SNAPSHOT||&magic==CONSTRAINT_SNAPSHOT||&magic==CHECK_SNAPSHOT||&magic==KEY_SNAPSHOT||&magic==FK_SNAPSHOT||&magic==TYPE_SNAPSHOT{None}
    else if &magic==JOURNALED_MAGIC || &magic==TYPED_JOURNALED||&magic==DEFAULT_JOURNALED||&magic==CONSTRAINT_JOURNALED||&magic==CHECK_JOURNALED||&magic==KEY_JOURNALED||&magic==FK_JOURNALED||&magic==TYPE_JOURNALED{
        let mut id=[0;16];d.get(&mut id)?;
        Some(SnapshotMeta{id,sequence:d.u64()?})
    }else{return Err(invalid("unsupported snapshot format or version").into());};
    let type_aliases=if named{read_type_aliases(&mut d)?}else{BTreeMap::new()};
    let schemas=if scoped{read_schemas(&mut d)?}else{BTreeSet::new()};
    let tables=d.count(limits.max_tables)?;
    let mut catalog=BTreeMap::new();let mut remaining=MAX_CELLS;
    for _ in 0..tables{
        let name=d.object_name()?;
        if catalog.contains_key(&name){return Err(invalid("duplicate table").into());}
        let width=d.count(256)?;
        if width==0{return Err(invalid("empty schema").into());}
        let mut names=Vec::with_capacity(width);
        let mut unique=BTreeSet::new();
        for _ in 0..width{
            let c=d.name()?;
            if !unique.insert(c.clone()){return Err(invalid("duplicate column").into());}
            names.push(c);
        }
        let types=read_types(&mut d,width,typed)?;
        let dictionary=read_dictionary(&mut d,&types)?;
        let defaults=read_defaults(&mut d,&types,&dictionary,has_defaults)?;
        let not_null=read_not_null(&mut d,types.len(),has_constraints)?;
        let checks=read_checks(&mut d,has_checks)?;
        let keys=read_keys(&mut d,&not_null,has_keys)?;
        let foreign=read_foreign(&mut d,has_foreign)?;
        let programs=super::compile_checks(&checks,&names,&types,&dictionary,None)?;
        let required=super::required_lanes(&types,&not_null);
        let lane_types=crate::wide::lane_types(&types);let width=lane_types.len();
        if width>256{return Err(invalid("physical schema width limit").into());}
        let rows=d.count(limits.max_table_rows)?;
        charge_cells(&mut remaining,rows,width)?;
        let blocks=d.count(rows)?;
        // Do not reserve a claimed block count before validating records.
        let mut pages=Vec::new();
        let mut ranges=vec![None::<(i64,i64)>;width];
        let mut observed=0usize;
        for _ in 0..blocks{
            let before=d.remaining;
            let offset=size-8-before;
            let hash_before=d.hash;
            let n=d.count(BLOCK_ROWS.min(rows-observed))?;
            if n==0{return Err(invalid("empty block").into());}
            observed+=n;
            // Validate paired NULL masks as well as native lane domains.
            let mut columns=Vec::with_capacity(width);
            for (range,t) in ranges.iter_mut().zip(&lane_types){
                let c=read_column(&mut d,n)?;
                if !crate::text::valid_range(*t,c.range(),dictionary.count_for(*t)){return Err(invalid("snapshot value outside logical type").into());}
                if let Some((lo,hi))=c.range(){
                    *range=Some(range.map_or((lo,hi),|(a,b)|(a.min(lo),b.max(hi))));
                }
                columns.push(c);
            }
            if !validate_blob_keys(&types,&columns,&dictionary)||!crate::wide::validate_pairs(&types,&columns){return Err(invalid("invalid wide NULL mask or floating coordinate").into());}
            if required.iter().any(|&i|!super::all_valid(&columns[i])){return Err(invalid("snapshot NOT NULL violation").into());}
            if !programs.is_empty(){
                let mut block=PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?;
                super::validate_check_block(&programs,&mut block)?;
            }
            pages.push(Page{offset,length:before-d.remaining,hash_before,hash_after:d.hash,rows:n,summary:None});
        }
        if observed!=rows{return Err(invalid("snapshot row count mismatch").into());}
        let table=Table::from_disk(width,DiskBlocks(Arc::new(Directory{
            file:file.clone(),pages,ranges,rows,store:None,types:Arc::from(types.clone()),text_count:dictionary.len(),dictionary:dictionary.clone(),
        })));
        super::validate_keys(&table,&[],&types,&keys,None)?;
        catalog.insert(name,Entry{names,types,table,rows,dictionary,defaults,not_null,checks,keys,foreign});
    }
    d.finish()?;
    validate_object_schemas(&catalog,&type_aliases,&schemas)?;
    super::foreign::validate_catalog(&catalog)?;
    Ok((Database{catalog,type_aliases,schemas,limits,transaction:None,random_state:super::RandomState::default(),main_scope_active:false},meta))
}

struct Temporary{path:PathBuf,armed:bool}
impl Drop for Temporary{
    fn drop(&mut self){if self.armed{let _=fs::remove_file(&self.path);}}
}

impl Database{
    /// Load a complete committed snapshot. On malformed data return an
    /// error; no partially loaded database becomes visible.
    pub fn open(path:impl AsRef<Path>,limits:Limits)->Result<Self,DatabaseError>{
        Ok(read_snapshot(path.as_ref(),limits)?.0)
    }

    /// Explicit checkpoint. Write a new sibling file, flush and sync
    /// it before replacing the target. On Unix also sync the directory.
    /// Caller must ensure exclusive ownership of the database path.
    pub fn checkpoint(&self,path:impl AsRef<Path>)->Result<(),DatabaseError>{
        if self.in_transaction(){return Err(super::error("checkpoint during active transaction"));}
        write_snapshot(self,path.as_ref(),None)
    }
}

pub(super) fn read_snapshot(path:&Path,limits:Limits)
    ->Result<(Database,Option<SnapshotMeta>),DatabaseError>
{
    let mut file=File::open(path)?;
    let metadata=file.metadata()?;
    if !metadata.is_file(){return Err(invalid("snapshot must be a regular file").into());}
    let mut magic=[0;8];file.read_exact(&mut magic)?;
    file.seek(SeekFrom::Start(0))?;
    if &magic==PAGED_MAGIC || &magic==GENERATION_MAGIC || &magic==INDEXED_MAGIC || &magic==CORRELATED_MAGIC || &magic==ADAPTIVE_MAGIC || &magic==RESIDUAL_MAGIC || &magic==TYPED_MAGIC || &magic==DEFAULT_MANIFEST || &magic==CONSTRAINT_MANIFEST || &magic==CHECK_MANIFEST || &magic==KEY_MANIFEST || &magic==FK_MANIFEST || &magic==TYPE_MANIFEST || &magic==SCHEMA_MANIFEST || &magic==PHYSICAL_INDEX_MANIFEST {
        let (db,meta,_,_)=incremental::read(path,file,limits)?;
        return Ok((db,Some(meta)));
    }
    let reader=BufReader::new(file.try_clone()?);
    decode(reader,metadata.len(),limits,Arc::new(Mutex::new(file)))
}
pub(super) fn write_snapshot(db:&Database,path:&Path,meta:Option<SnapshotMeta>)
    ->Result<(),DatabaseError>
{
    atomic_write(path,|file|{encode(db,BufWriter::new(file),meta)?;Ok(())})
}

/// Publish a synced sibling file, then sync the containing directory.
/// A returned error after rename does not imply publication failed.
pub(super) fn atomic_write(path:&Path,write:impl FnOnce(&File)->Result<(),DatabaseError>)
    ->Result<(),DatabaseError>
{
        let parent=path.parent().filter(|p|!p.as_os_str().is_empty()).unwrap_or_else(||Path::new("."));
        let name=path.file_name().ok_or_else(||invalid("invalid snapshot path"))?;
        let mut opened=None;
        for _ in 0..32{
            let mut tmp=std::ffi::OsString::from(".");
            tmp.push(name);
            tmp.push(format!(".tmp-{}-{}",std::process::id(),TEMP_ID.fetch_add(1,Ordering::Relaxed)));
            let temp=parent.join(tmp);
            match OpenOptions::new().write(true).create_new(true).open(&temp){
                Ok(file)=>{opened=Some((temp,file));break;}
                Err(e) if e.kind()==io::ErrorKind::AlreadyExists=>continue,
                Err(e)=>return Err(e.into()),
            }
        }
        let (temp,file)=opened.ok_or_else(||invalid("could not reserve checkpoint file"))?;
        let mut guard=Temporary{path:temp,armed:true};
        write(&file)?;
        file.sync_all()?;
        drop(file);
        fs::rename(&guard.path,path)?;
        guard.armed=false;
        // A failure here occurs AFTER publication. Report it rather
        // than claiming durability; the new file may already be visible.
        #[cfg(unix)]
        File::open(parent)?.sync_all()?;
        Ok(())
    }


fn write_type_aliases<W:Write>(e:&mut Encoder<W>,aliases:&BTreeMap<String,LogicalType>)->io::Result<()>{
    if aliases.len()>1024{return Err(invalid("type catalog limit"));}
    e.count(aliases.len())?;
    for (name,ty) in aliases{
        if !super::valid_type_alias_name(name){return Err(invalid("invalid type alias"));}
        e.object_name(name)?;write_type(e,*ty)?;
    }
    Ok(())
}
fn read_type_aliases<R:Read>(d:&mut Decoder<R>)->io::Result<BTreeMap<String,LogicalType>>{
    let count=d.count(1024)?;
    let mut out=BTreeMap::new();
    for _ in 0..count{
        let name=d.object_name()?;
        if !super::valid_type_alias_name(&name){return Err(invalid("invalid type alias"));}
        let ty=read_types(d,1,true)?[0];
        let schema=crate::nested::catalog_schema(ty).map_err(|_|invalid("invalid named type schema"))?;
        schema.validate().map_err(|_|invalid("invalid named type schema"))?;
        if out.insert(name,ty).is_some(){return Err(invalid("duplicate type alias"));}
    }
    Ok(out)
}


#[cfg(test)]
mod paired_lane_memo_tests{
    use super::*;
    #[test]
    fn bounded_lane_memo_codec_rejects_truncation_duplicate_keys_and_trailing_bytes(){
        let key=("t".to_owned(),"x".to_owned());
        let memo=PairedLaneMemo{lanes:BTreeMap::from([(key,Arc::new(vec![Some([1u8;32]),None]))])};
        let bytes=memo.encode_memo().unwrap();
        assert!(PairedLaneMemo::decode_memo(&bytes).unwrap()==memo);
        for n in 0..bytes.len(){assert!(PairedLaneMemo::decode_memo(&bytes[..n]).is_err());}
        let mut trailing=bytes.clone();trailing.push(0);
        assert!(PairedLaneMemo::decode_memo(&trailing).is_err());
        let mut duplicate=u32::MAX.to_le_bytes().to_vec();duplicate.extend_from_slice(&2u32.to_le_bytes());
        duplicate.extend_from_slice(&bytes[8..]);duplicate.extend_from_slice(&bytes[8..]);
        assert!(PairedLaneMemo::decode_memo(&duplicate).is_err());
        let mut oversized=bytes.clone();
        let pins_at=8+4+1+4+1;
        oversized[pins_at..pins_at+4].copy_from_slice(&4097u32.to_le_bytes());
        assert!(PairedLaneMemo::decode_memo(&oversized).is_err());
    }
    #[test]
    fn legacy_dense_memo_decodes_without_inventing_sparse_holes(){
        let mut bytes=1u32.to_le_bytes().to_vec();
        for key in ["t","x"]{
            bytes.extend_from_slice(&(key.len() as u32).to_le_bytes());
            bytes.extend_from_slice(key.as_bytes());
        }
        bytes.extend_from_slice(&2u32.to_le_bytes());
        bytes.extend_from_slice(&[0u8;32]);
        bytes.extend_from_slice(&[255u8;32]);
        let memo=PairedLaneMemo::decode_memo(&bytes).unwrap();
        let pins=memo.lanes.get(&("t".to_owned(),"x".to_owned())).unwrap();
        assert_eq!(pins.as_slice(),&[Some([0;32]),Some([255;32])]);
        let sparse=memo.encode_memo().unwrap();
        assert!(PairedLaneMemo::decode_memo(&sparse).unwrap()==memo);
    }
}
