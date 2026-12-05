//! External sort for streamed logical rows. Only the sort operator
//! owns temporary files. No persistent database or catalog is modified.
use super::*;
use std::collections::BinaryHeap;
use std::fs::{File,OpenOptions,DirBuilder};
use std::io::{self,Write,BufWriter};
use std::path::PathBuf;
use std::cmp::Ordering as Cmp;
use crate::database::{SortKey,compare_rows};

const RUN_BYTES:usize=8*1024*1024;
const MERGE_BATCH_BYTES:usize=256*1024;
const MAX_SPILL_BYTES:usize=1024*1024*1024;
const MAX_RUNS:usize=128;
fn io_error(e:io::Error)->DatabaseError{error(format!("Arrow sort spill I/O: {e}"))}
fn charge(row:&[Value])->usize{row.iter().map(row_charge).fold(64usize,usize::saturating_add)}
struct Directory(PathBuf);
impl Directory{
    fn new()->Result<Self,DatabaseError>{
        for _ in 0..16{
            let mut random=[0u8;16];getrandom::getrandom(&mut random).map_err(|_|error("Arrow spill random directory unavailable"))?;
            let suffix=random.iter().map(|b|format!("{b:02x}")).collect::<String>();
            let path=std::env::temp_dir().join(format!("rustedduck-sort-{suffix}"));
            let mut builder=DirBuilder::new();
            #[cfg(unix)]{use std::os::unix::fs::DirBuilderExt;builder.mode(0o700);}
            match builder.create(&path){Ok(())=>return Ok(Self(path)),Err(e) if e.kind()==io::ErrorKind::AlreadyExists=>continue,Err(e)=>return Err(io_error(e))}
        }
        Err(error("Arrow spill directory collision"))
    }
    fn path(&self,index:usize)->PathBuf{self.0.join(format!("run-{index}.arrow"))}
}
impl Drop for Directory{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}

struct QuotaWriter<W>{inner:W,written:usize,limit:usize}
impl<W:Write> Write for QuotaWriter<W>{
    fn write(&mut self,b:&[u8])->io::Result<usize>{
        if b.len()>self.limit.saturating_sub(self.written){return Err(io::Error::other("Arrow spill disk byte limit"));}
        let n=self.inner.write(b)?;self.written+=n;Ok(n)
    }
    fn flush(&mut self)->io::Result<()>{self.inner.flush()}
}
// Arrow canonicalizes integer value variants to a physical type.
// Preserve the native row variant alongside each temporary tuple so
// a spill does not change COUNT or unsigned SQL result semantics.
fn spill_schema(schema:&Schema)->SchemaRef{
    let mut fields=schema.fields().iter().cloned().collect::<Vec<_>>();
    fields.push(Arc::new(Field::new("__rd_spill_integer_tags",DataType::Binary,false)));
    Arc::new(Schema::new(fields))
}
fn encode(rows:&[Vec<Value>],schema:SchemaRef,types:&[T],spill:SchemaRef)->Result<RecordBatch,DatabaseError>{
    let batch=batch_from_rows(schema,types,rows).map_err(arrow_error)?;
    let mut tags=arrow_array::builder::BinaryBuilder::new();
    for row in rows{
        let tag=row.iter().map(|v|match v{Value::Integer(_)=>1u8,Value::Count(_)=>2,Value::Unsigned(_)=>3,_=>0}).collect::<Vec<_>>();
        tags.append_value(tag);
    }
    let mut arrays=batch.columns().to_vec();arrays.push(Arc::new(tags.finish()));
    RecordBatch::try_new(spill,arrays).map_err(arrow_error)
}
fn decode(batch:&RecordBatch,types:&[T],i:usize)->Result<Vec<Value>,DatabaseError>{
    if batch.num_columns()!=types.len()+1{return Err(error("invalid Arrow spill width"));}
    let tags=down::<BinaryArray>(batch.column(types.len()).as_ref()).map_err(arrow_error)?.value(i);
    if tags.len()!=types.len(){return Err(error("invalid Arrow spill integer tags"));}
    types.iter().zip(tags).enumerate().map(|(c,(&t,&tag))|{
        let v=value(batch.column(c).as_ref(),t,i).map_err(arrow_error)?;
        Ok(match tag{
            0=>v,
            1=>Value::Integer(signed(&v).map_err(arrow_error)?),
            2=>Value::Count(unsigned(&v).map_err(arrow_error)?),
            3=>Value::Unsigned(unsigned(&v).map_err(arrow_error)?),
            _=>return Err(error("invalid Arrow spill integer tag")),
        })
    }).collect()
}
/// A bounded replayable sequence of tiles. The last tile stays in
/// memory; earlier tiles are private IPC files. Unlike a sorted run,
/// a tile may be read repeatedly, in any order, by a join operator.
pub(super) struct TileStore{
    schema:SchemaRef,types:Vec<T>,rows:Vec<Vec<Value>>,bytes:usize,row_cap:usize,
    dir:Option<Directory>,files:usize,disk_bytes:usize,total_rows:usize,
}
impl TileStore{
    pub(super) fn new(schema:SchemaRef,types:Vec<T>,row_cap:usize)->Self{
        Self{schema,types,rows:Vec::new(),bytes:0,row_cap:row_cap.max(1),dir:None,files:0,disk_bytes:0,total_rows:0}
    }
    pub(super) fn push(&mut self,row:Vec<Value>)->Result<(),DatabaseError>{
        if row.len()!=self.types.len(){return Err(error("Arrow tile width mismatch"));}
        let size=charge(&row);
        if size>MAX_BATCH_BYTES/8{return Err(error("Arrow tile row byte limit"));}
        if !self.rows.is_empty()&&(self.rows.len()>=self.row_cap||self.bytes.saturating_add(size)>RUN_BYTES){self.flush()?;}
        self.bytes=self.bytes.saturating_add(size);self.rows.push(row);
        self.total_rows=self.total_rows.checked_add(1).ok_or_else(||error("Arrow tile row count overflow"))?;
        Ok(())
    }
    fn flush(&mut self)->Result<(),DatabaseError>{
        if self.rows.is_empty(){return Ok(());}
        if self.files>=65_536{return Err(error("Arrow replay tile file limit"));}
        if self.dir.is_none(){self.dir=Some(Directory::new()?);}
        let path=self.dir.as_ref().expect("tile directory").path(self.files);
        let mut options=OpenOptions::new();options.write(true).create_new(true);
        #[cfg(unix)]{use std::os::unix::fs::OpenOptionsExt;options.mode(0o600);}
        let file=options.open(path).map_err(io_error)?;
        let mut quota=QuotaWriter{inner:BufWriter::new(file),written:0,limit:MAX_SPILL_BYTES.saturating_sub(self.disk_bytes)};
        let schema=spill_schema(self.schema.as_ref());
        {
            let mut writer=arrow_ipc::writer::StreamWriter::try_new(&mut quota,schema.as_ref()).map_err(arrow_error)?;
            for rows in self.rows.chunks(crate::query::BLOCK_ROWS){
                let batch=encode(rows,self.schema.clone(),&self.types,schema.clone())?;
                writer.write(&batch).map_err(arrow_error)?;
            }
            writer.finish().map_err(arrow_error)?;
        }
        quota.flush().map_err(io_error)?;
        self.disk_bytes=self.disk_bytes.saturating_add(quota.written);
        self.files+=1;self.rows.clear();self.bytes=0;Ok(())
    }
    pub(super) fn tiles(&self)->usize{self.files+usize::from(!self.rows.is_empty())}
    pub(super) fn rows(&self)->usize{self.total_rows}
    pub(super) fn memory_bytes(&self)->usize{self.bytes}
    pub(super) fn read(&self,i:usize)->Result<Vec<Vec<Value>>,DatabaseError>{
        if i==self.files&&!self.rows.is_empty(){return Ok(self.rows.clone());}
        if i>=self.files{return Err(error("Arrow replay tile index out of range"));}
        let file=File::open(self.dir.as_ref().expect("tile directory").path(i)).map_err(io_error)?;
        let schema=spill_schema(self.schema.as_ref());
        let reader=arrow_ipc::reader::StreamReader::try_new(file,None).map_err(arrow_error)?;
        if reader.schema().as_ref()!=schema.as_ref(){return Err(error("Arrow replay tile schema mismatch"));}
        let mut run=Run{reader,batch:None,at:0};let mut rows=Vec::new();let mut bytes=0usize;
        while let Some(row)=run.next_row(&self.types,schema.as_ref())?{
            bytes=bytes.saturating_add(charge(&row));
            if rows.len()>=self.row_cap||bytes>MAX_BATCH_BYTES/4{return Err(error("Arrow replay tile resource limit"));}
            rows.push(row);
        }
        Ok(rows)
    }
}
pub(super) enum SortResult{Memory(Vec<Vec<Value>>),Disk(SpillMerge)}
pub(super) struct SpillBuilder{
    schema:SchemaRef,types:Vec<T>,keys:Arc<Vec<SortKey>>,rows:Vec<Vec<Value>>,bytes:usize,
    run_bytes:usize,run_rows:usize,dir:Option<Directory>,runs:usize,disk_bytes:usize,
}
impl SpillBuilder{
    pub(super) fn new(schema:SchemaRef,types:Vec<T>,keys:Vec<SortKey>,run_rows:usize)->Self{
        Self{schema,types,keys:Arc::new(keys),rows:Vec::new(),bytes:0,run_bytes:RUN_BYTES,run_rows:run_rows.max(1),
            dir:None,runs:0,disk_bytes:0}
    }
    pub(super) fn push(&mut self,row:Vec<Value>)->Result<(),DatabaseError>{
        let size=charge(&row);
        if size>MAX_BATCH_BYTES{return Err(error("Arrow sort spill row byte limit"));}
        if !self.rows.is_empty()&&(self.bytes.saturating_add(size)>self.run_bytes||self.rows.len()>=self.run_rows){self.flush_run()?;}
        self.bytes=self.bytes.saturating_add(size);self.rows.push(row);Ok(())
    }
    fn flush_run(&mut self)->Result<(),DatabaseError>{
        if self.rows.is_empty(){return Ok(());}
        if self.runs>=MAX_RUNS{return Err(error("Arrow sort spill run limit"));}
        if self.dir.is_none(){self.dir=Some(Directory::new()?);}
        self.rows.sort_unstable_by(|a,b|compare_rows(a,b,&self.keys));
        let path=self.dir.as_ref().expect("spill directory").path(self.runs);
        let mut options=OpenOptions::new();options.write(true).create_new(true);
        #[cfg(unix)]{use std::os::unix::fs::OpenOptionsExt;options.mode(0o600);}
        let file=options.open(path).map_err(io_error)?;
        let mut quota=QuotaWriter{inner:BufWriter::new(file),written:0,limit:MAX_SPILL_BYTES.saturating_sub(self.disk_bytes)};
        let schema=spill_schema(self.schema.as_ref());
        {
            let mut writer=arrow_ipc::writer::StreamWriter::try_new(&mut quota,schema.as_ref()).map_err(arrow_error)?;
            let mut start=0;
            while start<self.rows.len(){
                let mut end=start;let mut bytes=0usize;
                while end<self.rows.len()&&end-start<crate::query::BLOCK_ROWS{
                    let n=charge(&self.rows[end]);
                    if end>start&&bytes.saturating_add(n)>MERGE_BATCH_BYTES{break;}
                    bytes=bytes.saturating_add(n);end+=1;
                }
                let batch=encode(&self.rows[start..end],self.schema.clone(),&self.types,schema.clone())?;
                writer.write(&batch).map_err(arrow_error)?;start=end;
            }
            writer.finish().map_err(arrow_error)?;
        }
        quota.flush().map_err(io_error)?;
        self.disk_bytes=self.disk_bytes.saturating_add(quota.written);
        self.runs+=1;self.rows.clear();self.bytes=0;Ok(())
    }
    pub(super) fn finish(mut self)->Result<SortResult,DatabaseError>{
        if self.runs==0{
            self.rows.sort_unstable_by(|a,b|compare_rows(a,b,&self.keys));
            return Ok(SortResult::Memory(self.rows));
        }
        self.flush_run()?;
        let dir=self.dir.take().expect("spill directory");
        let schema=spill_schema(self.schema.as_ref());
        let mut readers=Vec::with_capacity(self.runs);
        for i in 0..self.runs{
            let file=File::open(dir.path(i)).map_err(io_error)?;
            let reader=arrow_ipc::reader::StreamReader::try_new(file,None).map_err(arrow_error)?;
            if reader.schema().as_ref()!=schema.as_ref(){return Err(error("Arrow spill schema mismatch"));}
            readers.push(Run{reader,batch:None,at:0});
        }
        let mut merge=SpillMerge{readers,heap:BinaryHeap::new(),types:self.types,keys:self.keys,
            schema,head_bytes:0,_dir:dir};
        for i in 0..merge.readers.len(){merge.advance(i)?;}
        Ok(SortResult::Disk(merge))
    }
}
struct Run{reader:arrow_ipc::reader::StreamReader<File>,batch:Option<RecordBatch>,at:usize}
impl Run{
    fn next_row(&mut self,types:&[T],schema:&Schema)->Result<Option<Vec<Value>>,DatabaseError>{
        loop{
            if let Some(b)=self.batch.as_ref(){
                if self.at<b.num_rows(){let row=decode(b,types,self.at)?;self.at+=1;return Ok(Some(row));}
            }
            self.batch=None;self.at=0;
            let Some(b)=self.reader.next()else{return Ok(None);};
            let b=b.map_err(arrow_error)?;
            if b.schema().as_ref()!=schema||b.get_array_memory_size()>MAX_BATCH_BYTES{return Err(error("Arrow spill batch resource/schema limit"));}
            self.batch=Some(b);
        }
    }
}
struct Head{row:Vec<Value>,run:usize,keys:Arc<Vec<SortKey>>}
impl PartialEq for Head{fn eq(&self,b:&Self)->bool{self.cmp(b)==Cmp::Equal}}
impl Eq for Head{}
impl PartialOrd for Head{fn partial_cmp(&self,b:&Self)->Option<Cmp>{Some(self.cmp(b))}}
impl Ord for Head{fn cmp(&self,b:&Self)->Cmp{compare_rows(&b.row,&self.row,&self.keys).then_with(||b.run.cmp(&self.run))}}
pub(super) struct SpillMerge{
    // Readers close before the private directory is removed.
    readers:Vec<Run>,heap:BinaryHeap<Head>,types:Vec<T>,keys:Arc<Vec<SortKey>>,schema:SchemaRef,head_bytes:usize,_dir:Directory,
}
impl SpillMerge{
    fn advance(&mut self,run:usize)->Result<(),DatabaseError>{
        if let Some(row)=self.readers[run].next_row(&self.types,self.schema.as_ref())?{
            self.head_bytes=self.head_bytes.saturating_add(charge(&row));
            self.heap.push(Head{row,run,keys:self.keys.clone()});
        }
        let buffers=self.readers.iter().filter_map(|r|r.batch.as_ref()).map(RecordBatch::get_array_memory_size).fold(0usize,usize::saturating_add);
        if buffers.saturating_add(self.head_bytes)>MAX_BATCH_BYTES{return Err(error("Arrow spill merge memory limit"));}
        Ok(())
    }
    pub(super) fn pop(&mut self)->Result<Option<Vec<Value>>,DatabaseError>{
        let Some(head)=self.heap.pop()else{return Ok(None);};
        self.head_bytes=self.head_bytes.saturating_sub(charge(&head.row));
        self.advance(head.run)?;Ok(Some(head.row))
    }
    pub(super) fn next_batch(&mut self,skip:&mut usize,remaining:&mut Option<usize>)->Result<Option<Vec<Vec<Value>>>,DatabaseError>{
        while *skip>0{
            if self.pop()?.is_none(){*skip=0;return Ok(None);}
            *skip-=1;
        }
        let cap=crate::query::BLOCK_ROWS.min(remaining.unwrap_or(usize::MAX));
        let mut rows=Vec::new();let mut bytes=0usize;
        while rows.len()<cap{
            let Some(head)=self.heap.peek()else{break;};
            let n=charge(&head.row);
            if !rows.is_empty()&&bytes.saturating_add(n)>RUN_BYTES{break;}
            bytes=bytes.saturating_add(n);
            rows.push(self.pop()?.expect("merge head"));
        }
        if let Some(n)=remaining.as_mut(){*n-=rows.len();}
        Ok((!rows.is_empty()).then_some(rows))
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn replay_tiles_can_be_read_multiple_times_and_remove_files(){
        let types=vec![T::BigInt];let schema=arrow_schema(&["x".into()],&types,&[true]).unwrap();
        let mut tiles=TileStore::new(schema,types,2);
        for n in 0..7{tiles.push(vec![Value::Integer(n)]).unwrap();}
        assert_eq!(tiles.tiles(),4);assert_eq!(tiles.rows(),7);
        let path=tiles.dir.as_ref().unwrap().0.clone();
        let expected=vec![vec![Value::Integer(2)],vec![Value::Integer(3)]];
        assert_eq!(tiles.read(1).unwrap(),expected);
        assert_eq!(tiles.read(3).unwrap(),vec![vec![Value::Integer(6)]]);
        assert_eq!(tiles.read(1).unwrap(),expected);
        drop(tiles);assert!(!path.exists());
    }
    #[test]
    fn spill_merge_preserves_nulls_count_variants_and_cleans_directory(){
        let types=vec![T::BigInt,T::BigInt];let schema=arrow_schema(&["x".into(),"n".into()],&types,&[true,true]).unwrap();
        let mut sort=SpillBuilder::new(schema,types,vec![(0,false,false)],2);
        for (x,n) in [(Some(3),1),(None,2),(Some(1),3),(Some(2),4),(Some(4),5)]{
            sort.push(vec![x.map_or(Value::Null,|x|Value::Integer(x)),Value::Count(n)]).unwrap();
        }
        let SortResult::Disk(mut merge)=sort.finish().unwrap()else{panic!("expected disk runs");};
        let path=merge._dir.0.clone();assert!(path.exists());
        let mut skip=1;let mut remaining=Some(3);
        let rows=merge.next_batch(&mut skip,&mut remaining).unwrap().unwrap();
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Count(4)],vec![Value::Integer(3),Value::Count(1)],vec![Value::Integer(4),Value::Count(5)]]);
        assert!(merge.next_batch(&mut skip,&mut remaining).unwrap().is_none());
        drop(merge);assert!(!path.exists());
    }
}
