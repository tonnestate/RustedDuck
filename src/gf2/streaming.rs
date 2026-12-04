//! External-memory exact Fourier contraction for dynamic binary forms.
//! Sorted runs are merged with checked signed cancellation; only a bounded
//! coefficient map is materialized. Temporary files are opt-in and private.
use super::{Gf2Error,normalize,scale,walsh};
use super::dynamic::{BitVector,DynamicBasis,DynamicWeight};
use super::ir::LocalFactor;
use std::collections::BTreeMap;
use std::fs::{self,File,OpenOptions};
use std::io::{self,BufReader,BufWriter,Read,Write};
use std::path::{Path,PathBuf};
use std::sync::atomic::{AtomicU64,Ordering};

#[derive(Debug)]
pub enum StreamingError{
    Math(Gf2Error),
    Io(io::Error),
}
impl From<Gf2Error> for StreamingError{
    fn from(e:Gf2Error)->Self{Self::Math(e)}
}
impl From<io::Error> for StreamingError{
    fn from(e:io::Error)->Self{Self::Io(e)}
}
impl std::fmt::Display for StreamingError{
    fn fmt(&self,f:&mut std::fmt::Formatter<'_>)->std::fmt::Result{
        match self{
            Self::Math(e)=>write!(f,"exact streaming contraction: {e:?}"),
            Self::Io(e)=>write!(f,"temporary Fourier run: {e}"),
        }
    }
}
impl std::error::Error for StreamingError{
    fn source(&self)->Option<&(dyn std::error::Error+'static)>{
        match self{Self::Io(e)=>Some(e),Self::Math(_)=>None}
    }
}
pub(crate) type Result<T>=std::result::Result<T,StreamingError>;

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct StreamingBudget{
    pub products:usize,
    /// Maximum distinct coefficients in the in-memory merge buffer.
    /// Input factors, bases, run metadata and I/O buffers are additional.
    pub buffer_terms:usize,
    /// Total live bytes of run records, including overlapping merge runs.
    /// Filesystem metadata and block-allocation overhead are excluded.
    pub disk_bytes:usize,
    /// Every record read or written consumes one unit.
    pub io_records:usize,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct StreamingPolicy{
    pub directory:PathBuf,
    pub budget:StreamingBudget,
}
#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct StreamingStats{
    pub products:usize,
    pub io_records:usize,
    pub peak_buffer_terms:usize,
    pub peak_disk_bytes:usize,
    pub runs_created:usize,
    pub merges:usize,
    pub peak_stage_support:usize,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct StreamingContraction{
    pub value:u128,
    pub rank:usize,
    /// Packed frequency record width after the exact global rank quotient.
    pub record_bytes:usize,
    pub stats:StreamingStats,
}

static NEXT_DIRECTORY:AtomicU64=AtomicU64::new(0);
const IO_BUFFER:usize=4096;

pub(crate) struct Store{
    path:PathBuf,
    width:usize,
    words:usize,
    record_bytes:usize,
    next_run:usize,
    live_bytes:usize,
    completed:bool,
    budget:StreamingBudget,
    stats:StreamingStats,
}

#[derive(Debug)]
pub(crate) struct Run{
    path:PathBuf,
    pub(crate) count:usize,
    pub(crate) shift:u32,
}

struct Writer{
    run:Run,
    file:BufWriter<File>,
}
pub(crate) struct Reader{
    file:BufReader<File>,
    remaining:usize,
}

impl Store{
    pub(crate) fn new(parent:&Path,width:usize,budget:StreamingBudget)->Result<Self>{
        let words=width/64+usize::from(width%64!=0);
        let record_bytes=words.checked_mul(8).and_then(|n|n.checked_add(16))
            .ok_or(Gf2Error::Overflow)?;
        for _ in 0..128{
            let id=NEXT_DIRECTORY.fetch_add(1,Ordering::Relaxed);
            let path=parent.join(format!("rustedduck-fourier-{}-{}",std::process::id(),id));
            let mut builder=fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path){
                Ok(())=>return Ok(Self{path,width,words,record_bytes,next_run:0,
                    live_bytes:0,completed:false,budget,stats:StreamingStats::default()}),
                Err(e) if e.kind()==io::ErrorKind::AlreadyExists=>continue,
                Err(e)=>return Err(e.into()),
            }
        }
        Err(io::Error::new(io::ErrorKind::AlreadyExists,"temporary run directory collision").into())
    }

    fn writer(&mut self)->Result<Writer>{
        let path=self.path.join(format!("run-{}",self.next_run));
        self.next_run=self.next_run.checked_add(1).ok_or(Gf2Error::Overflow)?;
        let file=OpenOptions::new().write(true).create_new(true).open(&path)?;
        self.stats.runs_created=self.next_run;
        Ok(Writer{run:Run{path,count:0,shift:127},file:BufWriter::with_capacity(IO_BUFFER,file)})
    }

    pub(crate) fn reader(&self,run:&Run)->Result<Reader>{
        let file=File::open(&run.path)?;
        let bytes=run.count.checked_mul(self.record_bytes).ok_or(Gf2Error::Overflow)?;
        if file.metadata()?.len()!=u64::try_from(bytes).map_err(|_|Gf2Error::Overflow)?{
            return Err(io::Error::new(io::ErrorKind::InvalidData,"invalid run length").into());
        }
        Ok(Reader{file:BufReader::with_capacity(IO_BUFFER,file),remaining:run.count})
    }

    fn io(&mut self)->Result<()>{
        if self.stats.io_records>=self.budget.io_records{return Err(Gf2Error::StateBudget.into());}
        self.stats.io_records+=1;Ok(())
    }

    pub(crate) fn product(&mut self)->Result<()>{
        if self.stats.products>=self.budget.products{return Err(Gf2Error::StateBudget.into());}
        self.stats.products+=1;Ok(())
    }

    fn write(&mut self,writer:&mut Writer,key:&BitVector,value:i128)->Result<()>{
        if value==0||key.width()!=self.width{return Err(Gf2Error::NonIntegral.into());}
        let bytes=self.live_bytes.checked_add(self.record_bytes).ok_or(Gf2Error::StateBudget)?;
        if bytes>self.budget.disk_bytes{return Err(Gf2Error::StateBudget.into());}
        self.io()?;
        for &word in key.words(){writer.file.write_all(&word.to_le_bytes())?;}
        writer.file.write_all(&value.to_le_bytes())?;
        writer.run.count=writer.run.count.checked_add(1).ok_or(Gf2Error::Overflow)?;
        writer.run.shift=writer.run.shift.min(value.unsigned_abs().trailing_zeros());
        self.live_bytes=bytes;
        self.stats.peak_disk_bytes=self.stats.peak_disk_bytes.max(bytes);
        Ok(())
    }

    pub(crate) fn read(&mut self,reader:&mut Reader)->Result<Option<(BitVector,i128)>>{
        if reader.remaining==0{return Ok(None);}
        self.io()?;
        let mut words=Vec::with_capacity(self.words);
        let mut word=[0u8;8];
        for _ in 0..self.words{reader.file.read_exact(&mut word)?;words.push(u64::from_le_bytes(word));}
        let mut value=[0u8;16];reader.file.read_exact(&mut value)?;
        let value=i128::from_le_bytes(value);
        if value==0{return Err(io::Error::new(io::ErrorKind::InvalidData,"zero run record").into());}
        reader.remaining-=1;
        Ok(Some((BitVector::from_words(self.width,words)?,value)))
    }

    pub(crate) fn note_stage(&mut self,count:usize){
        self.stats.peak_stage_support=self.stats.peak_stage_support.max(count);
    }

    /// On successful contraction require removal of the empty scratch
    /// directory. Error paths still use best-effort RAII cleanup.
    pub(crate) fn complete(mut self)->Result<StreamingStats>{
        if self.live_bytes!=0{return Err(Gf2Error::NonIntegral.into());}
        fs::remove_dir(&self.path)?;
        self.completed=true;
        Ok(self.stats)
    }

    pub(crate) fn remove(&mut self,run:Run)->Result<()>{
        fs::remove_file(run.path)?;
        self.live_bytes=self.live_bytes.checked_sub(run.count.checked_mul(self.record_bytes)
            .ok_or(Gf2Error::Overflow)?).ok_or(Gf2Error::NonIntegral)?;
        Ok(())
    }
}
impl Drop for Store{
    fn drop(&mut self){if !self.completed{let _=fs::remove_dir_all(&self.path);}}
}
impl Writer{
    fn finish(mut self)->Result<Run>{
        self.file.flush()?;
        if self.run.count==0{self.run.shift=0;}
        Ok(self.run)
    }
}

/// Merge two sorted unique runs. Inputs remain counted against the disk
/// allowance until the output is completely written and flushed.
fn merge(store:&mut Store,left:Run,right:Run)->Result<Run>{
    let mut a=store.reader(&left)?;let mut b=store.reader(&right)?;
    let mut x=store.read(&mut a)?;let mut y=store.read(&mut b)?;
    let mut out=store.writer()?;
    loop{
        match (&x,&y){
            (None,None)=>break,
            (Some((k,v)),None)=>{store.write(&mut out,k,*v)?;x=store.read(&mut a)?;}
            (None,Some((k,v)))=>{store.write(&mut out,k,*v)?;y=store.read(&mut b)?;}
            (Some((k,v)),Some((l,w)))=>match k.cmp(l){
                std::cmp::Ordering::Less=>{store.write(&mut out,k,*v)?;x=store.read(&mut a)?;}
                std::cmp::Ordering::Greater=>{store.write(&mut out,l,*w)?;y=store.read(&mut b)?;}
                std::cmp::Ordering::Equal=>{
                    let value=v.checked_add(*w).ok_or(Gf2Error::Overflow)?;
                    if value!=0{store.write(&mut out,k,value)?;}
                    x=store.read(&mut a)?;y=store.read(&mut b)?;
                }
            },
        }
    }
    let out=out.finish()?;
    drop(a);drop(b);
    store.remove(left)?;store.remove(right)?;
    store.stats.merges=store.stats.merges.saturating_add(1);
    Ok(out)
}

pub(crate) struct Accumulator{
    buffer:BTreeMap<BitVector,i128>,
    levels:Vec<Option<Run>>,
}
impl Accumulator{
    pub(crate) fn new()->Self{Self{buffer:BTreeMap::new(),levels:Vec::new()}}
    pub(crate) fn add(&mut self,store:&mut Store,key:BitVector,value:i128)->Result<()>{
        if value==0{return Ok(());}
        if store.budget.buffer_terms==0{return Err(Gf2Error::StateBudget.into());}
        if key.width()!=store.width{return Err(Gf2Error::InvalidShape.into());}
        if let Some(old)=self.buffer.get_mut(&key){
            *old=old.checked_add(value).ok_or(Gf2Error::Overflow)?;
            if *old==0{self.buffer.remove(&key);}
            return Ok(());
        }
        if self.buffer.len()>=store.budget.buffer_terms{self.flush(store)?;}
        self.buffer.insert(key,value);
        store.stats.peak_buffer_terms=store.stats.peak_buffer_terms.max(self.buffer.len());
        Ok(())
    }
    fn flush(&mut self,store:&mut Store)->Result<()>{
        if self.buffer.is_empty(){return Ok(());}
        let mut writer=store.writer()?;
        for (k,v) in std::mem::take(&mut self.buffer){store.write(&mut writer,&k,v)?;}
        let mut run=writer.finish()?;
        // Binary carry compaction limits the number of open run descriptors
        // to logarithmic in the number of flushed buffers.
        let mut level=0;
        loop{
            if level==self.levels.len(){self.levels.push(Some(run));return Ok(());}
            match self.levels[level].take(){
                None=>{self.levels[level]=Some(run);return Ok(());}
                Some(old)=>{run=merge(store,old,run)?;level+=1;}
            }
        }
    }
    pub(crate) fn finish(mut self,store:&mut Store)->Result<Option<Run>>{
        self.flush(store)?;
        let mut out=None;
        for run in self.levels.into_iter().flatten(){
            out=Some(match out{None=>run,Some(old)=>merge(store,old,run)?});
        }
        Ok(out)
    }
}

/// Insert spectra in reverse stage order. Each echelon pivot keeps
/// the first suffix in which it was introduced. Existing pivots never
/// change, so the pivots stamped >= first span exactly that suffix.
/// This replaces a full cloned basis at every stage with one basis.
pub(crate) struct SuffixBasis{
    pivots:BTreeMap<usize,(usize,BitVector)>,
}
impl SuffixBasis{
    pub(crate) fn new()->Self{Self{pivots:BTreeMap::new()}}
    pub(crate) fn insert(&mut self,stage:usize,mut row:BitVector)->Result<()>{
        while let Some(p)=row.highest(){
            if let Some((_,old))=self.pivots.get(&p){row.xor_assign(old)?;}
            else{self.pivots.insert(p,(stage,row));break;}
        }
        Ok(())
    }
    pub(crate) fn contains(&self,first:usize,mut row:BitVector)->Result<bool>{
        while let Some(p)=row.highest(){
            match self.pivots.get(&p){
                Some((stage,old)) if *stage>=first=>row.xor_assign(old)?,
                _=>return Ok(false),
            }
        }
        Ok(true)
    }
}

type Spectrum=Vec<(BitVector,i128)>;

/// Exact spectral contraction with spill-to-disk. The supplied directory
/// must exist and be writable. All files are scoped to a newly created
/// private subdirectory; cleanup is attempted on every exit. The caller
/// must not mutate the scratch files. Signed intermediate overflow and
/// I/O failure are explicit errors, never approximate results.
pub fn contract(width:usize,blocks:&[DynamicWeight<'_>],directory:&Path,
    budget:StreamingBudget)->Result<StreamingContraction>
{
    let factors=blocks.iter().map(|b|LocalFactor::new(width,b.forms,b.weights))
        .collect::<std::result::Result<Vec<_>,_>>()?;
    let mut rank=DynamicBasis::new(width);
    for f in &factors{for row in f.forms(){rank.insert(row.clone())?;}}
    let reduced_width=rank.rank();
    let record_bytes=(reduced_width/64+usize::from(reduced_width%64!=0))
        .checked_mul(8).and_then(|n|n.checked_add(16)).ok_or(Gf2Error::Overflow)?;
    let mut result=StreamingContraction{value:0,rank:reduced_width,record_bytes,
        stats:StreamingStats::default()};
    if factors.iter().any(|f|f.weights().iter().all(|&x|x==0)){return Ok(result);}
    let mut constant=1u128;
    let mut spectra=Vec::<Spectrum>::new();
    let mut denominator=0usize;let mut extracted=0usize;
    for f in &factors{
        if f.forms().is_empty(){
            constant=constant.checked_mul(f.weights()[0]).ok_or(Gf2Error::Overflow)?;
            continue;
        }
        let local=walsh(f.weights())?;
        let shift=local.iter().filter(|&&w|w!=0).map(|w|w.unsigned_abs().trailing_zeros())
            .min().unwrap_or(0);
        extracted=extracted.checked_add(shift as usize).ok_or(Gf2Error::Overflow)?;
        denominator=denominator.checked_add(f.forms().len()).ok_or(Gf2Error::Overflow)?;
        // Express characters in a basis of the global row span. This
        // linear bijection preserves XOR and the distinguished zero mode.
        let forms=f.forms().iter().map(|row|
            rank.coordinates(row.clone())?.ok_or(Gf2Error::NonIntegral))
            .collect::<std::result::Result<Vec<_>,_>>()?;
        let mut terms=Vec::new();
        for (i,w) in local.into_iter().enumerate(){
            if w==0{continue;}
            let mut frequency=BitVector::zero(reduced_width);
            for (j,f) in forms.iter().enumerate(){if i>>j&1!=0{frequency.xor_assign(f)?;}}
            terms.push((frequency,w>>shift));
        }
        spectra.push(terms);
    }
    if spectra.is_empty(){result.value=scale(constant,width)?;return Ok(result);}
    if budget.buffer_terms==0{return Err(Gf2Error::StateBudget.into());}
    spectra.sort_by_key(Vec::len);
    let mut suffix=SuffixBasis::new();
    for i in (0..spectra.len()).rev(){
        for (f,_) in &spectra[i]{suffix.insert(i,f.clone())?;}
    }
    if suffix.pivots.len()>reduced_width{return Err(Gf2Error::NonIntegral.into());}
    let mut store=Store::new(directory,reduced_width,budget)?;
    let mut first=store.writer()?;
    store.write(&mut first,&BitVector::zero(reduced_width),1)?;
    let mut live=first.finish()?;
    store.stats.peak_stage_support=1;
    for (i,spectrum) in spectra.iter().enumerate(){
        let mut reader=store.reader(&live)?;
        let mut next=Accumulator::new();
        while let Some((f,v))=store.read(&mut reader)?{
            let v=v>>live.shift;
            for (g,w) in spectrum{
                store.product()?;
                let mut key=f.clone();key.xor_assign(g)?;
                if !suffix.contains(i+1,key.clone())?{continue;}
                let value=v.checked_mul(*w).ok_or(Gf2Error::Overflow)?;
                next.add(&mut store,key,value)?;
            }
        }
        drop(reader);
        store.remove(live)?;
        let Some(run)=next.finish(&mut store)? else{
            result.stats=store.complete()?;return Ok(result);
        };
        if run.count==0{
            store.remove(run)?;result.stats=store.complete()?;return Ok(result);
        }
        extracted=extracted.checked_add(run.shift as usize).ok_or(Gf2Error::Overflow)?;
        store.stats.peak_stage_support=store.stats.peak_stage_support.max(run.count);
        live=run;
    }
    if live.count!=1{return Err(Gf2Error::NonIntegral.into());}
    let mut reader=store.reader(&live)?;
    let (key,value)=store.read(&mut reader)?.ok_or(Gf2Error::NonIntegral)?;
    if !key.is_zero(){return Err(Gf2Error::NonIntegral.into());}
    drop(reader);
    let value=normalize(value>>live.shift,width.checked_add(extracted).ok_or(Gf2Error::Overflow)?,
        denominator)?.checked_mul(constant).ok_or(Gf2Error::Overflow)?;
    store.remove(live)?;
    result.value=value;result.stats=store.complete()?;
    Ok(result)
}

#[cfg(test)]
mod tests{
    use super::*;
    fn budget()->StreamingBudget{StreamingBudget{products:100000,buffer_terms:1,
        disk_bytes:1_000_000,io_records:100000}}
    fn v(w:usize,i:&[usize])->BitVector{BitVector::from_indices(w,i).unwrap()}
    fn root()->Store{Store::new(&std::env::temp_dir(),0,budget()).unwrap()}
    #[test]
    fn one_record_buffer_matches_direct_and_cleans_scratch(){
        let root=root();
        let a=[v(3,&[0]),v(3,&[1])];let b=[v(3,&[1]),v(3,&[2])];
        let c=[v(3,&[0]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1,2,3,5]},
            DynamicWeight{forms:&b,weights:&[3,0,2,4]},
            DynamicWeight{forms:&c,weights:&[2,1,1,3]}];
        let r=contract(3,&blocks,&root.path,budget()).unwrap();
        assert_eq!(r.value,super::super::dynamic::contract(3,&blocks,32).unwrap().value);
        assert!(r.stats.merges>0);
        assert!(r.stats.peak_stage_support>1);
        assert!(r.stats.peak_buffer_terms<=1);
        assert!(r.stats.peak_disk_bytes<=budget().disk_bytes);
        assert_eq!(fs::read_dir(&root.path).unwrap().count(),0);
    }
    #[test]
    fn exact_cross_run_cancellation_and_normalization(){
        let root=root();
        let mut store=Store::new(&root.path,2,budget()).unwrap();
        let mut acc=Accumulator::new();
        acc.add(&mut store,v(2,&[0]),8).unwrap();
        acc.add(&mut store,v(2,&[1]),12).unwrap();
        acc.add(&mut store,v(2,&[0]),-8).unwrap();
        let run=acc.finish(&mut store).unwrap().unwrap();
        assert_eq!(run.count,1);assert_eq!(run.shift,2);
        let mut reader=store.reader(&run).unwrap();
        assert_eq!(store.read(&mut reader).unwrap(),Some((v(2,&[1]),12)));
        drop(reader);store.remove(run).unwrap();
        assert_eq!(store.live_bytes,0);
    }
    #[test]
    fn disk_io_and_product_budgets_decline_and_cleanup(){
        let root=root();
        let a=[v(2,&[0])];let b=[v(2,&[1])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1,2]},DynamicWeight{forms:&b,weights:&[1,3]}];
        for b in [StreamingBudget{disk_bytes:0,..budget()},
            StreamingBudget{io_records:1,..budget()},StreamingBudget{products:0,..budget()}]{
            assert!(matches!(contract(2,&blocks,&root.path,b),Err(StreamingError::Math(Gf2Error::StateBudget))));
            assert_eq!(fs::read_dir(&root.path).unwrap().count(),0);
        }
    }
    #[test]
    fn dynamic_support_above_128_coordinates(){
        let root=root();
        let forms:Vec<_>=(0..160).map(|i|[v(160,&[i])]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,0]}).collect();
        let result=contract(160,&blocks,&root.path,budget()).unwrap();
        assert_eq!(result.value,1);assert_eq!(result.rank,160);
        assert_eq!(result.stats.peak_stage_support,1);
    }
    #[test]
    fn zero_shortcut_and_invalid_directory_are_distinct(){
        let root=root();let a=[v(1,&[0])];
        let missing=root.path.join("missing");
        assert_eq!(contract(1,&[DynamicWeight{forms:&a,weights:&[0,0]}],&missing,budget()).unwrap().value,0);
        assert!(matches!(contract(1,&[DynamicWeight{forms:&a,weights:&[1,0]}],&missing,budget()),
            Err(StreamingError::Io(_))));
    }

    #[test]
    fn stamped_suffix_basis_matches_every_suffix_rank_membership(){
        let stages=[vec![v(4,&[0,1]),v(4,&[1,2])],
            vec![v(4,&[0,2]),v(4,&[3])],vec![v(4,&[0,3])]];
        let mut suffix=SuffixBasis::new();
        for (i,rows) in stages.iter().enumerate().rev(){
            for row in rows{suffix.insert(i,row.clone()).unwrap();}
        }
        for i in 0..=stages.len(){
            let rows:Vec<_>=stages[i..].iter().flatten().cloned().collect();
            let reference=DynamicBasis::from_rows(4,&rows).unwrap();
            for z in 0..16u64{
                let point=BitVector::from_words(4,vec![z]).unwrap();
                assert_eq!(suffix.contains(i,point.clone()).unwrap(),reference.contains(point).unwrap());
            }
        }
    }

    #[test]
    fn global_quotient_minimizes_disk_record_width_without_losing_multiplicity(){
        let root=root();
        let a=[v(100,&[0,99])];let b=[v(100,&[32,98])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1,2]},DynamicWeight{forms:&b,weights:&[1,3]}];
        let r=contract(100,&blocks,&root.path,budget()).unwrap();
        assert_eq!(r.rank,2);
        assert_eq!(r.record_bytes,24);
        assert_eq!(r.value,12u128<<98);
    }

    #[test]
    fn contradictory_pins_cancel_in_the_external_merge(){
        let root=root();
        let a=[v(1,&[0])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1,0]},
            DynamicWeight{forms:&a,weights:&[0,1]}];
        let result=contract(1,&blocks,&root.path,budget()).unwrap();
        assert_eq!(result.value,0);
        assert!(result.stats.products>0);
        assert_eq!(fs::read_dir(&root.path).unwrap().count(),0);
    }

    #[test]
    fn truncated_run_is_an_io_failure_not_an_exact_zero(){
        let root=root();
        let mut store=Store::new(&root.path,2,budget()).unwrap();
        let mut writer=store.writer().unwrap();
        store.write(&mut writer,&v(2,&[1]),7).unwrap();
        let run=writer.finish().unwrap();
        OpenOptions::new().write(true).open(&run.path).unwrap().set_len(0).unwrap();
        assert!(matches!(store.reader(&run),Err(StreamingError::Io(_))));
        drop(store);
        assert_eq!(fs::read_dir(&root.path).unwrap().count(),0);
    }
}
