//! Bound row arrays over immutable native result handles. No additional
//! result copy, SQL re-execution or application-buffer ownership.
use super::*;
use super::array::{advance,MAX_SETS,MAX_STRIDE};

#[derive(Clone,Copy)]
pub(super) struct Rowset{
    pub size:usize,pub stride:usize,pub offset_ptr:usize,
    pub status_ptr:usize,pub fetched_ptr:usize,
}
impl Default for Rowset{
    fn default()->Self{Self{size:1,stride:0,offset_ptr:0,status_ptr:0,fetched_ptr:0}}
}
impl Rowset{
    unsafe fn initialize(&self)->R<()>{
        if self.size==0||self.size>MAX_SETS||self.stride>MAX_STRIDE{return Err(fault("HY024","invalid rowset attributes"));}
        advance(self.status_ptr,0,2,self.size-1,2)?;
        advance(self.fetched_ptr,0,0,0,std::mem::size_of::<usize>())?;
        unsafe{put(self.fetched_ptr as *mut usize,0);}
        for i in 0..self.size{unsafe{self.status(i,3)?;}}
        Ok(())
    }
    unsafe fn status(&self,row:usize,status:u16)->R<()>{
        let p=advance(self.status_ptr,0,2,row,2)?;
        unsafe{put(p as *mut u16,status);}Ok(())
    }
    unsafe fn offset(&self)->R<usize>{
        if self.offset_ptr==0{Ok(0)}else{unsafe{read(self.offset_ptr)}}
    }
    fn at(&self,b:Binding,ty:i16,row:usize,offset:usize)->R<Binding>{
        let width=match ty{
            1|-8|-2=>usize::try_from(b.cap).map_err(|_|fault("HY090","negative result buffer length"))?,
            -7|-26|-6|-28=>1,
            -15|5|-17=>2,
            -16|4|-18|7=>4,
            -25|-27|8=>8,
            _=>return Err(unsupported("ODBC C rowset target type")),
        };
        let iw=std::mem::size_of::<isize>();
        if self.size>1{
            if b.data!=0&&width==0{return Err(fault("HY090","zero-width rowset value buffer"));}
            if self.stride!=0&&((b.data!=0&&self.stride<width)||(b.indicator!=0&&self.stride<iw)){
                return Err(fault("HY090","row stride smaller than bound field"));
            }
        }
        let mut b=b;b.ty=ty;
        b.data=advance(b.data,offset,if self.stride==0{width}else{self.stride},row,width)?;
        b.indicator=advance(b.indicator,offset,if self.stride==0{iw}else{self.stride},row,iw)?;
        Ok(b)
    }
}

/// A batch-level failure (invalid binding, overflow, etc.) is detected
/// before consuming rows. Cell-conversion errors mark the row and allow
/// remaining rows to be fetched. This driver retains one diagnostic.
pub(super) unsafe fn fetch(st:&mut Statement)->R<(Ret,Option<Fault>)>{
    let cfg=st.rowset;
    let r=st.result.as_mut().ok_or_else(||fault("24000","no open result cursor"))?;
    if r.kind!=1{return Err(fault("24000","result has no rows"));}
    unsafe{cfg.initialize()?;}
    r.pos=None;r.block_count=0;r.offsets.clear();
    let limit=if st.max_rows==0{r.count}else{r.count.min(st.max_rows as u64)};
    let n=limit.saturating_sub(r.next).min(cfg.size as u64) as usize;
    if n==0{return Ok((NO_DATA,None));}
    let offset=unsafe{cfg.offset()?};
    // Resolve default C widths once per bound column, even on NULL
    // values. Validate the final buffer addresses before any writes.
    let mut bindings=Vec::with_capacity(st.cols.len());
    for (&col,&b) in &st.cols{
        if col==0||col as u64>r.columns{return Err(fault("07009","column index out of range"));}
        let ty=if b.ty==99{wire::default_c(&wire::desc(r,col)?)?}else{b.ty};
        cfg.at(b,ty,n-1,offset)?;
        bindings.push((col,b,ty));
    }
    r.block_start=r.next;r.block_count=n;
    let mut ok=0usize;let mut first_error=None;let mut first_warning=None;
    for i in 0..n{
        r.pos=Some(r.block_start+i as u64);
        r.next+=1;
        let mut error=None;let mut truncated=false;
        for &(col,b,ty) in &bindings{
            let b=cfg.at(b,ty,i,offset)?;
            match unsafe{wire::output(r,col,ty,b.data,b.cap,b.indicator,false)}{
                Ok(INFO)=>truncated=true,
                Ok(_)=>{},
                Err(mut e)=>{e.row=Some(i+1);error=Some(e);break;}
            }
        }
        if let Some(e)=error{
            if first_error.is_none(){first_error=Some(e);}
            unsafe{cfg.status(i,5)?;}
        }else{
            ok+=1;
            if truncated&&first_warning.is_none(){
                let mut e=fault("01004","output data truncated");e.row=Some(i+1);first_warning=Some(e);
            }
            unsafe{cfg.status(i,if truncated{6}else{0})?;}
        }
        unsafe{put(cfg.fetched_ptr as *mut usize,i+1);}
    }
    // A block fetch requires explicit SQLSetPos before SQLGetData.
    // Single-row fetch retains the existing positioning semantics.
    r.pos=if cfg.size==1{Some(r.block_start)}else{None};
    r.offsets.clear();
    let diagnostic=first_error.or(first_warning);
    let status=if ok==0{ERROR}else if diagnostic.is_some(){INFO}else{SUCCESS};
    Ok((status,diagnostic))
}
pub(super) fn position(st:&mut Statement,row:usize,op:u16,lock:u16)->R<Ret>{
    if op!=0||lock!=0{return Err(unsupported("only SQL_POSITION with SQL_LOCK_NO_CHANGE is supported"));}
    let r=st.result.as_mut().ok_or_else(||fault("24000","no open result cursor"))?;
    if row==0||row>r.block_count{return Err(fault("HY107","row outside current rowset"));}
    r.pos=Some(r.block_start+(row-1) as u64);r.offsets.clear();Ok(SUCCESS)
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn result_layout_uses_fixed_c_width_not_buffer_length(){
        let b=Binding{ty:99,sql:0,data:1000,cap:0,indicator:2000,precision:0,scale:0};
        let cfg=Rowset{size:3,..Default::default()};
        let v=cfg.at(b,-25,2,16).unwrap();assert_eq!(v.data,1032);
        assert_eq!(v.indicator,2016+2*std::mem::size_of::<isize>());
        let cfg=Rowset{size:3,stride:64,..Default::default()};
        let v=cfg.at(b,-25,2,16).unwrap();assert_eq!(v.data,1144);assert_eq!(v.indicator,2144);
        assert!(cfg.at(b,-25,2,usize::MAX).is_err());
    }
}
