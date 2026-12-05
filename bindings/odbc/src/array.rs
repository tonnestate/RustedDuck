//! Parameter array layout follows the ODBC application parameter
//! descriptor: column-wise native C widths or a row-wise byte stride.
//! Pointer validity is the caller's obligation; all offset arithmetic
//! is checked, and no skipped row's value buffer is read.
use super::*;

pub(super) const MAX_SETS:usize=4096;
pub(super) const MAX_STRIDE:usize=16*1024*1024;
#[derive(Clone,Copy)]
pub(super) struct ParamArray{
    pub size:usize,pub stride:usize,pub offset_ptr:usize,
    pub operation_ptr:usize,pub status_ptr:usize,pub processed_ptr:usize,
}
impl Default for ParamArray{
    fn default()->Self{Self{size:1,stride:0,offset_ptr:0,operation_ptr:0,status_ptr:0,processed_ptr:0}}
}
fn offset_error()->Fault{fault("HY090","parameter buffer offset overflow")}
pub(super) fn advance(base:usize,offset:usize,stride:usize,row:usize,width:usize)->R<usize>{
    if base==0{return Ok(0);}
    let n=stride.checked_mul(row).and_then(|n|n.checked_add(offset)).ok_or_else(offset_error)?;
    let address=base.checked_add(n).ok_or_else(offset_error)?;
    address.checked_add(width).ok_or_else(offset_error)?;
    if n.checked_add(width).is_none_or(|n|n>isize::MAX as usize){return Err(offset_error());}
    Ok(address)
}
fn width(b:Binding)->R<usize>{
    let ty=if b.ty==99{match b.sql{-5=>-25,4=>-16,5=>-15,-6=>-26,-7=>-7,7=>7,8=>8,-2|-3|-4=>-2,_=>1}}else{b.ty};
    Ok(match ty{
        1|-8|-2=>usize::try_from(b.cap).map_err(|_|fault("HY090","invalid character buffer extent"))?,
        -7|-26|-6|-28=>1,
        -15|5|-17=>2,
        -16|4|-18|7=>4,
        -25|-27|8=>8,
        _=>return Err(unsupported("ODBC C parameter type")),
    })
}
impl ParamArray{
    pub(super) unsafe fn initialize(&self)->R<()>{
        if self.size==0||self.size>MAX_SETS||self.stride>MAX_STRIDE{return Err(fault("HY024","invalid parameter array attribute"));}
        if self.operation_ptr!=0{advance(self.operation_ptr,0,2,self.size-1,2)?;}
        if self.status_ptr!=0{advance(self.status_ptr,0,2,self.size-1,2)?;}
        if self.processed_ptr!=0{advance(self.processed_ptr,0,0,0,std::mem::size_of::<usize>())?;}
        unsafe{self.processed(0);}
        for row in 0..self.size{unsafe{self.status(row,7)?;}}
        Ok(())
    }
    pub(super) unsafe fn offset(&self)->R<usize>{
        if self.offset_ptr==0{Ok(0)}else{unsafe{read::<usize>(self.offset_ptr)}}
    }
    pub(super) unsafe fn proceed(&self,row:usize)->R<bool>{
        if self.operation_ptr==0{return Ok(true);}
        let addr=advance(self.operation_ptr,0,2,row,2)?;
        match unsafe{read::<u16>(addr)}?{0=>Ok(true),1=>Ok(false),_=>Err(fault("HY024","invalid parameter operation value"))}
    }
    pub(super) unsafe fn status(&self,row:usize,status:u16)->R<()>{
        if self.status_ptr!=0{
            let addr=advance(self.status_ptr,0,2,row,2)?;
            unsafe{put(addr as *mut u16,status);}
        }
        Ok(())
    }
    pub(super) unsafe fn processed(&self,count:usize){
        unsafe{put(self.processed_ptr as *mut usize,count);}
    }
    pub(super) fn at(&self,mut b:Binding,row:usize,offset:usize)->R<Binding>{
        // Preserve the single-set ABI, including NULL parameters
        // whose C value representation is never inspected.
        if self.size==1&&row==0{
            b.data=advance(b.data,offset,0,0,0)?;
            b.indicator=advance(b.indicator,offset,0,0,std::mem::size_of::<isize>())?;
            return Ok(b);
        }
        let value_width=width(b)?;
        let indicator_width=std::mem::size_of::<isize>();
        if self.stride!=0&&self.size>1&&
            ((b.data!=0&&self.stride<value_width)||(b.indicator!=0&&self.stride<indicator_width)){
            return Err(fault("HY090","row stride smaller than bound field"));
        }
        if self.stride==0&&self.size>1&&b.data!=0&&value_width==0{return Err(fault("HY090","zero-width parameter array buffer"));}
        b.data=advance(b.data,offset,if self.stride==0{value_width}else{self.stride},row,value_width)?;
        b.indicator=advance(b.indicator,offset,if self.stride==0{indicator_width}else{self.stride},row,indicator_width)?;
        Ok(b)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn single_null_parameter_does_not_require_a_supported_c_width(){
        let a=ParamArray::default();
        let indicator=-1isize;
        let b=Binding{ty:91,sql:91,data:0,cap:0,indicator:(&indicator as *const isize) as usize,precision:0,scale:0};
        let b=a.at(b,0,0).unwrap();
        assert_eq!(unsafe{wire::parameter(b)}.unwrap(),(0,Vec::new()));
    }
    #[test]fn column_and_row_stride_offsets(){
        let b=Binding{ty:-25,sql:-5,data:1000,cap:0,indicator:2000,precision:19,scale:0};
        let mut a=ParamArray{size:4,..Default::default()};
        let got=a.at(b,2,16).unwrap();assert_eq!(got.data,1032);assert_eq!(got.indicator,2016+2*std::mem::size_of::<isize>());
        a.stride=64;let got=a.at(b,2,16).unwrap();assert_eq!(got.data,1144);assert_eq!(got.indicator,2144);
        assert!(a.at(b,2,usize::MAX).is_err());
    }
}
