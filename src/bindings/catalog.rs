//! Driver metadata reports, using the existing immutable typed handles.
use super::*;
/// Filter wire: one byte include-table flag (0/1), then four
/// little-endian u32 lengths for catalog/schema/table/column, each
/// followed by UTF-8 bytes. 0xffffffff means absent, 0 means empty.
fn filters(bytes:&[u8])->Outcome<(bool,[Option<&str>;4])>{
    let (&flag,mut rest)=bytes.split_first().ok_or_else(||argument("missing catalog filter flag"))?;
    if flag>1{return Err(argument("invalid catalog filter flag"));}
    let mut out=[None;4];
    for v in &mut out{
        if rest.len()<4{return Err(argument("truncated catalog filter"));}
        let len=u32::from_le_bytes(rest[..4].try_into().expect("length"));rest=&rest[4..];
        if len==u32::MAX{continue;}
        let n=len as usize;
        if n>4096||n>rest.len(){return Err(argument("catalog filter length limit"));}
        *v=Some(std::str::from_utf8(&rest[..n]).map_err(|_|argument("catalog filter must be UTF-8"))?);rest=&rest[n..];
    }
    if !rest.is_empty(){return Err(argument("trailing catalog filter bytes"));}
    Ok((flag==1,out))
}
#[no_mangle]
pub unsafe extern "C" fn rd_catalog(id:u64,kind:u32,filter:*const u8,len:usize,out:*mut u64)->i32{
    boundary(||{
        unsafe{put(out,0)?;}
        if filter.is_null()||len>16_401{return Err(argument("invalid catalog filter buffer"));}
        let bytes=unsafe{std::slice::from_raw_parts(filter,len)};
        let (include,patterns)=filters(bytes)?;
        let c=connection(id)?;let reservation=Reservation::new()?;
        let (types,result)=c.lock().map_err(|_|poisoned())?.catalog_report(kind,patterns,include).map_err(db_fault)?;
        let result=reservation.publish_typed(types,result)?;
        unsafe{put(out,result)?;}Ok(OK)
    })
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn bounded_filter_wire(){
        let mut b=vec![1];for _ in 0..4{b.extend_from_slice(&u32::MAX.to_le_bytes());}
        assert_eq!(filters(&b).unwrap(),(true,[None;4]));
        b.push(0);assert!(filters(&b).is_err());
    }
}
