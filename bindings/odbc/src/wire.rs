//! ODBC application buffer conversion and native scalar wire decoding.
use super::*;
mod structures;

fn invalid()->Fault{fault("22018","invalid character or numeric conversion")}
fn overflow()->Fault{fault("22003","numeric conversion out of range")}
fn decimal_text(n:i128,scale:u8)->String{
    let mut s=n.unsigned_abs().to_string();let scale=scale as usize;
    if scale!=0{
        if s.len()<=scale{s=format!("{}{}","0".repeat(scale+1-s.len()),s);}
        s.insert(s.len()-scale,'.');
    }
    if n<0{s.insert(0,'-');}s
}
fn fixed<const N:usize>(b:&[u8])->R<[u8;N]>{b.try_into().map_err(|_|fault("HY000","invalid native cell payload"))}
fn text(b:&[u8])->R<&str>{std::str::from_utf8(b).map_err(|_|invalid())}
fn hex(b:&[u8])->String{let mut out=String::with_capacity(b.len()*2);for v in b{use std::fmt::Write;let _=write!(out,"{v:02x}");}out}
fn timestamp(n:i64,units:i64)->R<String>{
    let seconds=n.div_euclid(units);let day=seconds.div_euclid(86400);
    let day=i32::try_from(day).map_err(|_|overflow())?;
    let t=seconds.rem_euclid(86400);let fraction=n.rem_euclid(units);
    let mut result=format!("{} {:02}:{:02}:{:02}",rd::temporal::format_date(day),t/3600,t/60%60,t%60);
    if units>1{let digits=units.ilog10() as usize;result.push_str(&format!(".{fraction:0digits$}"));}
    Ok(result)
}
pub(super) fn scalar(kind:u32,b:&[u8])->R<String>{
    Ok(match kind{
        1=>i128::from_le_bytes(fixed(b)?).to_string(),
        2|3=>u128::from_le_bytes(fixed(b)?).to_string(),
        4=>if b==[0]{"0".into()}else if b==[1]{"1".into()}else{return Err(invalid());},
        5=>f64::from_le_bytes(fixed(b)?).to_string(),
        6=>{if b.len()!=18{return Err(invalid());}decimal_text(i128::from_le_bytes(fixed(&b[2..])?),b[1])},
        7=>rd::temporal::format_date(i32::from_le_bytes(fixed(b)?)),
        8=>rd::temporal::format_time(i64::from_le_bytes(fixed(b)?)),
        9=>timestamp(i64::from_le_bytes(fixed(b)?),1_000_000)?,
        10=>timestamp(i64::from_le_bytes(fixed(b)?),1)?,
        11=>timestamp(i64::from_le_bytes(fixed(b)?),1000)?,
        12=>timestamp(i64::from_le_bytes(fixed(b)?),1_000_000_000)?,
        13=>format!("{}+00:00",timestamp(i64::from_le_bytes(fixed(b)?),1_000_000)?),
        14|17|18|19|26=>text(b)?.to_owned(),
        15=>{let s=hex(&fixed::<16>(b)?);format!("{}-{}-{}-{}-{}",&s[..8],&s[8..12],&s[12..16],&s[16..20],&s[20..])},
        16=>hex(b),
        25=>{if b.len()!=16{return Err(invalid());}
            format!("{} months {} days {} microseconds",i32::from_le_bytes(fixed(&b[..4])?),i32::from_le_bytes(fixed(&b[4..8])?),i64::from_le_bytes(fixed(&b[8..])?))},
        20|21|22|23|24|27=>list(kind,b)?,
        _=>return Err(unsupported("native cell kind not supported")),
    })
}
fn list(kind:u32,mut b:&[u8])->R<String>{
    fn take<'a>(b:&mut &'a [u8],n:usize)->R<&'a[u8]>{
        if b.len()<n{return Err(invalid());}let (a,rest)=b.split_at(n);*b=rest;Ok(a)
    }
    let n=u64::from_le_bytes(fixed(take(&mut b,8)?)?);
    if n>b.len() as u64{return Err(invalid());}
    let mut out=String::from("[");
    for i in 0..n{
        if i!=0{out.push(',');}
        let valid=take(&mut b,1)?[0];
        if valid==0{out.push_str("NULL");continue;}
        if valid!=1{return Err(invalid());}
        let s=match kind{
            20=>i64::from_le_bytes(fixed(take(&mut b,8)?)?).to_string(),
            21=>u64::from_le_bytes(fixed(take(&mut b,8)?)?).to_string(),
            22=>scalar(4,take(&mut b,1)?)?,
            23=>scalar(5,take(&mut b,8)?)?,
            24=>scalar(6,take(&mut b,18)?)?,
            27=>{let len=usize::try_from(u64::from_le_bytes(fixed(take(&mut b,8)?)?)).map_err(|_|overflow())?;
                format!("'{}'",text(take(&mut b,len)?)?.replace('\'',"''"))},
            _=>return Err(invalid()),
        };
        out.push_str(&s);if out.len()>64*1024*1024{return Err(fault("HY001","list output limit"));}
    }
    if !b.is_empty(){return Err(invalid());}out.push(']');Ok(out)
}
pub(super) fn cell(r:&Rows,col:u16)->R<(u32,Vec<u8>)>{
    if col==0||col as u64>r.columns{return Err(fault("07009","column index out of range"));}
    let row=r.pos.ok_or_else(||fault("24000","cursor is not positioned"))? as usize;
    let mut kind=0;
    let b=variable(|p,n,out|unsafe{rd_cell(r.id,row,col as usize-1,&mut kind,p,n,out)})?;
    Ok((kind,b))
}
pub(super) fn desc(r:&Rows,col:u16)->R<Vec<u8>>{
    if col==0||col as u64>r.columns{return Err(fault("07009","column index out of range"));}
    variable(|p,n,out|unsafe{rd_column_type(r.id,col as usize-1,p,n,out)})
}
pub(super) fn metadata(d:&[u8])->R<(i16,usize,i16)>{
    let tag=*d.first().ok_or_else(invalid)?;
    Ok(match tag{
        0=>(-5,19,0),1=>(-6,3,0),2=>(5,5,0),3=>(4,10,0),
        4=>(5,3,0),5=>(4,5,0),6=>(-5,10,0),7=>(-7,1,0),
        8=>(3,20,0),9|10=>(3,39,0),11=>(12,0,0),12=>(7,7,0),13=>(8,15,0),
        14=>{if d.len()!=3{return Err(invalid());}(3,d[1] as usize,d[2] as i16)},
        15=>(91,10,0),16=>(92,15,6),17=>(93,26,6),
        19=>(93,19,0),20=>(93,23,3),21=>(93,29,9),
        // Time-zone and nested representations use lossless text.
        26=>(-4,0,0),24=>(12,36,0),_ =>(12,0,0),
    })
}
fn signed_text(s:&str)->R<i128>{s.parse::<i128>().map_err(|_|overflow())}
fn unsigned_text(s:&str)->R<u128>{s.parse::<u128>().map_err(|_|overflow())}
pub(super) fn default_c(d:&[u8])->R<i16>{Ok(match d.first().copied().ok_or_else(invalid)?{
    0=>-25,1=>-26,2=>-15,3=>-16,4=>-28,5=>-17,6=>-18,8=>-27,
    7=>-7,12=>7,13=>8,15=>91,16=>92,17|19|20|21=>93,26=>-2,_=>1,
})}
fn numeric<T:Copy>(v:T)->Vec<u8>{unsafe{std::slice::from_raw_parts((&v as *const T).cast::<u8>(),std::mem::size_of::<T>()).to_vec()}}
pub(super) fn param_c(b:Binding)->i16{
    if b.ty!=99{return b.ty;}
    match b.sql{
        -5=>-25,4=>-16,5=>-15,-6=>-26,-7=>-7,7=>7,8=>8,-2|-3|-4=>-2,
        9|91=>91,10|92=>92,11|93=>93,-11=>-11,_=>1,
    }
}
pub(super) fn c_width(ty:i16,cap:isize)->R<usize>{
    Ok(match ty{
        1|-8|-2=>usize::try_from(cap).map_err(|_|fault("HY090","negative buffer length"))?,
        -7|-26|-6|-28=>1,-15|5|-17=>2,-16|4|-18|7=>4,-25|-27|8=>8,
        9|91|10|92=>6,11|93|-11=>16,2=>19,
        _=>return Err(unsupported("ODBC C buffer type")),
    })
}
fn fixed_output(kind:u32,b:&[u8],ty:i16)->R<Vec<u8>>{
    if matches!(ty,2|9|10|11|91|92|93|-11){return structures::output(kind,b,ty);}
    let s=scalar(kind,b)?;
    Ok(match ty{
        -7=>{let v=match s.as_str(){"0"=>0u8,"1"=>1u8,_=>return Err(overflow())};vec![v]},
        -26|-6=>numeric(i8::try_from(signed_text(&s)?).map_err(|_|overflow())?),
        -28=>numeric(u8::try_from(unsigned_text(&s)?).map_err(|_|overflow())?),
        -15|5=>numeric(i16::try_from(signed_text(&s)?).map_err(|_|overflow())?),
        -17=>numeric(u16::try_from(unsigned_text(&s)?).map_err(|_|overflow())?),
        -16|4=>numeric(i32::try_from(signed_text(&s)?).map_err(|_|overflow())?),
        -18=>numeric(u32::try_from(unsigned_text(&s)?).map_err(|_|overflow())?),
        -25=>numeric(i64::try_from(signed_text(&s)?).map_err(|_|overflow())?),
        -27=>numeric(u64::try_from(unsigned_text(&s)?).map_err(|_|overflow())?),
        7=>{let v=s.parse::<f32>().map_err(|_|overflow())?;if v.is_infinite()&&s!="inf"&&s!="-inf"{return Err(overflow());}numeric(v)},
        8=>numeric(s.parse::<f64>().map_err(|_|overflow())?),
        _=>return Err(unsupported("requested ODBC C target type")),
    })
}
pub(super) unsafe fn output(r:&mut Rows,col:u16,mut ty:i16,data:usize,cap:isize,ind:usize,chunk:bool)->R<Ret>{
    if cap<0{return Err(fault("HY090","negative buffer length"));}
    if ty==99{ty=default_c(&desc(r,col)?)?;}
    let (kind,b)=cell(r,col)?;
    let (offset,done)=if chunk{
        match r.offsets.get(&col){Some((old,off,done)) if *old==ty=>(*off,*done),
            Some(_)=>return Err(fault("HY010","cannot change C type during SQLGetData")),None=>(0,false)}
    }else{(0,false)};
    if done{return Ok(NO_DATA);}
    if kind==0{
        if ind==0{return Err(fault("22002","NULL requires indicator"));}
        unsafe{put(ind as *mut isize,-1);}
        if chunk{r.offsets.insert(col,(ty,0,true));}return Ok(SUCCESS);
    }
    let (bytes,terminator,unit)=match ty{
        1=>(scalar(kind,&b)?.into_bytes(),1,1),
        -8=>{let mut v=Vec::new();for u in scalar(kind,&b)?.encode_utf16(){v.extend_from_slice(&u.to_ne_bytes());}(v,2,2)},
        -2 if kind==16=>(b,0,1),
        // Explicit RustedDuck extension: compound C_BINARY output is
        // a native schema/value parameter packet, never display text.
        -2 if matches!(kind,18..=24|27)=>{
            let row=r.pos.ok_or_else(||fault("24000","cursor is not positioned"))? as usize;
            let bytes=variable(|p,n,out|unsafe{rd_structured_cell(r.id,row,col as usize-1,p,n,out)})?;
            (bytes,0,1)
        }
        -2=>return Err(unsupported("binary target requires BLOB or a compound domain")),
        _=>{
            let v=fixed_output(kind,&b,ty)?;
            unsafe{put(ind as *mut isize,v.len() as isize);}
            if data==0{return Ok(SUCCESS);}
            // ODBC fixed-length target size is determined by C type.
            unsafe{std::ptr::copy_nonoverlapping(v.as_ptr(),data as *mut u8,v.len());}
            if chunk{r.offsets.insert(col,(ty,v.len(),true));}return Ok(SUCCESS);
        }
    };
    let rest=bytes.get(offset..).ok_or_else(||fault("HY010","invalid get-data offset"))?;
    unsafe{put(ind as *mut isize,rest.len() as isize);}
    if data==0{return Ok(SUCCESS);}
    let cap=cap as usize;
    let mut n=rest.len().min(cap.saturating_sub(terminator))/unit*unit;
    // Keep UTF-8 code points and UTF-16 surrogate pairs intact.
    if ty==1{while n>0&&n<rest.len()&&(rest[n]&0xc0)==0x80{n-=1;}}
    if ty== -8&&n>=2&&n<rest.len(){
        let last=u16::from_ne_bytes([rest[n-2],rest[n-1]]);if (0xd800..=0xdbff).contains(&last){n-=2;}
    }
    if n>0{unsafe{std::ptr::copy_nonoverlapping(rest.as_ptr(),data as *mut u8,n);}}
    if terminator!=0&&cap>=n+terminator{unsafe{std::ptr::write_bytes((data as *mut u8).add(n),0,terminator);}}
    let complete=n==rest.len()&&cap>=terminator;
    if chunk{r.offsets.insert(col,(ty,offset+n,complete));}
    Ok(if complete{SUCCESS}else{INFO})
}
fn decimal_param(s:&str,precision:usize,scale:i16)->R<(u32,Vec<u8>)>{
    if precision==0||precision>38||scale<0||scale as usize>precision{return Err(overflow());}
    let ty=rd::numeric::DecimalType::new(precision as u8,scale as u8).map_err(|_|overflow())?;
    let d=rd::numeric::Decimal::parse_exact(ty,s).map_err(|_|overflow())?;
    let mut bytes=vec![precision as u8,scale as u8];bytes.extend_from_slice(&d.coefficient().to_le_bytes());Ok((6,bytes))
}
fn typed_packet(tag:u8,s:String)->(u32,Vec<u8>){
    let mut out=vec![tag];out.extend_from_slice(s.as_bytes());(100,out)
}
fn from_text(s:String,b:Binding)->R<(u32,Vec<u8>)>{
    Ok(match b.sql{
        9|91=>typed_packet(15,s),
        10|92=>typed_packet(16,s),
        11|93=>typed_packet(if b.scale>6{21}else{17},s),
        -11=>typed_packet(24,s),
        2|3=>return decimal_param(&s,b.precision,b.scale),
        -6|5|4|-5=>(1,signed_text(&s)?.to_le_bytes().to_vec()),
        6|7|8=>{let n=s.parse::<f64>().map_err(|_|invalid())?;if !n.is_finite(){return Err(unsupported("nonfinite DOUBLE parameter"));}(5,n.to_le_bytes().to_vec())},
        -7=>{let v=match s.to_ascii_lowercase().as_str(){"0"|"false"=>0,"1"|"true"=>1,_=>return Err(invalid())};(4,vec![v])},
        _=>(26,s.into_bytes()),
    })
}
pub(super) unsafe fn parameter(b:Binding)->R<(u32,Vec<u8>)>{
    let n=if b.indicator==0{b.cap}else{unsafe{read::<isize>(b.indicator)}?};
    if b.indicator!=0&&n== -1{return Ok((0,Vec::new()));}
    if b.indicator!=0&&n<0&&n!= -3{return Err(unsupported("data-at-execution parameters"));}
    let ty=param_c(b);
    if matches!(ty,2|9|10|11|91|92|93|-11){return unsafe{structures::parameter(b,ty)};}
    let result=match ty{
        -2=>{
            let len=usize::try_from(n).map_err(|_|fault("HY090","invalid binary parameter length"))?;
            if len>524288||len>b.cap as usize{return Err(fault("HY090","binary parameter exceeds bound buffer"));}
            let bytes=unsafe{input(b.data as *const u8,len as isize,len)}?;
            (16,bytes)
        }
        1|-8=>{
            // A positive BufferLength bounds even an SQL_NTS scan.
            // When no indicator exists the declared buffer is treated
            // as NUL-terminated, never scanned beyond its byte extent.
            let len=if b.indicator==0{-3}else{n};
            if len>=0&&(len as usize)>1_048_576{return Err(fault("HY001","parameter length limit"));}
            if len>=0&&len>b.cap{return Err(fault("HY090","parameter length exceeds bound buffer"));}
            let bound=if b.cap>0{(b.cap as usize).min(1_048_576)}else{0};
            let s=if ty==1{String::from_utf8(unsafe{input(b.data as *const u8,len,bound)}?).map_err(|_|invalid())?}
                else{
                    if b.cap%2!=0||(len>=0&&len%2!=0){return Err(fault("HY090","odd UTF-16 byte length"));}
                    String::from_utf16(&unsafe{input(b.data as *const u16,if len== -3{-3}else{len/2},bound/2)}?).map_err(|_|invalid())?
                };
            return from_text(s,b);
        }
        -7=>{let n=unsafe{read::<u8>(b.data)}?;if n>1{return Err(invalid());}(4,vec![n])},
        -26|-6=>(1,(unsafe{read::<i8>(b.data)}? as i128).to_le_bytes().to_vec()),
        -28=>(2,(unsafe{read::<u8>(b.data)}? as u128).to_le_bytes().to_vec()),
        -15|5=>(1,(unsafe{read::<i16>(b.data)}? as i128).to_le_bytes().to_vec()),
        -17=>(2,(unsafe{read::<u16>(b.data)}? as u128).to_le_bytes().to_vec()),
        -16|4=>(1,(unsafe{read::<i32>(b.data)}? as i128).to_le_bytes().to_vec()),
        -18=>(2,(unsafe{read::<u32>(b.data)}? as u128).to_le_bytes().to_vec()),
        -25=>(1,(unsafe{read::<i64>(b.data)}? as i128).to_le_bytes().to_vec()),
        -27=>(2,(unsafe{read::<u64>(b.data)}? as u128).to_le_bytes().to_vec()),
        7|8=>{let n=if ty==7{unsafe{read::<f32>(b.data)}? as f64}else{unsafe{read::<f64>(b.data)}?};
            if !n.is_finite(){return Err(unsupported("nonfinite DOUBLE parameter"));}(5,n.to_le_bytes().to_vec())},
        _=>return Err(unsupported("ODBC C parameter type")),
    };
    Ok(result)
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn exact_decimal_and_timestamp(){assert_eq!(decimal_text(i128::MIN,3),"-170141183460469231731687303715884105.728");assert_eq!(timestamp(-1,1_000_000_000).unwrap(),"1969-12-31 23:59:59.999999999");}
}
