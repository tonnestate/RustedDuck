//! Fixed ODBC C structures, encoded fieldwise without reading padding.
use super::*;
fn u16_at(b:&[u8],i:usize)->R<u16>{Ok(u16::from_ne_bytes(fixed(b.get(i..i+2).ok_or_else(invalid)?)?))}
fn u32_at(b:&[u8],i:usize)->R<u32>{Ok(u32::from_ne_bytes(fixed(b.get(i..i+4).ok_or_else(invalid)?)?))}
fn temporal_error()->Fault{fault("22008","temporal value outside exact ODBC C structure domain")}
fn date_bytes(day:i32)->R<Vec<u8>>{
    if matches!(day,i32::MIN|i32::MAX){return Err(temporal_error());}
    let s=rd::temporal::format_date(day);let mut f=s.split('-');
    let year=f.next().and_then(|v|v.parse::<i16>().ok()).ok_or_else(temporal_error)?;
    let month=f.next().and_then(|v|v.parse::<u16>().ok()).ok_or_else(temporal_error)?;
    let day=f.next().and_then(|v|v.parse::<u16>().ok()).ok_or_else(temporal_error)?;
    if year<1||f.next().is_some(){return Err(temporal_error());}
    let mut out=Vec::with_capacity(6);
    out.extend_from_slice(&year.to_ne_bytes());out.extend_from_slice(&month.to_ne_bytes());
    out.extend_from_slice(&day.to_ne_bytes());Ok(out)
}
fn clock_bytes(s:i64)->R<Vec<u8>>{
    if !(0..86400).contains(&s){return Err(temporal_error());}
    let mut out=Vec::with_capacity(6);
    for v in [s/3600,s/60%60,s%60]{out.extend_from_slice(&(v as u16).to_ne_bytes());}
    Ok(out)
}
fn timestamp_bytes(kind:u32,b:&[u8])->R<Vec<u8>>{
    let (seconds,nanos)=match kind{
        7=>{let day=i32::from_le_bytes(fixed(b)?);date_bytes(day)?;(i64::from(day)*86400,0)},
        9|10|11|12=>{
            let n=i64::from_le_bytes(fixed(b)?);
            if matches!(n,i64::MIN|i64::MAX){return Err(temporal_error());}
            let units=match kind{9=>1_000_000,10=>1,11=>1000,_=>1_000_000_000};
            (n.div_euclid(units),(n.rem_euclid(units)*(1_000_000_000/units)) as u32)
        }
        _=>return Err(unsupported("timestamp structure requires zone-less timestamp or DATE")),
    };
    let day=i32::try_from(seconds.div_euclid(86400)).map_err(|_|temporal_error())?;
    let mut out=date_bytes(day)?;out.extend(clock_bytes(seconds.rem_euclid(86400))?);
    out.extend_from_slice(&nanos.to_ne_bytes());Ok(out)
}
fn numeric_parts(kind:u32,b:&[u8])->R<(u8,u8,bool,u128)>{
    let (width,scale,negative,mag)=match kind{
        1=>{let n=i128::from_le_bytes(fixed(b)?);(0,0,n<0,n.unsigned_abs())},
        2|3=>(0,0,false,u128::from_le_bytes(fixed(b)?)),
        6=>{if b.len()!=18{return Err(invalid());}let n=i128::from_le_bytes(fixed(&b[2..])?);(b[0],b[1],n<0,n.unsigned_abs())},
        _=>return Err(unsupported("SQL_C_NUMERIC requires exact integer or DECIMAL")),
    };
    let digits=if mag==0{1}else{mag.ilog10()+1};
    let width=if width==0{digits as u8}else{width};
    if width>38||scale>width||digits>u32::from(width){return Err(overflow());}
    Ok((width,scale,negative,mag))
}
fn guid_output(b:&[u8])->R<Vec<u8>>{
    let b=fixed::<16>(b)?;let mut out=Vec::with_capacity(16);
    out.extend_from_slice(&u32::from_be_bytes(fixed(&b[..4])?).to_ne_bytes());
    out.extend_from_slice(&u16::from_be_bytes(fixed(&b[4..6])?).to_ne_bytes());
    out.extend_from_slice(&u16::from_be_bytes(fixed(&b[6..8])?).to_ne_bytes());
    out.extend_from_slice(&b[8..]);Ok(out)
}
pub(super) fn output(kind:u32,b:&[u8],ty:i16)->R<Vec<u8>>{
    match ty{
        9|91 if kind==7=>date_bytes(i32::from_le_bytes(fixed(b)?)),
        10|92 if kind==8=>{let us=i64::from_le_bytes(fixed(b)?);if us%1_000_000!=0{return Err(temporal_error());}clock_bytes(us/1_000_000)},
        11|93=>timestamp_bytes(kind,b),
        2=>{let (precision,scale,negative,mag)=numeric_parts(kind,b)?;
            let mut out=vec![precision,scale,u8::from(!negative)];out.extend_from_slice(&mag.to_le_bytes());Ok(out)},
        -11 if kind==15=>guid_output(b),
        _=>Err(unsupported("requested ODBC structure conversion")),
    }
}
fn date_text(b:&[u8])->R<String>{
    let year=u16_at(b,0)? as i16;let month=u16_at(b,2)?;let day=u16_at(b,4)?;
    if year<1{return Err(temporal_error());}
    let s=format!("{year:04}-{month:02}-{day:02}");
    rd::temporal::parse_date(&s).map_err(|_|temporal_error())?;Ok(s)
}
fn time_text(b:&[u8],i:usize)->R<String>{
    let h=u16_at(b,i)?;let m=u16_at(b,i+2)?;let s=u16_at(b,i+4)?;
    if h>23||m>59||s>59{return Err(temporal_error());}Ok(format!("{h:02}:{m:02}:{s:02}"))
}
fn numeric_input(bytes:[u8;19],binding:Binding)->R<(u32,Vec<u8>)>{
    let precision=bytes[0];let scale=bytes[1] as i8;let sign=bytes[2];
    let mut mag=u128::from_le_bytes(fixed(&bytes[3..])?);
    if sign>1||precision==0||precision>38||i16::from(scale)>i16::from(precision){return Err(overflow());}
    if mag>=10u128.pow(u32::from(precision)){return Err(overflow());}
    let actual_scale=if scale<0{
        mag=mag.checked_mul(10u128.checked_pow(u32::from(scale.unsigned_abs())).ok_or_else(overflow)?).ok_or_else(overflow)?;0
    }else{scale as u8};
    let signed=i128::try_from(mag).map_err(|_|overflow())?;
    let n=if sign==0{-signed}else{signed};
    let digits=if mag==0{1}else{mag.ilog10()+1};
    let width=if binding.precision==0{(digits as usize).max(actual_scale as usize).max(precision as usize)}else{binding.precision};
    let scale=if binding.precision==0{i16::from(actual_scale)}else{binding.scale};
    decimal_param(&decimal_text(n,actual_scale),width,scale)
}
fn guid_input(b:[u8;16])->R<String>{
    let mut out=Vec::with_capacity(16);
    out.extend_from_slice(&u32_at(&b,0)?.to_be_bytes());out.extend_from_slice(&u16_at(&b,4)?.to_be_bytes());
    out.extend_from_slice(&u16_at(&b,6)?.to_be_bytes());out.extend_from_slice(&b[8..]);
    Ok(rd::uuid::format(u128::from_be_bytes(fixed(&out)?)))
}
pub(super) unsafe fn parameter(b:Binding,ty:i16)->R<(u32,Vec<u8>)>{
    match ty{
        9|91=>Ok(typed_packet(15,date_text(&unsafe{read::<[u8;6]>(b.data)}?)?)),
        10|92=>Ok(typed_packet(16,time_text(&unsafe{read::<[u8;6]>(b.data)}?,0)?)),
        11|93=>{
            let raw=unsafe{read::<[u8;16]>(b.data)}?;let fraction=u32_at(&raw,12)?;
            if fraction>=1_000_000_000||!(0..=9).contains(&b.scale){return Err(temporal_error());}
            if fraction%10u32.pow(9-b.scale as u32)!=0{return Err(temporal_error());}
            let text=format!("{} {}.{fraction:09}",date_text(&raw)?,time_text(&raw,6)?);
            Ok(typed_packet(if b.scale>6{21}else{17},text))
        }
        2=>numeric_input(unsafe{read::<[u8;19]>(b.data)}?,b),
        -11=>Ok(typed_packet(24,guid_input(unsafe{read::<[u8;16]>(b.data)}?)?)),
        _=>Err(unsupported("ODBC C structure parameter")),
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn binding(ty:i16)->Binding{Binding{ty,sql:0,data:0,cap:0,indicator:0,precision:0,scale:0}}
    #[test]fn date_and_negative_nanosecond_timestamp(){
        let day=rd::temporal::parse_date("2000-02-29").unwrap();
        assert_eq!(date_text(&output(7,&day.to_le_bytes(),91).unwrap()).unwrap(),"2000-02-29");
        let b=timestamp_bytes(12,&(-1i64).to_le_bytes()).unwrap();
        assert_eq!(b.len(),16);assert_eq!(date_text(&b).unwrap(),"1969-12-31");
        assert_eq!(time_text(&b,6).unwrap(),"23:59:59");assert_eq!(u32_at(&b,12).unwrap(),999_999_999);
        assert!(output(8,&1i64.to_le_bytes(),92).is_err());assert!(output(7,&i32::MAX.to_le_bytes(),91).is_err());
    }
    #[test]fn exact_numeric_struct(){
        let mut wire=vec![8,3];wire.extend_from_slice(&(-12345i128).to_le_bytes());
        let bytes=output(6,&wire,2).unwrap();assert_eq!(&bytes[..3],&[8,3,0]);
        assert_eq!(numeric_input(bytes.try_into().unwrap(),binding(2)).unwrap(),(6,wire));
        assert!(output(2,&u128::MAX.to_le_bytes(),2).is_err());
    }
    #[test]fn guid_roundtrip_and_array_widths(){
        let n=0x00112233445566778899aabbccddeeffu128;
        let b=output(15,&n.to_be_bytes(),-11).unwrap();
        assert_eq!(guid_input(b.try_into().unwrap()).unwrap(),"00112233-4455-6677-8899-aabbccddeeff");
        for (ty,width) in [(91,6),(92,6),(93,16),(2,19),(-11,16)]{assert_eq!(c_width(ty,0).unwrap(),width);}
    }
}
