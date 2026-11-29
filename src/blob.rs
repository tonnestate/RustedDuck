//! SQL binary literal parsing and lossless raw-byte dictionary encoding.
fn nibble(b:u8)->Option<u8>{
    match b{b'0'..=b'9'=>Some(b-b'0'),b'a'..=b'f'=>Some(b-b'a'+10),b'A'..=b'F'=>Some(b-b'A'+10),_=>None}
}
pub fn parse(text:&str)->Result<Vec<u8>,String>{
    let b=text.as_bytes();let mut out=Vec::with_capacity(b.len());let mut i=0;
    while i<b.len(){
        if b[i]==b'\\'{
            if i+3>=b.len()||b[i+1]!=b'x'{return Err("invalid BLOB escape".into());}
            let hi=nibble(b[i+2]).ok_or("invalid BLOB hex digit")?;
            let lo=nibble(b[i+3]).ok_or("invalid BLOB hex digit")?;
            out.push((hi<<4)|lo);i+=4;
        }else{
            if !b[i].is_ascii(){return Err("non-ASCII BLOB literal requires hex escapes".into());}
            out.push(b[i]);i+=1;
        }
    }
    Ok(out)
}
pub fn format(bytes:&[u8])->String{
    use std::fmt::Write;
    let mut out=String::new();
    for &b in bytes{
        if (32..=126).contains(&b)&&!matches!(b,b'\\'|b'\''|b'"'){out.push(char::from(b));}
        else{write!(&mut out,"\\x{b:02X}").expect("String writer");}
    }
    out
}
pub(crate) fn key(bytes:&[u8])->String{
    const HEX:&[u8;16]=b"0123456789abcdef";
    let mut out=String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes{out.push(char::from(HEX[usize::from(b>>4)]));out.push(char::from(HEX[usize::from(b&15)]));}
    out
}
pub(crate) fn valid_key(s:&str)->bool{
    s.len()%2==0&&s.bytes().all(|b|matches!(b,b'0'..=b'9'|b'a'..=b'f'))
}
pub(crate) fn decode(s:&str)->Option<Vec<u8>>{
    if !valid_key(s){return None;}
    s.as_bytes().chunks_exact(2).map(|p|Some((nibble(p[0])?<<4)|nibble(p[1])?)).collect()
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn all_bytes_and_order(){
        let bytes=(0..=255).collect::<Vec<u8>>();
        assert_eq!(parse(&format(&bytes)),Ok(bytes.clone()));
        assert_eq!(decode(&key(&bytes)),Some(bytes));
        assert_eq!(parse(r"A\x00\xff"),Ok(vec![65,0,255]));
        assert!(parse(r"\xG0").is_err());
        assert!(parse("é").is_err());
        assert_eq!(parse(""),Ok(vec![]));
        assert!(key(&[0,255])<key(&[1]));
        assert!(key(&[1])<key(&[1,0]));
    }
}

use crate::types::LogicalType;
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub(crate) enum Function{Hex,Unhex,ToBase64,FromBase64,OctetLength,Encode,Decode,Concat}
pub(crate) enum Output{Bytes(Vec<u8>),Text(String),Length(i64)}
impl Function{
    pub(crate) fn parse(s:&str)->Option<Self>{
        Some(match s{
            "hex"|"to_hex"=>Self::Hex,"unhex"|"from_hex"=>Self::Unhex,
            "base64"|"to_base64"=>Self::ToBase64,"from_base64"=>Self::FromBase64,
            "octet_length"=>Self::OctetLength,"encode"=>Self::Encode,"decode"=>Self::Decode,
            _=>return None,
        })
    }
    pub(crate) fn name(self)->&'static str{match self{
        Self::Hex=>"hex",Self::Unhex=>"unhex",Self::ToBase64=>"to_base64",Self::FromBase64=>"from_base64",
        Self::OctetLength=>"octet_length",Self::Encode=>"encode",Self::Decode=>"decode",Self::Concat=>"concat",
    }}
    pub(crate) fn arity(self)->usize{if self==Self::Concat{2}else{1}}
    pub(crate) fn null_input(self)->LogicalType{
        match self{Self::ToBase64|Self::OctetLength|Self::Decode|Self::Concat=>LogicalType::Blob,_=>LogicalType::Varchar}
    }
    pub(crate) fn result_type(self,types:&[LogicalType])->Option<LogicalType>{
        use LogicalType::*;
        match (self,types){
            (Self::Hex,[Blob|Varchar])|(Self::ToBase64,[Blob])|(Self::Decode,[Blob])=>Some(Varchar),
            (Self::Unhex|Self::FromBase64|Self::Encode,[Varchar])=>Some(Blob),
            (Self::OctetLength,[Blob])=>Some(BigInt),
            (Self::Concat,[Blob,Blob])=>Some(Blob),
            _=>None,
        }
    }
    pub(crate) fn apply(self,left:&[u8],right:Option<&[u8]>)->Result<Output,String>{
        let max=crate::text::MAX_BYTES;
        match self{
            Self::Hex=>{
                if left.len()>max/2{return Err("hex output limit".into());}
                Ok(Output::Text(key(left).to_ascii_uppercase()))
            }
            Self::Unhex=>Ok(Output::Bytes(unhex(left)?)),
            Self::ToBase64=>{
                if left.len()>max/4*3{return Err("base64 output limit".into());}
                Ok(Output::Text(to_base64(left)))
            }
            Self::FromBase64=>Ok(Output::Bytes(from_base64(left)?)),
            Self::OctetLength=>Ok(Output::Length(i64::try_from(left.len()).map_err(|_|"binary length overflow")?)),
            Self::Encode=>Ok(Output::Bytes(left.to_vec())),
            Self::Decode=>Ok(Output::Text(String::from_utf8(left.to_vec()).map_err(|_|"invalid UTF-8 binary input")?)),
            Self::Concat=>{
                let right=right.ok_or("missing concatenation operand")?;
                let len=left.len().checked_add(right.len()).ok_or("binary concatenation overflow")?;
                if len>max{return Err("binary output limit".into());}
                let mut out=Vec::with_capacity(len);out.extend_from_slice(left);out.extend_from_slice(right);
                Ok(Output::Bytes(out))
            }
        }
    }
}
fn unhex(mut bytes:&[u8])->Result<Vec<u8>,String>{
    let mut out=Vec::with_capacity((bytes.len()+1)/2);
    if bytes.len()%2!=0{out.push(nibble(bytes[0]).ok_or("invalid hex digit")?);bytes=&bytes[1..];}
    for p in bytes.chunks_exact(2){out.push((nibble(p[0]).ok_or("invalid hex digit")?<<4)|nibble(p[1]).ok_or("invalid hex digit")?);}
    Ok(out)
}
const BASE64:&[u8;64]=b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
fn to_base64(bytes:&[u8])->String{
    let mut out=String::with_capacity((bytes.len()+2)/3*4);
    for chunk in bytes.chunks(3){
        let a=chunk[0];let b=chunk.get(1).copied().unwrap_or(0);let c=chunk.get(2).copied().unwrap_or(0);
        out.push(char::from(BASE64[(a>>2) as usize]));
        out.push(char::from(BASE64[(((a&3)<<4)|(b>>4)) as usize]));
        out.push(if chunk.len()>1{char::from(BASE64[(((b&15)<<2)|(c>>6)) as usize])}else{'='});
        out.push(if chunk.len()>2{char::from(BASE64[(c&63) as usize])}else{'='});
    }
    out
}
fn from_base64(bytes:&[u8])->Result<Vec<u8>,String>{
    if bytes.len()%4!=0{return Err("invalid base64 length".into());}
    let value=|b:u8|->Result<u8,String>{BASE64.iter().position(|&x|x==b).map(|i|i as u8).ok_or("invalid base64 digit".into())};
    let mut out=Vec::with_capacity(bytes.len()/4*3);
    for (i,p) in bytes.chunks_exact(4).enumerate(){
        let last=i+1==bytes.len()/4;
        let a=value(p[0])?;let b=value(p[1])?;
        out.push((a<<2)|(b>>4));
        if p[2]==b'='{
            if !last||p[3]!=b'='||b&15!=0{return Err("invalid base64 padding".into());}
            continue;
        }
        let c=value(p[2])?;out.push((b<<4)|(c>>2));
        if p[3]==b'='{
            if !last||c&3!=0{return Err("invalid base64 padding".into());}
            continue;
        }
        out.push((c<<6)|value(p[3])?);
    }
    Ok(out)
}
#[cfg(test)]
mod binary_function_tests{
    use super::*;
    #[test]
    fn encodings_roundtrip(){
        for n in 0..=256{
            let bytes=(0..n).map(|i|i as u8).collect::<Vec<_>>();
            assert_eq!(unhex(key(&bytes).as_bytes()),Ok(bytes.clone()));
            assert_eq!(from_base64(to_base64(&bytes).as_bytes()),Ok(bytes));
        }
        assert_eq!(unhex(b"ABC"),Ok(vec![10,188]));
        assert_eq!(to_base64(b"foobar"),"Zm9vYmFy");
        assert!(from_base64(b"AA=A").is_err());
        assert!(unhex(b"GG").is_err());
        assert!(Function::Decode.apply(&[255],None).is_err());
    }
}
