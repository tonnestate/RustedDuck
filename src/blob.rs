//! Binary values backed by a canonical hexadecimal dictionary spelling.
//! This is an exact compatibility representation, not a raw-byte codec.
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
