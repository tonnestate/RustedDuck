//! UUID identity is a full 128-bit unsigned value, not a string ID.
//! Reuse both order-preserving unsigned lanes of UHUGEINT.
use crate::types::LogicalType;
use crate::wide::{self,Integer};
use crate::predicate::{Compare,Predicate};

pub fn parse(text:&str)->Result<u128,String>{
    let s=if let Some(inner)=text.strip_prefix('{'){inner.strip_suffix('}').ok_or("invalid UUID braces")?}else{text};
    if s.len()>256{return Err("UUID input too long".into());}
    let mut value=0u128;let mut digits=0;
    for b in s.bytes(){
        if b==b'-'{continue;}
        let n=match b{b'0'..=b'9'=>b-b'0',b'a'..=b'f'=>b-b'a'+10,b'A'..=b'F'=>b-b'A'+10,_=>return Err("invalid UUID hexadecimal digit".into())};
        if digits==32{return Err("UUID too long".into());}
        value=(value<<4)|u128::from(n);digits+=1;
    }
    if digits!=32{return Err("UUID requires 32 hexadecimal digits".into());}
    Ok(value)
}
pub fn format(value:u128)->String{
    format!("{:08x}-{:04x}-{:04x}-{:04x}-{:012x}",value>>96,(value>>80)&0xffff,(value>>64)&0xffff,(value>>48)&0xffff,value&0xffffffffffff)
}
pub(crate) fn encode(text:&str)->Result<Vec<Option<i64>>,String>{
    let (h,l)=wide::split(LogicalType::Uuid,Integer::Unsigned(parse(text)?)).ok_or("UUID encoding failed")?;
    Ok(vec![Some(h),Some(l)])
}
pub(crate) fn decode(h:i64,l:i64)->u128{
    wide::combine(LogicalType::Uuid,h,l).and_then(|v|v.as_u128()).expect("valid UUID lanes")
}
pub(crate) fn predicate(types:&[LogicalType],column:usize,op:Compare,text:&str)->Result<Predicate,String>{
    Ok(wide::comparison(types,column,op,Some(Integer::Unsigned(parse(text)?))))
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_order_and_format(){
        let values=[0,1,(1u128<<63)-1,1u128<<63,(1u128<<127)-1,1u128<<127,u128::MAX];
        let mut previous=None;
        for v in values{
            assert_eq!(parse(&format(v)),Ok(v));
            let (h,l)=wide::split(LogicalType::Uuid,Integer::Unsigned(v)).unwrap();
            assert_eq!(decode(h,l),v);
            if let Some(p)=previous{assert!(p<(h,l));}
            previous=Some((h,l));
        }
        assert_eq!(parse("{34AC0290-3132-4F21-9A83-FD26DCCD7A42}").map(format),Ok("34ac0290-3132-4f21-9a83-fd26dccd7a42".into()));
        assert!(parse("1234").is_err());
        assert!(parse("xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx").is_err());
    }
}
