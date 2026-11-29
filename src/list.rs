//! Initial homogeneous BIGINT LIST domain.
//! Encode signed order by flipping the sign bit before big-endian
//! serialization. NULL elements sort after all finite integers.
pub(crate) const MAX_ELEMENTS:usize=65_536;
pub fn parse(s:&str)->Result<Vec<Option<i64>>,String>{
    let s=s.trim();
    let inner=s.strip_prefix('[').and_then(|s|s.strip_suffix(']')).ok_or("invalid LIST literal")?.trim();
    if inner.is_empty(){return Ok(Vec::new());}
    let mut out=Vec::new();
    for field in inner.split(','){
        if out.len()>=MAX_ELEMENTS{return Err("LIST element limit".into());}
        let field=field.trim();
        out.push(if field.eq_ignore_ascii_case("null"){None}else{Some(field.parse::<i64>().map_err(|_|"invalid BIGINT LIST element")?)});
    }
    Ok(out)
}
pub fn format(v:&[Option<i64>])->String{
    let mut s=String::from("[");
    use std::fmt::Write;
    for (i,n) in v.iter().enumerate(){
        if i!=0{s.push_str(", ");}
        if let Some(n)=n{write!(&mut s,"{n}").expect("String writer");}else{s.push_str("NULL");}
    }
    s.push(']');s
}
pub(crate) fn encode(v:&[Option<i64>])->Vec<u8>{
    let mut out=Vec::with_capacity(v.len()*9);
    for n in v{
        match n{
            Some(n)=>{out.push(0);out.extend_from_slice(&((*n as u64)^(1u64<<63)).to_be_bytes());}
            None=>{out.push(1);out.extend_from_slice(&[0;8]);}
        }
    }
    out
}
pub(crate) fn valid(bytes:&[u8])->bool{
    bytes.len()%9==0&&bytes.len()/9<=MAX_ELEMENTS&&bytes.chunks_exact(9).all(|p|p[0]==0||(p[0]==1&&p[1..].iter().all(|&b|b==0)))
}
pub(crate) fn decode(bytes:&[u8])->Option<Vec<Option<i64>>>{
    if !valid(bytes){return None;}
    Some(bytes.chunks_exact(9).map(|p|if p[0]==1{None}else{
        Some((u64::from_be_bytes(p[1..].try_into().expect("8 byte element"))^(1u64<<63))as i64)
    }).collect())
}
pub(crate) fn compare(a:&[Option<i64>],b:&[Option<i64>])->std::cmp::Ordering{
    use std::cmp::Ordering;
    for (a,b) in a.iter().zip(b){
        let cmp=match(a,b){(Some(a),Some(b))=>a.cmp(b),(Some(_),None)=>Ordering::Less,(None,Some(_))=>Ordering::Greater,(None,None)=>Ordering::Equal};
        if cmp!=Ordering::Equal{return cmp;}
    }
    a.len().cmp(&b.len())
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_list_order_and_null_identity(){
        let lists=vec![vec![],vec![Some(i64::MIN)],vec![Some(-1)],vec![Some(0)],vec![Some(0),None],vec![Some(i64::MAX)],vec![None]];
        for a in &lists{
            assert_eq!(decode(&encode(a)),Some(a.clone()));
            assert_eq!(parse(&format(a)),Ok(a.clone()));
            for b in &lists{assert_eq!(compare(a,b),encode(a).cmp(&encode(b)));}
        }
        assert!(!valid(&[2;9]));assert!(parse("[1,]").is_err());assert!(parse("[9223372036854775808]").is_err());
    }
}
