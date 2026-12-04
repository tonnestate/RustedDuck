//! Exact byte-level deltas for explicitly tagged MVC structural records.
//! No semantic equivalence or rewriting of provenance is inferred here.
//! Both encodings reconstruct the original byte sequence, including order.
#[derive(Clone,Debug,Eq,PartialEq)]
pub(super) enum Patch<'a>{
    Splice{prefix:usize,suffix:usize,middle:&'a [u8]},
    Runs(Vec<(usize,&'a [u8])>),
}
impl Patch<'_>{
    /// Includes the base id, but excludes the common opcode.
    pub(super) fn cost(&self)->usize{
        match self{
            Self::Splice{middle,..}=>32usize.saturating_add(middle.len()),
            Self::Runs(runs)=>runs.iter().fold(16usize,|n,(_,b)|n.saturating_add(16).saturating_add(b.len())),
        }
    }
}

/// Restrict structural deltas to record families with an explicit format tag.
/// A tag alone does not assert that a record is a valid proof or graph.
pub(super) fn family(bytes:&[u8])->Option<[u8;8]>{
    let tag:[u8;8]=bytes.get(..8)?.try_into().ok()?;
    match &tag{
        b"RDGRAPH1"|b"RDKNOW01"|b"RDREAS01"|b"RDGF2M01"=>Some(tag),
        _=>None,
    }
}

pub(super) fn choose<'a>(base:&[u8],target:&'a [u8])->Option<Patch<'a>>{
    if family(base).is_none()||family(base)!=family(target)||base==target{return None;}
    let raw=target.len().saturating_add(8);
    let prefix=base.iter().zip(target).take_while(|(a,b)|a==b).count();
    let suffix=base[prefix..].iter().rev().zip(target[prefix..].iter().rev())
        .take_while(|(a,b)|a==b).count();
    let splice=Patch::Splice{prefix,suffix,middle:&target[prefix..target.len()-suffix]};
    let mut best=if splice.cost()<raw{Some(splice)}else{None};
    if base.len()==target.len(){
        let limit=best.as_ref().map_or(raw,Patch::cost);
        let mut runs:Vec<(usize,&[u8])>=Vec::new();
        let mut cost=16usize;
        let mut i=prefix;
        while i<target.len(){
            if base[i]==target[i]{i+=1;continue;}
            let start=i;
            while i<target.len()&&base[i]!=target[i]{i+=1;}
            // Merge small equal gaps: extending a run is cheaper than
            // another pair of u64 offset/length fields.
            if let Some((offset,previous))=runs.last_mut(){
                let offset_value:usize=*offset;
                let end=offset_value+previous.len();
                if start-end<=16{
                    cost=cost.saturating_add(i-end);
                    *previous=&target[offset_value..i];
                }else{
                    cost=cost.saturating_add(16+i-start);
                    runs.push((start,&target[start..i]));
                }
            }else{
                cost=cost.saturating_add(16+i-start);
                runs.push((start,&target[start..i]));
            }
            if cost>=limit{return best;}
        }
        if !runs.is_empty()&&cost<limit{best=Some(Patch::Runs(runs));}
    }
    best
}
pub(super) fn splice_len(base_len:usize,prefix:usize,suffix:usize,middle_len:usize)->Option<usize>{
    let preserved=prefix.checked_add(suffix)?;
    if preserved>base_len{return None;}
    preserved.checked_add(middle_len)
}
pub(super) fn splice(base:&[u8],prefix:usize,suffix:usize,middle:&[u8])->Option<Vec<u8>>{
    let len=splice_len(base.len(),prefix,suffix,middle.len())?;
    let mut out=Vec::with_capacity(len);
    out.extend_from_slice(&base[..prefix]);out.extend_from_slice(middle);
    out.extend_from_slice(&base[base.len()-suffix..]);
    if family(&out)!=family(base)||out==base{return None;}
    Some(out)
}
pub(super) fn apply_runs(base:&[u8],runs:&[(usize,&[u8])])->Option<Vec<u8>>{
    if runs.is_empty()||family(base).is_none(){return None;}
    let mut end=0;
    for &(offset,bytes) in runs{
        let next=offset.checked_add(bytes.len())?;
        if bytes.is_empty()||offset<end||next>base.len()||base[offset..next]==*bytes{return None;}
        end=next;
    }
    let mut out=base.to_vec();
    for &(offset,bytes) in runs{out[offset..offset+bytes.len()].copy_from_slice(bytes);}
    if family(&out)!=family(base){return None;}
    Some(out)
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_splice_and_disjoint_runs(){
        let mut a=b"RDGRAPH1".to_vec();a.extend((0..2000).map(|i|(i%251)as u8));
        let mut b=a.clone();b[100]^=1;b[1900]^=1;
        let p=choose(&a,&b).unwrap();
        assert_eq!(p.cost(),50);
        assert!(matches!(&p,Patch::Runs(_)));
        if let Patch::Runs(r)=p{assert_eq!(apply_runs(&a,&r),Some(b));}
        let mut c=a.clone();c.splice(1000..1002,[8,9,10,11,12]);
        let p=choose(&a,&c).unwrap();
        if let Patch::Splice{prefix,suffix,middle}=p{
            assert_eq!(splice(&a,prefix,suffix,middle),Some(c));
        }else{panic!("expected splice");}
    }
    #[test]
    fn invalid_ranges_and_unprofitable_records(){
        let b=b"RDGRAPH1abcdefghijklmnop";
        assert!(splice(b,usize::MAX,1,b"x").is_none());
        assert!(splice(b,10,20,b"x").is_none());
        assert!(apply_runs(b,&[(10,b"xx"),(11,b"y")]).is_none());
        assert!(apply_runs(b,&[(b.len(),b"x")]).is_none());
        assert!(apply_runs(b,&[(0,b"X")]).is_none());
        assert!(choose(b"ordinary text",b"ordinary text changed").is_none());
        assert!(choose(b,b).is_none());
        assert!(choose(b,b"RDGRAPH1different").is_none());
    }
    #[test]
    fn deterministic_roundtrip_over_many_edit_patterns(){
        let mut a=b"RDKNOW01".to_vec();a.extend((0..300).map(|i|(i%97)as u8));
        for i in 8..a.len(){
            let mut b=a.clone();b[i]^=31;
            let p=choose(&a,&b).unwrap();
            let decoded=match p{
                Patch::Splice{prefix,suffix,middle}=>splice(&a,prefix,suffix,middle),
                Patch::Runs(r)=>apply_runs(&a,&r),
            };
            assert_eq!(decoded,Some(b));
        }
    }
}
