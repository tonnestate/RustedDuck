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
pub(crate) fn valid_for(ty:crate::types::LogicalType,bytes:&[u8])->bool{
    valid(bytes)&&ty.array_length().map_or(true,|n|n as usize==bytes.len()/9)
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

use crate::types::LogicalType;
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub(crate) enum Function{Length,Extract,Contains,Append,Prepend,Concat,StrictConcat,Slice,Sum,Avg,Min,Max,Sort,Distinct,Reverse}
pub(crate) enum Output{Scalar(Option<i64>),List(Option<Vec<u8>>),Wide(Option<i128>)}
impl Function{
    pub(crate) fn parse(s:&str)->Option<Self>{Some(match s{
        "length"|"len"|"array_length"|"list_length"=>Self::Length,
        "list_extract"|"array_extract"|"list_element"|"array_element"=>Self::Extract,
        "list_contains"|"list_has"|"array_contains"|"array_has"=>Self::Contains,
        "list_append"|"array_append"|"array_push_back"=>Self::Append,
        "list_prepend"|"array_prepend"|"array_push_front"=>Self::Prepend,
        "list_concat"|"list_cat"|"array_concat"|"array_cat"=>Self::Concat,
        "list_slice"|"array_slice"=>Self::Slice,
        "list_sum"=>Self::Sum,"list_avg"=>Self::Avg,"list_min"=>Self::Min,"list_max"=>Self::Max,
        "list_sort"|"array_sort"=>Self::Sort,"list_distinct"|"array_distinct"=>Self::Distinct,
        "list_reverse"|"array_reverse"=>Self::Reverse,_=>return None,
    })}
    pub(crate) fn name(self)->&'static str{match self{
        Self::Length=>"length",Self::Extract=>"list_extract",Self::Contains=>"list_contains",
        Self::Append=>"list_append",Self::Prepend=>"list_prepend",Self::Concat=>"list_concat",
        Self::StrictConcat=>"list_concat_strict",Self::Slice=>"list_slice",
        Self::Sum=>"list_sum",Self::Avg=>"list_avg",Self::Min=>"list_min",Self::Max=>"list_max",
        Self::Sort=>"list_sort",Self::Distinct=>"list_distinct",Self::Reverse=>"list_reverse",
    }}
    pub(crate) fn accepts_arity(self,n:usize)->bool{match self{
        Self::Length|Self::Sum|Self::Avg|Self::Min|Self::Max|Self::Sort|Self::Distinct|Self::Reverse=>n==1,Self::Slice=>n==3,Self::Concat=>(1..=64).contains(&n),_=>n==2,
    }}
    pub(crate) fn input_type(self,i:usize)->LogicalType{
        if matches!(self,Self::Concat|Self::StrictConcat)||(self==Self::Prepend&&i==1)||(self!=Self::Prepend&&i==0){LogicalType::BigIntList}
        else{LogicalType::BigInt}
    }
    pub(crate) fn result_type(self)->LogicalType{match self{
        Self::Length|Self::Extract|Self::Min|Self::Max=>LogicalType::BigInt,
        Self::Sum=>LogicalType::HugeInt,Self::Avg=>LogicalType::Double,Self::Contains=>LogicalType::Boolean,_=>LogicalType::BigIntList,
    }}
    pub(crate) fn apply(self,lists:&[Option<&[u8]>],args:&[Option<i64>])->Result<Output,String>{
        if self==Self::Concat||self==Self::StrictConcat{
            if self==Self::StrictConcat&&lists.iter().any(Option::is_none){return Ok(Output::List(None));}
            let mut out=Vec::new();
            for bytes in lists.iter().flatten(){
                if out.len()+bytes.len()>MAX_ELEMENTS*9{return Err("LIST element limit".into());}
                out.extend_from_slice(bytes);
            }
            return Ok(Output::List(Some(out)));
        }
        let list=lists[0];
        if matches!(self,Self::Append|Self::Prepend){
            let mut out=list.unwrap_or(&[]).to_vec();
            if out.len()/9>=MAX_ELEMENTS{return Err("LIST element limit".into());}
            let element=encode(&[args[if self==Self::Prepend{0}else{1}]]);
            if self==Self::Prepend{let mut head=element;head.extend_from_slice(&out);out=head;}else{out.extend_from_slice(&element);}
            return Ok(Output::List(Some(out)));
        }
        let Some(bytes)=list else{return Ok(match self.result_type(){
            LogicalType::BigIntList=>Output::List(None),LogicalType::HugeInt=>Output::Wide(None),_=>Output::Scalar(None),
        });};
        let n=(bytes.len()/9)as i64;
        match self{
            Self::Length=>Ok(Output::Scalar(Some(n))),
            Self::Sum|Self::Avg|Self::Min|Self::Max=>{
                // Each element is at most 64 bits and there are at most
                // 65536 elements: the entire exact sum fits in i128.
                let mut count=0u64;let mut sum=0i128;
                let mut min=None::<i64>;let mut max=None::<i64>;
                for p in bytes.chunks_exact(9){
                    if p[0]==1{continue;}
                    let v=(u64::from_be_bytes(p[1..].try_into().expect("8 byte element"))^(1u64<<63))as i64;
                    count+=1;sum+=i128::from(v);
                    min=Some(min.map_or(v,|x|x.min(v)));max=Some(max.map_or(v,|x|x.max(v)));
                }
                Ok(match self{
                    Self::Sum=>Output::Wide((count!=0).then_some(sum)),
                    Self::Avg=>Output::Scalar(crate::numeric::scaled_mean(sum,count,0).map(crate::numeric::double_key)),
                    Self::Min=>Output::Scalar(min),Self::Max=>Output::Scalar(max),_=>unreachable!(),
                })
            }
            Self::Sort|Self::Distinct|Self::Reverse=>{
                // Compare native ordered nine-byte elements, not materialized
                // SQL values. DISTINCT drops NULL; its order is unspecified.
                let mut elements=bytes.chunks_exact(9).collect::<Vec<_>>();
                match self{
                    Self::Sort=>elements.sort_unstable(),
                    Self::Distinct=>{elements.retain(|p|p[0]==0);elements.sort_unstable();elements.dedup();}
                    Self::Reverse=>elements.reverse(),
                    _=>unreachable!(),
                }
                let mut out=Vec::with_capacity(elements.len()*9);
                for p in elements{out.extend_from_slice(p);}
                Ok(Output::List(Some(out)))
            }
            Self::Extract=>{
                let Some(index)=args[1]else{return Ok(Output::Scalar(None));};
                let index=if index<0{n+i128::from(index).max(i128::from(-n-1))as i64+1}else{index};
                if index<1||index>n{return Ok(Output::Scalar(None));}
                let at=(index as usize-1)*9;
                Ok(Output::Scalar(decode(&bytes[at..at+9]).ok_or("invalid LIST element")?[0]))
            }
            Self::Contains=>{
                let Some(v)=args[1]else{return Ok(Output::Scalar(None));};
                if n==0{return Ok(Output::Scalar(Some(0)));}
                let key=encode(&[Some(v)]);
                Ok(Output::Scalar(Some(i64::from(bytes.chunks_exact(9).any(|p|p==key.as_slice())))))
            }
            Self::Slice=>{
                let (Some(begin),Some(end))=(args[1],args[2])else{return Ok(Output::List(None));};
                let norm=|i:i64|if i<0{i128::from(n)+i128::from(i)+1}else{i128::from(i)};
                let begin=norm(begin).max(1);let end=norm(end).min(i128::from(n));
                if end<begin{return Ok(Output::List(Some(Vec::new())));}
                Ok(Output::List(Some(bytes[((begin-1)as usize)*9..(end as usize)*9].to_vec())))
            }
            _=>Err("invalid LIST function".into()),
        }
    }
}
#[cfg(test)]
mod function_tests{
    use super::*;
    #[test]
    fn exact_list_operations(){
        let bytes=encode(&[Some(-2),None,Some(8)]);
        let l=[Some(bytes.as_slice())];
        assert!(matches!(Function::Length.apply(&l,&[Some(0)]),Ok(Output::Scalar(Some(3)))));
        assert!(matches!(Function::Extract.apply(&l,&[Some(0),Some(-1)]),Ok(Output::Scalar(Some(8)))));
        assert!(matches!(Function::Extract.apply(&l,&[Some(0),Some(i64::MIN)]),Ok(Output::Scalar(None))));
        assert!(matches!(Function::Contains.apply(&l,&[Some(0),Some(-2)]),Ok(Output::Scalar(Some(1)))));
        assert!(matches!(Function::Contains.apply(&l,&[Some(0),Some(9)]),Ok(Output::Scalar(Some(0)))));
        assert!(matches!(Function::Slice.apply(&l,&[Some(0),Some(-2),Some(-1)]),Ok(Output::List(Some(v))) if decode(&v)==Some(vec![None,Some(8)])));
        assert!(matches!(Function::Append.apply(&l,&[Some(0),None]),Ok(Output::List(Some(v))) if decode(&v)==Some(vec![Some(-2),None,Some(8),None])));
        assert!(matches!(Function::Concat.apply(&[None,Some(&bytes)],&[None,Some(0)]),Ok(Output::List(Some(v))) if v==bytes));
        assert!(matches!(Function::StrictConcat.apply(&[None,Some(&bytes)],&[None,Some(0)]),Ok(Output::List(None))));
    }
}

#[cfg(test)]
mod aggregate_function_tests{
    use super::*;
    #[test]
    fn exact_list_aggregates_and_order(){
        let bytes=encode(&[Some(i64::MAX),None,Some(i64::MAX),Some(-2)]);
        let l=[Some(bytes.as_slice())];
        assert!(matches!(Function::Sum.apply(&l,&[Some(0)]),Ok(Output::Wide(Some(n))) if n==2*i128::from(i64::MAX)-2));
        assert!(matches!(Function::Min.apply(&l,&[Some(0)]),Ok(Output::Scalar(Some(-2)))));
        assert!(matches!(Function::Max.apply(&l,&[Some(0)]),Ok(Output::Scalar(Some(i64::MAX)))));
        assert!(matches!(Function::Sort.apply(&l,&[Some(0)]),Ok(Output::List(Some(v))) if decode(&v)==Some(vec![Some(-2),Some(i64::MAX),Some(i64::MAX),None])));
        assert!(matches!(Function::Distinct.apply(&l,&[Some(0)]),Ok(Output::List(Some(v))) if decode(&v)==Some(vec![Some(-2),Some(i64::MAX)])));
        assert!(matches!(Function::Reverse.apply(&l,&[Some(0)]),Ok(Output::List(Some(v))) if decode(&v)==Some(vec![Some(-2),Some(i64::MAX),None,Some(i64::MAX)])));
        for b in [vec![],encode(&[None,None])]{
            assert!(matches!(Function::Sum.apply(&[Some(&b)],&[Some(0)]),Ok(Output::Wide(None))));
            assert!(matches!(Function::Avg.apply(&[Some(&b)],&[Some(0)]),Ok(Output::Scalar(None))));
        }
        let b=encode(&[Some(1),None,Some(2)]);
        assert!(matches!(Function::Avg.apply(&[Some(&b)],&[Some(0)]),Ok(Output::Scalar(Some(v))) if v==crate::numeric::double_key(1.5)));
        assert!(matches!(Function::Sum.apply(&[None],&[None]),Ok(Output::Wide(None))));
    }
}

#[cfg(test)]
mod array_domain_tests{
    use super::*;
    #[test]
    fn exact_dimension_certificate(){
        let bytes=encode(&[Some(1),None,Some(i64::MIN)]);
        assert!(valid_for(LogicalType::BigIntArray(3),&bytes));
        assert!(valid_for(LogicalType::BigIntList,&bytes));
        assert!(!valid_for(LogicalType::BigIntArray(2),&bytes));
        assert!(!valid_for(LogicalType::BigIntArray(3),&[1;27]));
    }
}
