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
pub(crate) enum Function{Statistical(crate::statistics::Statistic),Length,Extract,Subscript,Contains,Append,Prepend,Concat,StrictConcat,Slice,Sum,Avg,Min,Max,Product,Median,Mode,Entropy,First,Last,AnyValue,FSum,FAvg,Sem,StringAgg,BoolAnd,BoolOr,BitAnd,BitOr,BitXor,BitStringAgg,Histogram,MapConstruct,MapCardinality,MapExtract,MapExtractValue,MapContains,MapContainsEntry,MapContainsValue,MapKeys,MapValues,MapConcat,StructPack,Row,StructExtract,StructInsert,StructUpdate,StructConcat,StructExtractAt,MapEntries,MapFromEntries,UnionValue,UnionExtract,UnionTag,EnumCode,EnumFirst,EnumLast,EnumRange,EnumRangeBoundary,JsonParse,JsonValid,JsonExtract,JsonExtractString,JsonArrow,JsonArrowText,JsonExists,JsonValue,JsonType,JsonArrayLength,JsonKeys,JsonStructure,JsonContains,JsonMergePatch,JsonObject,JsonArray,ToJson,JsonTransform,JsonTransformStrict,Unnest,BitCount,BitLength,BitOctetLength,BitGet,BitSet,BitPosition,BitPad,BitwiseAnd,BitwiseOr,BitwiseXor,BitwiseNot,BitShiftLeft,BitShiftRight,Skewness,Kurtosis,KurtosisPop,Mad,VarPop,VarSamp,StddevPop,StddevSamp,Sort,ReverseSort,GradeUp,Distinct,Unique,Count,ApproxCountDistinct,Aggregate,Reverse,Position,HasAny,HasAll,Intersect,InnerProduct,NegativeInnerProduct,Distance,CosineSimilarity,CosineDistance,CrossProduct,Resize,Select,Where,Transform,Filter,Reduce,Range,GenerateSeries,ListValue,ArrayValue,Comparison(crate::predicate::Compare),IsNull(bool)}
pub(crate) enum Output{Scalar(Option<i64>),List(Option<Vec<u8>>),Wide(Option<i128>)}
impl Function{
    pub(crate) fn parse(s:&str)->Option<Self>{Some(match s{
        "length"|"len"|"char_length"|"character_length"|"array_length"|"list_length"=>Self::Length,
        "list_extract"|"array_extract"|"list_element"|"array_element"=>Self::Extract,
        "list_contains"|"list_has"|"array_contains"|"array_has"=>Self::Contains,
        "list_position"|"list_indexof"|"array_position"|"array_indexof"=>Self::Position,
        "list_has_any"|"array_has_any"=>Self::HasAny,
        "list_has_all"|"array_has_all"=>Self::HasAll,
        "list_intersect"|"array_intersect"=>Self::Intersect,
        "list_inner_product"|"list_dot_product"|"array_inner_product"|"array_dot_product"=>Self::InnerProduct,
        "list_negative_inner_product"|"list_negative_dot_product"|"array_negative_inner_product"|"array_negative_dot_product"=>Self::NegativeInnerProduct,
        "list_distance"|"array_distance"=>Self::Distance,
        "list_cosine_similarity"|"array_cosine_similarity"=>Self::CosineSimilarity,
        "list_cosine_distance"|"array_cosine_distance"=>Self::CosineDistance,
        "array_cross_product"=>Self::CrossProduct,
        "list_resize"|"array_resize"=>Self::Resize,
        "list_select"|"array_select"=>Self::Select,
        "list_where"|"array_where"=>Self::Where,
        "list_transform"|"list_apply"|"array_transform"|"array_apply"|"apply"=>Self::Transform,
        "list_filter"|"array_filter"|"filter"=>Self::Filter,
        "list_reduce"|"array_reduce"|"reduce"=>Self::Reduce,
        "range"=>Self::Range,"generate_series"=>Self::GenerateSeries,
        "list_value"|"list_pack"=>Self::ListValue,"array_value"=>Self::ArrayValue,
        "list_append"|"array_append"|"array_push_back"=>Self::Append,
        "list_prepend"|"array_prepend"|"array_push_front"=>Self::Prepend,
        "list_concat"|"list_cat"|"array_concat"|"array_cat"=>Self::Concat,
        "list_slice"|"array_slice"=>Self::Slice,
        "list_sum"=>Self::Sum,"list_avg"=>Self::Avg,"list_min"=>Self::Min,"list_max"=>Self::Max,
        "list_sort"|"array_sort"=>Self::Sort,
        "list_reverse_sort"|"array_reverse_sort"=>Self::ReverseSort,
        "list_unique"|"array_unique"=>Self::Unique,
        "list_approx_count_distinct"=>Self::ApproxCountDistinct,
        "list_product"=>Self::Product,"list_median"=>Self::Median,
        "list_mode"=>Self::Mode,"list_entropy"=>Self::Entropy,
        "list_first"=>Self::First,"list_last"=>Self::Last,
        "list_any_value"=>Self::AnyValue,"list_fsum"=>Self::FSum,"list_favg"=>Self::FAvg,
        "list_sem"=>Self::Sem,"list_string_agg"=>Self::StringAgg,
        "list_bool_and"=>Self::BoolAnd,"list_bool_or"=>Self::BoolOr,
        "list_bit_and"=>Self::BitAnd,"list_bit_or"=>Self::BitOr,"list_bit_xor"=>Self::BitXor,
        "list_bitstring_agg"=>Self::BitStringAgg,
        "list_histogram"=>Self::Histogram,"map"=>Self::MapConstruct,"cardinality"=>Self::MapCardinality,
        "map_extract"|"element_at"=>Self::MapExtract,"map_extract_value"=>Self::MapExtractValue,"map_contains"=>Self::MapContains,
        "map_contains_entry"=>Self::MapContainsEntry,"map_contains_value"=>Self::MapContainsValue,
        "map_keys"=>Self::MapKeys,"map_values"=>Self::MapValues,"map_concat"=>Self::MapConcat,
        "unnest"=>Self::Unnest,
        "json_transform"|"from_json"=>Self::JsonTransform,"json_transform_strict"|"from_json_strict"=>Self::JsonTransformStrict,
        "json_structure"=>Self::JsonStructure,"json_contains"=>Self::JsonContains,"json_merge_patch"=>Self::JsonMergePatch,"json_object"=>Self::JsonObject,"json_array"=>Self::JsonArray,"to_json"|"array_to_json"|"row_to_json"=>Self::ToJson,
        "json"=>Self::JsonParse,"json_valid"=>Self::JsonValid,"json_extract"|"json_extract_path"=>Self::JsonExtract,"json_extract_string"|"json_extract_path_text"=>Self::JsonExtractString,"json_exists"=>Self::JsonExists,"json_value"=>Self::JsonValue,"json_type"=>Self::JsonType,"json_array_length"=>Self::JsonArrayLength,"json_keys"=>Self::JsonKeys,
        "enum_code"=>Self::EnumCode,"enum_first"=>Self::EnumFirst,"enum_last"=>Self::EnumLast,"enum_range"=>Self::EnumRange,"enum_range_boundary"=>Self::EnumRangeBoundary,
        "union_value"=>Self::UnionValue,"union_extract"=>Self::UnionExtract,"union_tag"=>Self::UnionTag,
        "struct_pack"=>Self::StructPack,"row"=>Self::Row,"struct_extract"=>Self::StructExtract,
        "struct_insert"=>Self::StructInsert,"struct_update"=>Self::StructUpdate,"struct_concat"=>Self::StructConcat,"struct_extract_at"=>Self::StructExtractAt,"map_entries"=>Self::MapEntries,"map_from_entries"=>Self::MapFromEntries,
        "bit_count"=>Self::BitCount,"bit_length"=>Self::BitLength,"get_bit"=>Self::BitGet,"set_bit"=>Self::BitSet,"bit_position"=>Self::BitPosition,"bitstring"=>Self::BitPad,"xor"=>Self::BitwiseXor,
        "list_skewness"=>Self::Skewness,"list_kurtosis"=>Self::Kurtosis,
        "list_kurtosis_pop"=>Self::KurtosisPop,"list_mad"=>Self::Mad,
        "list_var_pop"=>Self::VarPop,"list_var_samp"|"list_variance"=>Self::VarSamp,
        "list_stddev_pop"=>Self::StddevPop,"list_stddev_samp"|"list_stddev"=>Self::StddevSamp,
        "list_count"=>Self::Count,
        "list_aggregate"|"list_aggr"|"aggregate"|"array_aggregate"|"array_aggr"=>Self::Aggregate,
        "list_grade_up"|"array_grade_up"=>Self::GradeUp,"list_distinct"|"array_distinct"=>Self::Distinct,
        "list_reverse"|"array_reverse"=>Self::Reverse,_=>return None,
    })}
    pub(crate) fn name(self)->&'static str{match self{
        Self::Statistical(s)=>s.name(),
        Self::Length=>"length",Self::Extract=>"list_extract",Self::Subscript=>"subscript",Self::Contains=>"list_contains",
        Self::Position=>"list_position",Self::HasAny=>"list_has_any",Self::HasAll=>"list_has_all",Self::Intersect=>"list_intersect",
        Self::InnerProduct=>"list_inner_product",Self::NegativeInnerProduct=>"list_negative_inner_product",
        Self::Distance=>"list_distance",Self::CosineSimilarity=>"list_cosine_similarity",Self::CosineDistance=>"list_cosine_distance",
        Self::CrossProduct=>"array_cross_product",
        Self::Resize=>"list_resize",Self::Select=>"list_select",Self::Where=>"list_where",Self::Transform=>"list_transform",Self::Filter=>"list_filter",Self::Reduce=>"list_reduce",
        Self::Range=>"range",Self::GenerateSeries=>"generate_series",
        Self::ListValue=>"list_value",Self::ArrayValue=>"array_value",
        Self::Comparison(op)=>match op{crate::predicate::Compare::Eq=>"=",crate::predicate::Compare::Ne=>"<>",crate::predicate::Compare::Lt=>"<",crate::predicate::Compare::Le=>"<=",crate::predicate::Compare::Gt=>">",crate::predicate::Compare::Ge=>">="},
        Self::IsNull(false)=>"is null",Self::IsNull(true)=>"is not null",
        Self::Append=>"list_append",Self::Prepend=>"list_prepend",Self::Concat=>"list_concat",
        Self::StrictConcat=>"list_concat_strict",Self::Slice=>"list_slice",
        Self::Sum=>"list_sum",Self::Avg=>"list_avg",Self::Min=>"list_min",Self::Max=>"list_max",
        Self::Product=>"list_product",Self::Median=>"list_median",
        Self::Mode=>"list_mode",Self::Entropy=>"list_entropy",
        Self::First=>"list_first",Self::Last=>"list_last",
        Self::AnyValue=>"list_any_value",Self::FSum=>"list_fsum",Self::FAvg=>"list_favg",Self::Sem=>"list_sem",Self::StringAgg=>"list_string_agg",
        Self::BoolAnd=>"list_bool_and",Self::BoolOr=>"list_bool_or",
        Self::BitAnd=>"list_bit_and",Self::BitOr=>"list_bit_or",Self::BitXor=>"list_bit_xor",Self::BitStringAgg=>"list_bitstring_agg",
        Self::Histogram=>"list_histogram",Self::MapConstruct=>"map",Self::MapCardinality=>"cardinality",
        Self::MapExtract=>"map_extract",Self::MapExtractValue=>"map_extract_value",Self::MapContains=>"map_contains",Self::MapContainsEntry=>"map_contains_entry",Self::MapContainsValue=>"map_contains_value",Self::MapKeys=>"map_keys",Self::MapValues=>"map_values",Self::MapConcat=>"map_concat",Self::StructPack=>"struct_pack",Self::Row=>"row",Self::StructExtract=>"struct_extract",Self::StructInsert=>"struct_insert",Self::StructUpdate=>"struct_update",Self::StructConcat=>"struct_concat",Self::StructExtractAt=>"struct_extract_at",Self::MapEntries=>"map_entries",Self::MapFromEntries=>"map_from_entries",Self::UnionValue=>"union_value",Self::UnionExtract=>"union_extract",Self::UnionTag=>"union_tag",Self::EnumCode=>"enum_code",Self::EnumFirst=>"enum_first",Self::EnumLast=>"enum_last",Self::EnumRange=>"enum_range",Self::EnumRangeBoundary=>"enum_range_boundary",Self::JsonParse=>"json",Self::JsonValid=>"json_valid",Self::JsonExtract=>"json_extract",Self::JsonExtractString=>"json_extract_string",Self::JsonArrow=>"->",Self::JsonArrowText=>"->>",Self::JsonExists=>"json_exists",Self::JsonValue=>"json_value",Self::JsonType=>"json_type",Self::JsonArrayLength=>"json_array_length",Self::JsonKeys=>"json_keys",Self::JsonStructure=>"json_structure",Self::JsonContains=>"json_contains",Self::JsonMergePatch=>"json_merge_patch",Self::JsonObject=>"json_object",Self::JsonArray=>"json_array",Self::ToJson=>"to_json",Self::JsonTransform=>"json_transform",Self::JsonTransformStrict=>"json_transform_strict",Self::Unnest=>"unnest",
        Self::BitCount=>"bit_count",Self::BitLength=>"bit_length",Self::BitOctetLength=>"octet_length",Self::BitGet=>"get_bit",Self::BitSet=>"set_bit",Self::BitPosition=>"bit_position",Self::BitPad=>"bitstring",Self::BitwiseAnd=>"&",Self::BitwiseOr=>"|",Self::BitwiseXor=>"xor",Self::BitwiseNot=>"~",Self::BitShiftLeft=>"<<",Self::BitShiftRight=>">>",
        Self::Skewness=>"list_skewness",Self::Kurtosis=>"list_kurtosis",
        Self::KurtosisPop=>"list_kurtosis_pop",Self::Mad=>"list_mad",
        Self::VarPop=>"list_var_pop",Self::VarSamp=>"list_var_samp",
        Self::StddevPop=>"list_stddev_pop",Self::StddevSamp=>"list_stddev_samp",
        Self::Sort=>"list_sort",Self::ReverseSort=>"list_reverse_sort",Self::GradeUp=>"list_grade_up",Self::Unique=>"list_unique",Self::Count=>"list_count",Self::ApproxCountDistinct=>"list_approx_count_distinct",Self::Aggregate=>"list_aggregate",Self::Distinct=>"list_distinct",Self::Reverse=>"list_reverse",
    }}
    pub(crate) fn accepts_arity(self,n:usize)->bool{match self{
        Self::Statistical(s)=>n==s.arity(),
        Self::Length|Self::Sum|Self::Avg|Self::Min|Self::Max|Self::Distinct|Self::Unique|Self::Count|Self::ApproxCountDistinct|Self::Reverse|Self::Product|Self::Median|Self::Mode|Self::Entropy|Self::First|Self::Last|Self::AnyValue|Self::FSum|Self::FAvg|Self::Sem|Self::BoolAnd|Self::BoolOr|Self::BitAnd|Self::BitOr|Self::BitXor|Self::Skewness|Self::Kurtosis|Self::KurtosisPop|Self::Mad|Self::VarPop|Self::VarSamp|Self::StddevPop|Self::StddevSamp=>n==1,Self::StringAgg=>n==1||n==2,Self::Sort|Self::GradeUp=>(1..=3).contains(&n),Self::ReverseSort=>(1..=2).contains(&n),Self::Slice=>n==3||n==4,Self::Resize=>n==2||n==3,Self::Transform|Self::Filter=>n==4,Self::Reduce=>n==5||n==6,Self::Range|Self::GenerateSeries=>(1..=3).contains(&n),Self::ListValue=>n<=64,Self::ArrayValue=>(1..=64).contains(&n),Self::IsNull(_)=>n==1,Self::Aggregate=>(2..=4).contains(&n),Self::BitStringAgg=>n==1||n==3,Self::Histogram|Self::MapCardinality|Self::MapKeys|Self::MapValues=>n==1,Self::MapConcat=>(2..=64).contains(&n),Self::MapConstruct=>n==2,Self::StructPack=>n>=2&&n<=128&&n%2==0,Self::Row=>n<=64,Self::StructInsert|Self::StructUpdate=>n>=3&&n<=129&&n%2==1,Self::StructConcat=>(1..=64).contains(&n),Self::MapEntries|Self::MapFromEntries|Self::UnionTag|Self::EnumCode|Self::EnumFirst|Self::EnumLast|Self::EnumRange|Self::JsonParse|Self::JsonValid|Self::JsonStructure|Self::ToJson=>n==1,Self::Unnest=>n==1||n==2,Self::JsonArray=>n<=64,Self::JsonObject=>n<=128&&n%2==0,Self::JsonMergePatch=>(2..=64).contains(&n),Self::JsonType|Self::JsonArrayLength|Self::JsonKeys=>n==1||n==2,Self::MapContainsEntry=>n==3,Self::BitCount|Self::BitLength|Self::BitwiseNot=>n==1,Self::BitSet=>n==3,Self::Concat=>(1..=64).contains(&n),_=>n==2,
    }}
    pub(crate) fn input_type(self,i:usize)->LogicalType{
        if matches!(self,Self::Concat|Self::StrictConcat|Self::HasAny|Self::HasAll|Self::Intersect)||(self==Self::Prepend&&i==1)||(self!=Self::Prepend&&i==0){LogicalType::BigIntList}
        else{LogicalType::BigInt}
    }
    pub(crate) fn result_type(self)->LogicalType{match self{
        Self::Length|Self::Extract|Self::Min|Self::Max|Self::Position=>LogicalType::BigInt,
        Self::Sum=>LogicalType::HugeInt,Self::Avg=>LogicalType::Double,Self::Contains|Self::HasAny|Self::HasAll=>LogicalType::Boolean,_=>LogicalType::BigIntList,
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

use std::sync::Arc;
pub(crate) fn index(i:i64,n:usize)->Option<usize>{
    let n=n as i128;let i=i128::from(i);
    let at=if i<0{n+i}else{i-1};
    if at>=0&&at<n{Some(at as usize)}else{None}
}
pub(crate) fn text_format(values:&[Option<Arc<str>>])->String{
    let mut out=String::from("[");
    for (i,v) in values.iter().enumerate(){
        if i!=0{out.push_str(", ");}
        if let Some(v)=v{out.push('\'');out.push_str(&v.replace('\'',"''"));out.push('\'');}
        else{out.push_str("NULL");}
    }
    out.push(']');out
}
fn text_parse(text:&str)->Result<Vec<Option<Arc<str>>>,String>{
    let s=text.trim().strip_prefix('[').and_then(|s|s.strip_suffix(']')).ok_or("invalid VARCHAR LIST literal")?;
    let mut chars=s.chars().peekable();let mut out=Vec::new();
    while chars.peek().is_some_and(|c|c.is_whitespace()){chars.next();}
    if chars.peek().is_none(){return Ok(out);}
    loop{
        if out.len()>=MAX_ELEMENTS{return Err("LIST element limit".into());}
        while chars.peek().is_some_and(|c|c.is_whitespace()){chars.next();}
        let v=if chars.peek()==Some(&'\''){
            chars.next();let mut s=String::new();
            loop{match chars.next(){
                Some('\'') if chars.peek()==Some(&'\'')=>{chars.next();s.push('\'');}
                Some('\'')=>break,
                Some(c)=>s.push(c),
                None=>return Err("unterminated LIST string".into()),
            }}
            Some(Arc::<str>::from(s))
        }else{
            for c in "NULL".chars(){if !chars.next().is_some_and(|x|x.eq_ignore_ascii_case(&c)){return Err("VARCHAR LIST requires quoted strings or NULL".into());}}
            None
        };
        out.push(v);
        while chars.peek().is_some_and(|c|c.is_whitespace()){chars.next();}
        match chars.next(){None=>return Ok(out),Some(',')=>{},_=>return Err("invalid VARCHAR LIST separator".into())}
    }
}
pub(crate) fn text_encode(v:&[Option<Arc<str>>])->Result<Vec<u8>,String>{
    let mut out=Vec::new();
    for x in v{
        match x{
            None=>out.push(1),
            Some(s)=>{
                out.push(0);
                for b in s.bytes(){out.push(b);if b==0{out.push(1);}}
                out.extend_from_slice(&[0,0]);
            }
        }
        if out.len()>crate::text::MAX_BYTES{return Err("LIST byte limit".into());}
    }
    Ok(out)
}
pub(crate) fn text_decode(bytes:&[u8])->Option<Vec<Option<Arc<str>>>>{
    let mut i=0;let mut out=Vec::new();
    while i<bytes.len(){
        if out.len()>=MAX_ELEMENTS{return None;}
        match bytes[i]{
            1=>{i+=1;out.push(None);}
            0=>{
                i+=1;let mut s=Vec::new();
                loop{
                    let b=*bytes.get(i)?;i+=1;
                    if b==0{
                        let escape=*bytes.get(i)?;i+=1;
                        match escape{0=>break,1=>s.push(0),_=>return None}
                    }else{s.push(b);}
                }
                out.push(Some(Arc::<str>::from(String::from_utf8(s).ok()?)));
            }
            _=>return None,
        }
    }
    Some(out)
}
pub(crate) enum TextOutput{
    Scalar(Option<i64>),
    Text(Option<Arc<str>>),
    List(Vec<u8>),
}
// These operations preserve the declared UTF-8 byte collation and
// distinguish NULL elements from zero-length strings.
pub(crate) fn text_apply(f:Function,bytes:&[u8],arg:Option<i64>,needle:Option<&str>)->Result<TextOutput,String>{
    let mut elements=text_decode(bytes).ok_or("invalid VARCHAR LIST bytes")?;
    let cmp=|a:&Option<Arc<str>>,b:&Option<Arc<str>>|match(a,b){
        (Some(a),Some(b))=>a.cmp(b),
        (Some(_),None)=>std::cmp::Ordering::Less,
        (None,Some(_))=>std::cmp::Ordering::Greater,
        (None,None)=>std::cmp::Ordering::Equal,
    };
    Ok(match f{
        Function::Length=>TextOutput::Scalar(Some(elements.len() as i64)),
        Function::Extract=>TextOutput::Text(arg.and_then(|i|index(i,elements.len())).and_then(|i|elements[i].clone())),
        Function::Contains=>TextOutput::Scalar(needle.map(|s|i64::from(elements.iter().flatten().any(|v|v.as_ref()==s)))),
        Function::Min=>TextOutput::Text(elements.into_iter().flatten().min()),
        Function::Max=>TextOutput::Text(elements.into_iter().flatten().max()),
        Function::Sort=>{elements.sort_unstable_by(cmp);TextOutput::List(text_encode(&elements)?)}
        Function::Distinct=>{
            elements.retain(Option::is_some);
            elements.sort_unstable_by(cmp);elements.dedup();
            TextOutput::List(text_encode(&elements)?)
        }
        Function::Reverse=>{elements.reverse();TextOutput::List(text_encode(&elements)?)}
        _=>return Err("unsupported VARCHAR LIST function".into()),
    })
}
pub(crate) fn text_encode_for(ty:LogicalType,s:&str)->Result<Vec<u8>,String>{
    let values=text_parse(s)?;
    if ty.array_length().is_some_and(|n|n as usize!=values.len()){return Err("ARRAY dimension mismatch".into());}
    text_encode(&values)
}
pub(crate) fn valid_binary_for(ty:LogicalType,bytes:&[u8])->bool{
    if ty.is_bigint_sequence()||ty.is_ubigint_sequence(){valid_for(ty,bytes)}
    else if ty.decimal_element().is_some(){decimal_decode(ty,bytes).is_some_and(|v|ty.array_length().map_or(true,|n|n as usize==v.len()))}
    else if ty.float_element().is_some(){float_decode(ty,bytes).is_some_and(|v|ty.array_length().map_or(true,|n|n as usize==v.len()))}
    else if ty.is_bool_sequence(){bool_decode(bytes).is_some_and(|v|ty.array_length().map_or(true,|n|n as usize==v.len()))}
    else if ty.is_text_sequence(){text_decode(bytes).is_some_and(|v|ty.array_length().map_or(true,|n|n as usize==v.len()))}
    else if ty==LogicalType::BitString{crate::bitstring::valid(bytes)}
    else if ty.is_map(){crate::nested::valid_catalog_map(ty,bytes)}
    else if ty.is_nested(){crate::nested::valid_catalog_nested(ty,bytes)}
    else{ty==LogicalType::Blob}
}
#[cfg(test)]
mod text_sequence_tests{
    use super::*;
    #[test]
    fn exact_text_order_and_escape_roundtrip(){
        let values=vec![None,Some(Arc::<str>::from("")),Some(Arc::<str>::from("a\0b")),Some(Arc::<str>::from("O'Brien, []")),Some(Arc::<str>::from("ü"))];
        let bytes=text_encode(&values).unwrap();
        assert_eq!(text_decode(&bytes),Some(values.clone()));
        assert_eq!(text_parse(&text_format(&values)),Ok(values));
        assert!(text_encode_for(LogicalType::TextArray(2),"['a']").is_err());
        assert!(text_decode(&[0,0,2]).is_none());
        let seq=|s:&str|text_encode_for(LogicalType::TextList,s).unwrap();
        assert!(seq("[]")<seq("['']"));
        assert!(seq("['']")<seq("['a']"));
        assert!(seq("['a']")<seq("['aa']"));
        assert!(seq("['aa']")<seq("[NULL]"));
    }
}

 // 00 terminator; 01 FALSE; 10 TRUE; 11 NULL. Most significant
 // symbol first. Canonical zero padding makes byte order identical
 // to lexicographic SQL element order (NULLS LAST).
fn bool_symbol(v:Option<bool>)->u8{match v{Some(false)=>1,Some(true)=>2,None=>3}}
fn bool_encode(v:&[Option<bool>])->Vec<u8>{
    let mut bytes=vec![0;v.len()/4+1];
    for (i,&v) in v.iter().enumerate(){bytes[i/4]|=bool_symbol(v)<<(6-2*(i%4));}
    bytes
}
pub(crate) fn bool_decode(bytes:&[u8])->Option<Vec<Option<bool>>>{
    if bytes.is_empty()||bytes.len()>MAX_ELEMENTS/4+1{return None;}
    let mut out=Vec::new();
    for (i,&b) in bytes.iter().enumerate(){
        for j in 0..4{
            let shift=6-2*j;
            let symbol=(b>>shift)&3;
            if symbol==0{
                if i+1!=bytes.len()||b&((1u8<<shift)-1)!=0{return None;}
                return Some(out);
            }
            if out.len()>=MAX_ELEMENTS{return None;}
            out.push(match symbol{1=>Some(false),2=>Some(true),3=>None,_=>unreachable!()});
        }
    }
    None
}
pub fn bool_format(v:&[Option<bool>])->String{
    format!("[{}]",v.iter().map(|v|match v{Some(true)=>"true",Some(false)=>"false",None=>"NULL"}).collect::<Vec<_>>().join(", "))
}
pub(crate) fn bool_encode_for(ty:LogicalType,s:&str)->Result<Vec<u8>,String>{
    let inner=s.trim().strip_prefix('[').and_then(|v|v.strip_suffix(']')).ok_or("invalid BOOLEAN LIST literal")?.trim();
    let mut v=Vec::new();
    if !inner.is_empty(){
        for field in inner.split(','){
            if v.len()>=MAX_ELEMENTS{return Err("LIST element limit".into());}
            let x=field.trim();
            v.push(if x.eq_ignore_ascii_case("true"){Some(true)}else if x.eq_ignore_ascii_case("false"){Some(false)}
                else if x.eq_ignore_ascii_case("null"){None}else{return Err("invalid BOOLEAN LIST element".into());});
        }
    }
    if ty.array_length().is_some_and(|n|n as usize!=v.len()){return Err("ARRAY dimension mismatch".into());}
    Ok(bool_encode(&v))
}
pub(crate) fn bool_compare(a:&[Option<bool>],b:&[Option<bool>])->std::cmp::Ordering{
    a.iter().copied().map(bool_symbol).cmp(b.iter().copied().map(bool_symbol))
}
pub(crate) fn bool_apply(f:Function,bytes:&[u8],arg:Option<i64>)->Option<Output>{
    let mut v=bool_decode(bytes)?;
    let scalar=|x:Option<bool>|Output::Scalar(x.map(i64::from));
    Some(match f{
        Function::Length=>Output::Scalar(Some(v.len() as i64)),
        Function::Extract=>scalar(arg.and_then(|i|index(i,v.len())).and_then(|i|v[i])),
        Function::Contains=>scalar(arg.map(|a|v.contains(&Some(a!=0)))),
        Function::Min=>scalar(v.iter().copied().flatten().min()),
        Function::Max=>scalar(v.iter().copied().flatten().max()),
        Function::Sort=>{v.sort_unstable_by_key(|&x|bool_symbol(x));Output::List(Some(bool_encode(&v)))}
        Function::Reverse=>{v.reverse();Output::List(Some(bool_encode(&v)))}
        Function::Distinct=>{
            let mut out=Vec::new();
            for x in [false,true]{if v.contains(&Some(x)){out.push(Some(x));}}
            Output::List(Some(bool_encode(&out)))
        }
        _=>return None,
    })
}
#[cfg(test)]
mod bool_sequence_tests{
    use super::*;
    #[test]
    fn canonical_packing_and_order(){
        let mut lists=vec![vec![]];
        for _ in 0..5{
            let old=lists.clone();
            for v in old{for x in [Some(false),Some(true),None]{let mut w=v.clone();w.push(x);lists.push(w);}}
        }
        lists.sort_by(|a,b|bool_compare(a,b));lists.dedup();
        let enc=lists.iter().map(|v|bool_encode(v)).collect::<Vec<_>>();
        assert!(enc.windows(2).all(|p|p[0]<p[1]));
        for (v,b) in lists.iter().zip(&enc){assert_eq!(bool_decode(b),Some(v.clone()));}
        assert_eq!(bool_encode(&vec![Some(true);65536]).len(),16385);
        for bad in [&[][..],&[0,0],&[0x01],&[0xff]]{assert!(bool_decode(bad).is_none());}
        assert!(bool_encode_for(LogicalType::BoolArray(2),"[true]").is_err());
    }
}

 // Native signed coordinate -> ordered big-endian bytes. The leading
 // marker separates NULL from every finite or special floating value.
fn float_stride(element:LogicalType)->usize{if element==LogicalType::Float{5}else{9}}
fn float_encode(element:LogicalType,values:&[Option<i64>])->Vec<u8>{
    let stride=float_stride(element);let mut out=Vec::with_capacity(values.len()*stride);
    for &v in values{
        match v{
            None=>{out.push(1);out.resize(out.len()+stride-1,0);}
            Some(k)=>{
                out.push(0);
                if element==LogicalType::Float{out.extend_from_slice(&((k as i32 as u32)^(1u32<<31)).to_be_bytes());}
                else{out.extend_from_slice(&((k as u64)^(1u64<<63)).to_be_bytes());}
            }
        }
    }
    out
}
fn float_decode(ty:LogicalType,bytes:&[u8])->Option<Vec<Option<i64>>>{
    let element=ty.float_element()?;let stride=float_stride(element);
    if bytes.len()%stride!=0||bytes.len()/stride>MAX_ELEMENTS{return None;}
    bytes.chunks_exact(stride).map(|p|float_decode_element(element,p)).collect()
}
fn float_decode_element(element:LogicalType,p:&[u8])->Option<Option<i64>>{
    let stride=float_stride(element);
    if p.len()!=stride{return None;}
    if p[0]==1{return p[1..].iter().all(|&b|b==0).then_some(None);}
    if p[0]!=0{return None;}
    let key=if stride==5{(u32::from_be_bytes(p[1..].try_into().ok()?)^(1u32<<31))as i32 as i64}
        else{(u64::from_be_bytes(p[1..].try_into().ok()?)^(1u64<<63))as i64};
    crate::numeric::canonical_key(element,key).then_some(Some(key))
}
pub(crate) fn float_encode_for(ty:LogicalType,s:&str)->Result<Vec<u8>,String>{
    let element=ty.float_element().ok_or("invalid floating LIST type")?;
    let inner=s.trim().strip_prefix('[').and_then(|s|s.strip_suffix(']')).ok_or("invalid floating LIST literal")?.trim();
    let mut keys=Vec::new();
    if !inner.is_empty(){
        for field in inner.split(','){
            if keys.len()>=MAX_ELEMENTS{return Err("LIST element limit".into());}
            let x=field.trim();
            keys.push(if x.eq_ignore_ascii_case("null"){None}else{
                let spelling=x.strip_prefix('\'').and_then(|s|s.strip_suffix('\'')).unwrap_or(x);
                Some(crate::numeric::literal_key(element,spelling)?)
            });
        }
    }
    if ty.array_length().is_some_and(|n|n as usize!=keys.len()){return Err("ARRAY dimension mismatch".into());}
    Ok(float_encode(element,&keys))
}
pub(crate) fn float_value_keys(ty:LogicalType,bytes:&[u8])->Option<Vec<Option<i64>>>{
    let element=ty.float_element()?;
    Some(float_decode(ty,bytes)?.into_iter().map(|k|k.map(|k|{
        if element==LogicalType::Float{crate::numeric::double_key(f64::from(crate::numeric::float_from_key(k)))}else{k}
    })).collect())
}
pub fn float_format(values:&[Option<i64>])->String{
    format!("[{}]",values.iter().map(|v|v.map_or_else(||"NULL".into(),|k|crate::numeric::double_from_key(k).to_string())).collect::<Vec<_>>().join(", "))
}
pub(crate) fn float_convert(source:LogicalType,target:LogicalType,bytes:&[u8])->Option<Vec<u8>>{
    let target_element=target.float_element()?;
    let values=float_value_keys(source,bytes)?;
    if target.array_length().is_some_and(|n|n as usize!=values.len()){return None;}
    let converted=values.into_iter().map(|k|{
        let Some(k)=k else{return Some(None);};
        if target_element==LogicalType::Float{
            let d=crate::numeric::double_from_key(k);let f=d as f32;
            if d.is_finite()&&!f.is_finite(){return None;}
            Some(Some(crate::numeric::float_key(f)))
        }else{Some(Some(k))}
    }).collect::<Option<Vec<_>>>()?;
    Some(float_encode(target_element,&converted))
}
pub(crate) fn float_apply(f:Function,ty:LogicalType,bytes:&[u8],arg:Option<i64>)->Option<Output>{
    let element=ty.float_element()?;let stride=float_stride(element);
    if bytes.len()%stride!=0{return None;}
    let n=bytes.len()/stride;
    match f{
        Function::Length=>Some(Output::Scalar(Some(n as i64))),
        Function::Extract=>{
            let Some(i)=arg.and_then(|i|index(i,n))else{return Some(Output::Scalar(None));};
            Some(Output::Scalar(float_decode(ty,&bytes[i*stride..(i+1)*stride])?[0]))
        }
        Function::Sum|Function::Avg=>{
            // Ordinary SUM is order-sensitive in DuckDB. Do not silently
            // substitute compensated FSUM or a reordered summation.
            let mut sum=0.0f64;let mut count=0u64;
            if n>MAX_ELEMENTS{return None;}
            for p in bytes.chunks_exact(stride){
                if let Some(k)=float_decode_element(element,p)?{
                    let v=if element==LogicalType::Float{f64::from(crate::numeric::float_from_key(k))}
                        else{crate::numeric::double_from_key(k)};
                    sum+=v;count+=1;
                }
            }
            Some(Output::Scalar(if count==0{None}else{
                Some(crate::numeric::double_key(if f==Function::Avg{sum/count as f64}else{sum}))
            }))
        }
        Function::Min|Function::Max=>{
            let keys=float_decode(ty,bytes)?;
            let v=if f==Function::Min{keys.into_iter().flatten().min()}else{keys.into_iter().flatten().max()};
            Some(Output::Scalar(v))
        }
        Function::Sort|Function::Distinct|Function::Reverse=>{
            let mut chunks=bytes.chunks_exact(stride).collect::<Vec<_>>();
            match f{
                Function::Sort=>chunks.sort_unstable(),
                Function::Distinct=>{chunks.retain(|p|p[0]==0);chunks.sort_unstable();chunks.dedup();}
                Function::Reverse=>chunks.reverse(),
                _=>unreachable!(),
            }
            let mut out=Vec::with_capacity(chunks.len()*stride);
            for p in chunks{out.extend_from_slice(p);}
            Some(Output::List(Some(out)))
        }
        _=>None,
    }
}
#[cfg(test)]
mod floating_sequence_tests{
    use super::*;
    #[test]
    fn canonical_special_values_and_order(){
        for ty in [LogicalType::FloatList,LogicalType::DoubleList]{
            let b=float_encode_for(ty,"[-inf,-1,-0,0,1,inf,NaN,NULL]").unwrap();
            let keys=float_decode(ty,&b).unwrap();
            assert_eq!(keys[2],keys[3]);
            let stride=float_stride(ty.float_element().unwrap());
            assert!(b.chunks_exact(stride).collect::<Vec<_>>().windows(2).all(|p|p[0]<=p[1]));
            assert_eq!(b.len(),8*stride);
            assert!(matches!(float_apply(Function::Length,ty,&b,None),Some(Output::Scalar(Some(8)))));
            assert!(matches!(float_apply(Function::Extract,ty,&b,Some(-2)),Some(Output::Scalar(v)) if v==keys[6]));
            assert_eq!(float_encode_for(ty,&float_format(&float_value_keys(ty,&b).unwrap())),Ok(b));
        }
        let b=float_encode_for(LogicalType::DoubleList,"[1e300]").unwrap();
        assert!(float_convert(LogicalType::DoubleList,LogicalType::FloatList,&b).is_none());
        assert!(float_encode_for(LogicalType::FloatArray(2),"[1]").is_err());
    }
}

use crate::numeric::{Decimal,DecimalType};
// DECIMAL uses exact signed coefficients, not binary floating point.
// The sign-bit transform preserves ordering at the declared scale.
fn decimal_stride(d:DecimalType)->usize{if d.physical_lanes()==1{9}else{17}}
fn decimal_encode(d:DecimalType,values:&[Option<Decimal>])->Vec<u8>{
    let stride=decimal_stride(d);let mut out=Vec::with_capacity(values.len()*stride);
    for v in values{
        match v{
            None=>{out.push(1);out.resize(out.len()+stride-1,0);}
            Some(v)=>{
                out.push(0);let n=v.coefficient();
                if stride==9{out.extend_from_slice(&((n as i64 as u64)^(1u64<<63)).to_be_bytes());}
                else{out.extend_from_slice(&((n as u128)^(1u128<<127)).to_be_bytes());}
            }
        }
    }
    out
}
pub(crate) fn decimal_decode(ty:LogicalType,bytes:&[u8])->Option<Vec<Option<Decimal>>>{
    let d=ty.decimal_element()?;let stride=decimal_stride(d);
    if bytes.len()%stride!=0||bytes.len()/stride>MAX_ELEMENTS{return None;}
    bytes.chunks_exact(stride).map(|p|decimal_decode_element(d,p)).collect()
}
fn decimal_decode_element(d:DecimalType,p:&[u8])->Option<Option<Decimal>>{
    let stride=decimal_stride(d);
    if p.len()!=stride{return None;}
    if p[0]==1{return p[1..].iter().all(|&b|b==0).then_some(None);}
    if p[0]!=0{return None;}
    let n=if stride==9{((u64::from_be_bytes(p[1..].try_into().ok()?)^(1u64<<63))as i64)as i128}
        else{(u128::from_be_bytes(p[1..].try_into().ok()?)^(1u128<<127))as i128};
    Some(Some(Decimal::from_scaled(d,n).ok()?))
}
pub(crate) fn decimal_encode_for(ty:LogicalType,s:&str)->Result<Vec<u8>,String>{
    let d=ty.decimal_element().ok_or("invalid DECIMAL LIST type")?;
    let inner=s.trim().strip_prefix('[').and_then(|s|s.strip_suffix(']')).ok_or("invalid DECIMAL LIST literal")?.trim();
    let mut values=Vec::new();
    if !inner.is_empty(){
        for field in inner.split(','){
            if values.len()>=MAX_ELEMENTS{return Err("LIST element limit".into());}
            let x=field.trim();
            values.push(if x.eq_ignore_ascii_case("null"){None}else{
                let spelling=x.strip_prefix('\'').and_then(|s|s.strip_suffix('\'')).unwrap_or(x);
                Some(Decimal::parse_rounded(d,spelling).map_err(|e|format!("invalid DECIMAL LIST element: {e:?}"))?)
            });
        }
    }
    if ty.array_length().is_some_and(|n|n as usize!=values.len()){return Err("ARRAY dimension mismatch".into());}
    Ok(decimal_encode(d,&values))
}
pub fn decimal_format(v:&[Option<Decimal>])->String{
    format!("[{}]",v.iter().map(|v|v.map_or_else(||"NULL".into(),|d|d.to_string())).collect::<Vec<_>>().join(", "))
}
pub(crate) fn decimal_compare(a:&[Option<Decimal>],b:&[Option<Decimal>])->std::cmp::Ordering{
    use std::cmp::Ordering;
    for (a,b) in a.iter().zip(b){
        let cmp=match(a,b){(Some(a),Some(b))=>crate::numeric::compare_decimal(*a,*b),(Some(_),None)=>Ordering::Less,(None,Some(_))=>Ordering::Greater,(None,None)=>Ordering::Equal};
        if cmp!=Ordering::Equal{return cmp;}
    }
    a.len().cmp(&b.len())
}
pub(crate) fn decimal_convert(source:LogicalType,target:LogicalType,bytes:&[u8])->Option<Vec<u8>>{
    let d=target.decimal_element()?;let values=decimal_decode(source,bytes)?;
    if target.array_length().is_some_and(|n|n as usize!=values.len()){return None;}
    let v=values.into_iter().map(|v|match v{
        None=>Some(None),Some(v)=>Decimal::parse_rounded(d,&v.to_string()).ok().map(Some),
    }).collect::<Option<Vec<_>>>()?;
    Some(decimal_encode(d,&v))
}
// Preserve the distinction between malformed storage and arithmetic overflow.
pub(crate) fn decimal_aggregate(f:Function,ty:LogicalType,bytes:&[u8])->Result<Output,crate::numeric::NumericError>{
    use crate::numeric::{DecimalListAccumulator,NumericError};
    let d=ty.decimal_element().ok_or(NumericError::InvalidType)?;
    let stride=decimal_stride(d);
    if bytes.len()%stride!=0||bytes.len()/stride>MAX_ELEMENTS{return Err(NumericError::InvalidLiteral);}
    let mut accumulator=DecimalListAccumulator::new();
    for p in bytes.chunks_exact(stride){
        if let Some(v)=decimal_decode_element(d,p).ok_or(NumericError::InvalidLiteral)?{
            accumulator.push(v.coefficient());
        }
    }
    match f{
        Function::Sum=>Ok(Output::Wide(accumulator.sum()?)),
        Function::Avg=>Ok(Output::Scalar(accumulator.mean(d.scale()).map(crate::numeric::double_key))),
        _=>Err(NumericError::InvalidType),
    }
}
pub(crate) fn decimal_apply(f:Function,ty:LogicalType,bytes:&[u8],arg:Option<i64>)->Option<Output>{
    let d=ty.decimal_element()?;let stride=decimal_stride(d);
    if bytes.len()%stride!=0{return None;}
    let n=bytes.len()/stride;
    match f{
        Function::Length=>Some(Output::Scalar(Some(n as i64))),
        Function::Extract=>{
            let Some(i)=arg.and_then(|i|index(i,n))else{return Some(Output::Wide(None));};
            Some(Output::Wide(decimal_decode(ty,&bytes[i*stride..(i+1)*stride])?[0].map(Decimal::coefficient)))
        }
        Function::Sum|Function::Avg=>decimal_aggregate(f,ty,bytes).ok(),
        Function::Min|Function::Max=>{
            let keys=decimal_decode(ty,bytes)?.into_iter().flatten().map(Decimal::coefficient);
            Some(Output::Wide(if f==Function::Min{keys.min()}else{keys.max()}))
        }
        Function::Sort|Function::Distinct|Function::Reverse=>{
            let mut chunks=bytes.chunks_exact(stride).collect::<Vec<_>>();
            match f{
                Function::Sort=>chunks.sort_unstable(),
                Function::Distinct=>{chunks.retain(|p|p[0]==0);chunks.sort_unstable();chunks.dedup();}
                Function::Reverse=>chunks.reverse(),
                _=>unreachable!(),
            }
            let mut out=Vec::with_capacity(chunks.len()*stride);
            for p in chunks{out.extend_from_slice(p);}
            Some(Output::List(Some(out)))
        }
        _=>None,
    }
}
#[cfg(test)]
mod decimal_sequence_tests{
    use super::*;
    #[test]
    fn exact_coefficients_order_and_rescale(){
        let d=DecimalType::new(38,2).unwrap();let ty=LogicalType::DecimalList(d);
        let b=decimal_encode_for(ty,"[-999999999999999999999999999999999999.99, -0.01, 0, 0.01, 999999999999999999999999999999999999.99, NULL]").unwrap();
        let v=decimal_decode(ty,&b).unwrap();
        assert_eq!(v[0].unwrap().coefficient(),-(10i128.pow(38)-1));
        assert_eq!(v[4].unwrap().coefficient(),10i128.pow(38)-1);
        assert!(b.chunks_exact(17).collect::<Vec<_>>().windows(2).all(|p|p[0]<p[1]));
        assert_eq!(decimal_encode_for(ty,&decimal_format(&v)),Ok(b));
        let narrow=LogicalType::DecimalList(DecimalType::new(8,2).unwrap());
        assert_eq!(decimal_encode_for(narrow,"[1.235,-1.235,NULL]").unwrap().len(),27);
        let a=decimal_encode_for(narrow,"[1.235,-1.235,NULL]").unwrap();
        assert_eq!(decimal_format(&decimal_decode(narrow,&a).unwrap()),"[1.24, -1.24, NULL]");
        let wide=decimal_convert(narrow,ty,&a).unwrap();
        assert_eq!(decimal_format(&decimal_decode(ty,&wide).unwrap()),"[1.24, -1.24, NULL]");
        assert!(decimal_encode_for(LogicalType::DecimalArray(d,2),"[1]").is_err());
    }
}

#[cfg(test)]
mod numeric_list_aggregate_tests{
    use super::*;
    #[test]
    fn floating_and_decimal_aggregates(){
        for ty in [LogicalType::FloatList,LogicalType::DoubleList]{
            let b=float_encode_for(ty,"[1.5,NULL,2.5]").unwrap();
            assert!(matches!(float_apply(Function::Sum,ty,&b,None),Some(Output::Scalar(Some(k))) if crate::numeric::double_from_key(k)==4.0));
            assert!(matches!(float_apply(Function::Avg,ty,&b,None),Some(Output::Scalar(Some(k))) if crate::numeric::double_from_key(k)==2.0));
            let b=float_encode_for(ty,"[NULL]").unwrap();
            assert!(matches!(float_apply(Function::Sum,ty,&b,None),Some(Output::Scalar(None))));
            let b=float_encode_for(ty,"[inf,-inf]").unwrap();
            assert!(matches!(float_apply(Function::Avg,ty,&b,None),Some(Output::Scalar(Some(k))) if crate::numeric::double_from_key(k).is_nan()));
        }
        let ty=LogicalType::DecimalList(DecimalType::new(38,2).unwrap());
        let b=decimal_encode_for(ty,"[1.01,2.02,NULL]").unwrap();
        assert!(matches!(decimal_apply(Function::Sum,ty,&b,None),Some(Output::Wide(Some(303)))));
        assert!(matches!(decimal_apply(Function::Avg,ty,&b,None),Some(Output::Scalar(Some(k))) if crate::numeric::double_from_key(k)==1.515));
        let b=decimal_encode_for(ty,"[NULL]").unwrap();
        assert!(matches!(decimal_apply(Function::Sum,ty,&b,None),Some(Output::Wide(None))));
    }
}

#[cfg(test)]
mod streamed_numeric_aggregate_tests{
    use super::*;
    #[test]
    fn exact_cancellation_and_error_classification(){
        use crate::numeric::NumericError;
        let ty=LogicalType::DecimalList(DecimalType::new(38,0).unwrap());
        let m=10i128.pow(38)-1;
        let b=decimal_encode_for(ty,&format!("[{m},{m},NULL,-{m}]")).unwrap();
        assert!(matches!(decimal_aggregate(Function::Sum,ty,&b),Ok(Output::Wide(Some(v))) if v==m));
        let b=decimal_encode_for(ty,&format!("[{m},{m}]")).unwrap();
        assert!(matches!(decimal_aggregate(Function::Sum,ty,&b),Err(NumericError::Overflow)));
        assert!(matches!(decimal_aggregate(Function::Avg,ty,&b),Ok(Output::Scalar(Some(k))) if k==crate::numeric::double_key(m as f64)));
        assert!(matches!(decimal_aggregate(Function::Sum,ty,&[0;16]),Err(NumericError::InvalidLiteral)));
        let b=decimal_encode_for(ty,"[NULL,NULL]").unwrap();
        assert!(matches!(decimal_aggregate(Function::Sum,ty,&b),Ok(Output::Wide(None))));
        let ty=LogicalType::DoubleList;
        let b=float_encode_for(ty,"[1e16,1,-1e16]").unwrap();
        assert!(matches!(float_apply(Function::Sum,ty,&b,None),Some(Output::Scalar(Some(k))) if k==crate::numeric::double_key(0.0)));
    }
}

#[cfg(test)]
mod text_list_function_tests{
    use super::*;
    #[test]
    fn text_sort_distinct_and_membership(){
        let ty=LogicalType::TextList;
        let b=text_encode_for(ty,"['ü', NULL, '', 'a', 'ü']").unwrap();
        let same=|f,expected:&str|assert!(matches!(text_apply(f,&b,None,None),
            Ok(TextOutput::List(v)) if v==text_encode_for(ty,expected).unwrap()));
        same(Function::Sort,"['','a','ü','ü',NULL]");
        same(Function::Distinct,"['','a','ü']");
        same(Function::Reverse,"['ü','a','',NULL,'ü']");
        assert!(matches!(text_apply(Function::Min,&b,None,None),Ok(TextOutput::Text(Some(v))) if v.is_empty()));
        assert!(matches!(text_apply(Function::Max,&b,None,None),Ok(TextOutput::Text(Some(v))) if v.as_ref()=="ü"));
        assert!(matches!(text_apply(Function::Contains,&b,None,Some("")),Ok(TextOutput::Scalar(Some(1)))));
        assert!(matches!(text_apply(Function::Contains,&b,None,Some("x")),Ok(TextOutput::Scalar(Some(0)))));
        assert!(matches!(text_apply(Function::Contains,&b,None,None),Ok(TextOutput::Scalar(None))));
        assert!(matches!(text_apply(Function::Extract,&b,Some(-1),None),Ok(TextOutput::Text(Some(v))) if v.as_ref()=="ü"));
        let empty=text_encode_for(ty,"[]").unwrap();
        assert!(matches!(text_apply(Function::Min,&empty,None,None),Ok(TextOutput::Text(None))));
        assert!(matches!(text_apply(Function::Distinct,&empty,None,None),Ok(TextOutput::List(v)) if v.is_empty()));
        assert!(text_apply(Function::Sort,&[0,0,2],None,None).is_err());
    }
}

 // Shared sequence editing across the existing homogeneous codecs.
 // ARRAY inputs produce LIST outputs; the element domain is unchanged.
pub(crate) fn list_domain(t:LogicalType)->Option<LogicalType>{
    Some(match t{
        LogicalType::BigIntList|LogicalType::BigIntArray(_)=>LogicalType::BigIntList,
        LogicalType::UBigIntList|LogicalType::UBigIntArray(_)=>LogicalType::UBigIntList,
        LogicalType::TextList|LogicalType::TextArray(_)=>LogicalType::TextList,
        LogicalType::BoolList|LogicalType::BoolArray(_)=>LogicalType::BoolList,
        LogicalType::FloatList|LogicalType::FloatArray(_)=>LogicalType::FloatList,
        LogicalType::DoubleList|LogicalType::DoubleArray(_)=>LogicalType::DoubleList,
        LogicalType::DecimalList(d)|LogicalType::DecimalArray(d,_)=>LogicalType::DecimalList(d),
        _=>return None,
    })
}
pub(crate) fn sequence_element(t:LogicalType)->Option<LogicalType>{
    Some(match list_domain(t)?{
        LogicalType::BigIntList=>LogicalType::BigInt,
        LogicalType::UBigIntList=>LogicalType::UBigInt,
        LogicalType::TextList=>LogicalType::Varchar,
        LogicalType::BoolList=>LogicalType::Boolean,
        LogicalType::FloatList=>LogicalType::Float,
        LogicalType::DoubleList=>LogicalType::Double,
        LogicalType::DecimalList(d)=>LogicalType::Decimal(d),
        _=>return None,
    })
}
// Encode a single element from validated physical coordinates. In
// particular DECIMAL never passes through a binary floating value.
pub(crate) fn sequence_singleton(t:LogicalType,h:Option<i64>,lo:Option<i64>,text:Option<&str>)->Result<Vec<u8>,String>{
    let element=sequence_element(t).ok_or("invalid sequence type")?;
    match element{
        LogicalType::BigInt|LogicalType::UBigInt=>Ok(encode(&[h])),
        LogicalType::Boolean=>{
            let v=match h{None=>None,Some(0)=>Some(false),Some(1)=>Some(true),_=>return Err("invalid BOOLEAN coordinate".into())};
            Ok(bool_encode(&[v]))
        }
        LogicalType::Varchar=>{
            let v=match (h,text){(None,None)=>None,(Some(_),Some(s))=>Some(Arc::<str>::from(s)),_=>return Err("invalid VARCHAR coordinate".into())};
            text_encode(&[v])
        }
        LogicalType::Float|LogicalType::Double=>{
            if h.is_some_and(|k|!crate::numeric::canonical_key(element,k)){return Err("invalid floating coordinate".into());}
            Ok(float_encode(element,&[h]))
        }
        LogicalType::Decimal(d)=>{
            let v=match h{
                None=>{if lo.is_some(){return Err("invalid DECIMAL NULL lanes".into());}None},
                Some(h)=>Some(crate::numeric::decode_decimal(d,h,lo).ok_or("invalid DECIMAL coordinate")?),
            };
            Ok(decimal_encode(d,&[v]))
        }
        _=>Err("invalid sequence element type".into()),
    }
}
fn fixed_stride(t:LogicalType)->Option<usize>{
    if t.is_bigint_sequence()||t.is_ubigint_sequence(){Some(9)}
    else if let Some(e)=t.float_element(){Some(float_stride(e))}
    else{t.decimal_element().map(decimal_stride)}
}
pub(crate) fn slice_bounds(n:usize,begin:i64,end:i64)->std::ops::Range<usize>{
    let n=n as i128;
    let norm=|i:i64|if i<0{n+i128::from(i)+1}else{i128::from(i)};
    let start=(norm(begin)-1).clamp(0,n) as usize;
    let stop=norm(end).clamp(0,n) as usize;
    start..stop.max(start)
}
pub(crate) fn sequence_concat(t:LogicalType,inputs:&[Option<&[u8]>],strict:bool)->Result<Option<Vec<u8>>,String>{
    let t=list_domain(t).ok_or("invalid sequence type")?;
    if strict&&inputs.iter().any(Option::is_none){return Ok(None);}
    if let Some(stride)=fixed_stride(t){
        let mut out=Vec::new();
        for b in inputs.iter().flatten(){
            if b.len()%stride!=0{return Err("invalid sequence bytes".into());}
            let total=out.len().checked_add(b.len()).ok_or("LIST byte limit")?;
            if total/stride>MAX_ELEMENTS||total>crate::text::MAX_BYTES{return Err("LIST limit".into());}
            out.extend_from_slice(b);
        }
        return Ok(Some(out));
    }
    if t.is_bool_sequence(){
        let mut out=Vec::new();
        for b in inputs.iter().flatten(){
            let v=bool_decode(b).ok_or("invalid BOOLEAN LIST")?;
            if v.len()>MAX_ELEMENTS-out.len(){return Err("LIST element limit".into());}
            out.extend(v);
        }
        return Ok(Some(bool_encode(&out)));
    }
    if t.is_text_sequence(){
        let mut out=Vec::new();let mut count=0usize;
        for b in inputs.iter().flatten(){
            let v=text_decode(b).ok_or("invalid VARCHAR LIST")?;
            if v.len()>MAX_ELEMENTS-count||b.len()>crate::text::MAX_BYTES-out.len(){return Err("LIST limit".into());}
            count+=v.len();out.extend_from_slice(b);
        }
        return Ok(Some(out));
    }
    Err("invalid sequence type".into())
}
pub(crate) fn sequence_slice(t:LogicalType,bytes:Option<&[u8]>,begin:Option<i64>,end:Option<i64>)->Result<Option<Vec<u8>>,String>{
    let (Some(b),Some(begin),Some(end))=(bytes,begin,end)else{return Ok(None);};
    let t=list_domain(t).ok_or("invalid sequence type")?;
    if let Some(stride)=fixed_stride(t){
        if b.len()%stride!=0||b.len()/stride>MAX_ELEMENTS{return Err("invalid sequence bytes".into());}
        let r=slice_bounds(b.len()/stride,begin,end);
        return Ok(Some(b[r.start*stride..r.end*stride].to_vec()));
    }
    if t.is_bool_sequence(){
        let v=bool_decode(b).ok_or("invalid BOOLEAN LIST")?;
        return Ok(Some(bool_encode(&v[slice_bounds(v.len(),begin,end)])));
    }
    if t.is_text_sequence(){
        let v=text_decode(b).ok_or("invalid VARCHAR LIST")?;
        return text_encode(&v[slice_bounds(v.len(),begin,end)]).map(Some);
    }
    Err("invalid sequence type".into())
}
#[cfg(test)]
mod sequence_edit_tests{
    use super::*;
    #[test]
    fn typed_concat_slice_and_limits(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,a,b,expected) in [
            (LogicalType::BigIntList,encode(&[Some(1),None]),encode(&[Some(2)]),encode(&[Some(1),None,Some(2)])),
            (LogicalType::BoolList,bool_encode(&[Some(true),None]),bool_encode(&[Some(false)]),bool_encode(&[Some(true),None,Some(false)])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['ü',NULL]").unwrap(),text_encode_for(LogicalType::TextList,"['']").unwrap(),text_encode_for(LogicalType::TextList,"['ü',NULL,'']").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[1.5,NULL]").unwrap(),float_encode_for(LogicalType::FloatList,"[2.5]").unwrap(),float_encode_for(LogicalType::FloatList,"[1.5,NULL,2.5]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[1.5,NULL]").unwrap(),float_encode_for(LogicalType::DoubleList,"[2.5]").unwrap(),float_encode_for(LogicalType::DoubleList,"[1.5,NULL,2.5]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[1.01,NULL]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[2.02]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[1.01,NULL,2.02]").unwrap()),
        ]{
            assert_eq!(sequence_concat(t,&[Some(&a),None,Some(&b)],false),Ok(Some(expected.clone())));
            assert_eq!(sequence_concat(t,&[Some(&a),None],true),Ok(None));
            assert_eq!(sequence_slice(t,Some(&expected),Some(-1),Some(-1)),Ok(Some(b)));
            assert_eq!(sequence_slice(t,Some(&expected),Some(1),Some(2)),Ok(Some(a)));
            assert_eq!(sequence_slice(t,Some(&expected),None,Some(2)),Ok(None));
        }
        let max=bool_encode(&vec![Some(true);MAX_ELEMENTS]);
        let one=bool_encode(&[Some(false)]);
        assert!(sequence_concat(LogicalType::BoolList,&[Some(&max),Some(&one)],false).is_err());
    }
}

#[cfg(test)]
mod sequence_singleton_tests{
    use super::*;
    #[test]
    fn typed_singletons_and_nulls(){
        let d=DecimalType::new(38,2).unwrap();
        let m=10i128.pow(38)-1;
        let (h,lo)=crate::wide::split(LogicalType::HugeInt,crate::wide::Integer::Signed(m)).unwrap();
        for (t,h,lo,text,expected) in [
            (LogicalType::BigIntList,Some(-7),None,None,encode(&[Some(-7)])),
            (LogicalType::BoolList,Some(1),None,None,bool_encode(&[Some(true)])),
            (LogicalType::TextList,Some(0),None,Some("a\0ü"),text_encode_for(LogicalType::TextList,"['a\0ü']").unwrap()),
            (LogicalType::FloatList,Some(crate::numeric::float_key(1.25)),None,None,float_encode_for(LogicalType::FloatList,"[1.25]").unwrap()),
            (LogicalType::DoubleList,Some(crate::numeric::double_key(f64::INFINITY)),None,None,float_encode_for(LogicalType::DoubleList,"[inf]").unwrap()),
            (LogicalType::DecimalList(d),Some(h),Some(lo),None,decimal_encode(d,&[Some(Decimal::from_scaled(d,m).unwrap())])),
        ]{
            let one=sequence_singleton(t,h,lo,text).unwrap();
            assert_eq!(one,expected);
            let null=sequence_singleton(t,None,None,None).unwrap();
            let joined=sequence_concat(t,&[Some(&one),Some(&null)],false).unwrap().unwrap();
            assert!(valid_binary_for(t,&joined));
            assert_eq!(sequence_slice(t,Some(&joined),Some(-1),Some(-1)).unwrap(),Some(null));
        }
        assert!(sequence_singleton(LogicalType::BoolList,Some(2),None,None).is_err());
        assert!(sequence_singleton(LogicalType::DecimalList(d),None,Some(1),None).is_err());
    }
}

// Non-NULL keys borrow the existing canonical element bytes. Packed
// BOOLEAN values instead use one of two static single-symbol keys.
// No SQL scalar reconstruction or lossy numerical casts are needed.
fn visit_sequence_keys<'a>(t:LogicalType,b:&'a[u8],mut visit:impl FnMut(Option<&'a[u8]>))->Result<usize,String>{
    let t=list_domain(t).ok_or("invalid sequence type")?;
    if b.len()>crate::text::MAX_BYTES{return Err("LIST byte limit".into());}
    if let Some(stride)=fixed_stride(t){
        if b.len()%stride!=0||b.len()/stride>MAX_ELEMENTS{return Err("invalid LIST length".into());}
        let count=b.len()/stride;
        for p in b.chunks_exact(stride){
            let good=if let Some(d)=t.decimal_element(){decimal_decode_element(d,p).is_some()}
                else if let Some(e)=t.float_element(){float_decode_element(e,p).is_some()}
                else{p[0]==0||(p[0]==1&&p[1..].iter().all(|&x|x==0))};
            if !good{return Err("invalid LIST element".into());}
            visit(if p[0]==0{Some(p)}else{None});
        }
        return Ok(count);
    }
    if t.is_bool_sequence(){
        if b.is_empty()||b.len()>MAX_ELEMENTS/4+1{return Err("invalid BOOLEAN LIST".into());}
        let mut count=0usize;
        for (i,&byte) in b.iter().enumerate(){
            for j in 0..4{
                let shift=6-2*j;
                let symbol=(byte>>shift)&3;
                if symbol==0{
                    if i+1!=b.len()||byte&((1u8<<shift)-1)!=0{return Err("invalid BOOLEAN LIST terminator".into());}
                    return Ok(count);
                }
                if count>=MAX_ELEMENTS{return Err("LIST element limit".into());}
                count+=1;
                visit(match symbol{1=>Some(&b"\x01"[..]),2=>Some(&b"\x02"[..]),3=>None,_=>unreachable!()});
            }
        }
        return Err("missing BOOLEAN LIST terminator".into());
    }
    if t.is_text_sequence(){
        let mut count=0usize;let mut i=0;
        while i<b.len(){
            if count>=MAX_ELEMENTS{return Err("LIST element limit".into());}
            count+=1;
            let start=i;
            match b[i]{
                1=>{i+=1;visit(None);}
                0=>{
                    i+=1;
                    loop{
                        let c=*b.get(i).ok_or("truncated VARCHAR element")?;i+=1;
                        if c==0{
                            let e=*b.get(i).ok_or("truncated VARCHAR escape")?;i+=1;
                            match e{0=>break,1=>{},_=>return Err("invalid VARCHAR escape".into())}
                        }
                    }
                    // Escaping adds only ASCII after NUL; UTF-8 validity
                    // is equivalent before and after that transformation.
                    std::str::from_utf8(&b[start+1..i-2]).map_err(|_|"invalid UTF-8 LIST element")?;
                    visit(Some(&b[start..i]));
                }
                _=>return Err("invalid VARCHAR marker".into()),
            }
        }
        return Ok(count);
    }
    Err("invalid sequence type".into())
}
fn sequence_keys<'a>(t:LogicalType,b:&'a[u8])->Result<Vec<Option<&'a[u8]>>,String>{
    let mut keys=Vec::new();
    visit_sequence_keys(t,b,|key|keys.push(key))?;
    Ok(keys)
}
pub(crate) fn sequence_search(f:Function,t:LogicalType,list:&[u8],singleton:&[u8])->Result<Output,String>{
    let values=sequence_keys(t,list)?;
    let needle=sequence_keys(t,singleton)?;
    if needle.len()!=1{return Err("expected singleton LIST".into());}
    match f{
        Function::Position=>Ok(Output::Scalar(values.iter().position(|v|*v==needle[0]).map(|i|(i+1)as i64))),
        Function::Contains=>Ok(Output::Scalar(needle[0].map(|n|i64::from(values.iter().flatten().any(|v|*v==n))))),
        _=>Err("invalid LIST search".into()),
    }
}
pub(crate) fn sequence_set(f:Function,t:LogicalType,a:&[u8],b:&[u8])->Result<Output,String>{
    use std::collections::HashSet;
    let left=sequence_keys(t,a)?;
    let right=sequence_keys(t,b)?;
    match f{
        Function::HasAny=>{
            let set:HashSet<&[u8]>=left.into_iter().flatten().collect();
            Ok(Output::Scalar(Some(i64::from(right.into_iter().flatten().any(|v|set.contains(v))))))
        }
        Function::HasAll=>{
            let set:HashSet<&[u8]>=left.into_iter().flatten().collect();
            Ok(Output::Scalar(Some(i64::from(right.into_iter().flatten().all(|v|set.contains(v))))))
        }
        Function::Intersect=>{
            let mut set:HashSet<&[u8]>=right.into_iter().flatten().collect();
            // Removing the matching key guarantees uniqueness. The order
            // of first appearance in the left input is deterministic.
            let common=left.into_iter().flatten().filter(|v|set.remove(*v));
            if t.is_bool_sequence(){
                let v=common.map(|v|Some(v[0]==2)).collect::<Vec<_>>();
                Ok(Output::List(Some(bool_encode(&v))))
            }else{
                let mut out=Vec::new();
                for v in common{out.extend_from_slice(v);}
                Ok(Output::List(Some(out)))
            }
        }
        _=>Err("invalid LIST set operation".into()),
    }
}
#[cfg(test)]
mod sequence_set_tests{
    use super::*;
    #[test]
    fn exact_sets_and_first_position(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,a,b,expected) in [
            (LogicalType::BigIntList,encode(&[Some(2),None,Some(1),Some(2)]),encode(&[Some(1),Some(2),None]),encode(&[Some(2),Some(1)])),
            (LogicalType::BoolList,bool_encode(&[Some(true),None,Some(false),Some(true)]),bool_encode(&[Some(false),Some(true),None]),bool_encode(&[Some(true),Some(false)])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['ü',NULL,'a\0','ü']").unwrap(),text_encode_for(LogicalType::TextList,"['a\0','ü',NULL]").unwrap(),text_encode_for(LogicalType::TextList,"['ü','a\0']").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[NaN,NULL,-0,NaN]").unwrap(),float_encode_for(LogicalType::FloatList,"[0,NaN,NULL]").unwrap(),float_encode_for(LogicalType::FloatList,"[NaN,0]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[NaN,NULL,-0,NaN]").unwrap(),float_encode_for(LogicalType::DoubleList,"[0,NaN,NULL]").unwrap(),float_encode_for(LogicalType::DoubleList,"[NaN,0]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,NULL,1.01,999999999999999999999999999999999999.99]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[1.01,999999999999999999999999999999999999.99,NULL]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,1.01]").unwrap()),
        ]{
            assert!(matches!(sequence_set(Function::HasAny,t,&a,&b),Ok(Output::Scalar(Some(1)))));
            assert!(matches!(sequence_set(Function::HasAll,t,&a,&b),Ok(Output::Scalar(Some(1)))));
            assert!(matches!(sequence_set(Function::Intersect,t,&a,&b),Ok(Output::List(Some(v))) if v==expected));
            let one=sequence_slice(t,Some(&a),Some(1),Some(1)).unwrap().unwrap();
            assert!(matches!(sequence_search(Function::Position,t,&a,&one),Ok(Output::Scalar(Some(1)))));
            let null=sequence_singleton(t,None,None,None).unwrap();
            assert!(matches!(sequence_search(Function::Position,t,&a,&null),Ok(Output::Scalar(Some(2)))));
            assert!(matches!(sequence_set(Function::HasAll,t,&a,&null),Ok(Output::Scalar(Some(1)))));
            assert!(matches!(sequence_set(Function::HasAny,t,&a,&null),Ok(Output::Scalar(Some(0)))));
        }
    }
}

// Numerical folds consume canonical element coordinates directly. SQL
// FLOAT arithmetic stays f32 throughout the fold, DOUBLE stays f64.
// Only cosine requires a possible second pass over scaled coordinates.
impl Function{
    pub(crate) fn is_vector_fold(self)->bool{
        matches!(self,Self::InnerProduct|Self::NegativeInnerProduct|Self::Distance|Self::CosineSimilarity|Self::CosineDistance)
    }
}
pub(crate) fn vector_numeric(t:LogicalType)->bool{
    t.is_bigint_sequence()||t.float_element().is_some()||t.decimal_element().is_some()
}
fn vector_len(t:LogicalType,bytes:&[u8])->Result<usize,String>{
    if !vector_numeric(t){return Err("vector requires numeric elements".into());}
    let stride=fixed_stride(t).ok_or("invalid vector type")?;
    if bytes.len()%stride!=0{return Err("invalid vector length".into());}
    let n=bytes.len()/stride;
    if n>MAX_ELEMENTS||t.array_length().is_some_and(|d|d as usize!=n){return Err("invalid vector dimension".into());}
    Ok(n)
}
fn vector_value(t:LogicalType,p:&[u8])->Result<f64,String>{
    if let Some(e)=t.float_element(){
        let k=float_decode_element(e,p).ok_or("invalid float element")?.ok_or("vector contains NULL element")?;
        return Ok(if e==LogicalType::Float{f64::from(crate::numeric::float_from_key(k))}else{crate::numeric::double_from_key(k)});
    }
    if let Some(d)=t.decimal_element(){
        let v=decimal_decode_element(d,p).ok_or("invalid decimal element")?.ok_or("vector contains NULL element")?;
        // Match the explicit DECIMAL -> DOUBLE conversion, using the
        // existing exact-rational rounding path rather than two casts.
        return crate::numeric::scaled_mean(v.coefficient(),1,d.scale()).ok_or_else(||"invalid decimal conversion".into());
    }
    if t.is_bigint_sequence()&&p.len()==9{
        if p[0]!=0{return Err("vector contains NULL or invalid element".into());}
        let k=(u64::from_be_bytes(p[1..].try_into().map_err(|_|"invalid integer element")?)^(1u64<<63))as i64;
        return Ok(k as f64);
    }
    Err("invalid vector element".into())
}
macro_rules! vector_fold_impl{
    ($name:ident,$f:ty,$key:path)=>{
        fn $name(f:Function,at:LogicalType,a:&[u8],bt:LogicalType,b:&[u8])->Result<Option<i64>,String>{
            let n=vector_len(at,a)?;
            if n!=vector_len(bt,b)?{return Err("vector dimensions must be equal".into());}
            let cosine=matches!(f,Function::CosineSimilarity|Function::CosineDistance);
            if n==0&&cosine{return Ok(None);}
            let sa=fixed_stride(at).ok_or("invalid vector type")?;
            let sb=fixed_stride(bt).ok_or("invalid vector type")?;
            let pairs=||a.chunks_exact(sa).zip(b.chunks_exact(sb)).map(|(x,y)|{
                Ok::<($f,$f),String>((vector_value(at,x)? as $f,vector_value(bt,y)? as $f))
            });
            let mut sum:$f=0.0;
            let mut norm_a:$f=0.0;let mut norm_b:$f=0.0;
            let mut max_a:$f=0.0;let mut max_b:$f=0.0;
            for pair in pairs(){
                let(x,y)=pair?;
                if f==Function::Distance{let d=x-y;sum+=d*d;}
                else{
                    sum+=x*y;
                    if cosine{
                        norm_a+=x*x;norm_b+=y*y;
                        max_a=max_a.max(x.abs());max_b=max_b.max(y.abs());
                    }
                }
            }
            let out=match f{
                Function::InnerProduct=>sum,
                Function::NegativeInnerProduct=>-sum,
                Function::Distance=>sum.sqrt(),
                Function::CosineSimilarity|Function::CosineDistance=>{
                    let product=norm_a*norm_b;
                    let similarity=if sum.is_finite()&&product.is_finite()&&product>=<$f>::MIN_POSITIVE{
                        sum/product.sqrt()
                    }else if max_a==0.0||max_b==0.0||!max_a.is_finite()||!max_b.is_finite(){
                        <$f>::NAN
                    }else{
                        let(mut dot,mut aa,mut bb)=(0.0 as $f,0.0 as $f,0.0 as $f);
                        for pair in pairs(){
                            let(x,y)=pair?;let x=x/max_a;let y=y/max_b;
                            dot+=x*y;aa+=x*x;bb+=y*y;
                        }
                        dot/(aa*bb).sqrt()
                    };
                    let similarity=if similarity.is_nan(){similarity}else{similarity.clamp(-1.0,1.0)};
                    if f==Function::CosineDistance{1.0-similarity}else{similarity}
                }
                _=>return Err("invalid vector fold".into()),
            };
            Ok(Some($key(out)))
        }
    };
}
vector_fold_impl!(vector_fold_f32,f32,crate::numeric::float_key);
vector_fold_impl!(vector_fold_f64,f64,crate::numeric::double_key);

pub(crate) fn vector_fold(f:Function,at:LogicalType,a:&[u8],bt:LogicalType,b:&[u8],result:LogicalType)->Result<Option<i64>,String>{
    match result{
        LogicalType::Float=>vector_fold_f32(f,at,a,bt,b),
        LogicalType::Double=>vector_fold_f64(f,at,a,bt,b),
        _=>Err("invalid vector result type".into()),
    }
}

#[cfg(test)]
mod vector_fold_tests{
    use super::*;
    #[test]
    fn native_vector_math_and_edge_cases(){
        for (t,result) in [(LogicalType::FloatList,LogicalType::Float),(LogicalType::DoubleList,LogicalType::Double)]{
            let a=float_encode_for(t,"[3,4]").unwrap();
            let b=float_encode_for(t,"[0,4]").unwrap();
            let run=|f,a:&[u8],b:&[u8]|vector_fold(f,t,a,t,b,result).unwrap().map(|k|
                if result==LogicalType::Float{f64::from(crate::numeric::float_from_key(k))}else{crate::numeric::double_from_key(k)});
            assert_eq!(run(Function::InnerProduct,&a,&b),Some(16.0));
            assert_eq!(run(Function::NegativeInnerProduct,&a,&b),Some(-16.0));
            assert_eq!(run(Function::Distance,&a,&b),Some(3.0));
            assert!((run(Function::CosineSimilarity,&a,&b).unwrap()-0.8).abs()<1e-6);
            assert!((run(Function::CosineDistance,&a,&b).unwrap()-0.2).abs()<1e-6);
            let z=float_encode_for(t,"[0,0]").unwrap();
            assert!(run(Function::CosineSimilarity,&z,&a).unwrap().is_nan());
            assert_eq!(run(Function::InnerProduct,&[],&[]),Some(0.0));
            assert_eq!(run(Function::Distance,&[],&[]),Some(0.0));
            assert_eq!(run(Function::CosineDistance,&[],&[]),None);
            assert!(vector_fold(Function::Distance,t,&a,t,&[],result).is_err());
            let null=float_encode_for(t,"[NULL,4]").unwrap();
            assert!(vector_fold(Function::InnerProduct,t,&a,t,&null,result).is_err());
            let inf=float_encode_for(t,"[inf,4]").unwrap();
            assert!(run(Function::CosineSimilarity,&inf,&a).unwrap().is_nan());
            let huge=if result==LogicalType::Float{"[1e30,1e30]"}else{"[1e300,1e300]"};
            let tiny=if result==LogicalType::Float{"[1e-30,1e-30]"}else{"[1e-300,1e-300]"};
            for literal in [huge,tiny]{
                let x=float_encode_for(t,literal).unwrap();
                assert!((run(Function::CosineSimilarity,&x,&x).unwrap()-1.0).abs()<1e-6);
            }
        }
        let a=encode(&[Some(3),Some(4)]);
        let b=float_encode_for(LogicalType::DoubleList,"[3,4]").unwrap();
        assert_eq!(vector_fold(Function::InnerProduct,LogicalType::BigIntList,&a,LogicalType::DoubleList,&b,LogicalType::Double),Ok(Some(crate::numeric::double_key(25.0))));
    }
}

// The cross product is a fixed-dimensional operation. Read exactly
// three coordinates per operand and emit the existing FLOAT/DOUBLE
// ARRAY representation; no separate vector storage domain is needed.
pub(crate) fn vector_cross(at:LogicalType,a:&[u8],bt:LogicalType,b:&[u8],result:LogicalType)->Result<Vec<u8>,String>{
    let element=match result{
        LogicalType::FloatArray(3)=>LogicalType::Float,
        LogicalType::DoubleArray(3)=>LogicalType::Double,
        _=>return Err("cross product requires a three-dimensional floating ARRAY result".into()),
    };
    if vector_len(at,a)?!=3||vector_len(bt,b)?!=3{
        return Err("cross product requires three-dimensional vectors".into());
    }
    fn coordinates(t:LogicalType,b:&[u8])->Result<[f64;3],String>{
        let stride=fixed_stride(t).ok_or("invalid vector type")?;
        let mut out=[0.0;3];
        for (i,p) in b.chunks_exact(stride).enumerate(){
            out[i]=vector_value(t,p)?;
        }
        Ok(out)
    }
    let a=coordinates(at,a)?;
    let b=coordinates(bt,b)?;
    let keys=if element==LogicalType::Float{
        let [ax,ay,az]=a.map(|x|x as f32);
        let [bx,by,bz]=b.map(|x|x as f32);
        [
            ay*bz-az*by,
            az*bx-ax*bz,
            ax*by-ay*bx,
        ].map(|x|Some(crate::numeric::float_key(x)))
    }else{
        let [ax,ay,az]=a;
        let [bx,by,bz]=b;
        [
            ay*bz-az*by,
            az*bx-ax*bz,
            ax*by-ay*bx,
        ].map(|x|Some(crate::numeric::double_key(x)))
    };
    Ok(float_encode(element,&keys))
}

#[cfg(test)]
mod cross_product_tests{
    use super::*;
    #[test]
    fn native_cross_product_dimensions_and_orientation(){
        for t in [LogicalType::FloatArray(3),LogicalType::DoubleArray(3)]{
            let a=float_encode_for(t,"[1,2,3]").unwrap();
            let b=float_encode_for(t,"[4,5,6]").unwrap();
            let c=vector_cross(t,&a,t,&b,t).unwrap();
            let expected=float_encode_for(t,"[-3,6,-3]").unwrap();
            assert_eq!(c,expected);
            assert!(valid_binary_for(t,&c));
            assert_eq!(vector_cross(t,&b,t,&a,t).unwrap(),float_encode_for(t,"[3,-6,3]").unwrap());
            assert_eq!(vector_cross(t,&a,t,&a,t).unwrap(),float_encode_for(t,"[0,0,0]").unwrap());
            let e=t.float_element().unwrap();
            assert_eq!(vector_fold(Function::InnerProduct,t,&a,t,&c,e),Ok(Some(
                if e==LogicalType::Float{crate::numeric::float_key(0.0)}else{crate::numeric::double_key(0.0)}
            )));
            let null=float_encode_for(t,"[1,NULL,3]").unwrap();
            assert!(vector_cross(t,&a,t,&null,t).is_err());
            assert!(vector_cross(t,&a,t,&[],t).is_err());
            assert!(vector_cross(t,&a,t,&b,LogicalType::DoubleList).is_err());
        }
        let a=encode(&[Some(1),Some(0),Some(0)]);
        let b=float_encode_for(LogicalType::DoubleList,"[0,1,0]").unwrap();
        assert_eq!(vector_cross(LogicalType::BigIntList,&a,LogicalType::DoubleList,&b,LogicalType::DoubleArray(3)).unwrap(),
            float_encode_for(LogicalType::DoubleArray(3),"[0,0,1]").unwrap());
    }
}

// Rebuild a homogeneous sequence from borrowed canonical keys.
// Bound output growth before copying, including repeated VARCHAR keys.
fn gather_keys<'a>(t:LogicalType,keys:impl IntoIterator<Item=Option<&'a[u8]>>)->Result<Vec<u8>,String>{
    let t=list_domain(t).ok_or("invalid sequence type")?;
    if t.is_bool_sequence(){
        let mut v=Vec::new();
        for key in keys{
            if v.len()>=MAX_ELEMENTS{return Err("LIST element limit".into());}
            v.push(match key{None=>None,Some([1])=>Some(false),Some([2])=>Some(true),_=>return Err("invalid BOOLEAN key".into())});
        }
        return Ok(bool_encode(&v));
    }
    let stride=fixed_stride(t);
    let mut null=[0u8;17];null[0]=1;
    let null=&null[..stride.unwrap_or(1)];
    let mut out=Vec::new();
    for (i,key) in keys.into_iter().enumerate(){
        if i>=MAX_ELEMENTS{return Err("LIST element limit".into());}
        let p=match key{Some(p)=>p,None=>null};
        if p.len()>crate::text::MAX_BYTES.saturating_sub(out.len()){return Err("LIST byte limit".into());}
        out.extend_from_slice(p);
    }
    Ok(out)
}

pub(crate) fn sequence_resize(t:LogicalType,bytes:&[u8],size:Option<i64>,fill:&[u8])->Result<Vec<u8>,String>{
    let size=usize::try_from(size.unwrap_or(0)).map_err(|_|"LIST size must be nonnegative")?;
    if size>MAX_ELEMENTS{return Err("LIST element limit".into());}
    let values=sequence_keys(t,bytes)?;
    let fill=sequence_keys(t,fill)?;
    if fill.len()!=1{return Err("LIST_RESIZE requires one fill element".into());}
    let keep=size.min(values.len());
    gather_keys(t,values[..keep].iter().copied().chain(std::iter::repeat(fill[0]).take(size-keep)))
}

pub(crate) fn sequence_select(t:LogicalType,bytes:&[u8],indices:&[u8])->Result<Vec<u8>,String>{
    let values=sequence_keys(t,bytes)?;
    let indices=decode(indices).ok_or("invalid BIGINT index list")?;
    let mut selected=Vec::with_capacity(indices.len());
    for idx in indices{
        let idx=idx.ok_or("NULL index in LIST_SELECT")?;
        // Unlike list_extract, list_select does not use negative indexing.
        let key=idx.checked_sub(1).and_then(|i|usize::try_from(i).ok())
            .and_then(|i|values.get(i)).copied().flatten();
        selected.push(key);
    }
    gather_keys(t,selected)
}

#[cfg(test)]
mod sequence_gather_tests{
    use super::*;
    #[test]
    fn resize_and_select_all_domains(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,a,fill,extended,selected) in [
            (LogicalType::BigIntList,encode(&[Some(7),None]),encode(&[Some(8)]),encode(&[Some(7),None,Some(8),Some(8)]),encode(&[None,Some(7),None,None,Some(7)])),
            (LogicalType::BoolList,bool_encode(&[Some(true),None]),bool_encode(&[Some(false)]),bool_encode(&[Some(true),None,Some(false),Some(false)]),bool_encode(&[None,Some(true),None,None,Some(true)])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['ü',NULL]").unwrap(),text_encode_for(LogicalType::TextList,"['x']").unwrap(),text_encode_for(LogicalType::TextList,"['ü',NULL,'x','x']").unwrap(),text_encode_for(LogicalType::TextList,"[NULL,'ü',NULL,NULL,'ü']").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[1.25,NULL]").unwrap(),float_encode_for(LogicalType::FloatList,"[2.5]").unwrap(),float_encode_for(LogicalType::FloatList,"[1.25,NULL,2.5,2.5]").unwrap(),float_encode_for(LogicalType::FloatList,"[NULL,1.25,NULL,NULL,1.25]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[1.25,NULL]").unwrap(),float_encode_for(LogicalType::DoubleList,"[2.5]").unwrap(),float_encode_for(LogicalType::DoubleList,"[1.25,NULL,2.5,2.5]").unwrap(),float_encode_for(LogicalType::DoubleList,"[NULL,1.25,NULL,NULL,1.25]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,NULL]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[0.01]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,NULL,0.01,0.01]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[NULL,999999999999999999999999999999999999.99,NULL,NULL,999999999999999999999999999999999999.99]").unwrap()),
        ]{
            assert_eq!(sequence_resize(t,&a,Some(4),&fill),Ok(extended));
            assert_eq!(sequence_resize(t,&a,Some(2),&fill),Ok(a.clone()));
            assert_eq!(sequence_resize(t,&a,Some(1),&fill),sequence_slice(t,Some(&a),Some(1),Some(1)).map(|v|v.unwrap()));
            let empty=sequence_slice(t,Some(&a),Some(2),Some(1)).unwrap().unwrap();
            assert_eq!(sequence_resize(t,&a,None,&fill),Ok(empty));
            assert_eq!(sequence_select(t,&a,&encode(&[Some(2),Some(1),Some(0),Some(-1),Some(1)])),Ok(selected));
            assert!(sequence_select(t,&a,&encode(&[None])).is_err());
            assert!(sequence_resize(t,&a,Some(-1),&fill).is_err());
            assert!(sequence_resize(t,&a,Some(MAX_ELEMENTS as i64+1),&fill).is_err());
        }
    }
    #[test]
    fn repeated_text_is_bounded_before_copy(){
        let text="a".repeat(1024);
        let b=sequence_singleton(LogicalType::TextList,Some(0),None,Some(&text)).unwrap();
        assert!(sequence_resize(LogicalType::TextList,&b,Some(MAX_ELEMENTS as i64),&b).is_err());
        let idx=encode(&vec![Some(1);MAX_ELEMENTS]);
        assert!(sequence_select(LogicalType::TextList,&b,&idx).is_err());
    }
}

// Mask selection preserves input order and NULL payloads, and admits
// out-of-range true positions as NULL. NULL mask elements are invalid.
// Use the shared canonical-key gather path; no numerical recoding.
pub(crate) fn sequence_where(t:LogicalType,bytes:&[u8],mask:&[u8])->Result<Vec<u8>,String>{
    let values=sequence_keys(t,bytes)?;
    let mask=bool_decode(mask).ok_or("invalid BOOLEAN mask")?;
    if mask.iter().any(Option::is_none){return Err("NULL mask element in LIST_WHERE".into());}
    gather_keys(t,mask.into_iter().enumerate().filter_map(|(i,m)|{
        if m==Some(true){Some(values.get(i).copied().flatten())}else{None}
    }))
}

#[cfg(test)]
mod sequence_mask_tests{
    use super::*;
    #[test]
    fn mask_selection_preserves_all_domains(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,a,expected) in [
            (LogicalType::BigIntList,encode(&[Some(7),Some(8),None]),encode(&[Some(7),None,None])),
            (LogicalType::BoolList,bool_encode(&[Some(true),Some(false),None]),bool_encode(&[Some(true),None,None])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['ü','x',NULL]").unwrap(),text_encode_for(LogicalType::TextList,"['ü',NULL,NULL]").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[1.25,2.5,NULL]").unwrap(),float_encode_for(LogicalType::FloatList,"[1.25,NULL,NULL]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[1.25,2.5,NULL]").unwrap(),float_encode_for(LogicalType::DoubleList,"[1.25,NULL,NULL]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,0.01,NULL]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,NULL,NULL]").unwrap()),
        ]{
            let mask=bool_encode(&[Some(true),Some(false),Some(true),Some(true)]);
            let out=sequence_where(t,&a,&mask).unwrap();
            assert_eq!(out,expected);
            assert!(valid_binary_for(t,&out));
            let empty=sequence_slice(t,Some(&a),Some(2),Some(1)).unwrap().unwrap();
            assert_eq!(sequence_where(t,&a,&bool_encode(&[])),Ok(empty.clone()));
            assert_eq!(sequence_where(t,&a,&bool_encode(&[Some(false)])),Ok(empty));
            assert_eq!(sequence_where(t,&a,&bool_encode(&[Some(true)])),sequence_slice(t,Some(&a),Some(1),Some(1)).map(|v|v.unwrap()));
            assert!(sequence_where(t,&a,&bool_encode(&[None])).is_err());
            assert!(sequence_where(t,&a,&[]).is_err());
        }
    }
    #[test]
    fn empty_values_and_boundary_masks(){
        let t=LogicalType::BigIntList;
        assert_eq!(sequence_where(t,&[],&bool_encode(&[Some(true),Some(false),Some(true)])),Ok(encode(&[None,None])));
        let mask=bool_encode(&vec![Some(true);MAX_ELEMENTS]);
        let result=sequence_where(t,&[],&mask).unwrap();
        assert_eq!(result.len(),MAX_ELEMENTS*9);
        assert!(decode(&result).unwrap().iter().all(Option::is_none));
    }
}

// Adapt existing homogeneous child encodings to the scalar executor.
pub(crate) fn lambda_input(t:LogicalType,b:&[u8],dictionary:&mut crate::text::Dictionary)->Result<Vec<crate::predicate::Column>,String>{
    let lanes=if t.is_bigint_sequence()||t.is_ubigint_sequence(){
        vec![decode(b).ok_or("invalid BIGINT LIST")?]
    }else if t.is_bool_sequence(){
        vec![bool_decode(b).ok_or("invalid BOOLEAN LIST")?.into_iter().map(|v|v.map(i64::from)).collect()]
    }else if t.is_text_sequence(){
        let mut v=Vec::new();
        for x in text_decode(b).ok_or("invalid VARCHAR LIST")?{
            v.push(x.as_deref().map(|s|dictionary.intern(s)).transpose()?);
        }
        vec![v]
    }else if t.float_element().is_some(){
        vec![float_decode(t,b).ok_or("invalid floating LIST")?]
    }else if let Some(d)=t.decimal_element(){
        let mut out:Vec<Vec<Option<i64>>>=(0..d.physical_lanes()).map(|_|Vec::new()).collect();
        for x in decimal_decode(t,b).ok_or("invalid DECIMAL LIST")?{
            match x{
                None=>for lane in &mut out{lane.push(None);},
                Some(v) if out.len()==1=>out[0].push(Some(v.coefficient() as i64)),
                Some(v)=>{
                    let (h,l)=crate::wide::split(LogicalType::HugeInt,crate::wide::Integer::Signed(v.coefficient())).ok_or("invalid DECIMAL coefficient")?;
                    out[0].push(Some(h));out[1].push(Some(l));
                }
            }
        }
        out
    }else{return Err("unsupported lambda input type".into());};
    Ok(lanes.into_iter().map(crate::representation::choose).collect())
}
pub(crate) fn lambda_output_domain(t:LogicalType)->Option<LogicalType>{
    Some(match t{
        t if t.signed()=>LogicalType::BigIntList,
        LogicalType::UBigInt=>LogicalType::UBigIntList,
        LogicalType::Boolean=>LogicalType::BoolList,
        LogicalType::Varchar=>LogicalType::TextList,
        LogicalType::Float=>LogicalType::FloatList,
        LogicalType::Double=>LogicalType::DoubleList,
        LogicalType::Decimal(d)=>LogicalType::DecimalList(d),
        _=>return None,
    })
}
pub(crate) fn lambda_output(t:LogicalType,lanes:&[crate::predicate::Column],n:usize,dictionary:&crate::text::Dictionary)->Result<Vec<u8>,String>{
    if n>MAX_ELEMENTS||lanes.len()!=crate::wide::width(&[sequence_element(t).ok_or("invalid lambda type")?])||lanes.iter().any(|c|c.len()!=n){return Err("invalid lambda output shape".into());}
    let h=&lanes[0];
    if t.is_bigint_sequence()||t.is_ubigint_sequence(){return Ok(encode(&(0..n).map(|i|h.get(i)).collect::<Vec<_>>()));}
    if t.is_bool_sequence(){
        let mut v=Vec::with_capacity(n);
        for i in 0..n{v.push(match h.get(i){None=>None,Some(0)=>Some(false),Some(1)=>Some(true),_=>return Err("invalid BOOLEAN lambda result".into())});}
        return Ok(bool_encode(&v));
    }
    if t.is_text_sequence(){
        let mut out=Vec::new();
        for i in 0..n{
            let value=h.get(i).map(|id|dictionary.get(id).map(|s|s.as_ref()).ok_or("invalid text lambda ID")).transpose()?;
            let size=match value{None=>1,Some(s)=>s.len().checked_add(s.bytes().filter(|&b|b==0).count()).and_then(|v|v.checked_add(3)).ok_or("LIST byte limit")?};
            if size>crate::text::MAX_BYTES.saturating_sub(out.len()){return Err("LIST byte limit".into());}
            let b=sequence_singleton(t,h.get(i),None,value)?;
            out.extend_from_slice(&b);
        }
        return Ok(out);
    }
    if let Some(e)=t.float_element(){
        let v=(0..n).map(|i|h.get(i)).collect::<Vec<_>>();
        if v.iter().flatten().any(|&k|!crate::numeric::canonical_key(e,k)){return Err("invalid floating lambda result".into());}
        return Ok(float_encode(e,&v));
    }
    if let Some(d)=t.decimal_element(){
        let mut v=Vec::with_capacity(n);
        for i in 0..n{
            let lo=lanes.get(1).and_then(|c|c.get(i));
            v.push(match h.get(i){
                None=>{if lo.is_some(){return Err("invalid DECIMAL NULL lanes".into());}None},
                Some(h)=>Some(crate::numeric::decode_decimal(d,h,lo).ok_or("invalid DECIMAL lambda result")?),
            });
        }
        return Ok(decimal_encode(d,&v));
    }
    Err("unsupported lambda output type".into())
}

// FILTER differs from LIST_WHERE: an unknown predicate rejects the
// element, rather than making the entire mask invalid.
pub(crate) fn lambda_filter(t:LogicalType,b:&[u8],mask:&crate::predicate::Column)->Result<Vec<u8>,String>{
    let keys=sequence_keys(t,b)?;
    if mask.len()!=keys.len(){return Err("invalid lambda predicate shape".into());}
    let mut kept=Vec::new();
    for (i,key) in keys.into_iter().enumerate(){
        match mask.get(i){
            Some(1)=>kept.push(key),
            Some(0)|None=>{},
            _=>return Err("invalid BOOLEAN predicate coordinate".into()),
        }
    }
    gather_keys(t,kept)
}
#[cfg(test)]
mod lambda_filter_codec_tests{
    use super::*;
    #[test]
    fn exact_filter_and_unknown_predicates(){
        let d=DecimalType::new(38,2).unwrap();
        let t=LogicalType::DecimalList(d);
        let b=decimal_encode_for(t,"[999999999999999999999999999999999999.99,NULL,0.01,-2.02]").unwrap();
        let mask=crate::representation::choose(vec![Some(1),Some(1),None,Some(0)]);
        assert_eq!(lambda_filter(t,&b,&mask).unwrap(),decimal_encode_for(t,"[999999999999999999999999999999999999.99,NULL]").unwrap());
        assert!(lambda_filter(t,&b,&crate::representation::choose(vec![Some(1)])).is_err());
        assert!(lambda_filter(t,&b,&crate::representation::choose(vec![Some(2),None,None,None])).is_err());
    }
}


// Determine the exact cardinality before any allocation. i128 covers
// the full signed-i64 endpoint difference and the inclusive endpoint.
pub(crate) fn range_count(start:i64,stop:i64,step:i64,inclusive:bool)->Result<usize,String>{
    if step==0||(start>stop&&step>0)||(start<stop&&step<0){return Ok(0);}
    let diff=(i128::from(stop)-i128::from(start)).abs();
    let stride=i128::from(step).abs();
    let n=diff/stride+i128::from(inclusive||diff%stride!=0);
    if n>MAX_ELEMENTS as i128{return Err("LIST element limit".into());}
    Ok(n as usize)
}
pub(crate) fn range_encode(start:i64,stop:i64,step:i64,inclusive:bool)->Result<Vec<u8>,String>{
    let n=range_count(start,stop,step,inclusive)?;
    let mut out=Vec::with_capacity(n*9);
    for i in 0..n{
        let v=i128::from(start)+(i as i128)*i128::from(step);
        let v=i64::try_from(v).map_err(|_|"range coordinate overflow")?;
        out.push(0);out.extend_from_slice(&((v as u64)^(1u64<<63)).to_be_bytes());
    }
    Ok(out)
}

#[cfg(test)]
mod integer_range_tests{
    use super::*;
    #[test]
    fn exact_endpoints_and_limits(){
        for (start,stop,step,inclusive,expected) in [
            (0,5,1,false,vec![0,1,2,3,4]),
            (0,5,1,true,vec![0,1,2,3,4,5]),
            (5,-1,-2,false,vec![5,3,1]),
            (5,-1,-2,true,vec![5,3,1,-1]),
            (0,5,2,true,vec![0,2,4]),
            (0,5,2,false,vec![0,2,4]),
            (5,0,1,true,vec![]),
            (0,5,-1,false,vec![]),
            (0,5,0,true,vec![]),
            (7,7,-1,true,vec![7]),
            (7,7,1,false,vec![]),
            (i64::MAX-1,i64::MAX,1,true,vec![i64::MAX-1,i64::MAX]),
            (i64::MIN+1,i64::MIN,-1,true,vec![i64::MIN+1,i64::MIN]),
            (i64::MAX,i64::MIN,i64::MIN,true,vec![i64::MAX,-1]),
            (i64::MIN,i64::MAX,i64::MAX,true,vec![i64::MIN,-1,i64::MAX-1]),
        ]{
            let bytes=range_encode(start,stop,step,inclusive).unwrap();
            assert_eq!(decode(&bytes),Some(expected.into_iter().map(Some).collect()));
        }
        assert_eq!(range_count(0,MAX_ELEMENTS as i64,1,false),Ok(MAX_ELEMENTS));
        assert!(range_count(0,MAX_ELEMENTS as i64,1,true).is_err());
        assert!(range_encode(i64::MIN,i64::MAX,1,false).is_err());
    }
    #[test]
    fn exhaustive_small_range_matches_reference(){
        for a in -8i64..=8{
            for b in -8i64..=8{
                for step in -5i64..=5{
                    for inclusive in [false,true]{
                        let mut expected=Vec::new();
                        let mut v=a;
                        while (step>0&&(v<b||inclusive&&v==b))||(step<0&&(v>b||inclusive&&v==b)){
                            expected.push(Some(v));v+=step;
                        }
                        assert_eq!(decode(&range_encode(a,b,step,inclusive).unwrap()),Some(expected));
                    }
                }
            }
        }
    }
}


pub(crate) fn sequence_construct_type(element:LogicalType,array:Option<u32>)->Option<LogicalType>{
    let list=lambda_output_domain(element)?;
    Some(match (list,array){
        (t,None)=>t,
        (_,Some(0))=>return None,
        (LogicalType::BigIntList,Some(n))=>LogicalType::BigIntArray(n),
        (LogicalType::UBigIntList,Some(n))=>LogicalType::UBigIntArray(n),
        (LogicalType::TextList,Some(n))=>LogicalType::TextArray(n),
        (LogicalType::BoolList,Some(n))=>LogicalType::BoolArray(n),
        (LogicalType::FloatList,Some(n))=>LogicalType::FloatArray(n),
        (LogicalType::DoubleList,Some(n))=>LogicalType::DoubleArray(n),
        (LogicalType::DecimalList(d),Some(n))=>LogicalType::DecimalArray(d,n),
        _=>return None,
    })
}

#[cfg(test)]
mod sequence_construct_tests{
    use super::*;
    #[test]
    fn constructor_domain_and_coordinate_roundtrip(){
        let d=DecimalType::new(38,2).unwrap();
        let mut dictionary=crate::text::Dictionary::default();
        for (t,b) in [
            (LogicalType::BigIntList,encode(&[Some(i64::MIN),None,Some(i64::MAX)])),
            (LogicalType::BoolList,bool_encode(&[Some(false),None,Some(true)])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['ü',NULL,'a']").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[1.25,NULL,-2.5]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[1.25,NULL,-2.5]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,NULL,0.01]").unwrap()),
        ]{
            let array=sequence_construct_type(sequence_element(t).unwrap(),Some(3)).unwrap();
            let columns=lambda_input(t,&b,&mut dictionary).unwrap();
            let output=lambda_output(array,&columns,3,&dictionary).unwrap();
            assert_eq!(output,b);
            assert!(valid_binary_for(array,&output));
            assert_eq!(list_domain(array),Some(t));
        }
        assert!(sequence_construct_type(LogicalType::BigInt,Some(0)).is_none());
    }
}


// Sorting is a permutation of canonical keys, not a conversion to
// floating coordinates. Ties in grading preserve the original index.
pub(crate) fn sequence_order(t:LogicalType,b:&[u8],descending:bool,null_first:bool,grade:bool)->Result<Vec<u8>,String>{
    use std::cmp::Ordering;
    let keys=sequence_keys(t,b)?;
    let mut order=(0..keys.len()).collect::<Vec<_>>();
    order.sort_unstable_by(|&a,&b|{
        let cmp=match(keys[a],keys[b]){
            (None,None)=>Ordering::Equal,
            (None,Some(_))=>if null_first{Ordering::Less}else{Ordering::Greater},
            (Some(_),None)=>if null_first{Ordering::Greater}else{Ordering::Less},
            (Some(x),Some(y))=>if descending{y.cmp(x)}else{x.cmp(y)},
        };
        cmp.then_with(||a.cmp(&b))
    });
    if grade{
        return Ok(encode(&order.into_iter().map(|i|Some(i as i64+1)).collect::<Vec<_>>()));
    }
    gather_keys(t,order.into_iter().map(|i|keys[i]))
}

#[cfg(test)]
mod sequence_order_tests{
    use super::*;
    #[test]
    fn stable_grade_and_sort_all_domains(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,a,expected) in [
            (LogicalType::BigIntList,encode(&[Some(2),None,Some(1),Some(2)]),encode(&[Some(1),Some(2),Some(2),None])),
            (LogicalType::BoolList,bool_encode(&[Some(true),None,Some(false),Some(true)]),bool_encode(&[Some(false),Some(true),Some(true),None])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['ü',NULL,'a','ü']").unwrap(),text_encode_for(LogicalType::TextList,"['a','ü','ü',NULL]").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[2.5,NULL,-1.25,2.5]").unwrap(),float_encode_for(LogicalType::FloatList,"[-1.25,2.5,2.5,NULL]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[2.5,NULL,-1.25,2.5]").unwrap(),float_encode_for(LogicalType::DoubleList,"[-1.25,2.5,2.5,NULL]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,NULL,0.01,999999999999999999999999999999999999.99]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[0.01,999999999999999999999999999999999999.99,999999999999999999999999999999999999.99,NULL]").unwrap()),
        ]{
            assert_eq!(sequence_order(t,&a,false,false,false),Ok(expected));
            for (descending,null_first,positions) in [
                (false,false,vec![3,1,4,2]),(false,true,vec![2,3,1,4]),
                (true,false,vec![1,4,3,2]),(true,true,vec![2,1,4,3]),
            ]{
                let grade=sequence_order(t,&a,descending,null_first,true).unwrap();
                assert_eq!(decode(&grade),Some(positions.into_iter().map(Some).collect()));
                assert_eq!(sequence_order(t,&a,descending,null_first,false),sequence_select(t,&a,&grade));
            }
        }
    }
    #[test]
    fn grading_empty_and_duplicate_nulls(){
        let t=LogicalType::BigIntList;
        assert_eq!(sequence_order(t,&[],false,false,true),Ok(vec![]));
        let b=encode(&[None,Some(1),None,Some(1)]);
        assert_eq!(decode(&sequence_order(t,&b,true,true,true).unwrap()),Some(vec![Some(1),Some(3),Some(2),Some(4)]));
    }
}


// The negative-step interval is clamped after swapping the endpoints,
// just as the corresponding ascending interval would be. i128 also
// admits the absolute magnitude of i64::MIN without overflow.
pub(crate) fn sequence_slice_step(t:LogicalType,bytes:Option<&[u8]>,begin:Option<i64>,end:Option<i64>,step:Option<i64>)->Result<Option<Vec<u8>>,String>{
    let (Some(b),Some(begin),Some(end),Some(step))=(bytes,begin,end,step)else{return Ok(None);};
    if step==0{return Err("slice step cannot be zero".into());}
    if step==1{return sequence_slice(t,Some(b),Some(begin),Some(end));}
    let keys=sequence_keys(t,b)?;
    let bounds=if step<0{slice_bounds(keys.len(),end,begin)}else{slice_bounds(keys.len(),begin,end)};
    let stride=i128::from(step).abs();
    let count=if bounds.is_empty(){0}else{(bounds.len() as i128-1)/stride+1};
    let first=if step<0{bounds.end as i128-1}else{bounds.start as i128};
    let picked=(0..count).map(|i|keys[(first+i*i128::from(step)) as usize]);
    gather_keys(t,picked).map(Some)
}
pub(crate) fn sequence_count(t:LogicalType,b:&[u8],unique:bool)->Result<usize,String>{
    let keys=sequence_keys(t,b)?;
    if unique{
        // Hash borrowed canonical cells, not materialized scalar values.
        Ok(keys.into_iter().flatten().collect::<std::collections::HashSet<_>>().len())
    }else{Ok(keys.into_iter().flatten().count())}
}

#[cfg(test)]
mod sequence_stride_count_tests{
    use super::*;
    #[test]
    fn step_slice_exact_and_unique_counts(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,b,expected) in [
            (LogicalType::BigIntList,encode(&[Some(1),None,Some(3),Some(1),Some(3)]),encode(&[Some(3),Some(3),Some(1)])),
            (LogicalType::BoolList,bool_encode(&[Some(false),None,Some(true),Some(false),Some(true)]),bool_encode(&[Some(true),Some(true),Some(false)])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['a',NULL,'ü','a','ü']").unwrap(),text_encode_for(LogicalType::TextList,"['ü','ü','a']").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[1,NULL,3,1,3]").unwrap(),float_encode_for(LogicalType::FloatList,"[3,3,1]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[1,NULL,3,1,3]").unwrap(),float_encode_for(LogicalType::DoubleList,"[3,3,1]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[0.01,NULL,999999999999999999999999999999999999.99,0.01,999999999999999999999999999999999999.99]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,999999999999999999999999999999999999.99,0.01]").unwrap()),
        ]{
            assert_eq!(sequence_slice_step(t,Some(&b),Some(-1),Some(1),Some(-2)),Ok(Some(expected)));
            assert_eq!(sequence_slice_step(t,Some(&b),Some(1),Some(5),Some(2)),sequence_select(t,&b,&encode(&[Some(1),Some(3),Some(5)])).map(Some));
            assert_eq!(sequence_slice_step(t,Some(&b),Some(5),Some(1),Some(i64::MIN)),sequence_select(t,&b,&encode(&[Some(5)])).map(Some));
            assert_eq!(sequence_slice_step(t,Some(&b),Some(1),Some(5),None),Ok(None));
            assert!(sequence_slice_step(t,Some(&b),Some(1),Some(5),Some(0)).is_err());
            assert_eq!(sequence_count(t,&b,true),Ok(2));
            assert_eq!(sequence_count(t,&b,false),Ok(4));
        }
    }
}


impl Function{
    pub(crate) fn is_statistic(self)->bool{
        matches!(self,Self::Product|Self::Median|Self::Mad|Self::Skewness|Self::Kurtosis|Self::KurtosisPop|Self::VarPop|Self::VarSamp|Self::StddevPop|Self::StddevSamp|Self::Sem|Self::FSum|Self::FAvg)
    }
}
// Exact signed midpoint, including coefficients whose sum would overflow.
fn decimal_midpoint(a:i128,b:i128)->i128{
    match a.checked_add(b){
        Some(sum)=>sum/2,
        None=>a/2+b/2+(a%2+b%2)/2,
    }
}
pub(crate) fn statistic_type(f:Function,t:LogicalType)->Option<LogicalType>{
    if !vector_numeric(t){return None;}
    if matches!(f,Function::Median|Function::Mad){
        if let Some(d)=t.decimal_element(){return Some(LogicalType::Decimal(d));}
        if t.float_element()==Some(LogicalType::Float){return Some(LogicalType::Float);}
    }
    Some(LogicalType::Double)
}
pub(crate) fn sequence_statistic(f:Function,t:LogicalType,bytes:&[u8])->Result<Output,String>{
    let result=statistic_type(f,t).ok_or("statistic requires a numeric sequence")?;
    let n=vector_len(t,bytes)?;
    let stride=fixed_stride(t).ok_or("invalid statistic input")?;
    if matches!(f,Function::FSum|Function::FAvg){
        return compensated_sequence_sum(t,bytes,stride,f==Function::FAvg);
    }
    if f==Function::Mad{return sequence_mad(t,bytes);}
    if matches!(f,Function::Skewness|Function::Kurtosis|Function::KurtosisPop){
        return higher_moments(f,t,bytes,stride);
    }
    if f==Function::Median{
        let mut keys=sequence_keys(t,bytes)?.into_iter().flatten().collect::<Vec<_>>();
        let count=keys.len();
        if count==0{return Ok(if result.is_decimal(){Output::Wide(None)}else{Output::Scalar(None)});}
        // Selection needs only the middle order statistic, not a full sort.
        let (left,mid,_)=keys.select_nth_unstable(count/2);
        let hi=*mid;
        let lo=if count%2==0{*left.iter().max().ok_or("missing median predecessor")?}else{hi};
        if let Some(d)=t.decimal_element(){
            let coeff=|p:&[u8]|->Result<i128,String>{
                Ok(decimal_decode_element(d,p).flatten().ok_or("invalid DECIMAL median")?.coefficient())
            };
            return Ok(Output::Wide(Some(decimal_midpoint(coeff(lo)?,coeff(hi)?))));
        }
        let value=if t.is_bigint_sequence(){
            let int=|p:&[u8]|->Result<i128,String>{
                let raw=u64::from_be_bytes(p[1..].try_into().map_err(|_|"invalid BIGINT median")?);
                Ok(i128::from((raw^(1u64<<63))as i64))
            };
            crate::numeric::scaled_mean(int(lo)?+int(hi)?,2,0).ok_or("invalid integer median")?
        }else{
            let a=vector_value(t,lo)?;let b=vector_value(t,hi)?;
            if lo==hi{a}else if a.is_finite()&&b.is_finite(){
                // Avoid overflow in a+b or b-a.
                if (a+b).is_finite(){(a+b)*0.5}else{a*0.5+b*0.5}
            }else{(a+b)*0.5}
        };
        return Ok(Output::Scalar(Some(if result==LogicalType::Float{
            crate::numeric::float_key(value as f32)
        }else{crate::numeric::double_key(value)})));
    }
    // Same DOUBLE input contract as DuckDB product and variance. Welford
    // updates the central moment in a single pass with constant state.
    let mut count=0usize;
    let mut product=1.0f64;
    let mut mean=0.0f64;
    let mut m2=0.0f64;
    for p in bytes.chunks_exact(stride).take(n){
        if p[0]==1{
            if p[1..].iter().any(|&v|v!=0){return Err("invalid NULL cell".into());}
            continue;
        }
        let x=vector_value(t,p)?;
        count+=1;
        if f==Function::Product{product*=x;}
        else{
            let delta=x-mean;
            mean+=delta/count as f64;
            m2+=delta*(x-mean);
        }
    }
    if count==0{return Ok(Output::Scalar(None));}
    let sample=matches!(f,Function::VarSamp|Function::StddevSamp);
    if sample&&count<2{return Ok(Output::Scalar(None));}
    let value=match f{
        Function::Product=>product,
        Function::Sem=>(m2/count as f64).sqrt()/(count as f64).sqrt(),
        Function::VarPop|Function::VarSamp|Function::StddevPop|Function::StddevSamp=>{
            let variance=if count==1{0.0}else{m2/(count-usize::from(sample))as f64};
            if matches!(f,Function::StddevPop|Function::StddevSamp){variance.sqrt()}else{variance}
        }
        _=>return Err("invalid statistic".into()),
    };
    Ok(Output::Scalar(Some(crate::numeric::double_key(value))))
}
#[cfg(test)]
mod sequence_statistic_tests{
    use super::*;
    #[test]
    fn exact_median_and_streamed_statistics(){
        let t=LogicalType::BigIntList;
        let b=encode(&[Some(4),None,Some(1),Some(3),Some(2)]);
        let run=|f,b:&[u8]|match sequence_statistic(f,t,b).unwrap(){
            Output::Scalar(v)=>v.map(crate::numeric::double_from_key),_=>panic!("scalar result"),
        };
        assert_eq!(run(Function::Product,&b),Some(24.0));
        assert_eq!(run(Function::Median,&b),Some(2.5));
        assert_eq!(run(Function::VarPop,&b),Some(1.25));
        assert!((run(Function::VarSamp,&b).unwrap()-5.0/3.0).abs()<1e-14);
        assert!((run(Function::StddevPop,&b).unwrap()-1.25f64.sqrt()).abs()<1e-14);
        assert_eq!(run(Function::VarSamp,&encode(&[Some(1),None])),None);
        assert_eq!(run(Function::VarPop,&encode(&[Some(1),None])),Some(0.0));
        assert_eq!(run(Function::Product,&[]),None);
        assert_eq!(run(Function::Median,&encode(&[Some(i64::MAX),Some(i64::MIN)])),Some(-0.5));
        let d=DecimalType::new(38,2).unwrap();
        let t=LogicalType::DecimalList(d);
        let max=10i128.pow(38)-1;
        for (a,b,expected) in [(max,max-2,max-1),(-max,-max+2,-max+1),(-2,1,0),(1,2,1)]{
            let bytes=decimal_encode(d,&[Some(Decimal::from_scaled(d,a).unwrap()),Some(Decimal::from_scaled(d,b).unwrap())]);
            assert!(matches!(sequence_statistic(Function::Median,t,&bytes),Ok(Output::Wide(Some(v))) if v==expected));
        }
    }
    #[test]
    fn variance_and_median_reference_small_vectors(){
        for n in 2..=12{
            let values=(0..n).map(|i|Some((i*7%11)as i64-5)).collect::<Vec<_>>();
            let bytes=encode(&values);
            let mut sorted=values.iter().flatten().copied().collect::<Vec<_>>();sorted.sort();
            let mean=sorted.iter().sum::<i64>()as f64/n as f64;
            let var=sorted.iter().map(|&x|(x as f64-mean).powi(2)).sum::<f64>()/n as f64;
            let med=(sorted[(n-1)/2]+sorted[n/2])as f64/2.0;
            assert!(matches!(sequence_statistic(Function::Median,LogicalType::BigIntList,&bytes),Ok(Output::Scalar(Some(k))) if crate::numeric::double_from_key(k)==med));
            assert!(matches!(sequence_statistic(Function::VarPop,LogicalType::BigIntList,&bytes),Ok(Output::Scalar(Some(k))) if (crate::numeric::double_from_key(k)-var).abs()<1e-12));
        }
    }
}


// Shared frequency table: borrowed canonical keys, no scalar copies,
// stable iteration order for reproducible entropy accumulation.
fn sequence_frequencies<'a>(t:LogicalType,b:&'a[u8])->Result<(usize,std::collections::BTreeMap<&'a[u8],(usize,usize)>),String>{
    let keys=sequence_keys(t,b)?;
    let mut frequencies=std::collections::BTreeMap::<&[u8],(usize,usize)>::new();
    let mut count=0usize;
    for (i,key) in keys.into_iter().enumerate(){
        if let Some(key)=key{
            let state=frequencies.entry(key).or_insert((0,i));
            state.0+=1;count+=1;
        }
    }
    Ok((count,frequencies))
}
pub(crate) fn sequence_mode(t:LogicalType,b:&[u8])->Result<Option<Vec<u8>>,String>{
    let (_,frequencies)=sequence_frequencies(t,b)?;
    let mut best:Option<(&[u8],usize,usize)>=None;
    for (key,(count,first)) in frequencies{
        if best.is_none_or(|(_,n,i)|count>n||(count==n&&first<i)){
            best=Some((key,count,first));
        }
    }
    best.map(|(key,_,_)|gather_keys(t,std::iter::once(Some(key)))).transpose()
}
pub(crate) fn sequence_entropy(t:LogicalType,b:&[u8])->Result<f64,String>{
    let (n,frequencies)=sequence_frequencies(t,b)?;
    if n==0||frequencies.len()==1{return Ok(0.0);}
    // Each term is nonnegative. Compensated summation limits error
    // without converting or approximating the distinct element keys.
    let mut sum=0.0f64;let mut error=0.0f64;
    for (count,_) in frequencies.into_values(){
        let p=count as f64/n as f64;
        let y= -p*p.log2()-error;
        let next=sum+y;
        error=(next-sum)-y;
        sum=next;
    }
    Ok(sum)
}

#[cfg(test)]
mod sequence_frequency_tests{
    use super::*;
    #[test]
    fn exact_mode_and_entropy_across_domains(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,b,first) in [
            (LogicalType::BigIntList,encode(&[Some(9),Some(1),None,Some(1),Some(9)]),encode(&[Some(9)])),
            (LogicalType::BoolList,bool_encode(&[Some(true),Some(false),None,Some(false),Some(true)]),bool_encode(&[Some(true)])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['ü','a',NULL,'a','ü']").unwrap(),text_encode_for(LogicalType::TextList,"['ü']").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[9,1,NULL,1,9]").unwrap(),float_encode_for(LogicalType::FloatList,"[9]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[9,1,NULL,1,9]").unwrap(),float_encode_for(LogicalType::DoubleList,"[9]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,0.01,NULL,0.01,999999999999999999999999999999999999.99]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99]").unwrap()),
        ]{
            assert_eq!(sequence_mode(t,&b),Ok(Some(first)));
            assert_eq!(sequence_entropy(t,&b),Ok(1.0));
            let empty=gather_keys(t,std::iter::empty::<Option<&[u8]>>()).unwrap();
            let nulls=gather_keys(t,[None,None]).unwrap();
            for bytes in [&empty,&nulls]{
                assert_eq!(sequence_mode(t,bytes),Ok(None));
                assert_eq!(sequence_entropy(t,bytes),Ok(0.0));
            }
        }
    }
    #[test]
    fn frequency_ties_and_reference_entropy(){
        let t=LogicalType::BigIntList;
        for mask in 0u32..256{
            let mut list=Vec::new();
            for i in 0..4{list.push(match (mask>>(i*2))&3{0=>None,1=>Some(5),2=>Some(-1),_=>Some(2)});}
            let b=encode(&list);
            let mut distinct=Vec::<(i64,usize)>::new();
            for &v in list.iter().flatten(){
                if let Some((_,n))=distinct.iter_mut().find(|(x,_)|*x==v){*n+=1;}
                else{distinct.push((v,1));}
            }
            let expected=distinct.iter().fold(None,|best:Option<(i64,usize)>,&(v,n)|if best.is_none_or(|(_,m)|n>m){Some((v,n))}else{best});
            assert_eq!(sequence_mode(t,&b),Ok(expected.map(|(v,_)|encode(&[Some(v)]))));
            let n=distinct.iter().map(|(_,n)|*n).sum::<usize>();
            let h=distinct.iter().map(|(_,k)|{let p=*k as f64/n as f64;-p*p.log2()}).sum::<f64>();
            assert!((sequence_entropy(t,&b).unwrap()-h).abs()<1e-14);
        }
    }
}


// Online central moments. Update high-order moments before lower ones;
// every recurrence uses the previous M2 and M3.
fn higher_moments(f:Function,t:LogicalType,b:&[u8],stride:usize)->Result<Output,String>{
    let mut count=0usize;
    let (mut mean,mut m2,mut m3,mut m4)=(0.0f64,0.0f64,0.0f64,0.0f64);
    for p in b.chunks_exact(stride){
        if p[0]==1{
            if p[1..].iter().any(|&v|v!=0){return Err("invalid NULL cell".into());}
            continue;
        }
        let x=vector_value(t,p)?;
        let old=count as f64;
        count+=1;
        if count==1{mean=x;continue;}
        let n=count as f64;
        let delta=x-mean;
        let dn=delta/n;
        let dn2=dn*dn;
        let term=delta*dn*old;
        mean+=dn;
        if f!=Function::Skewness{
            m4+=term*dn2*(n*n-3.0*n+3.0)+6.0*dn2*m2-4.0*dn*m3;
        }
        m3+=term*dn*(n-2.0)-3.0*dn*m2;
        m2+=term;
    }
    let minimum=match f{Function::Skewness=>3,Function::Kurtosis=>4,Function::KurtosisPop=>2,_=>return Err("invalid moment".into())};
    if count<minimum{return Ok(Output::Scalar(None));}
    if !mean.is_finite()||!m2.is_finite()||!m3.is_finite()||
        (f!=Function::Skewness&&!m4.is_finite()){return Err("statistical moment out of range".into());}
    if m2<=0.0{return Ok(Output::Scalar(None));}
    let n=count as f64;
    let value=if f==Function::Skewness{
        let g1=n.sqrt()*(m3/m2)/m2.sqrt();
        (n*(n-1.0)).sqrt()/(n-2.0)*g1
    }else{
        let ratio=n*(m4/m2)/m2;
        if f==Function::KurtosisPop{ratio-3.0}
        else{(n-1.0)*((n+1.0)*ratio-3.0*(n-1.0))/((n-2.0)*(n-3.0))}
    };
    if !value.is_finite(){return Err("statistical moment out of range".into());}
    Ok(Output::Scalar(Some(crate::numeric::double_key(value))))
}
fn middle_pair<T:Copy+Ord>(v:&mut [T])->Option<(T,T)>{
    let n=v.len();if n==0{return None;}
    let (left,mid,_)=v.select_nth_unstable(n/2);
    let hi=*mid;
    Some((if n%2==0{*left.iter().max()?}else{hi},hi))
}
fn sequence_mad(t:LogicalType,b:&[u8])->Result<Output,String>{
    let keys=sequence_keys(t,b)?;
    if let Some(d)=t.decimal_element(){
        let mut v=keys.into_iter().flatten().map(|p|{
            decimal_decode_element(d,p).flatten().map(|v|v.coefficient()).ok_or("invalid DECIMAL MAD")
        }).collect::<Result<Vec<_>,_>>()?;
        let Some((lo,hi))=middle_pair(&mut v)else{return Ok(Output::Wide(None));};
        let center=decimal_midpoint(lo,hi);
        // Opposite signs can differ by more than i128::MAX, but never
        // exceed u128. Preserve the full distance until selection.
        let mut deviations=v.into_iter().map(|x|x.abs_diff(center)).collect::<Vec<_>>();
        let (lo,hi)=middle_pair(&mut deviations).ok_or("missing MAD")?;
        let midpoint=lo+(hi-lo)/2;
        let coeff=i128::try_from(midpoint).map_err(|_|"DECIMAL MAD overflow")?;
        Decimal::from_scaled(d,coeff).map_err(|_|"DECIMAL MAD overflow")?;
        return Ok(Output::Wide(Some(coeff)));
    }
    if t.is_bigint_sequence(){
        let mut v=keys.into_iter().flatten().map(|p|{
            let raw=u64::from_be_bytes(p[1..].try_into().map_err(|_|"invalid BIGINT MAD")?);
            Ok::<_,&str>(i128::from((raw^(1u64<<63))as i64))
        }).collect::<Result<Vec<_>,_>>()?;
        let Some((lo,hi))=middle_pair(&mut v)else{return Ok(Output::Scalar(None));};
        // Twice the center and twice each deviation retain half-integer
        // medians even beyond the exact integer range of binary64.
        let center2=lo+hi;
        let mut deviations=v.into_iter().map(|x|(2*x-center2).abs()).collect::<Vec<_>>();
        let (lo,hi)=middle_pair(&mut deviations).ok_or("missing MAD")?;
        let value=crate::numeric::scaled_mean(lo+hi,4,0).ok_or("invalid integer MAD")?;
        return Ok(Output::Scalar(Some(crate::numeric::double_key(value))));
    }
    let element=t.float_element().ok_or("invalid MAD type")?;
    let center=match sequence_statistic(Function::Median,t,b)?{
        Output::Scalar(Some(k))=>if element==LogicalType::Float{f64::from(crate::numeric::float_from_key(k))}else{crate::numeric::double_from_key(k)},
        Output::Scalar(None)=>return Ok(Output::Scalar(None)),
        _=>return Err("invalid median result".into()),
    };
    let mut deviations=Vec::new();
    for p in keys.into_iter().flatten(){
        let x=vector_value(t,p)?;
        let distance=(x-center).abs();
        deviations.push(if element==LogicalType::Float{
            crate::numeric::float_key(distance as f32)
        }else{crate::numeric::double_key(distance)});
    }
    let (lo,hi)=middle_pair(&mut deviations).ok_or("missing MAD")?;
    let decode=|k|if element==LogicalType::Float{f64::from(crate::numeric::float_from_key(k))}else{crate::numeric::double_from_key(k)};
    let a=decode(lo);let b=decode(hi);
    let value=if lo==hi{a}else if (a+b).is_finite(){(a+b)*0.5}else{a*0.5+b*0.5};
    Ok(Output::Scalar(Some(if element==LogicalType::Float{crate::numeric::float_key(value as f32)}else{crate::numeric::double_key(value)})))
}

#[cfg(test)]
mod higher_statistic_tests{
    use super::*;
    #[test]
    fn moments_and_degenerate_inputs(){
        let t=LogicalType::BigIntList;
        let run=|f,b:&[u8]|match sequence_statistic(f,t,b).unwrap(){
            Output::Scalar(v)=>v.map(crate::numeric::double_from_key),_=>panic!("scalar result"),
        };
        let b=encode(&[Some(1),None,Some(2),Some(3),Some(4)]);
        assert!(run(Function::Skewness,&b).unwrap().abs()<1e-14);
        assert!((run(Function::Kurtosis,&b).unwrap()+1.2).abs()<1e-12);
        assert!((run(Function::KurtosisPop,&b).unwrap()+1.36).abs()<1e-12);
        assert_eq!(run(Function::Mad,&b),Some(1.0));
        let c=encode(&[Some(7);4]);
        for f in [Function::Skewness,Function::Kurtosis,Function::KurtosisPop]{
            assert_eq!(run(f,&c),None);assert_eq!(run(f,&[]),None);
        }
        assert_eq!(run(Function::Kurtosis,&encode(&[Some(1),Some(2),Some(3)])),None);
        assert_eq!(run(Function::Mad,&c),Some(0.0));
        assert_eq!(run(Function::Mad,&encode(&[Some(i64::MAX-1),Some(i64::MAX)])),Some(0.5));
    }
    #[test]
    fn wide_decimal_and_float_mad(){
        let d=DecimalType::new(38,2).unwrap();
        let max=10i128.pow(38)-1;
        let b=decimal_encode(d,&[Some(Decimal::from_scaled(d,-max).unwrap()),Some(Decimal::from_scaled(d,max).unwrap())]);
        assert!(matches!(sequence_statistic(Function::Mad,LogicalType::DecimalList(d),&b),Ok(Output::Wide(Some(v))) if v==max));
        let b=decimal_encode(d,&[Some(Decimal::from_scaled(d,-max).unwrap()),Some(Decimal::from_scaled(d,max-2).unwrap()),Some(Decimal::from_scaled(d,max).unwrap())]);
        assert!(matches!(sequence_statistic(Function::Mad,LogicalType::DecimalList(d),&b),Ok(Output::Wide(Some(2)))));
        let t=LogicalType::FloatList;
        let b=float_encode_for(t,"[1,2,3,4,NULL]").unwrap();
        assert!(matches!(sequence_statistic(Function::Mad,t,&b),Ok(Output::Scalar(Some(v))) if crate::numeric::float_from_key(v)==1.0));
    }
}


#[derive(Clone,Copy,Debug)]
pub(crate) struct QuantileProbability{
    pub(crate) fraction:f64,
    pub(crate) exact:Option<(u128,u128)>,
}
pub(crate) fn quantile_type(t:LogicalType,continuous:bool)->Option<LogicalType>{
    if continuous{statistic_type(Function::Median,t)}else{sequence_element(t)}
}
pub(crate) fn sequence_quantile(t:LogicalType,b:&[u8],q:QuantileProbability,continuous:bool)->Result<Output,String>{
    let result=quantile_type(t,continuous).ok_or("unsupported quantile type")?;
    if !q.fraction.is_finite()||q.fraction.abs()>1.0{return Err("quantile must be between -1 and 1".into());}
    let mut keys=sequence_keys(t,b)?.into_iter().flatten().collect::<Vec<_>>();
    let n=keys.len();
    if n==0{return Ok(if continuous{
        if result.is_decimal(){Output::Wide(None)}else{Output::Scalar(None)}
    }else{Output::List(None)});}
    let p=q.fraction.abs();
    let descending=q.fraction.is_sign_negative();
    let rank=|i:usize|if descending{n-1-i}else{i};
    if !continuous{
        let i=if let Some((num,den))=q.exact{
            crate::numeric::quantile_decimal_rank(n,num,den).ok_or("invalid exact quantile")?
        }else{((n as f64*p).ceil() as usize).saturating_sub(1).min(n-1)};
        let key=*keys.select_nth_unstable(rank(i)).1;
        return gather_keys(t,[Some(key)]).map(|b|Output::List(Some(b)));
    }
    let position=(n-1)as f64*p;
    let low=position.floor() as usize;
    let high=position.ceil() as usize;
    let fraction=position-low as f64;
    let (a,b)=if low==high{
        let key=*keys.select_nth_unstable(rank(low)).1;(key,key)
    }else{
        let x=rank(low);let y=rank(high);
        let (left,upper,_)=keys.select_nth_unstable(x.max(y));
        let upper=*upper;let lower=*left.iter().max().ok_or("invalid quantile rank")?;
        if descending{(upper,lower)}else{(lower,upper)}
    };
    interpolate_quantile(t,result,a,b,fraction)
}
fn interpolate_quantile(t:LogicalType,result:LogicalType,a:&[u8],b:&[u8],fraction:f64)->Result<Output,String>{
    if let Some(d)=t.decimal_element(){
        let coeff=|key:&[u8]|decimal_decode_element(d,key).flatten().map(|v|v.coefficient()).ok_or("invalid DECIMAL quantile");
        let v=crate::numeric::quantile_interpolate_coeff(coeff(a)?,coeff(b)?,fraction).ok_or("invalid decimal interpolation")?;
        return Ok(Output::Wide(Some(v)));
    }
    let x=vector_value(t,a)?;let y=vector_value(t,b)?;
    let v=if a==b||fraction==0.0{x}
        else if fraction==1.0{y}
        else if t.is_bigint_sequence()&&fraction==0.5{
            let int=|p:&[u8]|->Result<i128,String>{
                Ok(i128::from((u64::from_be_bytes(p[1..].try_into().map_err(|_|"invalid BIGINT quantile")?)^(1u64<<63))as i64))
            };
            crate::numeric::scaled_mean(int(a)?+int(b)?,2,0).ok_or("invalid integer quantile")?
        }else{x*(1.0-fraction)+y*fraction};
    Ok(Output::Scalar(Some(if result==LogicalType::Float{crate::numeric::float_key(v as f32)}else{crate::numeric::double_key(v)})))
}

#[cfg(test)]
mod sequence_quantile_tests{
    use super::*;
    #[test]
    fn quantile_order_statistics_and_continuous_types(){
        let q=|fraction|QuantileProbability{fraction,exact:None};
        let t=LogicalType::BigIntList;
        let b=encode(&[Some(40),Some(10),None,Some(30),Some(20)]);
        for (p,expected) in [(0.0,10),(0.25,10),(0.5,20),(0.75,30),(1.0,40),(-0.25,40),(-1.0,10)]{
            assert!(matches!(sequence_quantile(t,&b,q(p),false),Ok(Output::List(Some(v))) if decode(&v)==Some(vec![Some(expected)])));
        }
        assert!(matches!(sequence_quantile(t,&b,q(0.25),true),Ok(Output::Scalar(Some(k))) if crate::numeric::double_from_key(k)==17.5));
        assert!(matches!(sequence_quantile(t,&b,q(-0.25),true),Ok(Output::Scalar(Some(k))) if crate::numeric::double_from_key(k)==32.5));
        assert!(matches!(sequence_quantile(t,&[],q(0.5),false),Ok(Output::List(None))));
        assert!(sequence_quantile(t,&b,q(1.1),true).is_err());
        let d=DecimalType::new(38,2).unwrap();
        let m=10i128.pow(38)-1;
        let t=LogicalType::DecimalList(d);
        let b=decimal_encode(d,&[Some(Decimal::from_scaled(d,-m).unwrap()),Some(Decimal::from_scaled(d,m).unwrap())]);
        assert!(matches!(sequence_quantile(t,&b,q(0.5),true),Ok(Output::Wide(Some(0)))));
        let t=LogicalType::TextList;
        let b=text_encode_for(t,"['z','a',NULL,'b']").unwrap();
        assert!(matches!(sequence_quantile(t,&b,q(0.5),false),Ok(Output::List(Some(v))) if v==text_encode_for(t,"['b']").unwrap()));
        assert!(sequence_quantile(t,&b,q(0.5),true).is_err());
    }
}


// Native aggregate folds over the existing BOOLEAN and BIGINT codecs.
// Unlike scalar three-valued AND/OR, aggregate BOOL_AND/OR skip NULL.
pub(crate) fn bit_fold_type(f:Function,t:LogicalType)->Option<LogicalType>{
    match f{
        Function::BoolAnd|Function::BoolOr if t.is_bool_sequence()=>Some(LogicalType::Boolean),
        Function::BitAnd|Function::BitOr|Function::BitXor if t.is_bigint_sequence()=>Some(LogicalType::BigInt),
        _=>None,
    }
}
pub(crate) fn sequence_bit_fold(f:Function,t:LogicalType,b:&[u8])->Result<Option<i64>,String>{
    let ty=bit_fold_type(f,t).ok_or("unsupported bit aggregate input type")?;
    if ty==LogicalType::Boolean{
        // A two-bit symbol is 00=end, 01=false, 10=true, 11=NULL.
        // Consume and validate the terminator even after the aggregate
        // is logically determined. No decoded vector is allocated.
        if b.is_empty()||b.len()>MAX_ELEMENTS/4+1{return Err("invalid BOOLEAN LIST".into());}
        let (mut seen_false,mut seen_true,mut count)=(false,false,0usize);
        for (i,&byte) in b.iter().enumerate(){
            for j in 0..4{
                let shift=6-2*j;
                let symbol=(byte>>shift)&3;
                if symbol==0{
                    if i+1!=b.len()||byte&((1u8<<shift)-1)!=0||
                        t.array_length().is_some_and(|n|n as usize!=count){
                        return Err("invalid BOOLEAN LIST terminator or dimension".into());
                    }
                    return Ok((seen_false||seen_true).then_some(i64::from(
                        if f==Function::BoolAnd{!seen_false}else{seen_true}
                    )));
                }
                if count>=MAX_ELEMENTS{return Err("LIST element limit".into());}
                count+=1;
                match symbol{1=>seen_false=true,2=>seen_true=true,3=>{},_=>unreachable!()}
            }
        }
        return Err("missing BOOLEAN LIST terminator".into());
    }
    if b.len()%9!=0||b.len()/9>MAX_ELEMENTS||
        t.array_length().is_some_and(|n|n as usize!=b.len()/9){
        return Err("invalid BIGINT LIST length".into());
    }
    let mut acc=None::<i64>;
    for p in b.chunks_exact(9){
        match p[0]{
            1 if p[1..].iter().all(|&x|x==0)=>continue,
            0=>{},
            _=>return Err("invalid BIGINT LIST cell".into()),
        }
        // Undo the order-preserving sign-bit transform before combining
        // actual two's-complement integer bits.
        let v=(u64::from_be_bytes(p[1..].try_into().map_err(|_|"invalid BIGINT cell")?)^(1u64<<63))as i64;
        acc=Some(match (acc,f){
            (None,_)=>v,
            (Some(a),Function::BitAnd)=>a&v,
            (Some(a),Function::BitOr)=>a|v,
            (Some(a),Function::BitXor)=>a^v,
            _=>return Err("invalid bit aggregate".into()),
        });
    }
    Ok(acc)
}

#[cfg(test)]
mod sequence_bit_fold_tests{
    use super::*;
    #[test]
    fn exhaustive_boolean_folds(){
        let t=LogicalType::BoolList;
        for len in 0..=5u32{
            for mut code in 0..3u32.pow(len){
                let mut v=Vec::new();
                for _ in 0..len{
                    v.push(match code%3{0=>None,1=>Some(false),_=>Some(true)});
                    code/=3;
                }
                let b=bool_encode(&v);
                let present=v.iter().flatten().copied().collect::<Vec<_>>();
                let and=(!present.is_empty()).then_some(i64::from(present.iter().all(|&x|x)));
                let or=(!present.is_empty()).then_some(i64::from(present.iter().any(|&x|x)));
                assert_eq!(sequence_bit_fold(Function::BoolAnd,t,&b),Ok(and));
                assert_eq!(sequence_bit_fold(Function::BoolOr,t,&b),Ok(or));
            }
        }
        assert!(sequence_bit_fold(Function::BoolAnd,t,&[0x01]).is_err());
        assert!(sequence_bit_fold(Function::BoolOr,t,&[0xff]).is_err());
        assert!(sequence_bit_fold(Function::BoolOr,LogicalType::BoolArray(2),&bool_encode(&[Some(true)])).is_err());
    }
    #[test]
    fn exhaustive_signed_bit_folds(){
        let t=LogicalType::BigIntList;
        let alphabet=[None,Some(0),Some(-1),Some(i64::MIN),Some(i64::MAX),Some(9),Some(3)];
        for mut code in 0..7u32.pow(4){
            let mut v=Vec::new();
            for _ in 0..4{v.push(alphabet[(code%7)as usize]);code/=7;}
            let b=encode(&v);
            assert_eq!(sequence_bit_fold(Function::BitAnd,t,&b),Ok(v.iter().flatten().copied().reduce(|a,b|a&b)));
            assert_eq!(sequence_bit_fold(Function::BitOr,t,&b),Ok(v.iter().flatten().copied().reduce(|a,b|a|b)));
            assert_eq!(sequence_bit_fold(Function::BitXor,t,&b),Ok(v.iter().flatten().copied().reduce(|a,b|a^b)));
        }
        for f in [Function::BitAnd,Function::BitOr,Function::BitXor]{
            assert_eq!(sequence_bit_fold(f,t,&[]),Ok(None));
            assert!(sequence_bit_fold(f,t,&[2;9]).is_err());
            assert!(sequence_bit_fold(f,t,&[1;9]).is_err());
            assert!(sequence_bit_fold(f,LogicalType::BigIntArray(2),&encode(&[Some(1)])).is_err());
        }
    }
}


// Select only requested order statistics. Each recursion partitions
// disjoint subranges around the middle requested rank. The caller
// supplies sorted unique ranks; selected keys borrow the input bytes.
fn multi_select<'a>(keys:&mut [&'a[u8]],base:usize,ranks:&[usize],out:&mut [&'a[u8]]){
    if ranks.is_empty(){return;}
    let m=ranks.len()/2;
    let pivot=ranks[m]-base;
    let (left,selected,right)=keys.select_nth_unstable(pivot);
    out[m]=*selected;
    let (before,tail)=out.split_at_mut(m);
    multi_select(left,base,&ranks[..m],before);
    multi_select(right,ranks[m]+1,&ranks[m+1..],&mut tail[1..]);
}
pub(crate) fn quantile_many_direction(qs:&[QuantileProbability])->Result<bool,String>{
    if qs.len()>MAX_ELEMENTS{return Err("quantile parameter list limit".into());}
    let mut positive=false;let mut negative=false;
    for q in qs{
        if !q.fraction.is_finite()||q.fraction.abs()>1.0||
            q.exact.is_some_and(|(num,den)|den==0||num>den){
            return Err("invalid quantile probability".into());
        }
        positive|=q.fraction>0.0;
        negative|=q.fraction.is_sign_negative();
    }
    if positive&&negative{return Err("quantile parameters must have consistent signs".into());}
    Ok(negative)
}
pub(crate) fn sequence_quantiles(t:LogicalType,b:&[u8],qs:&[QuantileProbability],continuous:bool)->Result<Option<Vec<u8>>,String>{
    let result=quantile_type(t,continuous).ok_or("unsupported quantile type")?;
    let domain=sequence_construct_type(result,None).ok_or("unsupported quantile result")?;
    let descending=quantile_many_direction(qs)?;
    let mut keys=sequence_keys(t,b)?.into_iter().flatten().collect::<Vec<_>>();
    let n=keys.len();
    if n==0{return Ok(None);}
    let rank=|i:usize|if descending{n-1-i}else{i};
    let mut requests=Vec::with_capacity(qs.len());
    let mut ranks=Vec::with_capacity(qs.len()*2);
    for q in qs{
        let p=q.fraction.abs();
        let (lo,hi,fraction)=if continuous{
            let position=(n-1)as f64*p;
            let low=position.floor() as usize;
            (rank(low),rank(position.ceil() as usize),position-low as f64)
        }else{
            let i=if let Some((num,den))=q.exact{
                crate::numeric::quantile_decimal_rank(n,num,den).ok_or("invalid exact quantile")?
            }else{((n as f64*p).ceil() as usize).saturating_sub(1).min(n-1)};
            (rank(i),rank(i),0.0)
        };
        requests.push((lo,hi,fraction));
        ranks.push(lo);ranks.push(hi);
    }
    ranks.sort_unstable();ranks.dedup();
    let mut selected=vec![&[][..];ranks.len()];
    multi_select(&mut keys,0,&ranks,&mut selected);
    let at=|r:usize|selected[ranks.binary_search(&r).expect("planned quantile rank")];
    if !continuous{
        return gather_keys(domain,requests.into_iter().map(|(r,_,_)|Some(at(r)))).map(Some);
    }
    if let LogicalType::Decimal(d)=result{
        let mut values=Vec::with_capacity(requests.len());
        for (lo,hi,fraction) in requests{
            let Output::Wide(Some(v))=interpolate_quantile(t,result,at(lo),at(hi),fraction)?else{return Err("invalid DECIMAL quantile".into());};
            values.push(Some(Decimal::from_scaled(d,v).map_err(|_|"DECIMAL quantile overflow")?));
        }
        return Ok(Some(decimal_encode(d,&values)));
    }
    let mut values=Vec::with_capacity(requests.len());
    for (lo,hi,fraction) in requests{
        let Output::Scalar(Some(v))=interpolate_quantile(t,result,at(lo),at(hi),fraction)?else{return Err("invalid numeric quantile".into());};
        values.push(Some(v));
    }
    Ok(Some(float_encode(result,&values)))
}

#[cfg(test)]
mod sequence_multi_quantile_tests{
    use super::*;
    fn q(fraction:f64)->QuantileProbability{QuantileProbability{fraction,exact:None}}
    #[test]
    fn shared_ranks_preserve_parameter_order_and_duplicates(){
        let t=LogicalType::BigIntList;
        let b=encode(&[Some(40),Some(10),None,Some(30),Some(20)]);
        let qs=[q(0.75),q(0.0),q(0.25),q(1.0),q(0.25)];
        assert_eq!(sequence_quantiles(t,&b,&qs,false),Ok(Some(encode(&[Some(30),Some(10),Some(10),Some(40),Some(10)]))));
        let expected=float_encode_for(LogicalType::DoubleList,"[32.5,10,17.5,40,17.5]").unwrap();
        assert_eq!(sequence_quantiles(t,&b,&qs,true),Ok(Some(expected)));
        assert_eq!(sequence_quantiles(t,&b,&[q(-0.25),q(0.0),q(-1.0)],false),Ok(Some(encode(&[Some(40),Some(40),Some(10)]))));
        assert_eq!(sequence_quantiles(t,&b,&[],false),Ok(Some(vec![])));
        assert_eq!(sequence_quantiles(t,&[],&qs,true),Ok(None));
        assert!(sequence_quantiles(t,&b,&[q(-0.5),q(0.5)],true).is_err());
        assert!(sequence_quantiles(t,&b,&[q(f64::NAN)],false).is_err());
    }
    #[test]
    fn shared_selection_matches_sorted_reference(){
        for n in 1..=64usize{
            let v=(0..n).map(|i|Some((i*37%23)as i64-11)).collect::<Vec<_>>();
            let b=encode(&v);
            let mut sorted=v.clone();sorted.sort_unstable();
            let qs=(0..=16).rev().map(|i|q(i as f64/16.0)).collect::<Vec<_>>();
            let expected=qs.iter().map(|q|sorted[((n as f64*q.fraction).ceil()as usize).saturating_sub(1)]).collect::<Vec<_>>();
            assert_eq!(sequence_quantiles(LogicalType::BigIntList,&b,&qs,false),Ok(Some(encode(&expected))));
            let expected=qs.iter().map(|q|match sequence_quantile(LogicalType::BigIntList,&b,*q,true).unwrap(){
                Output::Scalar(v)=>v,_=>panic!("scalar quantile")
            }).collect::<Vec<_>>();
            assert_eq!(sequence_quantiles(LogicalType::BigIntList,&b,&qs,true),Ok(Some(float_encode(LogicalType::Double,&expected))));
        }
    }
    #[test]
    fn decimal_and_ordinal_multi_quantiles(){
        let d=DecimalType::new(38,2).unwrap();
        let t=LogicalType::DecimalList(d);
        let b=decimal_encode_for(t,"[-999999999999999999999999999999999999.99,999999999999999999999999999999999999.99]").unwrap();
        let expected=decimal_encode_for(t,"[0.00,-999999999999999999999999999999999999.99,999999999999999999999999999999999999.99]").unwrap();
        assert_eq!(sequence_quantiles(t,&b,&[q(0.5),q(0.0),q(1.0)],true),Ok(Some(expected)));
        let t=LogicalType::TextList;
        let b=text_encode_for(t,"['z',NULL,'a','b']").unwrap();
        assert_eq!(sequence_quantiles(t,&b,&[q(1.0),q(0.0),q(0.5)],false),Ok(Some(text_encode_for(t,"['z','a','b']").unwrap())));
        let t=LogicalType::BoolList;
        let b=bool_encode(&[Some(true),None,Some(false)]);
        assert_eq!(sequence_quantiles(t,&b,&[q(1.0),q(0.0)],false),Ok(Some(bool_encode(&[Some(true),Some(false)]))));
    }
}


// Positional aggregates retain NULL, unlike min/max/mode. Validate the
// input dimension, then preserve the selected native cell unchanged.
pub(crate) fn sequence_endpoint(t:LogicalType,b:&[u8],last:bool)->Result<Option<Vec<u8>>,String>{
    let keys=sequence_keys(t,b)?;
    if t.array_length().is_some_and(|n|n as usize!=keys.len()){
        return Err("invalid sequence dimension".into());
    }
    let key=if last{keys.last()}else{keys.first()};
    match key.copied().flatten(){
        None=>Ok(None),
        Some(key)=>gather_keys(t,[Some(key)]).map(Some),
    }
}

// Bounded join with the empty-string/NULL distinction kept explicitly.
// Accept borrowed text or freshly formatted scalar values.
pub(crate) fn append_aggregate_text(out:&mut String,seen:&mut bool,separator:&str,value:&str)->Result<(),String>{
    let extra=value.len().checked_add(if *seen{separator.len()}else{0}).ok_or("string aggregate size overflow")?;
    if extra>crate::text::MAX_BYTES.saturating_sub(out.len()){
        return Err("string aggregate byte limit".into());
    }
    if *seen{out.push_str(separator);}
    out.push_str(value);
    *seen=true;
    Ok(())
}
pub(crate) fn sequence_string_agg(t:LogicalType,b:&[u8],separator:&str)->Result<Option<String>,String>{
    if !t.is_text_sequence(){return Err("VARCHAR sequence required".into());}
    let keys=sequence_keys(t,b)?;
    if t.array_length().is_some_and(|n|n as usize!=keys.len()){
        return Err("invalid sequence dimension".into());
    }
    let mut out=String::new();let mut seen=false;
    for key in keys.into_iter().flatten(){
        // A canonical text cell is marker, escaped UTF-8, terminator.
        let body=&key[1..key.len()-2];
        if !body.contains(&0){
            let text=std::str::from_utf8(body).map_err(|_|"invalid UTF-8")?;
            append_aggregate_text(&mut out,&mut seen,separator,text)?;
        }else{
            let mut decoded=Vec::with_capacity(body.len());let mut i=0;
            while i<body.len(){
                let c=body[i];decoded.push(c);i+=if c==0{2}else{1};
            }
            let text=std::str::from_utf8(&decoded).map_err(|_|"invalid UTF-8")?;
            append_aggregate_text(&mut out,&mut seen,separator,text)?;
        }
    }
    Ok(seen.then_some(out))
}

#[cfg(test)]
mod endpoint_and_string_aggregate_tests{
    use super::*;
    #[test]
    fn exact_endpoints_and_null_positions(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,b,first,last) in [
            (LogicalType::BigIntList,encode(&[Some(i64::MIN),None,Some(i64::MAX)]),encode(&[Some(i64::MIN)]),encode(&[Some(i64::MAX)])),
            (LogicalType::BoolList,bool_encode(&[Some(false),None,Some(true)]),bool_encode(&[Some(false)]),bool_encode(&[Some(true)])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['',NULL,'ü']").unwrap(),text_encode_for(LogicalType::TextList,"['']").unwrap(),text_encode_for(LogicalType::TextList,"['ü']").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[1,NULL,2]").unwrap(),float_encode_for(LogicalType::FloatList,"[1]").unwrap(),float_encode_for(LogicalType::FloatList,"[2]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[1,NULL,2]").unwrap(),float_encode_for(LogicalType::DoubleList,"[1]").unwrap(),float_encode_for(LogicalType::DoubleList,"[2]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[0.01,NULL,999999999999999999999999999999999999.99]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[0.01]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99]").unwrap()),
        ]{
            assert_eq!(sequence_endpoint(t,&b,false),Ok(Some(first.clone())));
            assert_eq!(sequence_endpoint(t,&b,true),Ok(Some(last.clone())));
            let first_key=sequence_keys(t,&first).unwrap()[0];
            let last_key=sequence_keys(t,&last).unwrap()[0];
            let b=gather_keys(t,[None,first_key,last_key,None]).unwrap();
            assert_eq!(sequence_endpoint(t,&b,false),Ok(None));
            assert_eq!(sequence_endpoint(t,&b,true),Ok(None));
            let empty=gather_keys(t,std::iter::empty::<Option<&[u8]>>()).unwrap();
            assert_eq!(sequence_endpoint(t,&empty,false),Ok(None));
        }
    }
    #[test]
    fn string_aggregate_preserves_empty_and_embedded_nul(){
        let t=LogicalType::TextList;
        let b=text_encode(&[Some("".into()),None,Some("a\0b".into()),Some("ü".into())]).unwrap();
        assert_eq!(sequence_string_agg(t,&b,"|"),Ok(Some("|a\0b|ü".into())));
        assert_eq!(sequence_string_agg(t,&b,""),Ok(Some("a\0bü".into())));
        assert_eq!(sequence_string_agg(t,&[1,1],","),Ok(None));
        assert_eq!(sequence_string_agg(t,&[],","),Ok(None));
        assert_eq!(sequence_string_agg(t,&text_encode_for(t,"['']").unwrap(),","),Ok(Some(String::new())));
        let mut out="x".repeat(crate::text::MAX_BYTES);
        let mut seen=true;
        assert!(append_aggregate_text(&mut out,&mut seen,",","").is_err());
    }
    #[test]
    fn standard_error_matches_population_reference(){
        let t=LogicalType::BigIntList;
        let run=|v:&[Option<i64>]|match sequence_statistic(Function::Sem,t,&encode(v)).unwrap(){
            Output::Scalar(v)=>v.map(crate::numeric::double_from_key),_=>panic!("scalar SEM")
        };
        assert_eq!(run(&[]),None);
        assert_eq!(run(&[None]),None);
        assert_eq!(run(&[Some(1)]),Some(0.0));
        assert!((run(&[Some(1),None,Some(2),Some(2),Some(2),Some(2)]).unwrap()-0.17888543819998318).abs()<1e-14);
    }
}


// Keep ordinary SUM and AVG independent of compensated aggregates.
// TwoSum recovers the rounding residual of each binary64 addition;
// a non-finite final sum is returned directly, as in DuckDB.
fn compensated_sequence_sum(t:LogicalType,b:&[u8],stride:usize,average:bool)->Result<Output,String>{
    let mut sum=0.0f64;
    let mut error=0.0f64;
    let mut count=0usize;
    for cell in b.chunks_exact(stride){
        if cell[0]==1{
            if cell[1..].iter().any(|&v|v!=0){return Err("invalid NULL cell".into());}
            continue;
        }
        let x=vector_value(t,cell)?;
        let next=sum+x;
        let part=next-sum;
        let residual=(sum-(next-part))+(x-part);
        error-=residual;
        sum=next;
        count+=1;
    }
    if count==0{return Ok(Output::Scalar(None));}
    let total=if sum.is_finite(){sum-error}else{sum};
    let value=if average{total/count as f64}else{total};
    Ok(Output::Scalar(Some(crate::numeric::double_key(value))))
}
pub(crate) fn sequence_any_value(t:LogicalType,b:&[u8])->Result<Option<Vec<u8>>,String>{
    let keys=sequence_keys(t,b)?;
    if t.array_length().is_some_and(|n|n as usize!=keys.len()){
        return Err("invalid sequence dimension".into());
    }
    keys.into_iter().flatten().next().map(|key|gather_keys(t,[Some(key)])).transpose()
}
#[cfg(test)]
mod compensated_and_any_value_tests{
    use super::*;
    #[test]
    fn compensation_retains_small_terms_and_nulls(){
        let t=LogicalType::DoubleList;
        let run=|f,b:&[u8]|match sequence_statistic(f,t,b).unwrap(){
            Output::Scalar(v)=>v.map(crate::numeric::double_from_key),_=>panic!("scalar")
        };
        let b=float_encode_for(t,"[10000000000000000,1,NULL,-10000000000000000]").unwrap();
        assert_eq!(run(Function::FSum,&b),Some(1.0));
        assert_eq!(run(Function::FAvg,&b),Some(1.0/3.0));
        assert_eq!(run(Function::FSum,&[]),None);
        assert_eq!(run(Function::FAvg,&float_encode_for(t,"[NULL,NULL]").unwrap()),None);
        let b=float_encode(LogicalType::Double,&[Some(crate::numeric::double_key(f64::MAX)),Some(crate::numeric::double_key(f64::MAX))]);
        assert_eq!(run(Function::FSum,&b),Some(f64::INFINITY));
        let b=encode(&[Some(1),None,Some(3)]);
        assert!(matches!(sequence_statistic(Function::FAvg,LogicalType::BigIntList,&b),Ok(Output::Scalar(Some(k))) if crate::numeric::double_from_key(k)==2.0));
    }
    #[test]
    fn any_value_preserves_original_coordinates(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,b,expected) in [
            (LogicalType::BigIntList,encode(&[None,Some(i64::MIN),Some(1)]),encode(&[Some(i64::MIN)])),
            (LogicalType::BoolList,bool_encode(&[None,Some(false),Some(true)]),bool_encode(&[Some(false)])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"[NULL,'','ü']").unwrap(),text_encode_for(LogicalType::TextList,"['']").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[NULL,1.25,2]").unwrap(),float_encode_for(LogicalType::FloatList,"[1.25]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[NULL,1.25,2]").unwrap(),float_encode_for(LogicalType::DoubleList,"[1.25]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[NULL,999999999999999999999999999999999999.99,0.01]").unwrap(),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99]").unwrap()),
        ]{
            assert_eq!(sequence_any_value(t,&b),Ok(Some(expected)));
            assert_eq!(sequence_any_value(t,&gather_keys(t,[None,None]).unwrap()),Ok(None));
            assert_eq!(sequence_any_value(t,&gather_keys(t,std::iter::empty::<Option<&[u8]>>()).unwrap()),Ok(None));
        }
    }
}


// Native deterministic hash of a canonical cell. The byte hash is
// independent of row position, dictionary ID and process hash seeds.
fn cardinality_hash(bytes:&[u8])->u64{
    let mut h=0xcbf29ce484222325u64;
    for &b in bytes{h=(h^u64::from(b)).wrapping_mul(0x100000001b3);}
    h=(h^(h>>30)).wrapping_mul(0xbf58476d1ce4e5b9);
    h=(h^(h>>27)).wrapping_mul(0x94d049bb133111eb);
    h^(h>>31)
}
#[derive(Clone,Debug)]
struct CardinalitySketch{registers:[u8;64]}
impl CardinalitySketch{
    fn new()->Self{Self{registers:[0;64]}}
    fn insert(&mut self,hash:u64){
        let index=(hash&63)as usize;
        let rank=((hash>>6)|(1u64<<58)).trailing_zeros()as u8+1;
        self.registers[index]=self.registers[index].max(rank);
    }
    #[cfg(test)]
    fn merge(&mut self,other:&Self){
        for (a,b) in self.registers.iter_mut().zip(other.registers){*a=(*a).max(b);}
    }
    // Ertl's corrected HLL estimator. Use register histograms rather
    // than counting individual distinct values. An empty sketch is zero.
    fn estimate(&self)->u64{
        let mut counts=[0u32;60];
        for &r in &self.registers{counts[r as usize]+=1;}
        if counts[0]==64{return 0;}
        let m=64.0;
        let mut z=m*hll_tau(1.0-f64::from(counts[59])/m);
        for k in (1..=58).rev(){z=(z+f64::from(counts[k]))*0.5;}
        z+=m*hll_sigma(f64::from(counts[0])/m);
        (m*m/(2.0*std::f64::consts::LN_2*z)).round() as u64
    }
}
fn hll_sigma(mut x:f64)->f64{
    if x==1.0{return f64::INFINITY;}
    let mut z=x;let mut weight=1.0;
    loop{
        x*=x;
        let next=z+weight*x;
        if next==z{return z;}
        z=next;weight*=2.0;
    }
}
fn hll_tau(mut x:f64)->f64{
    if x==0.0||x==1.0{return 0.0;}
    let mut z=1.0-x;let mut weight=1.0;
    loop{
        x=x.sqrt();weight*=0.5;
        let next=z-weight*(1.0-x)*(1.0-x);
        if next==z{return z/3.0;}
        z=next;
    }
}
pub(crate) fn sequence_approx_count_distinct(t:LogicalType,b:&[u8])->Result<i64,String>{
    let mut sketch=CardinalitySketch::new();
    let count=visit_sequence_keys(t,b,|key|{
        if let Some(key)=key{sketch.insert(cardinality_hash(key));}
    })?;
    if t.array_length().is_some_and(|n|n as usize!=count){
        return Err("invalid sequence dimension".into());
    }
    i64::try_from(sketch.estimate()).map_err(|_|"cardinality estimate overflow".into())
}
#[cfg(test)]
mod native_cardinality_tests{
    use super::*;
    #[test]
    fn register_merge_and_duplicate_idempotence(){
        let mut direct=CardinalitySketch::new();
        let mut a=CardinalitySketch::new();let mut b=CardinalitySketch::new();
        for i in 0..10000u64{
            let h=cardinality_hash(&i.to_be_bytes());
            direct.insert(h);direct.insert(h);
            if i%2==0{a.insert(h)}else{b.insert(h)}
        }
        a.merge(&b);
        assert_eq!(a.registers,direct.registers);
        assert_eq!(a.estimate(),direct.estimate());
        assert_eq!(CardinalitySketch::new().estimate(),0);
    }
    #[test]
    fn cardinality_reference_and_duplicate_invariance(){
        let t=LogicalType::BigIntList;
        for n in [1,10,100,1000,10000]{
            let values=(0..n).map(|i|Some(i as i64)).collect::<Vec<_>>();
            let a=sequence_approx_count_distinct(t,&encode(&values)).unwrap();
            let doubled=values.iter().rev().chain(values.iter()).copied().chain([None]).collect::<Vec<_>>();
            assert_eq!(sequence_approx_count_distinct(t,&encode(&doubled)),Ok(a));
            assert!((a as f64-n as f64).abs()<=1.0+n as f64*0.5);
        }
        assert_eq!(sequence_approx_count_distinct(t,&[]),Ok(0));
        assert_eq!(sequence_approx_count_distinct(t,&encode(&[None,None])),Ok(0));
    }
    #[test]
    fn all_domains_nulls_and_canonical_cells(){
        let d=DecimalType::new(38,2).unwrap();
        for (t,b) in [
            (LogicalType::BigIntList,encode(&[None,Some(i64::MIN),Some(i64::MIN)])),
            (LogicalType::BoolList,bool_encode(&[None,Some(false),Some(false)])),
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"[NULL,'ü','ü']").unwrap()),
            (LogicalType::FloatList,float_encode_for(LogicalType::FloatList,"[NULL,1.25,1.25]").unwrap()),
            (LogicalType::DoubleList,float_encode_for(LogicalType::DoubleList,"[NULL,1.25,1.25]").unwrap()),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[NULL,999999999999999999999999999999999999.99,999999999999999999999999999999999999.99]").unwrap()),
        ]{
            assert_eq!(sequence_approx_count_distinct(t,&b),Ok(1));
            assert_eq!(sequence_approx_count_distinct(t,&gather_keys(t,[None,None]).unwrap()),Ok(0));
        }
        assert!(sequence_approx_count_distinct(LogicalType::BoolList,&[0xff]).is_err());
        assert!(sequence_approx_count_distinct(LogicalType::BigIntArray(2),&encode(&[Some(1)])).is_err());
    }
}


/// Native LIST histogram producing the recursive MAP representation.
/// NULL input is handled by the caller; an empty/all-NULL sequence
/// returns a NULL map. Decode only distinct keys after counting.
pub fn sequence_histogram(t:LogicalType,b:&[u8])->Result<(crate::nested::NestedType,crate::nested::NestedValue),String>{
    use crate::nested::{NestedType as T,NestedValue as V};
    let element=sequence_element(t).ok_or("unsupported histogram domain")?;
    let schema=T::Map(Box::new(T::Scalar(element)),Box::new(T::Scalar(LogicalType::UBigInt)));
    let mut frequencies=std::collections::BTreeMap::<&[u8],u64>::new();
    let count=visit_sequence_keys(t,b,|key|{
        if let Some(key)=key{*frequencies.entry(key).or_default()+=1;}
    })?;
    if t.array_length().is_some_and(|n|n as usize!=count){return Err("invalid histogram sequence dimension".into());}
    if frequencies.is_empty(){return Ok((schema,V::Null));}
    let mut entries=Vec::with_capacity(frequencies.len());
    for (key,n) in frequencies{
        let value=match element{
            LogicalType::BigInt=>{
                let raw=u64::from_be_bytes(key[1..].try_into().map_err(|_|"invalid BIGINT histogram key")?);
                V::Integer(i128::from((raw^(1u64<<63))as i64))
            }
            LogicalType::UBigInt=>V::Integer(i128::from(u64::from_be_bytes(key[1..].try_into().map_err(|_|"invalid UBIGINT histogram key")?))),
            LogicalType::Boolean=>V::Boolean(key==[2]),
            LogicalType::Varchar=>{
                let decoded=text_decode(key).and_then(|mut v|v.pop().flatten()).ok_or("invalid text histogram key")?;
                V::Text(decoded.to_string())
            }
            LogicalType::Float|LogicalType::Double=>V::FloatKey(float_decode_element(element,key).flatten().ok_or("invalid floating histogram key")?),
            LogicalType::Decimal(d)=>V::Decimal(decimal_decode_element(d,key).flatten().ok_or("invalid DECIMAL histogram key")?.coefficient()),
            _=>return Err("unsupported histogram element".into()),
        };
        entries.push((value,V::Integer(i128::from(n))));
    }
    let value=V::Map(entries);
    // Enforce recursive payload and node limits before returning.
    schema.encode_value(&value).map_err(|e|format!("histogram encoding: {e:?}"))?;
    Ok((schema,value))
}
#[cfg(test)]
mod histogram_kernel_tests{
    use super::*;
    use crate::nested::{NestedType as T,NestedValue as V};
    #[test]
    fn integer_histogram_matches_reference(){
        let t=LogicalType::BigIntList;
        for mut code in 0..5u32.pow(5){
            let mut list=Vec::new();
            for _ in 0..5{list.push(match code%5{0=>None,1=>Some(-2),2=>Some(0),3=>Some(7),_=>Some(i64::MAX)});code/=5;}
            let mut expected=std::collections::BTreeMap::<i64,i128>::new();
            for &v in list.iter().flatten(){*expected.entry(v).or_default()+=1;}
            let (schema,value)=sequence_histogram(t,&encode(&list)).unwrap();
            assert_eq!(schema,T::Map(Box::new(T::Scalar(LogicalType::BigInt)),Box::new(T::Scalar(LogicalType::UBigInt))));
            let expected=if expected.is_empty(){V::Null}else{V::Map(expected.into_iter().map(|(k,v)|(V::Integer(i128::from(k)),V::Integer(v))).collect())};
            assert_eq!(value,expected);
            assert_eq!(schema.decode_value(&schema.encode_value(&value).unwrap()),Ok(value));
        }
    }
    #[test]
    fn text_decimal_boolean_and_float_histograms(){
        let d=DecimalType::new(38,2).unwrap();
        let max=10i128.pow(38)-1;
        let cases=[
            (LogicalType::TextList,text_encode_for(LogicalType::TextList,"['z',NULL,'a','z']").unwrap(),V::Map(vec![(V::Text("a".into()),V::Integer(1)),(V::Text("z".into()),V::Integer(2))])),
            (LogicalType::BoolList,bool_encode(&[Some(true),None,Some(false),Some(true)]),V::Map(vec![(V::Boolean(false),V::Integer(1)),(V::Boolean(true),V::Integer(2))])),
            (LogicalType::DecimalList(d),decimal_encode_for(LogicalType::DecimalList(d),"[999999999999999999999999999999999999.99,0.01,NULL,999999999999999999999999999999999999.99]").unwrap(),V::Map(vec![(V::Decimal(1),V::Integer(1)),(V::Decimal(max),V::Integer(2))])),
            (LogicalType::FloatList,float_encode(LogicalType::Float,&[Some(crate::numeric::float_key(1.0)),Some(crate::numeric::float_key(1.0)),None]),V::Map(vec![(V::FloatKey(crate::numeric::float_key(1.0)),V::Integer(2))])),
            (LogicalType::DoubleList,float_encode(LogicalType::Double,&[Some(crate::numeric::double_key(1.0)),Some(crate::numeric::double_key(f64::NAN)),Some(crate::numeric::double_key(f64::NAN))]),V::Map(vec![(V::FloatKey(crate::numeric::double_key(1.0)),V::Integer(1)),(V::FloatKey(crate::numeric::double_key(f64::NAN)),V::Integer(2))])),
        ];
        for (t,b,expected) in cases{
            let (schema,value)=sequence_histogram(t,&b).unwrap();
            assert_eq!(value,expected);
            assert_eq!(schema.decode_value(&schema.encode_value(&value).unwrap()),Ok(value));
        }
        assert!(sequence_histogram(LogicalType::BigIntArray(2),&encode(&[Some(1)])).is_err());
    }
}


pub(crate) fn nested_sequence_value(t:LogicalType,b:&[u8])->Result<crate::nested::NestedValue,String>{
    use crate::nested::NestedValue as V;
    let element=sequence_element(t).ok_or("unsupported MAP input")?;
    let domain=list_domain(t).ok_or("unsupported MAP input")?;
    let values=match element{
        LogicalType::UBigInt=>unsigned_decode(b).ok_or("invalid UBIGINT list")?.into_iter().map(|x|x.map_or(V::Null,|x|V::Integer(i128::from(x)))).collect(),
        LogicalType::BigInt=>decode(b).ok_or("invalid BIGINT list")?.into_iter().map(|x|x.map_or(V::Null,|x|V::Integer(i128::from(x)))).collect::<Vec<_>>(),
        LogicalType::Boolean=>bool_decode(b).ok_or("invalid BOOLEAN list")?.into_iter().map(|x|x.map_or(V::Null,V::Boolean)).collect(),
        LogicalType::Varchar=>text_decode(b).ok_or("invalid VARCHAR list")?.into_iter().map(|x|x.map_or(V::Null,|x|V::Text(x.to_string()))).collect(),
        LogicalType::Float|LogicalType::Double=>float_decode(domain,b).ok_or("invalid float list")?.into_iter().map(|x|x.map_or(V::Null,V::FloatKey)).collect(),
        LogicalType::Decimal(_)=>decimal_decode(domain,b).ok_or("invalid decimal list")?.into_iter().map(|x|x.map_or(V::Null,|x|V::Decimal(x.coefficient()))).collect(),
        _=>return Err("unsupported MAP input type".into()),
    };
    if t.array_length().is_some_and(|n|n as usize!=values.len()){return Err("invalid MAP sequence dimension".into());}
    Ok(V::Sequence(values))
}
pub(crate) fn map_from_lists(kt:LogicalType,k:&[u8],vt:LogicalType,v:&[u8])->Result<Vec<u8>,String>{
    let t=LogicalType::map_type(sequence_element(kt).ok_or("unsupported key list")?,sequence_element(vt).ok_or("unsupported value list")?).ok_or("unsupported map type")?;
    let schema=crate::nested::catalog_map_schema(t).ok_or("invalid map schema")?;
    let keys=nested_sequence_value(kt,k)?;let values=nested_sequence_value(vt,v)?;
    let map=schema.map_from_sequences(&keys,&values).map_err(|e|format!("MAP: {e:?}"))?;
    schema.encode_value(&map).map_err(|e|format!("MAP: {e:?}"))
}


// Convert decoded MAP children into the native homogeneous list codec.
// Never reinterpret unsigned values as signed list elements.
pub(crate) fn map_child_list(t:LogicalType,values:&[crate::nested::NestedValue])->Result<Vec<u8>,String>{
    use crate::nested::NestedValue as V;
    if values.len()>MAX_ELEMENTS{return Err("LIST element limit".into());}
    macro_rules! collect_values{
        ($pattern:pat=>$value:expr)=>{values.iter().map(|v|match v{
            V::Null=>Ok(None),$pattern=>Ok(Some($value)),_=>Err("invalid MAP child type".to_owned()),
        }).collect::<Result<Vec<_>,String>>()?}
    }
    let bytes=match t{
        LogicalType::BigInt=>encode(&collect_values!(V::Integer(v)=>i64::try_from(*v).map_err(|_|"BIGINT MAP child overflow")?)),
        LogicalType::UBigInt=>unsigned_encode(&collect_values!(V::Integer(v)=>u64::try_from(*v).map_err(|_|"UBIGINT MAP child overflow")?)),
        LogicalType::Boolean=>bool_encode(&collect_values!(V::Boolean(v)=>*v)),
        LogicalType::Varchar=>text_encode(&collect_values!(V::Text(v)=>Arc::<str>::from(v.as_str())))?,
        LogicalType::Float|LogicalType::Double=>float_encode(t,&collect_values!(V::FloatKey(v)=>*v)),
        LogicalType::Decimal(d)=>decimal_encode(d,&collect_values!(V::Decimal(v)=>Decimal::from_scaled(d,*v).map_err(|_|"DECIMAL MAP child overflow")?)),
        _=>return Err("MAP child LIST domain not implemented".into()),
    };
    if bytes.len()>crate::text::MAX_BYTES{return Err("LIST byte limit".into());}
    Ok(bytes)
}


// The physical UBIGINT lane is biased by 2^63. The existing signed
// codec's sign-bit transform cancels this bias, giving raw big-endian
// unsigned payloads with the same NULL markers and lexical order.
pub(crate) fn unsigned_encode(v:&[Option<u64>])->Vec<u8>{
    encode(&v.iter().map(|v|v.map(|x|(x^(1u64<<63))as i64)).collect::<Vec<_>>())
}
pub(crate) fn unsigned_decode(b:&[u8])->Option<Vec<Option<u64>>>{
    Some(decode(b)?.into_iter().map(|v|v.map(|x|(x as u64)^(1u64<<63))).collect())
}
pub(crate) fn unsigned_encode_for(t:LogicalType,s:&str)->Result<Vec<u8>,String>{
    let inner=s.trim().strip_prefix('[').and_then(|v|v.strip_suffix(']')).ok_or("invalid UBIGINT LIST literal")?.trim();
    let mut values=Vec::new();
    if !inner.is_empty(){
        for field in inner.split(','){
            if values.len()>=MAX_ELEMENTS{return Err("LIST element limit".into());}
            let field=field.trim();
            values.push(if field.eq_ignore_ascii_case("null"){None}else{Some(field.parse::<u64>().map_err(|_|"invalid UBIGINT LIST element")?)});
        }
    }
    if t.array_length().is_some_and(|n|n as usize!=values.len()){return Err("ARRAY dimension mismatch".into());}
    Ok(unsigned_encode(&values))
}
pub fn unsigned_format(v:&[Option<u64>])->String{
    use std::fmt::Write;
    let mut s=String::from("[");
    for (i,v) in v.iter().enumerate(){
        if i!=0{s.push_str(", ");}
        if let Some(v)=v{write!(&mut s,"{v}").expect("String writer");}else{s.push_str("NULL");}
    }
    s.push(']');s
}
pub(crate) fn unsigned_compare(a:&[Option<u64>],b:&[Option<u64>])->std::cmp::Ordering{
    for (a,b) in a.iter().zip(b){
        let cmp=match(a,b){(Some(a),Some(b))=>a.cmp(b),(Some(_),None)=>std::cmp::Ordering::Less,(None,Some(_))=>std::cmp::Ordering::Greater,(None,None)=>std::cmp::Ordering::Equal};
        if !cmp.is_eq(){return cmp;}
    }
    a.len().cmp(&b.len())
}
pub(crate) fn unsigned_apply(f:Function,bytes:Option<&[u8]>,index:Option<i64>)->Result<Output,String>{
    if matches!(f,Function::Sum|Function::Avg){
        let mut sum=0i128;let mut count=0u64;
        if let Some(bytes)=bytes{
            if !valid(bytes){return Err("invalid UBIGINT LIST".into());}
            for p in bytes.chunks_exact(9){
                if p[0]==0{
                    sum+=i128::from(u64::from_be_bytes(p[1..].try_into().map_err(|_|"invalid UBIGINT element")?));
                    count+=1;
                }
            }
        }
        return Ok(if f==Function::Sum{Output::Wide((count!=0).then_some(sum))}
            else{Output::Scalar(if count==0{None}else{crate::numeric::scaled_mean(sum,count,0).map(crate::numeric::double_key)})});
    }
    if let Some(bytes)=bytes{if !valid(bytes){return Err("invalid UBIGINT LIST".into());}}
    f.apply(&[bytes],&[None,index])
}
#[cfg(test)]
mod unsigned_sequence_tests{
    use super::*;
    #[test]
    fn exact_unsigned_codec_order_and_sum(){
        let t=LogicalType::UBigIntList;
        let v=[Some(0),Some(1u64<<63),Some(u64::MAX),None];
        let b=unsigned_encode(&v);
        assert_eq!(unsigned_decode(&b),Some(v.to_vec()));
        assert_eq!(unsigned_encode_for(t,&unsigned_format(&v)),Ok(b.clone()));
        assert!(unsigned_encode_for(t,"[-1]").is_err());
        assert!(unsigned_encode_for(t,"[18446744073709551616]").is_err());
        assert!(unsigned_encode_for(LogicalType::UBigIntArray(2),"[1]").is_err());
        assert!(valid_binary_for(t,&b));
        assert!(matches!(unsigned_apply(Function::Sum,Some(&b),None),Ok(Output::Wide(Some(x))) if x==i128::from(u64::MAX)+i128::from(1u64<<63)));
        assert!(matches!(unsigned_apply(Function::Max,Some(&b),None),Ok(Output::Scalar(Some(i64::MAX)))));
        assert!(matches!(unsigned_apply(Function::Min,Some(&b),None),Ok(Output::Scalar(Some(i64::MIN)))));
        let vals=[Some(0),Some(1),Some((1u64<<63)-1),Some(1u64<<63),Some(u64::MAX),None];
        for a in vals{for b in vals{assert_eq!(unsigned_compare(&[a],&[b]),unsigned_encode(&[a]).cmp(&unsigned_encode(&[b])));}}
    }
}

#[cfg(test)]
mod length_overload_sql_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn text_lengths_and_sequence_lengths_remain_distinct(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute(
            "SELECT length('ä🦆'),len('ä🦆'),char_length('ä🦆'),character_length('ä🦆'),strlen('ä🦆'),bit_length('ä🦆'),length([1,2,3]),length('101'::BIT),bit_length('101'::BIT)"
        ).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![2,2,2,2,6,48,3,3,3].into_iter().map(Value::Integer).collect::<Vec<_>>()]);
    }
    #[test]
    fn text_length_overloads_on_nullable_columns(){
        let mut db=Database::default();
        db.execute("CREATE TABLE len_test(id BIGINT, s VARCHAR)").unwrap();
        db.execute("INSERT INTO len_test VALUES (1,'ä🦆'),(2,NULL),(3,'')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute(
            "SELECT length(s),char_length(s),bit_length(s) FROM len_test ORDER BY id"
        ).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Integer(2),Value::Integer(48)],vec![Value::Null;3],vec![Value::Integer(0);3]]);
    }
}
