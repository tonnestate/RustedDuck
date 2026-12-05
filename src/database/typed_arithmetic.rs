//! Bound logical numeric operations over compressed block coordinates.
use super::{bind_order,cache_limit,error,finish_rows,Database,DatabaseError,LogicalType,ResultSet,Value};
use crate::expression::Arithmetic;
use crate::numeric::{self,Decimal,DecimalColumn,DecimalType,FloatColumn,FloatPrecision};
use crate::optimizer::ColumnRef;
use crate::predicate::{Column,FilterProgram,Predicate,PredicateBlock};
use crate::query::{QueryError,Selection};
use crate::sql::{Agg,Item,Name,Scalar,Select};
use std::collections::BTreeMap;
use crate::wide;
use crate::text::Dictionary;

const MAX_EVAL_CELLS:usize=8_388_608;
const MAX_GROUP_CELLS:usize=8_388_608;

fn numeric_type(t:LogicalType)->bool{t.is_float()||t.is_decimal()}
fn integer_type(t:LogicalType)->bool{t.signed()||t.unsigned()||matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt)}
pub(super) fn schema_typed(types:&[LogicalType])->bool{types.iter().copied().any(|t|numeric_type(t)||t.is_temporal()||matches!(t,LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)))}
pub(super) fn requires_typed(e:&Scalar)->bool{
    match e{
        Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::TemporalPart(..)|Scalar::TemporalDiff(..)|Scalar::TemporalCall(..)|Scalar::BinaryCall(..)|Scalar::ListCall(..)=>true,
        Scalar::Cast(e,t,_)=>crate::bindings::foreign_scalar::has_cast_target(*t)||numeric_type(*t)||matches!(t,LogicalType::Varchar|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::Interval|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz|LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_))||requires_typed(e),
        Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)=>requires_typed(a)||requires_typed(b),
        Scalar::Not(a)=>requires_typed(a),
        _=>false,
    }
}
pub(super) fn expression_typed(e:&Scalar,types:&[LogicalType])->bool{
    fn contains_cast(e:&Scalar)->bool{
        match e{
            Scalar::Cast(..)=>true,
            Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)=>contains_cast(a)||contains_cast(b),
            Scalar::Not(a)=>contains_cast(a),
            _=>false,
        }
    }
    schema_typed(types)||requires_typed(e)||(types.contains(&LogicalType::Varchar)&&(contains_cast(e)||matches!(e,Scalar::Binary(..))))
}
pub(super) fn query_typed(s:&Select,types:&[LogicalType])->bool{
    s.items.iter().any(|i|match i{
        Item::Aggregate(Agg::Avg,_)|Item::AggregateExpression(Agg::Avg,_)=>true,
        Item::Expression(e)|Item::AggregateExpression(_,e)=>expression_typed(e,types),
        Item::Aggregate(Agg::Sum,Some(_))=>types.iter().any(|t|t.is_decimal()),
        _=>false,
    })
}

struct Bound{ty:LogicalType,kind:Kind}
enum Kind{
    Input(usize),Constant(Vec<Option<i64>>),
    Binary(Arithmetic,Box<Bound>,Box<Bound>),
    WidenFloat(Box<Bound>),
    DecimalCast(Box<Bound>,bool),
    IntegerCast(Box<Bound>,bool),
    RoundedIntegerCast(Box<Bound>,bool),
    RealNumericCast(Box<Bound>,bool),
    TemporalCast(Box<Bound>,bool),
    TemporalBinary(Arithmetic,Box<Bound>,Box<Bound>),
    IntervalBinary(Arithmetic,Box<Bound>,Box<Bound>),
    CalendarInterval(Arithmetic,Box<Bound>,Box<Bound>),
    TimestampDifference(Box<Bound>,Box<Bound>),
    TemporalPart(crate::temporal::Part,Box<Bound>,bool),
    TemporalDiff(crate::temporal::Part,Box<Bound>,Box<Bound>,bool),
    TemporalCall(crate::temporal::CalendarCall,Vec<Bound>),
    TextCast(Box<Bound>,bool),
    BlobLiteral(Option<Vec<u8>>),
    StringLiteral(Option<String>),
    BinaryCall(crate::blob::Function,Vec<Bound>),
    ForeignScalar(std::sync::Arc<crate::bindings::foreign_scalar::ScalarCallback>,Vec<Bound>),
    ListCall(crate::list::Function,Vec<Bound>),
    ArrayCast(Box<Bound>,bool),
    TextSequenceCall(crate::list::Function,Vec<Bound>),
    SequenceEdit(crate::list::Function,Vec<Bound>),
    SequencePush(Box<Bound>,Box<Bound>,bool),
    SequenceSearch(crate::list::Function,Box<Bound>,Box<Bound>,LogicalType),
    SequenceSet(crate::list::Function,Box<Bound>,Box<Bound>,LogicalType),
    VectorFold(crate::list::Function,Box<Bound>,Box<Bound>),
    VectorCross(Box<Bound>,Box<Bound>),
    SequenceResize(Box<Bound>,Box<Bound>,Box<Bound>),
    SequenceSelect(Box<Bound>,Box<Bound>,bool),
    LambdaTransform(Box<Bound>,Box<Bound>,bool,bool),
    LambdaReduce(Box<Bound>,Box<Bound>,Option<Box<Bound>>,bool),
    IntegerRange(Vec<Bound>,bool),
    SequenceConstruct(Vec<Bound>),
    SequenceOrder(Box<Bound>,bool,bool,bool),
    SequenceCount(Box<Bound>,bool),
    SequenceApproxCountDistinct(Box<Bound>),
    MapOperation(crate::list::Function,Vec<Bound>),
    MapAccess(crate::list::Function,Vec<Bound>),
    StructPack(Vec<Bound>),
    RecursiveConstruct(Vec<Bound>),
    RecursiveSequence(crate::list::Function,Vec<Bound>),
    RecursiveKeyOp(Box<Bound>,crate::list::Function,bool,bool),
    RecursiveAggregate(Box<Bound>,crate::list::Function),
    RecursiveSetOp(crate::list::Function,Box<Bound>,Box<Bound>),
    RecursiveSelection(crate::list::Function,Vec<Bound>),
    RecursiveArrayCast(Box<Bound>,bool),
    UnionConstruct(Box<Bound>),
    UnionProject(Box<Bound>,Option<usize>),
    UnionCast(Box<Bound>,Vec<u8>,bool),
    EnumCast(Box<Bound>,bool),
    JsonCast(Box<Bound>,bool),
    JsonQuery(crate::list::Function,Vec<Bound>),
    JsonMultiPath(crate::list::Function,Box<Bound>,Box<Bound>,bool),
    JsonStructural(crate::list::Function,Vec<Bound>),
    JsonTransform(Box<Bound>,crate::nested::NestedType,bool),
    EnumQuery(crate::list::Function,Vec<Bound>,crate::nested::NestedType),
    StructProject(Vec<Bound>,Vec<crate::nested::StructSource>),
    StructExtract(Box<Bound>,usize),
    MapEntries(Box<Bound>,bool),
    UnsignedSequenceCall(crate::list::Function,Vec<Bound>),
    SequenceBitStringAgg(Box<Bound>,Option<(i64,i64)>),
    BitStringCast(Box<Bound>,bool),
    BitScalar(crate::list::Function,Vec<Bound>),
    SequenceStatistic(crate::list::Function,Box<Bound>),
    SequenceFrequency(Box<Bound>,bool),
    SequenceEndpoint(Box<Bound>,bool,bool),
    SequenceStringAgg(Box<Bound>,Option<String>),
    SequenceBitFold(crate::list::Function,Box<Bound>),
    SequenceQuantile(Box<Bound>,crate::list::QuantileProbability,bool),
    SequenceQuantiles(Box<Bound>,Vec<crate::list::QuantileProbability>,bool),
    Comparison(crate::predicate::Compare,Box<Bound>,Box<Bound>),
    IsNull(Box<Bound>,bool),
    BooleanNot(Box<Bound>),
    BooleanLogic(bool,Box<Bound>,Box<Bound>),
    BoolSequenceCall(crate::list::Function,Vec<Bound>),
    FloatSequenceCall(crate::list::Function,Vec<Bound>),
    FloatSequenceCast(Box<Bound>,bool),
    DecimalSequenceCall(crate::list::Function,Vec<Bound>),
    DecimalSequenceCast(Box<Bound>,bool),
    BlobCast(Box<Bound>,bool),
    IntegerExpression(crate::expression::ExpressionProgram),
}
fn decimal_type(w:u8,s:u8)->Result<DecimalType,DatabaseError>{
    DecimalType::new(w,s).map_err(|_|error("DECIMAL arithmetic result exceeds precision 38"))
}
fn literal_text(e:&Scalar)->Option<Option<String>>{
    match e{
        Scalar::Literal(n)=>Some(n.map(|n|n.to_string())),
        Scalar::WideLiteral(n)=>Some(Some(n.to_string())),
        Scalar::RealLiteral(n)=>Some(Some(n.clone())),
        _=>None,
    }
}
fn constant(ty:LogicalType,text:Option<&str>,try_cast:bool)->Result<Bound,DatabaseError>{
    let value=match text{
        None=>Ok(vec![None;wide::width(&[ty])]),
        Some(s)=>match ty{
            LogicalType::Decimal(d)=>numeric::encode_decimal(d,s),
            LogicalType::Float|LogicalType::Double=>numeric::literal_key(ty,s).map(|k|vec![Some(k)]),
            _=>Err("typed literal requires FLOAT, DOUBLE or DECIMAL".into()),
        },
    };
    let value=match value{Ok(v)=>v,Err(_) if try_cast=>vec![None;wide::width(&[ty])],Err(e)=>return Err(error(e))};
    Ok(Bound{ty,kind:Kind::Constant(value)})
}
fn literal_type(text:&str)->Result<LogicalType,DatabaseError>{
    if text.contains('e')||text.contains('E'){return Ok(LogicalType::Double);}
    let text=text.trim_start_matches(|c|c=='-'||c=='+');
    let (a,b)=text.split_once('.').unwrap_or((text,""));
    let width=a.trim_start_matches('0').len()+b.len();
    let w=u8::try_from(width.max(1)).map_err(|_|error("numeric literal precision limit"))?;
    let s=u8::try_from(b.len()).map_err(|_|error("numeric literal scale limit"))?;
    Ok(LogicalType::Decimal(decimal_type(w,s)?))
}
fn quantile_probability(literal:&str)->Result<crate::list::QuantileProbability,DatabaseError>{
    let fraction=literal.parse::<f64>().map_err(|_|error("invalid quantile probability"))?;
    if !fraction.is_finite()||fraction.abs()>1.0{return Err(error("quantile probability must be between -1 and 1"));}
    let exact=match literal_type(&literal)?{
        LogicalType::Decimal(d)=>{
            let v=Decimal::parse_exact(d,&literal).map_err(|_|error("invalid exact quantile probability"))?;
            let numerator=v.coefficient().unsigned_abs();let denominator=10u128.pow(u32::from(d.scale()));
            if numerator>denominator{return Err(error("quantile probability must be between -1 and 1"));}
            Some((numerator,denominator))
        }
        _=>None,
    };
    Ok(crate::list::QuantileProbability{fraction,exact})
}
// The parser retains numeric list literal spellings inside a typed Cast.
// Do not round these spellings via the default DOUBLE[] literal codec.
fn quantile_literal_list(e:&Scalar)->Result<Option<Vec<crate::list::QuantileProbability>>,DatabaseError>{
    let Scalar::Cast(inner,t,false)=e else{return Ok(None);};
    if !t.is_bigint_sequence()&&t.float_element().is_none(){return Ok(None);}
    let Scalar::TextLiteral(text)=inner.as_ref()else{return Ok(None);};
    let body=text.trim().strip_prefix('[').and_then(|v|v.strip_suffix(']')).ok_or_else(||error("invalid quantile list literal"))?.trim();
    let mut qs=Vec::new();
    if !body.is_empty(){
        for token in body.split(','){
            if qs.len()>=crate::list::MAX_ELEMENTS{return Err(error("quantile parameter list limit"));}
            qs.push(quantile_probability(token.trim())?);
        }
    }
    crate::list::quantile_many_direction(&qs).map_err(|e|error(e))?;
    Ok(Some(qs))
}
fn widen(b:Bound)->Bound{
    if b.ty==LogicalType::Double{b}else{Bound{ty:LogicalType::Double,kind:Kind::WidenFloat(Box::new(b))}}
}
#[inline(never)]
fn bind_list(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{

            if matches!(f,crate::list::Function::Statistical(_)){return Err(error("statistical aggregate requires supported series query"));}
            if !f.accepts_arity(args.len()){return Err(error("invalid LIST function arity"));}
    if let Some(b)=bind_list_stage_0(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_1(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_2(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_3(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_4(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_5(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_6(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_7(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_8(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_9(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_10(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_11(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_12(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_13(f,args,types,resolve)?{return Ok(b);}
    if let Some(b)=bind_list_stage_14(f,args,types,resolve)?{return Ok(b);}
    bind_list_fallback(f,args,types,resolve)
}
#[inline(never)]
fn bind_list_stage_0(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if *f==Function::BitLength && !matches!(&args[0],Scalar::Literal(None)){
                let b=bind(&args[0],types,resolve)?;
                if b.ty==LogicalType::Varchar{
                    return Ok(Bound{ty:LogicalType::BigInt,kind:Kind::BinaryCall(crate::blob::Function::TextBitLength,vec![b])});
                }
            }
            if *f==Function::BitCount&&!matches!(&args[0],Scalar::Literal(None)){
                let t=conditional_value(&args[0],types,resolve)?.ty;
                if t.signed()||t.unsigned()||t==LogicalType::HugeInt{
                    return bind_math(numeric::MathFunction::BitCount,args,types,resolve);
                }
            }
            if matches!(f,Function::BitwiseAnd|Function::BitwiseOr|Function::BitwiseXor|Function::BitwiseNot|Function::BitShiftLeft|Function::BitShiftRight){
                // Keep BITSTRING dispatch unchanged. Integer overloads
                // share the existing exact numeric expression path.
                // A BITSTRING shift always has an integer RHS; that
                // operand must not select the integer overload.
                let first=args.first().ok_or_else(||error("missing bitwise operand"))?;
                let first_ty=if matches!(first,Scalar::Literal(None)){None}
                    else{Some(conditional_value(first,types,resolve)?.ty)};
                let integral=if let Some(t)=first_ty{integer_type(t)}
                    else if let Some(e)=args.get(1){
                        !matches!(e,Scalar::Literal(None))&&integer_type(conditional_value(e,types,resolve)?.ty)
                    }else{false};
                if integral{return bind_math(numeric::MathFunction::IntBit(*f),args,types,resolve);}
            }
            if crate::bitstring::scalar_function(*f){
                let mut bound=Vec::new();
                for (i,e) in args.iter().enumerate(){
                    let target=if crate::bitstring::numeric_arg(*f,i){LogicalType::Integer}else{LogicalType::BitString};
                    let b=if matches!(e,Scalar::Literal(None)){
                        Bound{ty:target,kind:Kind::Constant(vec![None])}
                    }else if target==LogicalType::Integer{
                        let b=bind(e,types,resolve)?;
                        if !integer_type(b.ty)&&!numeric_type(b.ty){return Err(error("bit index requires numeric input"));}
                        bind(&Scalar::Cast(Box::new(e.clone()),target,false),types,resolve)?
                    }else if *f==Function::BitPad&&i==0&&matches!(e,Scalar::TextLiteral(_)){
                        bind(&Scalar::Cast(Box::new(e.clone()),target,false),types,resolve)?
                    }else{bind(e,types,resolve)?};
                    if b.ty!=target{return Err(error("BITSTRING operation requires BITSTRING input"));}
                    bound.push(b);
                }
                let ty=match f{Function::BitCount|Function::BitLength=>LogicalType::BigInt,Function::BitGet|Function::BitPosition=>LogicalType::Integer,_=>LogicalType::BitString};
                return Ok(Bound{ty,kind:Kind::BitScalar(*f,bound)});
            }
            if matches!(f,Function::Length|Function::Count|Function::Extract|Function::First|Function::Last|Function::AnyValue|Function::Reverse|Function::Contains|Function::Position|Function::Append|Function::Prepend|Function::Concat|Function::StrictConcat){
                use crate::nested as ns;
                let concat=matches!(f,Function::Concat|Function::StrictConcat);
                let base_index=if *f==Function::Prepend{1}else if concat{args.iter().position(|e|!matches!(e,Scalar::Literal(None))).unwrap_or(0)}else{0};
                // Probe only a well-typed base. The legacy binder handles
                // NULL and other specialized scalar-list overloads below.
                if let Ok(base)=bind(&args[base_index],types,resolve){
                    if base.ty.is_nested(){
                        let schema=ns::catalog_schema(base.ty).map_err(|_|error("invalid recursive schema"))?;
                        if let Some(child)=ns::sequence_child(&schema){
                            let child_ty=ns::catalog_type(child).map_err(|_|error("unsupported recursive child"))?;
                            let list_ty=ns::catalog_type(&ns::NestedType::List(Box::new(child.clone()))).map_err(|_|error("recursive LIST type"))?;
                            let ty=match f{
                                Function::Length|Function::Count|Function::Position=>LogicalType::BigInt,
                                Function::Contains=>LogicalType::Boolean,
                                Function::Extract|Function::First|Function::Last|Function::AnyValue=>child_ty,
                                _=>list_ty,
                            };
                            let mut inputs=Vec::new();
                            if concat{
                                for e in args{
                                    if matches!(e,Scalar::Literal(None)){inputs.push(Bound{ty:list_ty,kind:Kind::Constant(vec![None])});continue;}
                                    let b=bind(e,types,resolve)?;
                                    let s=ns::catalog_schema(b.ty).map_err(|_|error("recursive LIST_CONCAT requires sequences"))?;
                                    if ns::sequence_child(&s)!=Some(child){return Err(error("recursive LIST_CONCAT requires identical element schemas"));}
                                    inputs.push(b);
                                }
                            }else{
                                inputs.push(base);
                                if args.len()==2{
                                    let e=&args[1-base_index];
                                    let b=if *f==Function::Extract{
                                        bind(&Scalar::Cast(Box::new(e.clone()),LogicalType::BigInt,false),types,resolve)?
                                    }else if matches!(e,Scalar::Literal(None)){
                                        Bound{ty:child_ty,kind:Kind::Constant(vec![None;wide::width(&[child_ty])])}
                                    }else{
                                        let b=bind(e,types,resolve)?;
                                        if ns::catalog_schema(b.ty).ok().as_ref()!=Some(child){return Err(error("recursive LIST element schema mismatch"));}
                                        b
                                    };
                                    inputs.push(b);
                                }
                            }
                            return Ok(Bound{ty,kind:Kind::RecursiveSequence(*f,inputs)});
                        }
                    }
                }
            }
            if *f==Function::Length{
                let b=bind(&args[0],types,resolve)?;
                if b.ty==LogicalType::BitString{return Ok(Bound{ty:LogicalType::BigInt,kind:Kind::BitScalar(Function::BitLength,vec![b])});}
                if b.ty==LogicalType::Varchar{
                    return Ok(Bound{ty:LogicalType::BigInt,kind:Kind::BinaryCall(crate::blob::Function::CharLength,vec![b])});
                }
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_1(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if *f==Function::Aggregate{
                if let [input,Scalar::TextLiteral(name),lo,hi]=args.as_slice(){
                    if name.eq_ignore_ascii_case("bitstring_agg"){
                        return bind(&Scalar::ListCall(Function::BitStringAgg,vec![input.clone(),lo.clone(),hi.clone()]),types,resolve);
                    }
                    return Err(error("unsupported four-argument LIST_AGGREGATE"));
                }
                if let [input,Scalar::TextLiteral(name),prob]=args.as_slice(){
                    if matches!(name.to_ascii_lowercase().as_str(),"string_agg"|"group_concat"){
                        return bind(&Scalar::ListCall(Function::StringAgg,vec![input.clone(),prob.clone()]),types,resolve);
                    }
                    let continuous=match name.to_ascii_lowercase().as_str(){
                        "quantile_cont"=>true,
                        "quantile_disc"|"quantile"=>false,
                        _=>return Err(error("LIST_AGGREGATE parameterized function not yet supported")),
                    };
                    let many=quantile_literal_list(prob)?;
                    let q=if many.is_none(){
                        let literal=literal_text(prob).flatten().ok_or_else(||error("quantile requires a constant numeric probability"))?;
                        Some(quantile_probability(&literal)?)
                    }else{None};
                    let input=if matches!(input,Scalar::Literal(None)){
                        Bound{ty:LogicalType::BigIntList,kind:Kind::Constant(vec![None])}
                    }else{bind(input,types,resolve)?};
                    let ty=crate::list::quantile_type(input.ty,continuous).ok_or_else(||error("unsupported quantile input type"))?;
                    if let Some(qs)=many{
                        let ty=crate::list::sequence_construct_type(ty,None).ok_or_else(||error("unsupported multi-quantile result type"))?;
                        return Ok(Bound{ty,kind:Kind::SequenceQuantiles(Box::new(input),qs,continuous)});
                    }
                    return Ok(Bound{ty,kind:Kind::SequenceQuantile(Box::new(input),q.ok_or_else(||error("missing quantile probability"))?,continuous)});
                }
                let [input,Scalar::TextLiteral(name)]=args.as_slice()else{return Err(error("LIST_AGGREGATE requires a supported constant aggregate name and no extra arguments"));};
                let op=match name.to_ascii_lowercase().as_str(){
                    "count"=>Function::Count,"histogram"=>Function::Histogram,"approx_count_distinct"=>Function::ApproxCountDistinct,"sum"=>Function::Sum,"avg"|"mean"=>Function::Avg,
                    "min"=>Function::Min,"max"=>Function::Max,
                    "product"=>Function::Product,"median"=>Function::Median,
                    "mode"=>Function::Mode,"entropy"=>Function::Entropy,
                    "first"|"arbitrary"=>Function::First,"last"=>Function::Last,
                    "any_value"=>Function::AnyValue,"fsum"|"kahan_sum"|"sumkahan"=>Function::FSum,"favg"=>Function::FAvg,
                    "sem"=>Function::Sem,"string_agg"|"group_concat"=>Function::StringAgg,
                    "bool_and"=>Function::BoolAnd,"bool_or"=>Function::BoolOr,
                    "bit_and"=>Function::BitAnd,"bit_or"=>Function::BitOr,"bit_xor"=>Function::BitXor,"bitstring_agg"=>Function::BitStringAgg,
                    "skewness"=>Function::Skewness,"kurtosis"=>Function::Kurtosis,
                    "kurtosis_pop"=>Function::KurtosisPop,"mad"=>Function::Mad,
                    "var_pop"=>Function::VarPop,"var_samp"|"variance"=>Function::VarSamp,
                    "stddev_pop"=>Function::StddevPop,"stddev_samp"|"stddev"=>Function::StddevSamp,
                    _=>return Err(error("LIST_AGGREGATE function not yet supported")),
                };
                return bind(&Scalar::ListCall(op,vec![input.clone()]),types,resolve);
            }
            if matches!(f,Function::First|Function::Last|Function::AnyValue|Function::StringAgg){
                let input=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:if *f==Function::StringAgg{LogicalType::TextList}else{LogicalType::BigIntList},kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                let child=crate::list::sequence_element(input.ty).ok_or_else(||error("LIST aggregate requires a supported sequence"))?;
                if *f==Function::StringAgg{
                    let separator=match args.get(1){
                        None=>Some(",".to_owned()),
                        Some(Scalar::TextLiteral(v))=>Some(v.clone()),
                        Some(Scalar::Literal(None))=>None,
                        _=>return Err(error("LIST_STRING_AGG separator must be a constant string or NULL")),
                    };
                    return Ok(Bound{ty:LogicalType::Varchar,kind:Kind::SequenceStringAgg(Box::new(input),separator)});
                }
                return Ok(Bound{ty:child,kind:Kind::SequenceEndpoint(Box::new(input),*f==Function::Last,*f==Function::AnyValue)});
            }
            if matches!(f,Function::BoolAnd|Function::BoolOr|Function::BitAnd|Function::BitOr|Function::BitXor){
                let default=if matches!(f,Function::BoolAnd|Function::BoolOr){LogicalType::BoolList}else{LogicalType::BigIntList};
                let input=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:default,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                let ty=crate::list::bit_fold_type(*f,input.ty).ok_or_else(||error("LIST bit aggregate requires BOOLEAN or BIGINT elements matching its operation"))?;
                return Ok(Bound{ty,kind:Kind::SequenceBitFold(*f,Box::new(input))});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_2(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if matches!(f,Function::Min|Function::Max|Function::Mode|Function::Entropy|Function::Histogram)&&!matches!(&args[0],Scalar::Literal(None)){
                let input=bind(&args[0],types,resolve)?;
                if input.ty.is_nested(){
                    use crate::nested as ns;
                    let schema=ns::catalog_schema(input.ty).map_err(|_|error("invalid recursive schema"))?;
                    let child=ns::sequence_child(&schema).ok_or_else(||error("recursive aggregate requires sequence input"))?;
                    let ty=match f{
                        Function::Entropy=>LogicalType::Double,
                        Function::Histogram=>ns::catalog_type(&ns::NestedType::Map(Box::new(child.clone()),Box::new(ns::NestedType::Scalar(LogicalType::UBigInt))))
                            .map_err(|_|error("recursive histogram result schema"))?,
                        _=>ns::catalog_type(child).map_err(|_|error("unsupported aggregate child type"))?,
                    };
                    return Ok(Bound{ty,kind:Kind::RecursiveAggregate(Box::new(input),*f)});
                }
            }
            if matches!(f,Function::Mode|Function::Entropy){
                let input=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:LogicalType::BigIntList,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                let child=crate::list::sequence_element(input.ty).ok_or_else(||error("LIST frequency aggregate requires supported sequence input"))?;
                let mode=*f==Function::Mode;
                return Ok(Bound{ty:if mode{child}else{LogicalType::Double},kind:Kind::SequenceFrequency(Box::new(input),mode)});
            }
            if f.is_statistic(){
                let input=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:LogicalType::BigIntList,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                let ty=crate::list::statistic_type(*f,input.ty).ok_or_else(||error("LIST statistic requires supported numeric input"))?;
                return Ok(Bound{ty,kind:Kind::SequenceStatistic(*f,Box::new(input))});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_3(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if *f==Function::BitStringAgg{
                let input=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:LogicalType::BigIntList,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                if !input.ty.is_bigint_sequence(){return Err(error("LIST_BITSTRING_AGG requires a BIGINT sequence"));}
                let bounds=if args.len()==3{
                    let bound=|e:&Scalar|->Result<i64,DatabaseError>{
                        literal_text(e).flatten().and_then(|v|v.parse::<i64>().ok()).ok_or_else(||error("BITSTRING bounds must be constant BIGINT values"))
                    };
                    let lo=bound(&args[1])?;let hi=bound(&args[2])?;
                    crate::bitstring::RangeBitmap::new(lo,hi).map_err(DatabaseError::Sql)?;
                    Some((lo,hi))
                }else{None};
                return Ok(Bound{ty:LogicalType::BitString,kind:Kind::SequenceBitStringAgg(Box::new(input),bounds)});
            }
            if matches!(f,Function::JsonTransform|Function::JsonTransformStrict){
                let spec=match &args[1]{
                    Scalar::TextLiteral(s)=>s.as_str(),
                    Scalar::Cast(inner,t,false) if is_json_type(*t)=>match inner.as_ref(){Scalar::TextLiteral(s)=>s.as_str(),_=>return Err(error("JSON transform requires constant structure"))},
                    _=>return Err(error("JSON transform requires constant structure")),
                };
                let schema=crate::json::transform_schema(spec).map_err(|_|error("invalid or unsupported JSON transform structure"))?;
                let ty=crate::nested::catalog_type(&schema).map_err(|_|error("JSON transform result schema limit"))?;
                let input=if matches!(&args[0],Scalar::Literal(None)){Bound{ty:LogicalType::Varchar,kind:Kind::StringLiteral(None)}}else{bind(&args[0],types,resolve)?};
                if input.ty!=LogicalType::Varchar&&!is_json_type(input.ty){return Err(error("JSON transform requires JSON or VARCHAR"));}
                return Ok(Bound{ty,kind:Kind::JsonTransform(Box::new(input),schema,*f==Function::JsonTransformStrict)});
            }
            if matches!(f,Function::JsonStructure|Function::JsonContains|Function::JsonMergePatch|Function::JsonObject|Function::JsonArray|Function::ToJson){
                let mut inputs=Vec::new();
                for (i,e) in args.iter().enumerate(){
                    let b=if matches!(e,Scalar::Literal(None)){Bound{ty:LogicalType::Varchar,kind:Kind::StringLiteral(None)}}else{bind(e,types,resolve)?};
                    if matches!(f,Function::JsonStructure|Function::JsonContains|Function::JsonMergePatch)&&b.ty!=LogicalType::Varchar&&!is_json_type(b.ty){return Err(error("JSON document argument requires JSON or VARCHAR"));}
                    if *f==Function::JsonObject&&i%2==0&&b.ty!=LogicalType::Varchar{return Err(error("JSON_OBJECT key requires VARCHAR"));}
                    crate::nested::catalog_schema(b.ty).map_err(|_|error("unsupported JSON serialization type"))?;
                    inputs.push(b);
                }
                let ty=if *f==Function::JsonContains{LogicalType::Boolean}else{crate::nested::catalog_type(&crate::nested::NestedType::Json).map_err(|_|error("invalid JSON type"))?};
                return Ok(Bound{ty,kind:Kind::JsonStructural(*f,inputs)});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_4(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if matches!(f,Function::JsonExtract|Function::JsonExtractString|Function::JsonArrow|Function::JsonArrowText){
                use crate::nested as ns;
                let input=if matches!(&args[0],Scalar::Literal(None)){Bound{ty:LogicalType::Varchar,kind:Kind::StringLiteral(None)}}else{bind(&args[0],types,resolve)?};
                if matches!(f,Function::JsonArrow|Function::JsonArrowText)&&!is_json_type(input.ty){return Err(error("JSON arrow requires JSON input"));}
                if input.ty!=LogicalType::Varchar&&!is_json_type(input.ty){return Err(error("JSON extraction requires JSON or VARCHAR"));}
                let path=match &args[1]{
                    Scalar::Literal(None)=>Bound{ty:LogicalType::Varchar,kind:Kind::StringLiteral(None)},
                    Scalar::Literal(Some(i)) if *i>=0=>Bound{ty:LogicalType::Varchar,kind:Kind::StringLiteral(Some(format!("$[{i}]")))},
                    e=>bind(e,types,resolve)?,
                };
                let f=if matches!(f,Function::JsonExtractString|Function::JsonArrowText){Function::JsonExtractString}else{Function::JsonExtract};
                let child=if f==Function::JsonExtractString{ns::NestedType::Scalar(LogicalType::Varchar)}else{ns::NestedType::Json};
                let is_list=path.ty.is_text_sequence();
                let wildcard=if let Kind::StringLiteral(Some(p))=&path.kind{crate::json::path_has_wildcard(p).map_err(|_|error("invalid JSON path"))?}else{false};
                if is_list||wildcard{
                    let ty=ns::catalog_type(&ns::NestedType::List(Box::new(child))).map_err(|_|error("JSON extraction result schema"))?;
                    return Ok(Bound{ty,kind:Kind::JsonMultiPath(f,Box::new(input),Box::new(path),wildcard)});
                }
                if path.ty!=LogicalType::Varchar{return Err(error("JSON path must be VARCHAR, a nonnegative literal index, or VARCHAR[]"));}
                let ty=ns::catalog_type(&child).map_err(|_|error("JSON extraction result schema"))?;
                return Ok(Bound{ty,kind:Kind::JsonQuery(f,vec![input,path])});
            }
            if matches!(f,Function::JsonParse|Function::JsonValid|Function::JsonExtract|Function::JsonExtractString|Function::JsonExists|Function::JsonValue|Function::JsonType|Function::JsonArrayLength|Function::JsonKeys){
                let mut inputs=Vec::new();
                for e in args{
                    inputs.push(if matches!(e,Scalar::Literal(None)){Bound{ty:LogicalType::Varchar,kind:Kind::StringLiteral(None)}}else{bind(e,types,resolve)?});
                }
                if inputs[0].ty!=LogicalType::Varchar&&!is_json_type(inputs[0].ty){return Err(error("JSON function requires JSON or VARCHAR input"));}
                if inputs.get(1).is_some_and(|b|b.ty!=LogicalType::Varchar){return Err(error("JSON path must be VARCHAR"));}
                let ty=match f{
                    Function::JsonValid|Function::JsonExists=>LogicalType::Boolean,
                    Function::JsonExtractString|Function::JsonType=>LogicalType::Varchar,
                    Function::JsonArrayLength=>LogicalType::UBigInt,
                    Function::JsonKeys=>LogicalType::TextList,
                    _=>crate::nested::catalog_type(&crate::nested::NestedType::Json).map_err(|_|error("invalid JSON type"))?,
                };
                return Ok(Bound{ty,kind:Kind::JsonQuery(*f,inputs)});
            }
            if matches!(f,Function::EnumCode|Function::EnumFirst|Function::EnumLast|Function::EnumRange|Function::EnumRangeBoundary){
                use crate::nested as ns;
                let mut inputs=Vec::new();
                for e in args{
                    if matches!(e,Scalar::Literal(None)){inputs.push(None);}else{inputs.push(Some(bind(e,types,resolve)?));}
                }
                let ty=inputs.iter().flatten().next().ok_or_else(||error("ENUM query requires a typed ENUM argument"))?.ty;
                let schema=ns::catalog_schema(ty).map_err(|_|error("ENUM query requires ENUM input"))?;
                let ns::NestedType::Enum(labels)=&schema else{return Err(error("ENUM query requires ENUM input"));};
                if inputs.iter().flatten().any(|b|b.ty!=ty){return Err(error("ENUM boundary types must match"));}
                let inputs=inputs.into_iter().map(|b|b.unwrap_or(Bound{ty,kind:Kind::Constant(vec![None])})).collect();
                let result=match f{
                    Function::EnumCode=>if labels.len()<=256{LogicalType::UTinyInt}else{LogicalType::USmallInt},
                    Function::EnumFirst|Function::EnumLast=>LogicalType::Varchar,
                    _=>LogicalType::TextList,
                };
                return Ok(Bound{ty:result,kind:Kind::EnumQuery(*f,inputs,schema)});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_5(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if *f==Function::UnionValue{
                use crate::nested as ns;
                let [Scalar::TextLiteral(name),expr]=args.as_slice()else{return Err(error("UNION_VALUE requires one named argument"));};
                let child=if matches!(expr,Scalar::Literal(None)){
                    Bound{ty:LogicalType::BigInt,kind:Kind::Constant(vec![None])}
                }else{bind(expr,types,resolve)?};
                let schema=ns::NestedType::Union(vec![ns::Field{name:name.clone(),ty:ns::catalog_schema(child.ty).map_err(|_|error("unsupported UNION member"))?}]);
                let ty=ns::catalog_type(&schema).map_err(|_|error("invalid UNION schema"))?;
                return Ok(Bound{ty,kind:Kind::UnionConstruct(Box::new(child))});
            }
            if matches!(f,Function::UnionExtract|Function::UnionTag){
                use crate::nested as ns;
                let input=bind(&args[0],types,resolve)?;
                let schema=ns::catalog_schema(input.ty).map_err(|_|error("UNION input required"))?;
                if !matches!(&schema,ns::NestedType::Union(_)){return Err(error("UNION input required"));}
                let (ty,index)=if *f==Function::UnionTag{
                    let ns::NestedType::Union(fields)=&schema else{return Err(error("UNION input required"));};
                    let ty=ns::catalog_type(&ns::NestedType::Enum(fields.iter().map(|f|f.name.clone()).collect())).map_err(|_|error("invalid UNION tag schema"))?;
                    (ty,None)
                }else{
                    let Scalar::TextLiteral(name)=&args[1]else{return Err(error("UNION_EXTRACT requires a constant tag"));};
                    let (i,child)=ns::union_member(&schema,name).map_err(|_|error("unknown UNION tag"))?;
                    (ns::catalog_type(child).map_err(|_|error("unsupported UNION member"))?,Some(i))
                };
                return Ok(Bound{ty,kind:Kind::UnionProject(Box::new(input),index)});
            }
            if *f==Function::Row{
                let mut children=Vec::new();let mut bound=Vec::new();
                for e in args{
                    let b=if matches!(e,Scalar::Literal(None)){
                        Bound{ty:LogicalType::BigInt,kind:Kind::Constant(vec![None])}
                    }else if let Scalar::Literal(Some(v))=e{
                        bind(&Scalar::Cast(Box::new(e.clone()),if i32::try_from(*v).is_ok(){LogicalType::Integer}else{LogicalType::BigInt},false),types,resolve)?
                    }else{bind(e,types,resolve)?};
                    children.push(crate::nested::catalog_schema(b.ty).map_err(|e|error(format!("TUPLE child: {e:?}")))?);
                    bound.push(b);
                }
                let ty=crate::nested::intern_catalog_schema(&crate::nested::NestedType::Tuple(children)).map_err(|e|error(format!("TUPLE schema: {e:?}")))?;
                return Ok(Bound{ty,kind:Kind::StructPack(bound)});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_6(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if *f==Function::StructPack{
                let mut fields=Vec::new();let mut bound=Vec::new();
                for pair in args.chunks_exact(2){
                    let Scalar::TextLiteral(name)=&pair[0]else{return Err(error("STRUCT_PACK requires named fields"));};
                    let b=if matches!(&pair[1],Scalar::Literal(None)){
                        Bound{ty:LogicalType::BigInt,kind:Kind::Constant(vec![None])}
                    }else if let Scalar::Literal(Some(v))=&pair[1]{
                        bind(&Scalar::Cast(Box::new(pair[1].clone()),if i32::try_from(*v).is_ok(){LogicalType::Integer}else{LogicalType::BigInt},false),types,resolve)?
                    }else{bind(&pair[1],types,resolve)?};
                    let ty=crate::nested::catalog_schema(b.ty).map_err(|e|error(format!("STRUCT field: {e:?}")))?;
                    fields.push(crate::nested::Field{name:name.clone(),ty});bound.push(b);
                }
                let ty=crate::nested::intern_catalog_schema(&crate::nested::NestedType::Struct(fields)).map_err(|e|error(format!("STRUCT schema: {e:?}")))?;
                return Ok(Bound{ty,kind:Kind::StructPack(bound)});
            }
            if matches!(f,Function::StructInsert|Function::StructUpdate|Function::StructConcat){
                use crate::nested as ns;
                let mut inputs=Vec::new();
                let (schema,plan)=if *f==Function::StructConcat{
                    let mut schemas=Vec::new();
                    for e in args{
                        let b=bind(e,types,resolve)?;
                        schemas.push(ns::catalog_schema(b.ty).map_err(|_|error("STRUCT_CONCAT requires STRUCT inputs"))?);
                        inputs.push(b);
                    }
                    ns::struct_concat_plan(&schemas)
                }else{
                    let base=bind(&args[0],types,resolve)?;
                    let schema=ns::catalog_schema(base.ty).map_err(|_|error("STRUCT input required"))?;
                    inputs.push(base);
                    let mut fields=Vec::new();
                    for pair in args[1..].chunks_exact(2){
                        let Scalar::TextLiteral(name)=&pair[0]else{return Err(error("STRUCT requires named arguments"));};
                        let b=if matches!(&pair[1],Scalar::Literal(None)){
                            Bound{ty:LogicalType::BigInt,kind:Kind::Constant(vec![None])}
                        }else if let Scalar::Literal(Some(v))=&pair[1]{
                            bind(&Scalar::Cast(Box::new(pair[1].clone()),if i32::try_from(*v).is_ok(){LogicalType::Integer}else{LogicalType::BigInt},false),types,resolve)?
                        }else{bind(&pair[1],types,resolve)?};
                        fields.push(ns::Field{name:name.clone(),ty:ns::catalog_schema(b.ty).map_err(|_|error("unsupported STRUCT child type"))?});
                        inputs.push(b);
                    }
                    ns::struct_edit_plan(&schema,&fields,*f==Function::StructUpdate)
                }.map_err(|e|error(format!("STRUCT projection: {e:?}")))?;
                let ty=ns::intern_catalog_schema(&schema).map_err(|e|error(format!("STRUCT schema: {e:?}")))?;
                return Ok(Bound{ty,kind:Kind::StructProject(inputs,plan)});
            }
            if matches!(f,Function::StructExtract|Function::StructExtractAt){
                let input=bind(&args[0],types,resolve)?;
                let schema=crate::nested::catalog_schema(input.ty).map_err(|_|error("STRUCT or TUPLE schema required"))?;
                let tuple=matches!(&schema,crate::nested::NestedType::Tuple(_));
                let (index,child)=if *f==Function::StructExtractAt||tuple{
                    if !matches!(&args[1],Scalar::Literal(Some(_))|Scalar::WideLiteral(_)){
                        return Err(error("positional extraction requires a constant integer"));
                    }
                    let i=literal_text(&args[1]).flatten().and_then(|v|v.parse::<usize>().ok()).and_then(|v|v.checked_sub(1)).ok_or_else(||error("STRUCT index must be positive"))?;
                    (i,schema.field_at(i).map_err(|_|error("STRUCT index out of range"))?)
                }else{
                    let Scalar::TextLiteral(name)=&args[1]else{return Err(error("STRUCT_EXTRACT requires a constant field name"));};
                    schema.field(name).map_err(|_|error("unknown STRUCT field"))?
                };
                let ty=crate::nested::catalog_type(child).map_err(|_|error("unsupported STRUCT field type"))?;
                return Ok(Bound{ty,kind:Kind::StructExtract(Box::new(input),index)});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_7(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if matches!(f,Function::MapEntries|Function::MapFromEntries){
                let input=if matches!(&args[0],Scalar::Literal(None)){
                    let ty=LogicalType::map_type(LogicalType::BigInt,LogicalType::BigInt).ok_or_else(||error("MAP type"))?;
                    let ty=if *f==Function::MapEntries{ty}else{
                        let schema=crate::nested::catalog_schema(ty).and_then(|s|s.map_entries_type()).map_err(|_|error("MAP entries schema"))?;
                        crate::nested::catalog_type(&schema).map_err(|_|error("MAP entries schema"))?
                    };
                    Bound{ty,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                let schema=crate::nested::catalog_schema(input.ty).map_err(|_|error("MAP entries schema required"))?;
                let result=if *f==Function::MapEntries{
                    schema.map_entries_type().map_err(|_|error("MAP_ENTRIES requires MAP"))?
                }else{
                    use crate::nested::NestedType as T;
                    let T::List(row)=schema else{return Err(error("MAP_FROM_ENTRIES requires STRUCT list"));};
                    let T::Struct(fields)=*row else{return Err(error("MAP_FROM_ENTRIES requires STRUCT list"));};
                    if fields.len()!=2{return Err(error("MAP_FROM_ENTRIES requires two fields"));}
                    T::Map(Box::new(fields[0].ty.clone()),Box::new(fields[1].ty.clone()))
                };
                let ty=crate::nested::catalog_type(&result).map_err(|_|error("unsupported MAP entries result"))?;
                return Ok(Bound{ty,kind:Kind::MapEntries(Box::new(input),*f==Function::MapFromEntries)});
            }
            if *f==Function::Subscript{
                let base=bind(&args[0],types,resolve)?;
                let operation=if base.ty.is_map()||base.ty.is_nested()&&matches!(crate::nested::catalog_schema(base.ty),Ok(crate::nested::NestedType::Map(..))){Function::MapExtractValue}
                    else if base.ty.is_nested()&&matches!(crate::nested::catalog_schema(base.ty),Ok(crate::nested::NestedType::Struct(_)|crate::nested::NestedType::Tuple(_))){Function::StructExtract}
                    else{Function::Extract};
                return bind(&Scalar::ListCall(operation,args.clone()),types,resolve);
            }
            if matches!(f,Function::MapExtract|Function::MapExtractValue|Function::MapContains|Function::MapContainsEntry|Function::MapContainsValue|Function::MapKeys|Function::MapValues|Function::MapConcat){
                let default=LogicalType::map_type(LogicalType::BigInt,LogicalType::BigInt).ok_or_else(||error("MAP type"))?;
                if *f==Function::MapConcat{
                    let mut inputs=Vec::new();let mut ty=None;
                    for e in args{
                        if matches!(e,Scalar::Literal(None)){inputs.push(None);continue;}
                        let b=bind(e,types,resolve)?;
                        if !matches!(crate::nested::catalog_schema(b.ty),Ok(crate::nested::NestedType::Map(..))){return Err(error("MAP_CONCAT requires MAP inputs"));}
                        if ty.is_some_and(|t|t!=b.ty){return Err(error("MAP_CONCAT requires identical MAP child types"));}
                        ty=Some(b.ty);inputs.push(Some(b));
                    }
                    let ty=ty.unwrap_or(default);
                    let inputs=inputs.into_iter().map(|b|b.unwrap_or(Bound{ty,kind:Kind::Constant(vec![None])})).collect();
                    return Ok(Bound{ty,kind:Kind::MapAccess(*f,inputs)});
                }
                let map=if matches!(&args[0],Scalar::Literal(None)){Bound{ty:default,kind:Kind::Constant(vec![None])}}else{bind(&args[0],types,resolve)?};
                use crate::nested as ns;
                let schema=ns::catalog_schema(map.ty).map_err(|_|error("MAP function requires MAP input"))?;
                let ns::NestedType::Map(key_schema,value_schema)=schema else{return Err(error("MAP function requires MAP input"));};
                let key=ns::catalog_type(&key_schema).map_err(|_|error("unsupported MAP key type"))?;
                let value=ns::catalog_type(&value_schema).map_err(|_|error("unsupported MAP value type"))?;
                let mut inputs=vec![map];
                if matches!(f,Function::MapExtract|Function::MapExtractValue|Function::MapContains|Function::MapContainsEntry){
                    inputs.push(bind_map_child(&args[1],key,types,resolve)?);
                }
                if *f==Function::MapContainsValue{
                    inputs.push(bind_map_child(&args[1],value,types,resolve)?);
                }else if *f==Function::MapContainsEntry{
                    inputs.push(bind_map_child(&args[2],value,types,resolve)?);
                }
                let ty=match f{
                    Function::MapContains|Function::MapContainsEntry|Function::MapContainsValue=>LogicalType::Boolean,
                    Function::MapExtractValue=>value,
                    Function::MapKeys=>ns::catalog_type(&ns::NestedType::List(key_schema)).map_err(|_|error("MAP key LIST domain not implemented"))?,
                    _=>ns::catalog_type(&ns::NestedType::List(value_schema)).map_err(|_|error("MAP value LIST domain not implemented"))?,
                };
                return Ok(Bound{ty,kind:Kind::MapAccess(*f,inputs)});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_8(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if matches!(f,Function::Histogram|Function::MapConstruct|Function::MapCardinality){
                let mut bound=Vec::new();
                for e in args{
                    let b=if matches!(e,Scalar::Literal(None)){
                        let ty=if *f==Function::MapCardinality{LogicalType::map_type(LogicalType::BigInt,LogicalType::BigInt).ok_or_else(||error("MAP type"))?}else{LogicalType::BigIntList};
                        Bound{ty,kind:Kind::Constant(vec![None])}
                    }else{bind(e,types,resolve)?};
                    bound.push(b);
                }
                let ty=match f{
                    Function::Histogram=>LogicalType::map_type(crate::list::sequence_element(bound[0].ty).ok_or_else(||error("HISTOGRAM requires LIST input"))?,LogicalType::UBigInt).ok_or_else(||error("unsupported histogram type"))?,
                    Function::MapConstruct=>{
                        use crate::nested as ns;
                        let k=ns::catalog_schema(bound[0].ty).map_err(|_|error("MAP requires key LIST"))?;
                        let v=ns::catalog_schema(bound[1].ty).map_err(|_|error("MAP requires value LIST"))?;
                        let k=ns::sequence_child(&k).ok_or_else(||error("MAP requires key LIST"))?.clone();
                        let v=ns::sequence_child(&v).ok_or_else(||error("MAP requires value LIST"))?.clone();
                        ns::catalog_type(&ns::NestedType::Map(Box::new(k),Box::new(v))).map_err(|_|error("unsupported MAP type"))?
                    }
                    Function::MapCardinality if matches!(crate::nested::catalog_schema(bound[0].ty),Ok(crate::nested::NestedType::Map(..)))=>LogicalType::UBigInt,
                    _=>return Err(error("CARDINALITY requires MAP")),
                };
                return Ok(Bound{ty,kind:Kind::MapOperation(*f,bound)});
            }
            if *f==Function::ApproxCountDistinct{
                let input=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:LogicalType::BigIntList,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                if list_domain(input.ty).is_none(){return Err(error("approximate distinct count requires sequence input"));}
                return Ok(Bound{ty:LogicalType::BigInt,kind:Kind::SequenceApproxCountDistinct(Box::new(input))});
            }
            if matches!(f,Function::Distinct|Function::Unique){
                if let Ok(input)=bind(&args[0],types,resolve){
                    if input.ty.is_nested(){
                        use crate::nested as ns;
                        let schema=ns::catalog_schema(input.ty).map_err(|_|error("invalid recursive schema"))?;
                        let child=ns::sequence_child(&schema).ok_or_else(||error("LIST function requires a sequence"))?;
                        let ty=if *f==Function::Unique{LogicalType::UBigInt}else{
                            ns::catalog_type(&ns::NestedType::List(Box::new(child.clone()))).map_err(|_|error("recursive LIST result type"))?
                        };
                        return Ok(Bound{ty,kind:Kind::RecursiveKeyOp(Box::new(input),*f,false,false)});
                    }
                }
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_9(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if matches!(f,Function::Count|Function::Unique){
                let input=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:LogicalType::BigIntList,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                if list_domain(input.ty).is_none(){return Err(error("LIST count requires sequence input"));}
                let unique=*f==Function::Unique;
                return Ok(Bound{ty:if unique{LogicalType::UBigInt}else{LogicalType::BigInt},kind:Kind::SequenceCount(Box::new(input),unique)});
            }
            if matches!(f,Function::Sort|Function::ReverseSort|Function::GradeUp){
                let input=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:LogicalType::BigIntList,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                let domain=if input.ty.is_nested(){
                    use crate::nested as ns;
                    let schema=ns::catalog_schema(input.ty).map_err(|_|error("invalid recursive schema"))?;
                    let child=ns::sequence_child(&schema).ok_or_else(||error("LIST sort requires sequence input"))?;
                    ns::catalog_type(&ns::NestedType::List(Box::new(child.clone()))).map_err(|_|error("recursive LIST result type"))?
                }else{list_domain(input.ty).ok_or_else(||error("LIST sort requires sequence input"))?};
                let option=|i:usize|->Result<Option<String>,DatabaseError>{
                    match args.get(i){
                        None=>Ok(None),
                        Some(Scalar::TextLiteral(v))=>Ok(Some(v.trim().to_ascii_uppercase())),
                        _=>Err(error("LIST sort options must be constant strings")),
                    }
                };
                let reverse=*f==Function::ReverseSort;
                let descending=if reverse{true}else{
                    match option(1)?.as_deref(){
                        None|Some("ASC"|"ASCENDING"|"ORDER_DEFAULT")=>false,
                        Some("DESC"|"DESCENDING")=>true,
                        _=>return Err(error("invalid LIST sort direction")),
                    }
                };
                let null_first=match option(if reverse{1}else{2})?.as_deref(){
                    None|Some("NULLS LAST"|"NULLS_LAST"|"ORDER_DEFAULT")=>false,
                    Some("NULLS FIRST"|"NULLS_FIRST")=>true,
                    _=>return Err(error("invalid LIST NULL ordering")),
                };
                let grade=*f==Function::GradeUp;
                let ty=if grade{LogicalType::BigIntList}else{domain};
                if input.ty.is_nested(){
                    return Ok(Bound{ty,kind:Kind::RecursiveKeyOp(Box::new(input),*f,descending,null_first)});
                }
                return Ok(Bound{ty,kind:Kind::SequenceOrder(Box::new(input),descending,null_first,grade)});
            }
            if matches!(f,Function::ListValue|Function::ArrayValue){
                let outer=|n:&Name|resolve(n);
                let mut bound=Vec::with_capacity(args.len());
                let mut element=None;
                for e in args{
                    if matches!(e,Scalar::Literal(None)){bound.push(None);continue;}
                    // Integral literal tokens are not fixed-point literals.
                    let b=if matches!(e,Scalar::Literal(Some(_))){
                        bind(&Scalar::Cast(Box::new(e.clone()),LogicalType::BigInt,false),types,resolve)?
                    }else{aggregate_input(e,types,&outer)?};
                    let t=if b.ty.signed(){LogicalType::BigInt}else{b.ty};
                    if crate::list::lambda_output_domain(t).is_none(){
                        crate::nested::catalog_schema(t).map_err(|_|error("unsupported sequence element domain"))?;
                    }
                    element=Some(if let Some(prev)=element{construct_common(prev,t)?}else{t});
                    bound.push(Some(b));
                }
                let element=element.unwrap_or(LogicalType::BigInt);
                let mut inputs=Vec::with_capacity(bound.len());
                for b in bound{
                    inputs.push(match b{
                        None=>Bound{ty:element,kind:Kind::Constant(vec![None;wide::width(&[element])])},
                        Some(b)=>construct_cast(b,element)?,
                    });
                }
                let dim=(*f==Function::ArrayValue).then_some(args.len() as u32);
                if let Some(ty)=crate::list::sequence_construct_type(element,dim){
                    return Ok(Bound{ty,kind:Kind::SequenceConstruct(inputs)});
                }
                let child=crate::nested::catalog_schema(element).map_err(|_|error("unsupported recursive sequence element"))?;
                let schema=if let Some(n)=dim{crate::nested::NestedType::Array(Box::new(child),n)}else{crate::nested::NestedType::List(Box::new(child))};
                let ty=crate::nested::intern_catalog_schema(&schema).map_err(|e|error(format!("recursive sequence: {e:?}")))?;
                return Ok(Bound{ty,kind:Kind::RecursiveConstruct(inputs)});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_10(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if matches!(f,Function::Range|Function::GenerateSeries){
                let mut bound=Vec::with_capacity(3);
                let constant=|v|Bound{ty:LogicalType::BigInt,kind:Kind::Constant(vec![Some(v)])};
                if args.len()==1{bound.push(constant(0));}
                for e in args{
                    bound.push(bind(&Scalar::Cast(Box::new(e.clone()),LogicalType::BigInt,false),types,resolve)?);
                }
                if bound.len()==2{bound.push(constant(1));}
                return Ok(Bound{ty:LogicalType::BigIntList,kind:Kind::IntegerRange(bound,*f==Function::GenerateSeries)});
            }
            if let Function::Comparison(op)=f{
                let local=|n:&Name|resolve(n);
                let mut a=aggregate_input(&args[0],types,&local)?;
                let mut b=aggregate_input(&args[1],types,&local)?;
                if matches!(&args[0],Scalar::Literal(None)){
                    a=Bound{ty:b.ty,kind:Kind::Constant(vec![None;wide::width(&[b.ty])])};
                }
                if matches!(&args[1],Scalar::Literal(None)){
                    b=Bound{ty:a.ty,kind:Kind::Constant(vec![None;wide::width(&[a.ty])])};
                }
                let ae=is_enum_type(a.ty);let be=is_enum_type(b.ty);
                if ae||be{
                    if a.ty==b.ty&&ae{
                        return Ok(Bound{ty:LogicalType::Boolean,kind:Kind::Comparison(*op,Box::new(a),Box::new(b))});
                    }
                    if !(ae||a.ty==LogicalType::Varchar)||!(be||b.ty==LogicalType::Varchar){
                        return Err(error("ENUM comparison requires ENUM or VARCHAR"));
                    }
                    if ae{a=Bound{ty:LogicalType::Varchar,kind:Kind::EnumCast(Box::new(a),false)};}
                    if be{b=Bound{ty:LogicalType::Varchar,kind:Kind::EnumCast(Box::new(b),false)};}
                }
                // Compare exact signed integers and DECIMAL using the
                // rational comparison below. No rounding to a narrow type.
                let exact=|t:LogicalType|t.signed()||t.is_decimal();
                if a.ty.is_float()&&!b.ty.is_float(){
                    if let Some(text)=literal_text(&args[1]){b=constant(a.ty,text.as_deref(),false)?;}
                }
                if b.ty.is_float()&&!a.ty.is_float(){
                    if let Some(text)=literal_text(&args[0]){a=constant(b.ty,text.as_deref(),false)?;}
                }
                if !((exact(a.ty)&&exact(b.ty))||(a.ty.is_float()&&b.ty.is_float())||
                    (a.ty==b.ty&&matches!(a.ty,LogicalType::Varchar|LogicalType::Boolean|LogicalType::BitString|
                        LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::TimestampS|
                        LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz))){
                    return Err(error("unsupported scalar comparison; use explicit CAST"));
                }
                return Ok(Bound{ty:LogicalType::Boolean,kind:Kind::Comparison(*op,Box::new(a),Box::new(b))});
            }
            if let Function::IsNull(not)=f{
                let local=|n:&Name|resolve(n);
                let a=aggregate_input(&args[0],types,&local)?;
                return Ok(Bound{ty:LogicalType::Boolean,kind:Kind::IsNull(Box::new(a),*not)});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_11(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if *f==Function::Reduce{
                let (Scalar::TextLiteral(acc),Scalar::TextLiteral(elem),Scalar::TextLiteral(index))=(&args[1],&args[2],&args[3])else{return Err(error("invalid reduce lambda parameters"));};
                let list=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:LogicalType::BigIntList,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                let child=lambda_child_type(list.ty).ok_or_else(||error("LIST_REDUCE requires sequence input"))?;
                let outer=|n:&Name|resolve(n);
                let initial=if let Some(e)=args.get(5){
                    Some(if matches!(e,Scalar::Literal(None)){
                        Bound{ty:child,kind:Kind::Constant(vec![None;wide::width(&[child])])}
                    }else{aggregate_input(e,types,&outer)?})
                }else{None};
                let local=|name:&Name|->Result<ColumnRef,DatabaseError>{
                    if name.qualifier.is_none(){
                        if &name.column==acc{return Ok(ColumnRef{relation:0,column:0});}
                        if &name.column==elem{return Ok(ColumnRef{relation:0,column:1});}
                        if !index.is_empty()&& &name.column==index{return Ok(ColumnRef{relation:0,column:2});}
                    }
                    Err(error("unknown reduce lambda parameter"))
                };
                let accumulator=initial.as_ref().map_or(child,|v|v.ty);
                if lambda_result_list(accumulator).is_none(){
                    return Err(error("unsupported LIST_REDUCE accumulator type"));
                }
                let mut local_types=vec![accumulator,child];
                if !index.is_empty(){local_types.push(LogicalType::BigInt);}
                let body=if matches!(&args[4],Scalar::Literal(None)){
                    Bound{ty:accumulator,kind:Kind::Constant(vec![None;wide::width(&[accumulator])])}
                }else{aggregate_input(&args[4],&local_types,&local)?};
                // This first implementation requires a stable accumulator
                // domain. Explicit casts avoid silent narrowing or rounding.
                if body.ty!=accumulator{return Err(error("LIST_REDUCE lambda must return accumulator type; use explicit CAST"));}
                return Ok(Bound{ty:accumulator,kind:Kind::LambdaReduce(Box::new(list),Box::new(body),initial.map(Box::new),!index.is_empty())});
            }
            if matches!(f,Function::Transform|Function::Filter){
                let (Scalar::TextLiteral(param),Scalar::TextLiteral(index))=(&args[1],&args[2])else{return Err(error("invalid lambda parameters"));};
                let list=if matches!(&args[0],Scalar::Literal(None)){
                    Bound{ty:LogicalType::BigIntList,kind:Kind::Constant(vec![None])}
                }else{bind(&args[0],types,resolve)?};
                let child=lambda_child_type(list.ty).ok_or_else(||error("LIST_TRANSFORM requires sequence input"))?;
                let mut local_types=vec![child];
                if !index.is_empty(){local_types.push(LogicalType::BigInt);}
                let local=|name:&Name|->Result<ColumnRef,DatabaseError>{
                    if name.qualifier.is_none(){
                        if &name.column==param{return Ok(ColumnRef{relation:0,column:0});}
                        if !index.is_empty()&& &name.column==index{return Ok(ColumnRef{relation:0,column:1});}
                    }
                    Err(error("unknown lambda parameter; outer references not yet supported"))
                };
                let body=aggregate_input(&args[3],&local_types,&local)?;
                let filter=*f==Function::Filter;
                let body=if filter&&matches!(&args[3],Scalar::Literal(None)){
                    Bound{ty:LogicalType::Boolean,kind:Kind::Constant(vec![None])}
                }else{body};
                let ty=if filter{
                    if body.ty!=LogicalType::Boolean{return Err(error("LIST_FILTER requires BOOLEAN predicate"));}
                    if list.ty.is_nested(){
                        let schema=crate::nested::catalog_schema(list.ty).map_err(|_|error("invalid recursive schema"))?;
                        let child=crate::nested::sequence_child(&schema).ok_or_else(||error("invalid recursive LIST type"))?;
                        crate::nested::catalog_type(&crate::nested::NestedType::List(Box::new(child.clone()))).map_err(|_|error("invalid recursive LIST result"))?
                    }else{list_domain(list.ty).ok_or_else(||error("invalid LIST type"))?}
                }else{lambda_result_list(body.ty).ok_or_else(||error("lambda result requires a supported homogeneous element type"))?};
                return Ok(Bound{ty,kind:Kind::LambdaTransform(Box::new(list),Box::new(body),!index.is_empty(),filter)});
            }
            if matches!(f,Function::Resize|Function::Select|Function::Where){
                let list=if matches!(&args[0],Scalar::Literal(None)){None}else{Some(bind(&args[0],types,resolve)?)};
                let recursive=list.as_ref().map(|b|b.ty.is_nested()).unwrap_or(false);
                let child=if recursive{
                    let schema=crate::nested::catalog_schema(list.as_ref().expect("checked input").ty).map_err(|_|error("invalid recursive schema"))?;
                    Some(crate::nested::sequence_child(&schema).ok_or_else(||error("LIST operation requires sequence input"))?.clone())
                }else{None};
                let ty=if let Some(c)=&child{
                    crate::nested::catalog_type(&crate::nested::NestedType::List(Box::new(c.clone()))).map_err(|_|error("recursive LIST result type"))?
                }else{list.as_ref().map(|b|list_domain(b.ty).ok_or_else(||error("LIST operation requires sequence input"))).transpose()?.unwrap_or(LogicalType::BigIntList)};

                let list=list.unwrap_or(Bound{ty,kind:Kind::Constant(vec![None])});
                if matches!(f,Function::Select|Function::Where){
                    let mask=*f==Function::Where;
                    let arg_ty=if mask{LogicalType::BoolList}else{LogicalType::BigIntList};
                    let indices=if matches!(&args[1],Scalar::Literal(None)){
                        Bound{ty:arg_ty,kind:Kind::Constant(vec![None])}
                    }else if mask&&matches!(&args[1],Scalar::Cast(inner,t,false) if t.is_bigint_sequence()&&matches!(inner.as_ref(),Scalar::TextLiteral(v) if crate::list::parse(v).is_ok_and(|v|v.iter().all(Option::is_none)))){
                        // Empty and all-NULL bracket literals are initially
                        // inferred as BIGINT[]. Context supplies BOOLEAN[].
                        bind(&Scalar::Cast(Box::new(args[1].clone()),arg_ty,false),types,resolve)?
                    }else{bind(&args[1],types,resolve)?};
                    if mask&&!indices.ty.is_bool_sequence(){return Err(error("LIST_WHERE requires BOOLEAN mask"));}
                    if !mask&&!indices.ty.is_bigint_sequence(){return Err(error("LIST_SELECT requires BIGINT indices"));}
                    if recursive{return Ok(Bound{ty,kind:Kind::RecursiveSelection(*f,vec![list,indices])});}
                    return Ok(Bound{ty,kind:Kind::SequenceSelect(Box::new(list),Box::new(indices),mask)});
                }
                let size=bind(&Scalar::Cast(Box::new(args[1].clone()),LogicalType::BigInt,false),types,resolve)?;
                if let Some(child)=child{
                    use crate::nested as ns;
                    let element=ns::catalog_type(&child).map_err(|_|error("unsupported recursive child"))?;
                    let fill=if args.len()==2||matches!(&args[2],Scalar::Literal(None)){
                        Bound{ty:element,kind:Kind::Constant(vec![None;wide::width(&[element])])}
                    }else{
                        let b=bind(&args[2],types,resolve)?;
                        if ns::catalog_schema(b.ty).ok().as_ref()!=Some(&child){return Err(error("recursive LIST_RESIZE fill schema mismatch; use explicit CAST"));}
                        b
                    };
                    return Ok(Bound{ty,kind:Kind::RecursiveSelection(*f,vec![list,size,fill])});
                }
                let element=crate::list::sequence_element(ty).ok_or_else(||error("invalid LIST element type"))?;
                let fill=if args.len()==2||matches!(&args[2],Scalar::Literal(None)){
                    Bound{ty:element,kind:Kind::Constant(vec![None;wide::width(&[element])])}
                }else{
                    let b=bind(&args[2],types,resolve)?;
                    if b.ty==element{b}
                    else if (numeric_type(element)||integer_type(element))&&(numeric_type(b.ty)||integer_type(b.ty)){
                        bind(&Scalar::Cast(Box::new(args[2].clone()),element,false),types,resolve)?
                    }else{return Err(error("LIST_RESIZE fill type mismatch; use explicit CAST"));}
                };
                return Ok(Bound{ty,kind:Kind::SequenceResize(Box::new(list),Box::new(size),Box::new(fill))});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_12(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if *f==Function::CrossProduct{
                let a=if matches!(&args[0],Scalar::Literal(None)){None}else{Some(bind(&args[0],types,resolve)?)};
                let b=if matches!(&args[1],Scalar::Literal(None)){None}else{Some(bind(&args[1],types,resolve)?)};
                for x in a.iter().chain(b.iter()){
                    if !crate::list::vector_numeric(x.ty){return Err(error("ARRAY_CROSS_PRODUCT requires numeric operands"));}
                    if x.ty.array_length().is_some_and(|n|n!=3){return Err(error("ARRAY_CROSS_PRODUCT requires dimension 3"));}
                }
                let ty=if a.iter().chain(b.iter()).next().is_some()&&a.iter().chain(b.iter()).all(|x|x.ty.float_element()==Some(LogicalType::Float)){
                    LogicalType::FloatArray(3)
                }else{LogicalType::DoubleArray(3)};
                let a=a.unwrap_or(Bound{ty,kind:Kind::Constant(vec![None])});
                let b=b.unwrap_or(Bound{ty,kind:Kind::Constant(vec![None])});
                return Ok(Bound{ty,kind:Kind::VectorCross(Box::new(a),Box::new(b))});
            }
            if f.is_vector_fold(){
                let a=if matches!(&args[0],Scalar::Literal(None)){None}else{Some(bind(&args[0],types,resolve)?)};
                let b=if matches!(&args[1],Scalar::Literal(None)){None}else{Some(bind(&args[1],types,resolve)?)};
                if a.iter().chain(b.iter()).any(|x|!crate::list::vector_numeric(x.ty)){
                    return Err(error("vector function requires numeric LIST or ARRAY operands"));
                }
                if let (Some(a),Some(b))=(&a,&b){
                    if let (Some(x),Some(y))=(a.ty.array_length(),b.ty.array_length()){
                        if x!=y{return Err(error("vector dimensions must be equal"));}
                    }
                }
                let ty=if a.iter().chain(b.iter()).next().is_some()&&a.iter().chain(b.iter()).all(|x|x.ty.float_element()==Some(LogicalType::Float)){
                    LogicalType::Float
                }else{LogicalType::Double};
                let null_ty=if ty==LogicalType::Float{LogicalType::FloatList}else{LogicalType::DoubleList};
                let a=a.unwrap_or(Bound{ty:null_ty,kind:Kind::Constant(vec![None])});
                let b=b.unwrap_or(Bound{ty:null_ty,kind:Kind::Constant(vec![None])});
                return Ok(Bound{ty,kind:Kind::VectorFold(*f,Box::new(a),Box::new(b))});
            }
            if matches!(f,Function::HasAny|Function::HasAll|Function::Intersect){
                let a=if matches!(&args[0],Scalar::Literal(None)){None}else{Some(bind(&args[0],types,resolve)?)};
                let b=if matches!(&args[1],Scalar::Literal(None)){None}else{Some(bind(&args[1],types,resolve)?)};
                if a.iter().chain(b.iter()).any(|x|x.ty.is_nested()){
                    use crate::nested as ns;
                    let schema=ns::catalog_schema(a.as_ref().filter(|x|x.ty.is_nested()).or(b.as_ref()).ok_or_else(||error("missing recursive operand"))?.ty)
                        .map_err(|_|error("invalid recursive schema"))?;
                    let child=ns::sequence_child(&schema).ok_or_else(||error("LIST set operation requires sequence operands"))?;
                    for operand in a.iter().chain(b.iter()){
                        let other=ns::catalog_schema(operand.ty).map_err(|_|error("invalid sequence schema"))?;
                        if ns::sequence_child(&other)!=Some(child){return Err(error("LIST element schemas must match; use explicit CAST"));}
                    }
                    let domain=ns::catalog_type(&ns::NestedType::List(Box::new(child.clone()))).map_err(|_|error("recursive LIST result type"))?;
                    let a=a.unwrap_or(Bound{ty:domain,kind:Kind::Constant(vec![None])});
                    let b=b.unwrap_or(Bound{ty:domain,kind:Kind::Constant(vec![None])});
                    let ty=if *f==Function::Intersect{domain}else{LogicalType::Boolean};
                    return Ok(Bound{ty,kind:Kind::RecursiveSetOp(*f,Box::new(a),Box::new(b))});
                }
                let domain=a.as_ref().or(b.as_ref()).map(|b|list_domain(b.ty).ok_or_else(||error("LIST set operation requires sequence operands"))).transpose()?.unwrap_or(LogicalType::BigIntList);
                if a.iter().chain(b.iter()).any(|b|list_domain(b.ty)!=Some(domain)){return Err(error("LIST element types must match; use explicit CAST"));}
                let a=a.unwrap_or(Bound{ty:domain,kind:Kind::Constant(vec![None])});
                let b=b.unwrap_or(Bound{ty:domain,kind:Kind::Constant(vec![None])});
                let ty=if *f==Function::Intersect{domain}else{LogicalType::Boolean};
                return Ok(Bound{ty,kind:Kind::SequenceSet(*f,Box::new(a),Box::new(b),domain)});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_13(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if matches!(f,Function::Position|Function::Contains){
                let list=if matches!(&args[0],Scalar::Literal(None)){None}else{Some(bind(&args[0],types,resolve)?)};
                let domain=if let Some(b)=&list{
                    list_domain(b.ty).ok_or_else(||error("LIST search requires sequence input"))?
                }else if matches!(&args[1],Scalar::Literal(None)){LogicalType::BigIntList}
                else{
                    let b=bind(&args[1],types,resolve)?;
                    match b.ty{
                        LogicalType::Varchar=>LogicalType::TextList,
                        LogicalType::Boolean=>LogicalType::BoolList,
                        LogicalType::Float=>LogicalType::FloatList,
                        LogicalType::Double=>LogicalType::DoubleList,
                        LogicalType::Decimal(d)=>LogicalType::DecimalList(d),
                        t if integer_type(t)=>LogicalType::BigIntList,
                        _=>return Err(error("unsupported LIST element domain")),
                    }
                };
                let element=crate::list::sequence_element(domain).ok_or_else(||error("invalid LIST element type"))?;
                let list=list.unwrap_or(Bound{ty:domain,kind:Kind::Constant(vec![None])});
                let value=if matches!(&args[1],Scalar::Literal(None)){
                    Bound{ty:element,kind:Kind::Constant(vec![None;wide::width(&[element])])}
                }else{
                    let b=bind(&args[1],types,resolve)?;
                    if b.ty==element{b}
                    else if (numeric_type(element)||integer_type(element))&&(numeric_type(b.ty)||integer_type(b.ty)){
                        // Require an explicit cast rather than accidentally
                        // rounding a needle into an equal stored coordinate.
                        if integer_type(element)&&integer_type(b.ty)||element==LogicalType::Double&&b.ty==LogicalType::Float{
                            bind(&Scalar::Cast(Box::new(args[1].clone()),element,false),types,resolve)?
                        }else if matches!(&args[1],Scalar::Literal(Some(_))|Scalar::WideLiteral(_))&&integer_type(element){
                            bind(&Scalar::Cast(Box::new(args[1].clone()),element,false),types,resolve)?
                        }else{return Err(error("LIST search requires explicit CAST to element type"));}
                    }else{return Err(error("LIST search element type mismatch"));}
                };
                let ty=if *f==Function::Position{LogicalType::BigInt}else{LogicalType::Boolean};
                return Ok(Bound{ty,kind:Kind::SequenceSearch(*f,Box::new(list),Box::new(value),domain)});
            }
            if matches!(f,Function::Append|Function::Prepend){
                let prepend=*f==Function::Prepend;
                let (list_expr,element_expr)=if prepend{(&args[1],&args[0])}else{(&args[0],&args[1])};
                let list=if matches!(list_expr,Scalar::Literal(None)){None}else{Some(bind(list_expr,types,resolve)?)};
                // For an untyped NULL list, infer the existing homogeneous
                // domain from the element rather than treating NULL as BIGINT[].
                let ty=if let Some(b)=&list{
                    list_domain(b.ty).ok_or_else(||error("LIST append/prepend requires a sequence"))?
                }else if matches!(element_expr,Scalar::Literal(None)){
                    LogicalType::BigIntList
                }else{
                    let b=bind(element_expr,types,resolve)?;
                    match b.ty{
                        LogicalType::Varchar=>LogicalType::TextList,
                        LogicalType::Boolean=>LogicalType::BoolList,
                        LogicalType::Float=>LogicalType::FloatList,
                        LogicalType::Double=>LogicalType::DoubleList,
                        LogicalType::Decimal(d) if !matches!(element_expr,Scalar::Literal(Some(_))|Scalar::WideLiteral(_))=>LogicalType::DecimalList(d),
                        t if integer_type(t)||t.is_decimal()=>LogicalType::BigIntList,
                        _=>return Err(error("unsupported LIST element domain")),
                    }
                };
                let element=crate::list::sequence_element(ty).ok_or_else(||error("invalid LIST type"))?;
                let list=list.unwrap_or(Bound{ty,kind:Kind::Constant(vec![None])});
                let value=if matches!(element_expr,Scalar::Literal(None)){
                    Bound{ty:element,kind:Kind::Constant(vec![None;wide::width(&[element])])}
                }else{
                    let b=bind(element_expr,types,resolve)?;
                    if b.ty==element{b}
                    else if (numeric_type(element)||integer_type(element))&&(numeric_type(b.ty)||integer_type(b.ty)){
                        bind(&Scalar::Cast(Box::new(element_expr.clone()),element,false),types,resolve)?
                    }else{return Err(error("LIST element type mismatch; use explicit CAST"));}
                };
                return Ok(Bound{ty,kind:Kind::SequencePush(Box::new(list),Box::new(value),prepend)});
            }
            if *f==Function::Slice&&!matches!(&args[0],Scalar::Literal(None)){
                let base=bind(&args[0],types,resolve)?;
                if base.ty.is_nested(){
                    use crate::nested as ns;
                    let schema=ns::catalog_schema(base.ty).map_err(|_|error("invalid recursive schema"))?;
                    let child=ns::sequence_child(&schema).ok_or_else(||error("LIST_SLICE requires a sequence"))?;
                    let ty=ns::catalog_type(&ns::NestedType::List(Box::new(child.clone()))).map_err(|_|error("recursive LIST result type"))?;
                    let mut inputs=vec![base];
                    for e in &args[1..]{inputs.push(bind(&Scalar::Cast(Box::new(e.clone()),LogicalType::BigInt,false),types,resolve)?);}
                    return Ok(Bound{ty,kind:Kind::RecursiveSelection(*f,inputs)});
                }
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_stage_14(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Option<Bound>,DatabaseError>{
    #[allow(unused_imports)]
    use crate::list::{Function,list_domain};
    // A stage returns None only if no overload was selected.
    // The local closure preserves all existing early return/error paths.
    let mut matched=true;
    let result=(||->Result<Bound,DatabaseError>{
            if matches!(f,Function::Concat|Function::StrictConcat|Function::Slice){
                let count=if *f==Function::Slice{1}else{args.len()};
                let mut bound=Vec::with_capacity(args.len());
                let mut domain=None;
                for e in &args[..count]{
                    if matches!(e,Scalar::Literal(None)){bound.push(None);continue;}
                    let b=bind(e,types,resolve)?;
                    let t=list_domain(b.ty).ok_or_else(||error("LIST operation requires sequence input"))?;
                    if domain.is_some_and(|d|d!=t){return Err(error("LIST element types must match; use explicit CAST"));}
                    domain=Some(t);bound.push(Some(b));
                }
                let ty=domain.unwrap_or(LogicalType::BigIntList);
                let mut bound=bound.into_iter().map(|b|b.unwrap_or(Bound{ty,kind:Kind::Constant(vec![None])})).collect::<Vec<_>>();
                if *f==Function::Slice{
                    for e in &args[1..]{
                        bound.push(bind(&Scalar::Cast(Box::new(e.clone()),LogicalType::BigInt,false),types,resolve)?);
                    }
                }
                return Ok(Bound{ty,kind:Kind::SequenceEdit(*f,bound)});
            }
        matched=false;
        Err(QueryError::InvalidBindings.into())
    })();
    if matched{result.map(Some)}else{Ok(None)}
}
#[inline(never)]
fn bind_list_fallback(f:&crate::list::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    use crate::list::{Function,list_domain};
    Ok({
            let first=if matches!(args.first(),Some(Scalar::Literal(None))){None}else{Some(bind(&args[0],types,resolve)?)};
            if first.as_ref().is_some_and(|b|b.ty.is_ubigint_sequence()){
                let ty=match f{
                    Function::Length=>LogicalType::BigInt,
                    Function::Extract|Function::Min|Function::Max=>LogicalType::UBigInt,
                    Function::Sum=>LogicalType::HugeInt,Function::Avg=>LogicalType::Double,
                    Function::Distinct|Function::Reverse=>LogicalType::UBigIntList,
                    _=>return Err(error("UBIGINT LIST overload not yet supported")),
                };
                let mut bound=vec![first.expect("checked input")];
                if *f==Function::Extract{bound.push(bind(&Scalar::Cast(Box::new(args[1].clone()),LogicalType::BigInt,false),types,resolve)?);}
                return Ok(Bound{ty,kind:Kind::UnsignedSequenceCall(*f,bound)});
            }
            if let Some(element)=first.as_ref().and_then(|b|b.ty.decimal_element()){
                use crate::list::Function;
                let ty=match f{
                    Function::Length=>LogicalType::BigInt,
                    Function::Extract|Function::Min|Function::Max=>LogicalType::Decimal(element),
                    Function::Sum=>LogicalType::Decimal(crate::numeric::DecimalType::new(38,element.scale()).map_err(|_|error("invalid DECIMAL SUM type"))?),
                    Function::Avg=>LogicalType::Double,
                    Function::Sort|Function::Distinct|Function::Reverse=>LogicalType::DecimalList(element),
                    _=>return Err(error("DECIMAL LIST function overload not yet supported"))
                };
                let mut bound=vec![first.expect("checked input")];
                if *f==Function::Extract{
                    bound.push(bind(&Scalar::Cast(Box::new(args[1].clone()),LogicalType::BigInt,false),types,resolve)?);
                }
                return Ok(Bound{ty,kind:Kind::DecimalSequenceCall(*f,bound)});
            }
            if let Some(element)=first.as_ref().and_then(|b|b.ty.float_element()){
                use crate::list::Function;
                let ty=match f{
                    Function::Length=>LogicalType::BigInt,
                    Function::Extract|Function::Min|Function::Max=>element,
                    Function::Sum|Function::Avg=>LogicalType::Double,
                    Function::Sort|Function::Distinct|Function::Reverse=>if element==LogicalType::Float{LogicalType::FloatList}else{LogicalType::DoubleList},
                    _=>return Err(error("floating LIST function overload not yet supported"))
                };
                let mut bound=vec![first.expect("checked input")];
                if *f==Function::Extract{
                    bound.push(bind(&Scalar::Cast(Box::new(args[1].clone()),LogicalType::BigInt,false),types,resolve)?);
                }
                return Ok(Bound{ty,kind:Kind::FloatSequenceCall(*f,bound)});
            }
            if first.as_ref().is_some_and(|b|b.ty.is_bool_sequence()){
                use crate::list::Function;
                let ty=match f{
                    Function::Length=>LogicalType::BigInt,Function::Extract|Function::Contains|Function::Min|Function::Max=>LogicalType::Boolean,
                    Function::Sort|Function::Distinct|Function::Reverse=>LogicalType::BoolList,
                    _=>return Err(error("BOOLEAN LIST function overload not yet supported"))
                };
                let mut bound=vec![first.expect("checked input")];
                if *f==Function::Extract{
                    bound.push(bind(&Scalar::Cast(Box::new(args[1].clone()),LogicalType::BigInt,false),types,resolve)?);
                }else if *f==Function::Contains{
                    let b=if matches!(&args[1],Scalar::Literal(None)){Bound{ty:LogicalType::Boolean,kind:Kind::Constant(vec![None])}}
                    else{bind(&args[1],types,resolve)?};
                    if b.ty!=LogicalType::Boolean{return Err(error("BOOLEAN LIST membership requires BOOLEAN"));}
                    bound.push(b);
                }
                return Ok(Bound{ty,kind:Kind::BoolSequenceCall(*f,bound)});
            }
            if let Some(first)=first.filter(|b|b.ty.is_text_sequence()){
                use crate::list::Function;
                let ty=match f{
                    Function::Length=>LogicalType::BigInt,
                    Function::Extract|Function::Min|Function::Max=>LogicalType::Varchar,
                    Function::Contains=>LogicalType::Boolean,
                    Function::Sort|Function::Distinct|Function::Reverse=>LogicalType::TextList,
                    _=>return Err(error("VARCHAR LIST function overload not yet supported"))
                };
                let mut bound=vec![first];
                if *f==Function::Extract{
                    let b=bind(&Scalar::Cast(Box::new(args[1].clone()),LogicalType::BigInt,false),types,resolve)?;
                    bound.push(b);
                }else if *f==Function::Contains{
                    let b=if matches!(&args[1],Scalar::Literal(None)){
                        Bound{ty:LogicalType::Varchar,kind:Kind::Constant(vec![None])}
                    }else{bind(&args[1],types,resolve)?};
                    if b.ty!=LogicalType::Varchar{return Err(error("VARCHAR LIST membership requires VARCHAR"));}
                    bound.push(b);
                }
                return Ok(Bound{ty,kind:Kind::TextSequenceCall(*f,bound)});
            }
            let mut bound=Vec::new();
            for (i,e) in args.iter().enumerate(){
                let target=f.input_type(i);
                let b=if matches!(e,Scalar::Literal(None)){
                    Bound{ty:target,kind:Kind::Constant(vec![None])}
                }else if target==LogicalType::BigInt{
                    bind(&Scalar::Cast(Box::new(e.clone()),target,false),types,resolve)?
                }else{bind(e,types,resolve)?};
                if b.ty!=target&&!(target==LogicalType::BigIntList&&b.ty.is_bigint_sequence()){return Err(error("LIST function requires BIGINT[] or BIGINT argument"));}
                bound.push(b);
            }
            Bound{ty:f.result_type(),kind:Kind::ListCall(*f,bound)}
    })
}
// Foreign overloads use exact domains; only untyped literal arguments
// may be converted during binding. No arbitrary implicit cast is invented.
fn bound_foreign_cast(input:Bound,spec:std::sync::Arc<crate::bindings::foreign_scalar::CastSpec>,try_cast:bool)->Bound{
    let ty=spec.target;
    let callback:std::sync::Arc<crate::bindings::foreign_scalar::ScalarCallback>=
        std::sync::Arc::new(move |_,rows|(spec.call)(try_cast,rows));
    Bound{ty,kind:Kind::ForeignScalar(callback,vec![input])}
}
fn bind_foreign_scalar(name:&str,args:&[Scalar],types:&[LogicalType],
    resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    let candidates=crate::bindings::foreign_scalar::candidates(name,args.len());
    if candidates.is_empty(){return Err(error(format!("no matching foreign scalar overload: {name}")));}
    // Bind argument subexpressions exactly once; a candidate search must
    // not repeatedly execute user bind callbacks on nested functions.
    let mut inputs=args.iter().map(|arg|{
        if matches!(arg,Scalar::Literal(None)){Ok(None)}
        else{bind(arg,types,resolve).map(Some)}
    }).collect::<Result<Vec<_>,DatabaseError>>()?;
    enum Conversion{
        Exact,Null(LogicalType),
        NativeLiteral(Bound),
        Foreign(std::sync::Arc<crate::bindings::foreign_scalar::CastSpec>),
    }
    let mut best=None;let mut ambiguous=false;
    for spec in candidates{
        let mut plan=Vec::with_capacity(args.len());
        let mut cost=0u64;let mut conversions=0usize;
        for (i,arg) in args.iter().enumerate(){
            let Some(target)=spec.parameter(i)else{break;};
            let conversion=match &inputs[i]{
                None=>{conversions+=1;cost=cost.saturating_add(2);Conversion::Null(target)}
                Some(b) if b.ty==target=>Conversion::Exact,
                Some(b)=>{
                    if let Some(cast)=crate::bindings::foreign_scalar::cast(b.ty,target){
                        if cast.implicit_cost<0{break;}
                        conversions+=1;cost=cost.saturating_add(1+cast.implicit_cost as u64);
                        Conversion::Foreign(cast)
                    }else if literal_text(arg).is_some(){
                        let Ok(converted)=bind(&Scalar::Cast(Box::new(arg.clone()),target,false),types,resolve)else{break;};
                        if converted.ty!=target{break;}
                        conversions+=1;cost=cost.saturating_add(1);
                        Conversion::NativeLiteral(converted)
                    }else{break;}
                }
            };
            plan.push(conversion);
        }
        if plan.len()!=args.len(){continue;}
        // Preserve exact-match precedence independently of cost magnitude.
        let rank=(conversions,cost,spec.varargs.is_some());
        match &best{
            None=>{best=Some((rank,spec,plan));ambiguous=false;}
            Some((old,_,_)) if rank<*old=>{best=Some((rank,spec,plan));ambiguous=false;}
            Some((old,_,_)) if rank==*old=>ambiguous=true,
            _=>{},
        }
    }
    if ambiguous{return Err(error(format!("ambiguous foreign scalar overload: {name}")));}
    let (_,spec,plan)=best.ok_or_else(||error(format!("no matching foreign scalar overload: {name}")))?;
    let mut bound=Vec::with_capacity(plan.len());
    for (i,step) in plan.into_iter().enumerate(){
        let b=match step{
            Conversion::Exact=>inputs[i].take().ok_or_else(||error("missing exact foreign argument"))?,
            Conversion::Null(t)=>conditional_null(t),
            Conversion::NativeLiteral(b)=>b,
            Conversion::Foreign(cast)=>bound_foreign_cast(inputs[i].take().ok_or_else(||error("missing foreign cast input"))?,cast,false),
        };
        bound.push(b);
    }
    fn foldable(e:&Scalar)->bool{
        match e{
            Scalar::Literal(_)|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::Boolean(_)=>true,
            Scalar::Cast(inner,t,_)=>!crate::bindings::foreign_scalar::has_cast_target(*t)&&foldable(inner),_=>false,
        }
    }
    let metadata=args.iter().zip(&bound).map(|(e,b)|{
        let folded=(foldable(e)&&!matches!(&b.kind,Kind::ForeignScalar(..))).then(||->Result<Value,String>{
            let mut dictionary=Dictionary::default();let mut work=0;
            let block=PredicateBlock::from_columns(1,Vec::new(),cache_limit()).map_err(|e|format!("{e:?}"))?;
            let lanes=b.eval(&block,None,1,&mut work,&mut dictionary).map_err(|e|format!("{e:?}"))?;
            let output=PredicateBlock::from_columns(1,lanes,cache_limit()).map_err(|e|format!("{e:?}"))?;
            Ok(super::wide_select::read_value_at(&output,b.ty,&dictionary,0,0))
        });
        crate::bindings::foreign_scalar::ScalarArgument{ty:b.ty,folded}
    }).collect::<Vec<_>>();
    let id=crate::bindings::foreign_scalar::connection_id().ok_or_else(||error("missing foreign scalar context"))?;
    let callback=(spec.prepare)(id,&metadata).map_err(DatabaseError::Sql)?;
    Ok(Bound{ty:spec.result,kind:Kind::ForeignScalar(callback,bound)})
}
fn eval_foreign_scalar(result:LogicalType,callback:&crate::bindings::foreign_scalar::ScalarCallback,args:&[Bound],
    block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
    let width=wide::width(&[result]);let mut out=vec![Vec::with_capacity(n);width];
    if n==0{return Ok(out.into_iter().map(crate::representation::choose).collect());}
    charge(work,n,args.len().max(1))?;
    let inputs=args.iter().map(|a|{
        let lanes=a.eval(block,selected,n,work,dictionary)?;
        Ok::<_,QueryError>(PredicateBlock::from_columns(n,lanes,cache_limit())?)
    }).collect::<Result<Vec<_>,_>>()?;
    let types=args.iter().map(|a|a.ty).collect::<Vec<_>>();
    // Bound the foreign bridge's intermediate row buffer independently of
    // the native block size. Never memoize a foreign callback.
    for start in (0..n).step_by(2048){
        let end=(start+2048).min(n);
        let rows=(start..end).map(|row|inputs.iter().zip(&types)
            .map(|(input,&ty)|super::wide_select::read_value_at(input,ty,dictionary,0,row)).collect::<Vec<_>>()).collect::<Vec<_>>();
        let values=callback(&types,&rows).map_err(QueryError::ScalarData)?;
        if values.len()!=rows.len(){return Err(QueryError::InvalidBindings);}
        for value in values{
            let input=match value{
                Value::Nested(schema,bytes)=>{
                    let schema=crate::nested::NestedType::decode_schema(schema).map_err(|_|QueryError::InvalidBindings)?;
                    let value=schema.decode_value(&bytes).map_err(|_|QueryError::InvalidBindings)?;
                    Some(crate::sql::Input::Structured(crate::sql::StructuredParameter::new(&schema,&value).map_err(QueryError::ScalarData)?))
                }
                other=>match super::insert_input_from_value(other).map_err(|e|QueryError::ScalarData(format!("{e:?}")))?{
                    crate::sql::InsertCell::Value(v)=>v,_=>return Err(QueryError::InvalidBindings),
                }
            };
            let lanes=dictionary.encode(result,input).map_err(QueryError::ScalarData)?;
            if lanes.len()!=width{return Err(QueryError::InvalidBindings);}
            for (dst,cell) in out.iter_mut().zip(lanes){dst.push(cell);}
        }
    }
    Ok(out.into_iter().map(crate::representation::choose).collect())
}
#[inline(never)]
fn bind_binary(f:&crate::blob::Function,args:&Vec<Scalar>,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    if let crate::blob::Function::External(name)=f{return bind_foreign_scalar(name,args,types,resolve);}
    Ok({
            if let crate::blob::Function::PreparedScalar(ty)=f{
                let [value]=args.as_slice()else{return Err(error("invalid prepared scalar"));};
                if matches!(value,Scalar::Literal(None)){return Ok(conditional_null(*ty));}
                if ty.is_sequence()||ty.is_map()||ty.is_nested(){
                    if let Scalar::Cast(inner,LogicalType::Blob,false)=value{
                        let Scalar::TextLiteral(text)=inner.as_ref()else{return Err(error("invalid structured parameter payload"));};
                        let bytes=crate::blob::decode(text).ok_or_else(||error("invalid structured parameter hex"))?;
                        if !crate::list::valid_binary_for(*ty,&bytes){return Err(error("invalid structured parameter domain"));}
                        return Ok(Bound{ty:*ty,kind:Kind::BlobLiteral(Some(bytes))});
                    }
                }
                if *ty==LogicalType::Boolean{
                    let Scalar::Boolean(v)=value else{return Err(error("invalid prepared boolean"));};
                    return Ok(Bound{ty:*ty,kind:Kind::Constant(vec![Some(i64::from(*v))])});
                }
                if *ty==LogicalType::Varchar{
                    let Scalar::TextLiteral(s)=value else{return Err(error("invalid prepared text"));};
                    return Ok(Bound{ty:*ty,kind:Kind::StringLiteral(Some(s.clone()))});
                }
                return bind(&Scalar::Cast(Box::new(value.clone()),*ty,false),types,resolve);
            }
            if advanced_predicate(*f){
                return bind_advanced_predicate(*f,args,types,resolve);
            }
            if effect_function(*f){
                return bind_effect(*f,args,types,resolve);
            }
            if conditional_function(*f){
                return bind_conditional(*f,args,types,resolve);
            }
            if let crate::blob::Function::Math(math)=f{
                return bind_math(*math,args,types,resolve);
            }
            // Normalize PARSE_FILENAME overloads before binding the fixed
            // (VARCHAR, BOOLEAN, VARCHAR) argument tuple.
            let filename_args;
            let args=if *f==crate::blob::Function::ParseFilename{
                let default_mode=||Scalar::TextLiteral("both_slash".into());
                filename_args=match args.as_slice(){
                    [path]=>vec![path.clone(),Scalar::Boolean(false),default_mode()],
                    [path,second]=>{
                        if !matches!(second,Scalar::Literal(None))&&bind(second,types,resolve)?.ty==LogicalType::Varchar{
                            vec![path.clone(),Scalar::Boolean(false),second.clone()]
                        }else{vec![path.clone(),second.clone(),default_mode()]}
                    }
                    [path,trim,mode]=>vec![path.clone(),trim.clone(),mode.clone()],
                    _=>return Err(error("invalid PARSE_FILENAME arity")),
                };
                &filename_args
            }else{args};
            let mut bound=Vec::new();
            for (i,e) in args.iter().enumerate(){
                let b=if *f==crate::blob::Function::ParseFilename&&i==1{
                    if matches!(e,Scalar::Literal(None)){conditional_null(LogicalType::Boolean)}
                    else{
                        let b=bind(e,types,resolve)?;
                        if b.ty!=LogicalType::Boolean{return Err(error("PARSE_FILENAME trim_extension requires BOOLEAN"));}
                        b
                    }
                }else if matches!(e,Scalar::Literal(None)){
                    let ty=if f.score_arg(i){LogicalType::Double}else if f.numeric_arg(i){LogicalType::BigInt}else{f.null_input()};
                    Bound{ty,kind:Kind::Constant(vec![None])}
                }else if f.score_arg(i){
                    bind(&Scalar::Cast(Box::new(e.clone()),LogicalType::Double,false),types,resolve)?
                }else if f.numeric_arg(i){
                    // Integral SQL literals are otherwise inferred as
                    // DECIMAL by the generic typed expression binder.
                    let b=bind(e,types,resolve)?;
                    if !integer_type(b.ty)&&!matches!(b.ty,LogicalType::Decimal(d) if d.scale()==0){
                        return Err(error("string index requires an integral argument"));
                    }
                    bind(&Scalar::Cast(Box::new(e.clone()),LogicalType::BigInt,false),types,resolve)?
                }else{bind(e,types,resolve)?};
                bound.push(b);
            }
            if *f==crate::blob::Function::Concat&&bound.iter().any(|b|b.ty.is_sequence()){
                return bind(&Scalar::ListCall(crate::list::Function::StrictConcat,args.clone()),types,resolve);
            }
            if *f==crate::blob::Function::OctetLength&&bound[0].ty==LogicalType::BitString{
                return Ok(Bound{ty:LogicalType::BigInt,kind:Kind::BitScalar(crate::list::Function::BitOctetLength, bound)});
            }
            // The SQL || operator uses the binary dispatcher for BLOB
            // and VARCHAR. Preserve strict NULL propagation, inferring
            // an untyped NULL from the other string operand.
            let function=if *f==crate::blob::Function::Concat&&bound.iter().any(|b|b.ty==LogicalType::Varchar){
                for (b,e) in bound.iter_mut().zip(args){
                    if matches!(e,Scalar::Literal(None)){b.ty=LogicalType::Varchar;}
                }
                crate::blob::Function::TextConcat
            }else{*f};
            let ty=function.result_type(&bound.iter().map(|b|b.ty).collect::<Vec<_>>()).ok_or_else(||error("unsupported binary function argument types"))?;
            Bound{ty,kind:Kind::BinaryCall(function,bound)}
    })
}
fn bind(e:&Scalar,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    if let Some(text)=literal_text(e){
        let ty=text.as_deref().map(literal_type).transpose()?.unwrap_or(LogicalType::Decimal(decimal_type(1,0)?));
        return constant(ty,text.as_deref(),false);
    }
    Ok(match e{
        Scalar::TextLiteral(s)=>Bound{ty:LogicalType::Varchar,kind:Kind::StringLiteral(Some(s.clone()))},
        Scalar::ListCall(f,args)=>return bind_list(f,args,types,resolve),
        Scalar::BinaryCall(f,args)=>return bind_binary(f,args,types,resolve),
        Scalar::Boolean(v)=>Bound{ty:LogicalType::Boolean,kind:Kind::Constant(vec![Some(if *v{1}else{0})])},
        Scalar::Not(a)=>{
            let a=bind_boolean(a,types,resolve)?;
            Bound{ty:LogicalType::Boolean,kind:Kind::BooleanNot(Box::new(a))}
        }
        Scalar::Logic(and,a,b)=>{
            let a=bind_boolean(a,types,resolve)?;let b=bind_boolean(b,types,resolve)?;
            Bound{ty:LogicalType::Boolean,kind:Kind::BooleanLogic(*and,Box::new(a),Box::new(b))}
        }
        Scalar::Column(n)=>{
            let c=resolve(n)?.column;
            Bound{ty:types[c],kind:Kind::Input(wide::start(types,c))}
        }
        Scalar::TemporalCall(f,args)=>{
            use crate::temporal::CalendarCall as C;
            let mut bound=args.iter().map(|e|bind(e,types,resolve)).collect::<Result<Vec<_>,_>>()?;
            if !f.accepts_arity(bound.len()){return Err(error("invalid temporal function arity"));}
            if f.is_clock(){
                return Ok(Bound{ty:f.result_type(),kind:Kind::TemporalCall(*f,bound)});
            }
            if *f==C::Age{
                use LogicalType::*;
                for (i,b) in bound.iter_mut().enumerate(){
                    if matches!(&args[i],Scalar::Literal(None)){*b=conditional_null(Timestamp);}
                    else if matches!(b.ty,Date|TimestampS|TimestampMs|TimestampNs|TimestampTz){
                        let old=std::mem::replace(b,conditional_null(Timestamp));
                        *b=Bound{ty:Timestamp,kind:Kind::TemporalCast(Box::new(old),false)};
                    }else if b.ty!=Timestamp{return Err(error("AGE requires calendar timestamps"));}
                }
                return Ok(Bound{ty:Interval,kind:Kind::TemporalCall(*f,bound)});
            }
            if *f==C::TimezoneConvert{
                use LogicalType::*;
                if matches!(&args[0],Scalar::Literal(None)){bound[0]=conditional_null(Varchar);}
                if bound[0].ty!=Varchar{return Err(error("TIMEZONE requires a VARCHAR zone"));}
                if matches!(&args[1],Scalar::Literal(None)){bound[1]=conditional_null(Timestamp);}
                if matches!(bound[1].ty,Date|TimestampS|TimestampMs|TimestampNs){
                    let b=std::mem::replace(&mut bound[1],conditional_null(Timestamp));
                    bound[1]=Bound{ty:Timestamp,kind:Kind::TemporalCast(Box::new(b),false)};
                }
                let ty=match bound[1].ty{
                    Timestamp=>TimestampTz,TimestampTz=>Timestamp,
                    _=>return Err(error("TIMEZONE requires TIMESTAMP or TIMESTAMPTZ")),
                };
                return Ok(Bound{ty,kind:Kind::TemporalCall(*f,bound)});
            }
            if *f==C::TimeBucket{
                use LogicalType::*;
                if matches!(&args[0],Scalar::Literal(None)){bound[0]=conditional_null(Interval);}
                if bound[0].ty!=Interval{return Err(error("TIME_BUCKET width must be INTERVAL"));}
                if matches!(&args[1],Scalar::Literal(None)){bound[1]=conditional_null(Timestamp);}
                let timestamp=|t|matches!(t,Timestamp|TimestampS|TimestampMs|TimestampNs|TimestampTz);
                let convert=|b:&mut Bound,target|{
                    if b.ty!=target{
                        let old=std::mem::replace(b,conditional_null(target));
                        *b=Bound{ty:target,kind:Kind::TemporalCast(Box::new(old),false)};
                    }
                };
                if !timestamp(bound[1].ty)&&bound[1].ty!=Date{return Err(error("TIME_BUCKET requires DATE or TIMESTAMP"));}
                if timestamp(bound[1].ty)&&bound[1].ty!=TimestampTz{convert(&mut bound[1],Timestamp);}
                if bound.len()==3{
                    if matches!(&args[2],Scalar::Literal(None)){bound[2]=conditional_null(Interval);}
                    if bound[2].ty==Varchar{
                        if bound[1].ty!=TimestampTz{return Err(error("TIME_BUCKET zone requires TIMESTAMPTZ"));}
                    }else if bound[2].ty!=Interval{
                        if !timestamp(bound[2].ty)&&bound[2].ty!=Date{return Err(error("TIME_BUCKET anchor must be INTERVAL, DATE or TIMESTAMP"));}
                        if bound[1].ty==TimestampTz||bound[2].ty==TimestampTz{
                            convert(&mut bound[1],TimestampTz);
                            convert(&mut bound[2],TimestampTz);
                        }else if timestamp(bound[2].ty)||bound[1].ty==Timestamp{
                            convert(&mut bound[1],Timestamp);
                            convert(&mut bound[2],Timestamp);
                        }
                    }
                }
                return Ok(Bound{ty:bound[1].ty,kind:Kind::TemporalCall(*f,bound)});
            }
            if matches!(f,C::ToInterval(_)|C::ToTimestamp|C::NormalizedInterval){
                use crate::temporal::Part;
                let target=match f{
                    C::NormalizedInterval=>LogicalType::Interval,
                    C::ToTimestamp|C::ToInterval(Part::Second|Part::Millisecond)=>LogicalType::Double,
                    _=>LogicalType::BigInt,
                };
                if matches!(&args[0],Scalar::Literal(None)){
                    bound[0]=conditional_null(target);
                }else if target==LogicalType::Interval{
                    if bound[0].ty!=target{return Err(error("NORMALIZED_INTERVAL requires INTERVAL"));}
                }else{
                    if !integer_type(bound[0].ty)&&!numeric_type(bound[0].ty){
                        return Err(error("temporal constructor requires numeric input"));
                    }
                    if bound[0].ty!=target{
                        bound[0]=bind(&Scalar::Cast(Box::new(args[0].clone()),target,false),types,resolve)?;
                    }
                }
                return Ok(Bound{ty:f.result_type(),kind:Kind::TemporalCall(*f,bound)});
            }
            if f.is_dynamic(){
                use LogicalType::*;
                if matches!(&args[0],Scalar::Literal(None)){bound[0]=conditional_null(Varchar);}
                if bound[0].ty!=Varchar{return Err(error("date unit must be VARCHAR"));}
                let difference=matches!(f,C::DynamicDiff|C::DynamicSub);
                if matches!(&args[1],Scalar::Literal(None)){
                    let ty=if difference&&!matches!(&args[2],Scalar::Literal(None)){bound[2].ty}else{Timestamp};
                    bound[1]=conditional_null(ty);
                }
                if difference&&matches!(&args[2],Scalar::Literal(None)){bound[2]=conditional_null(bound[1].ty);}
                let precise=|t|matches!(t,TimestampS|TimestampMs|TimestampNs);
                let convert=|b:&mut Bound|{
                    let old=std::mem::replace(b,conditional_null(Timestamp));
                    *b=Bound{ty:Timestamp,kind:Kind::TemporalCast(Box::new(old),false)};
                };
                if *f!=C::DynamicPart{
                    for b in &mut bound[1..]{if precise(b.ty){convert(b);}}
                }
                let ty=if difference{
                    if bound[1].ty==Date&&bound[2].ty==Timestamp{convert(&mut bound[1]);}
                    if bound[1].ty==Timestamp&&bound[2].ty==Date{convert(&mut bound[2]);}
                    if bound[1].ty==TimestampTz&&matches!(bound[2].ty,Date|Timestamp){
                        let b=std::mem::replace(&mut bound[2],conditional_null(TimestampTz));
                        bound[2]=Bound{ty:TimestampTz,kind:Kind::TemporalCast(Box::new(b),false)};
                    }else if bound[2].ty==TimestampTz&&matches!(bound[1].ty,Date|Timestamp){
                        let b=std::mem::replace(&mut bound[1],conditional_null(TimestampTz));
                        bound[1]=Bound{ty:TimestampTz,kind:Kind::TemporalCast(Box::new(b),false)};
                    }
                    if bound[1].ty!=bound[2].ty||!matches!(bound[1].ty,Date|Timestamp|TimestampTz|Time){
                        return Err(error("unsupported temporal difference operands"));
                    }
                    BigInt
                }else if *f==C::DynamicTrunc{
                    match bound[1].ty{Date|Timestamp=>Timestamp,TimestampTz=>TimestampTz,Interval=>Interval,_=>return Err(error("unsupported DATE_TRUNC input"))}
                }else{
                    if !matches!(bound[1].ty,Date|Timestamp|TimestampTz|TimestampS|TimestampMs|TimestampNs|Time|TimeTz|Interval){
                        return Err(error("unsupported DATE_PART input"));
                    }
                    BigInt
                };
                return Ok(Bound{ty,kind:Kind::TemporalCall(*f,bound)});
            }
            // Legacy EPOCH_MS(BIGINT) is the inverse timestamp constructor.
            let mut call=*f;
            if call==C::EpochMs&&(integer_type(bound[0].ty)||matches!(&args[0],Scalar::Literal(Some(_)))){
                call=C::MakeTimestampMs;
            }
            let ty=call.result_type();
            if call.is_constructor(){
                if bound.iter().any(|b|!integer_type(b.ty)&&!numeric_type(b.ty)){return Err(error("temporal constructor requires numeric arguments"));}
            }else{
                let epoch=matches!(call,C::Epoch|C::EpochMs|C::EpochUs|C::EpochNs);
                if matches!(&args[0],Scalar::Literal(None)){
                    bound[0]=conditional_null(LogicalType::Timestamp);
                }
                let input=bound[0].ty;
                if !matches!(input,LogicalType::Date|LogicalType::Timestamp|LogicalType::TimestampTz){
                    if epoch&&matches!(input,LogicalType::Interval|LogicalType::Time|LogicalType::TimeTz|LogicalType::TimestampTz|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs){
                        // Preserve the physical epoch scale rather than
                        // narrowing nanosecond coordinates prematurely.
                    }else if matches!(input,LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs){
                        let b=bound.remove(0);
                        bound.push(Bound{ty:LogicalType::Timestamp,kind:Kind::TemporalCast(Box::new(b),false)});
                    }else{return Err(error("unsupported temporal function operand"));}
                }
            }
            Bound{ty,kind:Kind::TemporalCall(call,bound)}
        }
        Scalar::TemporalDiff(part,a,b,complete)=>{
            let a_null=matches!(a.as_ref(),Scalar::Literal(None));
            let b_null=matches!(b.as_ref(),Scalar::Literal(None));
            let mut a=bind(a,types,resolve)?;let mut b=bind(b,types,resolve)?;
            if a_null{a=conditional_null(if b_null{LogicalType::Timestamp}else{b.ty});}
            if b_null{b=conditional_null(a.ty);}
            // DuckDB 1.5 binds these functions at microsecond precision.
            // Reuse the existing checked timestamp conversion.
            let precise=|t|matches!(t,LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs);
            if precise(a.ty){a=Bound{ty:LogicalType::Timestamp,kind:Kind::TemporalCast(Box::new(a),false)};}
            if precise(b.ty){b=Bound{ty:LogicalType::Timestamp,kind:Kind::TemporalCast(Box::new(b),false)};}
            if a.ty==LogicalType::Date&&b.ty==LogicalType::Timestamp{
                a=Bound{ty:LogicalType::Timestamp,kind:Kind::TemporalCast(Box::new(a),false)};
            }else if a.ty==LogicalType::Timestamp&&b.ty==LogicalType::Date{
                b=Bound{ty:LogicalType::Timestamp,kind:Kind::TemporalCast(Box::new(b),false)};
            }
            if a.ty==LogicalType::TimestampTz&&matches!(b.ty,LogicalType::Date|LogicalType::Timestamp){
                b=Bound{ty:LogicalType::TimestampTz,kind:Kind::TemporalCast(Box::new(b),false)};
            }else if b.ty==LogicalType::TimestampTz&&matches!(a.ty,LogicalType::Date|LogicalType::Timestamp){
                a=Bound{ty:LogicalType::TimestampTz,kind:Kind::TemporalCast(Box::new(a),false)};
            }
            let part=crate::temporal::Part::parse_difference(part).ok_or_else(||error("unsupported difference part"))?;
            if a.ty!=b.ty||!part.supports_difference(a.ty,*complete){return Err(error("unsupported temporal difference operands"));}
            Bound{ty:LogicalType::BigInt,kind:Kind::TemporalDiff(part,Box::new(a),Box::new(b),*complete)}
        }
        Scalar::TemporalPart(part,input,truncate)=>{
            let b=if matches!(input.as_ref(),Scalar::Literal(None)){conditional_null(LogicalType::Timestamp)}else{bind(input,types,resolve)?};
            let part=if *truncate{crate::temporal::Part::parse_difference(part)}else{crate::temporal::Part::parse(part)}
                .ok_or_else(||error("unsupported temporal part"))?;
            let ty=part.output_type(b.ty,*truncate).ok_or_else(||error("unsupported temporal part for input type"))?;
            Bound{ty,kind:Kind::TemporalPart(part,Box::new(b),*truncate)}
        }
        Scalar::Cast(input,target,try_cast)=>{
            // Registered conversions take precedence for the exact source
            // and target domains. The native binder still handles literals
            // and all types without a matching foreign conversion.
            if crate::bindings::foreign_scalar::has_cast_target(*target)&&!matches!(input.as_ref(),Scalar::Literal(None)){
                if let Ok(b)=bind(input,types,resolve){
                    if let Some(spec)=crate::bindings::foreign_scalar::cast(b.ty,*target){
                        return Ok(bound_foreign_cast(b,spec,*try_cast));
                    }
                }
            }
            // A typed Boolean identity cast (including the typed NULL)
            // must survive the window FILTER lowering. Do not recode
            // predicate values or change their UNKNOWN semantics.
            if *target==LogicalType::Boolean{
                if matches!(input.as_ref(),Scalar::Literal(None)){
                    return Ok(Bound{ty:LogicalType::Boolean,kind:Kind::Constant(vec![None])});
                }
                let bound=bind(input,types,resolve)?;
                if bound.ty==LogicalType::Boolean{return Ok(bound);}
                return Err(error("unsupported typed CAST to BOOLEAN"));
            }
            if target.decimal_element().is_some(){
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(None)});}
                let spelling=match input.as_ref(){
                    Scalar::TextLiteral(text)=>Some(text),
                    Scalar::Cast(inner,t,false) if t.is_sequence()=>match inner.as_ref(){Scalar::TextLiteral(text)=>Some(text),_=>None},
                    _=>None,
                };
                if let Some(text)=spelling{
                    let bytes=match crate::list::decimal_encode_for(*target,text){Ok(v)=>Some(v),Err(_) if *try_cast=>None,Err(e)=>return Err(error(e))};
                    return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(bytes)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty.decimal_element().is_some(){
                    if b.ty.decimal_element()==target.decimal_element(){return Ok(Bound{ty:*target,kind:Kind::ArrayCast(Box::new(b),*try_cast)});}
                    return Ok(Bound{ty:*target,kind:Kind::DecimalSequenceCast(Box::new(b),*try_cast)});
                }
                return Err(error("DECIMAL LIST/ARRAY requires a DECIMAL sequence or literal"));
            }
            if target.float_element().is_some(){
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(None)});}
                let spelling=match input.as_ref(){
                    Scalar::TextLiteral(text)=>Some(text),
                    Scalar::Cast(inner,t,false) if t.is_sequence()=>match inner.as_ref(){Scalar::TextLiteral(text)=>Some(text),_=>None},
                    _=>None,
                };
                if let Some(text)=spelling{
                    let bytes=match crate::list::float_encode_for(*target,text){Ok(v)=>Some(v),Err(_) if *try_cast=>None,Err(e)=>return Err(error(e))};
                    return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(bytes)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty.float_element().is_some(){
                    if b.ty.float_element()==target.float_element(){return Ok(Bound{ty:*target,kind:Kind::ArrayCast(Box::new(b),*try_cast)});}
                    return Ok(Bound{ty:*target,kind:Kind::FloatSequenceCast(Box::new(b),*try_cast)});
                }
                return Err(error("floating LIST/ARRAY requires a floating sequence or literal"));
            }
            if target.is_bool_sequence(){
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(None)});}
                let spelling=match input.as_ref(){
                    Scalar::TextLiteral(text)=>Some(text),
                    Scalar::Cast(inner,t,false) if t.is_sequence()=>match inner.as_ref(){Scalar::TextLiteral(text)=>Some(text),_=>None},
                    _=>None,
                };
                if let Some(text)=spelling{
                    let bytes=match crate::list::bool_encode_for(*target,text){Ok(v)=>Some(v),Err(_) if *try_cast=>None,Err(e)=>return Err(error(e))};
                    return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(bytes)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty.is_bool_sequence(){return Ok(Bound{ty:*target,kind:Kind::ArrayCast(Box::new(b),*try_cast)});}
                return Err(error("BOOLEAN LIST/ARRAY requires a matching element type"));
            }
            if target.is_text_sequence(){
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(None)});}
                // A bracket literal with only NULL elements is initially
                // inferred as BIGINT[]. Its literal spelling is still available.
                let spelling=match input.as_ref(){
                    Scalar::TextLiteral(text)=>Some(text),
                    Scalar::Cast(inner,t,false) if t.is_sequence()=>match inner.as_ref(){Scalar::TextLiteral(text)=>Some(text),_=>None},
                    _=>None,
                };
                if let Some(text)=spelling{
                    let bytes=match crate::list::text_encode_for(*target,text){Ok(v)=>Some(v),Err(_) if *try_cast=>None,Err(e)=>return Err(error(e))};
                    return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(bytes)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty.is_text_sequence(){return Ok(Bound{ty:*target,kind:Kind::ArrayCast(Box::new(b),*try_cast)});}
                return Err(error("VARCHAR LIST/ARRAY requires a matching element type"));
            }
            if target.is_nested(){
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(None)});}
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                let src=crate::nested::catalog_schema(b.ty).map_err(|_|error("nested CAST source schema"))?;
                let dst=crate::nested::catalog_schema(*target).map_err(|_|error("nested CAST target schema"))?;
                if matches!(&dst,crate::nested::NestedType::Json){
                    if b.ty!=LogicalType::Varchar{return Err(error("JSON cast currently requires VARCHAR"));}
                    return Ok(Bound{ty:*target,kind:Kind::JsonCast(Box::new(b),*try_cast)});
                }
                if matches!(&dst,crate::nested::NestedType::Enum(_)){
                    if b.ty!=LogicalType::Varchar&&!matches!(&src,crate::nested::NestedType::Enum(_)){return Err(error("ENUM cast requires VARCHAR or ENUM source"));}
                    return Ok(Bound{ty:*target,kind:Kind::EnumCast(Box::new(b),*try_cast)});
                }
                if matches!(&dst,crate::nested::NestedType::Union(_)){
                    let plan=crate::nested::union_cast_plan(&src,&dst).map_err(|_|error("UNION cast requires unambiguous exact member schemas"))?;
                    return Ok(Bound{ty:*target,kind:Kind::UnionCast(Box::new(b),plan,matches!(&src,crate::nested::NestedType::Union(_)))});
                }
                if let (Some(a),Some(z))=(crate::nested::sequence_child(&src),crate::nested::sequence_child(&dst)){
                    if a==z{return Ok(Bound{ty:*target,kind:Kind::RecursiveArrayCast(Box::new(b),*try_cast)});}
                }
                if let Scalar::Cast(inner,_,false)=input.as_ref(){
                    if matches!(inner.as_ref(),Scalar::TextLiteral(s) if s=="[]")&&matches!(&dst,crate::nested::NestedType::List(_)){
                        let bytes=dst.encode_value(&crate::nested::NestedValue::Sequence(Vec::new())).map_err(|_|error("empty recursive LIST"))?;
                        return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(Some(bytes))});
                    }
                }
                return Err(error("nested CAST requires identical element schema"));
            }
            if target.is_ubigint_sequence(){
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(None)});}
                let spelling=match input.as_ref(){Scalar::TextLiteral(s)=>Some(s),Scalar::Cast(inner,t,false) if t.is_sequence()=>match inner.as_ref(){Scalar::TextLiteral(s)=>Some(s),_=>None},_=>None};
                if let Some(s)=spelling{
                    let bytes=match crate::list::unsigned_encode_for(*target,s){Ok(v)=>Some(v),Err(_) if *try_cast=>None,Err(e)=>return Err(error(e))};
                    return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(bytes)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty.is_ubigint_sequence(){return Ok(Bound{ty:*target,kind:Kind::ArrayCast(Box::new(b),*try_cast)});}
                return Err(error("UBIGINT LIST cast requires UBIGINT sequence or literal"));
            }
            if target.is_bigint_sequence(){
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(None)});}
                if let Scalar::TextLiteral(text)=input.as_ref(){
                    let bytes=match crate::list::parse(text).and_then(|v|{
                        if target.array_length().is_some_and(|n|n as usize!=v.len()){return Err("ARRAY dimension mismatch".into());}
                        Ok(crate::list::encode(&v))
                    }){Ok(v)=>Some(v),Err(_) if *try_cast=>None,Err(e)=>return Err(error(e))};
                    return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(bytes)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty.is_bigint_sequence(){return Ok(Bound{ty:*target,kind:Kind::ArrayCast(Box::new(b),*try_cast)});}
                return Err(error("only BIGINT LIST/ARRAY or literal casts supported"));
            }
            if *target==LogicalType::BitString{
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(None)});}
                if let Scalar::TextLiteral(text)=input.as_ref(){
                    let value=match crate::bitstring::BitString::parse(text){
                        Ok(v)=>Some(v.into_bytes()),Err(_) if *try_cast=>None,Err(e)=>return Err(error(e))
                    };
                    return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(value)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty==LogicalType::Varchar{return Ok(Bound{ty:*target,kind:Kind::BitStringCast(Box::new(b),*try_cast)});}
                return Err(error("BITSTRING cast requires BITSTRING or VARCHAR"));
            }
            if *target==LogicalType::Blob{
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(None)});}
                if let Scalar::TextLiteral(text)=input.as_ref(){
                    let value=match crate::blob::parse(text){Ok(v)=>Some(v),Err(_) if *try_cast=>None,Err(e)=>return Err(error(e))};
                    return Ok(Bound{ty:*target,kind:Kind::BlobLiteral(value)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty==LogicalType::Varchar{return Ok(Bound{ty:*target,kind:Kind::BlobCast(Box::new(b),*try_cast)});}
                return Err(error("BLOB cast requires BLOB or VARCHAR"));
            }
            if *target==LogicalType::Uuid{
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::Constant(vec![None,None])});}
                if let Scalar::TextLiteral(text)=input.as_ref(){
                    let v=match crate::uuid::encode(text){Ok(v)=>v,Err(_) if *try_cast=>vec![None,None],Err(e)=>return Err(error(e))};
                    return Ok(Bound{ty:*target,kind:Kind::Constant(v)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty==LogicalType::Varchar{return Ok(Bound{ty:*target,kind:Kind::TextCast(Box::new(b),*try_cast)});}
                return Err(error("UUID cast requires UUID or VARCHAR"));
            }
            if target.is_temporal(){
                if let Scalar::TextLiteral(text)=input.as_ref(){
                    let result=if *target==LogicalType::Interval{
                        crate::temporal::Interval::parse(text).map(|v|{let(h,l)=v.lanes();vec![Some(h),Some(l)]})
                    }else{crate::temporal::parse_coordinate(*target,text).map(|v|vec![Some(v)])};
                    let value=match result{Ok(v)=>v,Err(_) if *try_cast=>vec![None;wide::width(&[*target])],Err(e)=>return Err(error(e))};
                    return Ok(Bound{ty:*target,kind:Kind::Constant(value)});
                }
                if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Bound{ty:*target,kind:Kind::Constant(vec![None;wide::width(&[*target])])});}
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty==LogicalType::Varchar{return Ok(Bound{ty:*target,kind:Kind::TextCast(Box::new(b),*try_cast)});}
                if matches!((b.ty,*target),(LogicalType::Time,LogicalType::TimeTz)|(LogicalType::TimeTz,LogicalType::Time))||((b.ty.timestamp_units().is_some()||b.ty==LogicalType::TimestampTz)&&(target.timestamp_units().is_some()||matches!(target,LogicalType::Date|LogicalType::Time|LogicalType::TimestampTz|LogicalType::TimeTz)))||(b.ty==LogicalType::Date&&(target.timestamp_units().is_some()||*target==LogicalType::TimestampTz)){
                    return Ok(Bound{ty:*target,kind:Kind::TemporalCast(Box::new(b),*try_cast)});
                }
                return Err(error("unsupported temporal CAST"));
            }
            if *target==LogicalType::Varchar{
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if is_json_type(b.ty){return Ok(Bound{ty:*target,kind:Kind::JsonCast(Box::new(b),*try_cast)});}
                if b.ty.is_nested()&&matches!(crate::nested::catalog_schema(b.ty),Ok(crate::nested::NestedType::Enum(_))){
                    return Ok(Bound{ty:*target,kind:Kind::EnumCast(Box::new(b),*try_cast)});
                }
                if b.ty==LogicalType::BitString{return Ok(Bound{ty:*target,kind:Kind::BitStringCast(Box::new(b),*try_cast)});}
                if b.ty==LogicalType::Blob{return Ok(Bound{ty:*target,kind:Kind::BlobCast(Box::new(b),*try_cast)});}
                if numeric_type(b.ty)||integer_type(b.ty)||matches!(b.ty,LogicalType::Boolean|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::Interval|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz|LogicalType::Uuid){
                    return Ok(Bound{ty:*target,kind:Kind::TextCast(Box::new(b),*try_cast)});
                }
                return Err(error("unsupported VARCHAR CAST source"));
            }
            if integer_type(*target){
                // Preserve exact integer literal domains even when another
                // expression or column activates the typed execution path.
                let integer=match input.as_ref(){
                    Scalar::Literal(n)=>Some(n.map(|v|wide::Integer::Signed(v as i128))),
                    Scalar::WideLiteral(n)=>Some(Some(*n)),
                    _=>None,
                };
                if let Some(v)=integer{
                    let value=match wide::encode_value(*target,v){
                        Some(v)=>v,None if *try_cast=>vec![None;wide::width(&[*target])],
                        None=>return Err(error("integer CAST overflow")),
                    };
                    return Ok(Bound{ty:*target,kind:Kind::Constant(value)});
                }
                let b=bind(input,types,resolve)?;
                if b.ty==*target{return Ok(b);}
                if b.ty==LogicalType::Varchar{
                    return Ok(Bound{ty:*target,kind:Kind::TextCast(Box::new(b),*try_cast)});
                }
                if numeric_type(b.ty)||integer_type(b.ty)||b.ty==LogicalType::Boolean{
                    return Ok(Bound{ty:*target,kind:Kind::RoundedIntegerCast(Box::new(b),*try_cast)});
                }
                return Err(error("unsupported integer CAST source"));
            }
            if !numeric_type(*target){return Err(error("unsupported typed CAST target"));}
            if let Some(text)=literal_text(input){
                // Scientific notation is a DOUBLE expression, not a
                // fixed-point literal, when explicitly cast to DECIMAL.
                if !(target.is_decimal()&&text.as_deref().is_some_and(|s|s.contains('e')||s.contains('E'))){
                    return constant(*target,text.as_deref(),*try_cast);
                }
            }
            let b=bind(input,types,resolve)?;
            if b.ty==*target{return Ok(b);}
            if b.ty==LogicalType::Float&&*target==LogicalType::Double{return Ok(widen(b));}
            if b.ty.is_decimal()&&target.is_decimal(){
                Bound{ty:*target,kind:Kind::DecimalCast(Box::new(b),*try_cast)}
            }else if b.ty==LogicalType::Varchar{
                Bound{ty:*target,kind:Kind::TextCast(Box::new(b),*try_cast)}
            }else if numeric_type(b.ty){
                Bound{ty:*target,kind:Kind::RealNumericCast(Box::new(b),*try_cast)}
            }else if b.ty.signed()||b.ty.unsigned()||matches!(b.ty,LogicalType::HugeInt|LogicalType::UHugeInt|LogicalType::Boolean){
                Bound{ty:*target,kind:Kind::IntegerCast(Box::new(b),*try_cast)}
            }else{return Err(error("unsupported numeric CAST; use an admitted numeric source"));}
        }
        Scalar::Binary(op,a,b)=>{
            let mut l=bind(a,types,resolve)?;let mut r=bind(b,types,resolve)?;
            if l.ty==LogicalType::Interval||r.ty==LogicalType::Interval{
                use LogicalType::*;
                if *op==Arithmetic::Multiply{
                    let (interval,factor,expr)=if l.ty==Interval{(l,r,b.as_ref())}else{(r,l,a.as_ref())};
                    let target=if integer_type(factor.ty)||matches!(expr,Scalar::Literal(None)){BigInt}
                        else if numeric_type(factor.ty){Double}
                        else{return Err(error("INTERVAL scale requires numeric factor"));};
                    let factor=conditional_cast(factor,expr,target,types,resolve)?;
                    return Ok(Bound{ty:Interval,kind:Kind::IntervalBinary(*op,Box::new(interval),Box::new(factor))});
                }
                if l.ty==Interval&&matches!(b.as_ref(),Scalar::Literal(None)){r=conditional_null(Interval);}
                if r.ty==Interval&&matches!(a.as_ref(),Scalar::Literal(None)){l=conditional_null(Interval);}
                if r.ty==Interval&&*op==Arithmetic::Subtract&&matches!(a.as_ref(),Scalar::Literal(Some(0))){
                    // Unary minus is lowered by the parser to zero minus expression.
                    l=Bound{ty:Interval,kind:Kind::Constant(vec![Some(0),Some(0)])};
                }
                if l.ty==LogicalType::Interval&&r.ty==LogicalType::Interval&&matches!(op,Arithmetic::Add|Arithmetic::Subtract){
                    return Ok(Bound{ty:LogicalType::Interval,kind:Kind::IntervalBinary(*op,Box::new(l),Box::new(r))});
                }
                let calendar=|ty|matches!(ty,LogicalType::Date|LogicalType::Timestamp);
                if (calendar(l.ty)&&r.ty==LogicalType::Interval&&matches!(op,Arithmetic::Add|Arithmetic::Subtract))||
                    (l.ty==LogicalType::Interval&&calendar(r.ty)&&*op==Arithmetic::Add){
                    return Ok(Bound{ty:LogicalType::Timestamp,kind:Kind::CalendarInterval(*op,Box::new(l),Box::new(r))});
                }
                return Err(error("unsupported INTERVAL arithmetic"));
            }
            if l.ty==LogicalType::Timestamp&&r.ty==LogicalType::Timestamp&&*op==Arithmetic::Subtract{
                return Ok(Bound{ty:LogicalType::Interval,kind:Kind::TimestampDifference(Box::new(l),Box::new(r))});
            }
            if l.ty.is_temporal()||r.ty.is_temporal(){
                // SQL integer literals normally bind to INTEGER when they fit.
                // Keep the existing decimal-literal path for all other arithmetic.
                let adopt=|expr:&Scalar,bound:Bound|->Result<Bound,DatabaseError>{
                    if let Scalar::Literal(n)=expr{
                        let value=n.map(i32::try_from).transpose().map_err(|_|error("DATE offset outside INTEGER range"))?;
                        return Ok(Bound{ty:LogicalType::Integer,kind:Kind::Constant(vec![value.map(i64::from)])});
                    }
                    Ok(bound)
                };
                if l.ty==LogicalType::Date{r=adopt(b,r)?;}
                if r.ty==LogicalType::Date{l=adopt(a,l)?;}
                let offset=|t|matches!(t,LogicalType::TinyInt|LogicalType::SmallInt|LogicalType::Integer|LogicalType::UTinyInt|LogicalType::USmallInt);
                let target=match (*op,l.ty,r.ty){
                    (Arithmetic::Add,LogicalType::Date,t) if offset(t)=>LogicalType::Date,
                    (Arithmetic::Add,t,LogicalType::Date) if offset(t)=>LogicalType::Date,
                    (Arithmetic::Subtract,LogicalType::Date,t) if offset(t)=>LogicalType::Date,
                    (Arithmetic::Subtract,LogicalType::Date,LogicalType::Date)=>LogicalType::BigInt,
                    (Arithmetic::Add,LogicalType::Date,LogicalType::Time)|(Arithmetic::Add,LogicalType::Time,LogicalType::Date)=>LogicalType::Timestamp,
                    _=>return Err(error("unsupported temporal arithmetic")),
                };
                return Ok(Bound{ty:target,kind:Kind::TemporalBinary(*op,Box::new(l),Box::new(r))});
            }
            if integer_type(l.ty)||integer_type(r.ty){
                let adopt=|e:&Scalar,b:Bound|->Result<Bound,DatabaseError>{
                    if matches!(e,Scalar::Literal(Some(_))|Scalar::WideLiteral(_)){
                        conditional_value(e,types,resolve)
                    }else{Ok(b)}
                };
                l=adopt(a,l)?;r=adopt(b,r)?;
            }
            if integer_type(l.ty)&&integer_type(r.ty){
                let target=math_common_domain(&[l.ty,r.ty])?;
                if l.ty!=target{l=bind(&Scalar::Cast(Box::new(a.as_ref().clone()),target,false),types,resolve)?;}
                if r.ty!=target{r=bind(&Scalar::Cast(Box::new(b.as_ref().clone()),target,false),types,resolve)?;}
                return Ok(Bound{ty:target,kind:Kind::Binary(*op,Box::new(l),Box::new(r))});
            }
            // Literal adoption is performed in the floating operand's
            // precision, not by operating on a bit key or decimal coefficient.
            if l.ty.is_float()&&!r.ty.is_float(){
                if let Some(text)=literal_text(b){r=constant(l.ty,text.as_deref(),false)?;}
            }
            if r.ty.is_float()&&!l.ty.is_float(){
                if let Some(text)=literal_text(a){l=constant(r.ty,text.as_deref(),false)?;}
            }
            let target=match (l.ty,r.ty){
                (LogicalType::Float,LogicalType::Float)=>LogicalType::Float,
                (a,b) if a.is_float()&&b.is_float()=>{
                    l=widen(l);r=widen(r);LogicalType::Double
                }
                (LogicalType::Decimal(a),LogicalType::Decimal(b))=>{
                    let (w,s)=match op{
                        Arithmetic::Add|Arithmetic::Subtract=>{
                            let s=a.scale().max(b.scale());
                            (1+(a.width()-a.scale()).max(b.width()-b.scale())+s,s)
                        }
                        Arithmetic::Multiply=>(a.width()+b.width(),a.scale()+b.scale()),
                    };
                    LogicalType::Decimal(decimal_type(w,s)?)
                }
                _=>return Err(error("typed arithmetic requires two decimal or floating operands; mixed columns are unsupported")),
            };
            Bound{ty:target,kind:Kind::Binary(*op,Box::new(l),Box::new(r))}
        }
        _=>return Err(error("unsupported typed scalar expression")),
    })
}
// Numeric/boolean expressions over the physical output of a JOIN.
// Dictionary-dependent operands are deliberately excluded: each input
// retains its own independent string and nested-value coordinates.
pub(super) struct JoinExpression(Bound);
impl JoinExpression{
    pub(super) fn bind(e:&Scalar,types:&[LogicalType],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Self,DatabaseError>{
        fn allowed(t:LogicalType)->bool{integer_type(t)||numeric_type(t)||t==LogicalType::Boolean}
        fn check(e:&Scalar,types:&[LogicalType],
            resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<(),DatabaseError>{
            match e{
                Scalar::Column(n)=>{
                    if !allowed(types[resolve(n)?.column]){return Err(error("computed JOIN output requires numeric or boolean operands"));}
                }
                Scalar::Literal(_)|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::Boolean(_)=>{},
                Scalar::Cast(a,t,_) if allowed(*t)=>check(a,types,resolve)?,
                Scalar::Binary(_,a,b)=>{check(a,types,resolve)?;check(b,types,resolve)?;}
                Scalar::Not(a)=>check(a,types,resolve)?,
                Scalar::Logic(_,a,b)=>{check(a,types,resolve)?;check(b,types,resolve)?;}
                Scalar::ListCall(crate::list::Function::Comparison(_)|crate::list::Function::IsNull(_),args)|
                Scalar::BinaryCall(crate::blob::Function::DistinctFrom(_)|crate::blob::Function::Between(_)|crate::blob::Function::TupleIn(_),args)=>{
                    for arg in args{check(arg,types,resolve)?;}
                }
                _=>return Err(error("unsupported computed JOIN output expression")),
            }
            Ok(())
        }
        check(e,types,resolve)?;
        let b=aggregate_input(e,types,resolve)?;
        if !allowed(b.ty){return Err(error("unsupported computed JOIN output type"));}
        Ok(Self(b))
    }
    /// A mutation owns one staged dictionary for both input rows.
    /// Admit deterministic scalar expressions only. In particular
    /// legacy SQL WAL replay must not re-evaluate clock or randomness.
    fn check_mutation_expression(e:&Scalar)->Result<(),DatabaseError>{
        use crate::blob::Function as F;
        use crate::list::Function as L;
        match e{
            Scalar::Column(_)|Scalar::Literal(_)|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::Boolean(_)=>{},
            Scalar::Cast(a,..)|Scalar::Not(a)|Scalar::TemporalPart(_,a,_)=>Self::check_mutation_expression(a)?,
            Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)|Scalar::TemporalDiff(_,a,b,_)=>{
                Self::check_mutation_expression(a)?;Self::check_mutation_expression(b)?;
            }
            Scalar::TemporalCall(f,args) if !f.is_clock()&&*f!=crate::temporal::CalendarCall::Age=>{
                for arg in args{Self::check_mutation_expression(arg)?;}
            }
            Scalar::ListCall(L::Comparison(_)|L::IsNull(_),args)|
            Scalar::BinaryCall(F::DistinctFrom(_)|F::Between(_)|F::TupleIn(_)|F::LikeMatch(..)|
                F::Math(_)|F::CaseWhen|F::CaseValue|F::If|F::Coalesce|F::IfNull|F::NullIf|
                F::Concat|F::TextConcat|F::ConcatMany|F::ConcatWs|F::Upper|F::Lower|F::Trim|
                F::LTrim|F::RTrim|F::Replace|F::Substring|F::Left|F::Right|F::Strlen|F::CharLength,args)=>{
                for arg in args{Self::check_mutation_expression(arg)?;}
            }
            _=>return Err(error("unsupported or nondeterministic mutation expression")),
        }
        Ok(())
    }
    pub(super) fn bind_mutation_guard(e:&Scalar,types:&[LogicalType],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Self,DatabaseError>{
        Self::check_mutation_expression(e)?;
        Ok(Self(bind_boolean(e,types,resolve)?))
    }
    pub(super) fn bind_mutation_assignment(e:&Scalar,types:&[LogicalType],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,target:LogicalType)->Result<Self,DatabaseError>{
        Self::check_mutation_expression(e)?;
        let b=aggregate_input(e,types,resolve)?;
        let bound=conditional_cast(b,e,target,types,resolve)?;
        if bound.ty!=target{return Err(error("mutation assignment type mismatch"));}
        Ok(Self(bound))
    }
    pub(super) fn ty(&self)->LogicalType{self.0.ty}
    pub(super) fn eval(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,
        work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        self.0.eval(block,selected,n,work,dictionary)
    }
}
// The original physical payload columns are shared; only computed key
// lanes are appended. The ordinary scalar binder provides their types.
pub(super) fn computed_join_entry(entry:&super::Entry,alias:&str,keys:&[(String,Scalar)],
    mut budget:impl FnMut(usize,usize)->Result<(),DatabaseError>)->Result<super::Entry,DatabaseError>{
    let resolve=|n:&Name|->Result<ColumnRef,DatabaseError>{
        if n.qualifier.as_deref()!=Some(alias){return Err(error("computed JOIN key must belong to its input"));}
        let column=entry.names.iter().position(|v|v==&n.column).ok_or_else(||error("unknown computed JOIN column"))?;
        Ok(ColumnRef{relation:0,column})
    };
    let bound=keys.iter().map(|(_,e)|aggregate_input(e,&entry.types,&resolve)).collect::<Result<Vec<_>,_>>()?;
    for b in &bound{
        let t=b.ty;
        if !(integer_type(t)||numeric_type(t)||t==LogicalType::Boolean||t==LogicalType::Varchar||
            super::relational::fixed_logical_join_type(t)){
            return Err(error("computed JOIN requires a canonical scalar key"));
        }
    }
    let mut names=entry.names.clone();names.extend(keys.iter().map(|(n,_)|n.clone()));
    let mut types=entry.types.clone();types.extend(bound.iter().map(|b|b.ty));
    let width=wide::width(&types);
    if width>256{return Err(error("computed JOIN physical width limit"));}
    budget(entry.rows.max(1),width)?;
    let mut dictionary=entry.dictionary.clone();
    let mut work=0usize;
    let mut blocks=Vec::with_capacity(entry.table.block_count());
    for id in 0..entry.table.block_count(){
        let block=entry.table.block_at(id)?;
        let n=block.row_count();
        let mut columns=(0..block.column_count()).map(|i|block.column(i).expect("bound column").clone()).collect::<Vec<_>>();
        for b in &bound{columns.extend(b.eval(&block,None,n,&mut work,&mut dictionary)?);}
        blocks.push(PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?);
    }
    Ok(super::Entry{names,types:types.clone(),table:crate::query::Table::new(width,blocks)?,
        rows:entry.rows,dictionary,defaults:vec![None;width],not_null:vec![false;types.len()],
        checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()})
}
pub(super) fn output_type(e:&Scalar,types:&[LogicalType],resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<LogicalType,DatabaseError>{
    Ok(bind(e,types,resolve)?.ty)
}

fn aggregate_input(e:&Scalar,types:&[LogicalType],resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    if !requires_typed(e)&&types.iter().all(|t|!t.is_wide()&&!t.is_float()&&!t.is_decimal()&&!matches!(t,LogicalType::Varchar|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::Interval|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz)){
        let (expr,ty)=super::scalar::bind_scalar(e,types,resolve)?;
        let program=crate::expression::ExpressionProgram::compile(types.len(),&[expr]).map_err(QueryError::from)?;
        Ok(Bound{ty,kind:Kind::IntegerExpression(program)})
    }else{bind(e,types,resolve)}
}
// Bind a typed scalar literal once, outside the candidate loop.
 // Restrict to actual constants, not arbitrary cast expressions.
pub(super) fn constant_join_operand(e:&Scalar)->Result<Option<(Value,LogicalType)>,DatabaseError>{
    let Scalar::Cast(input,t,_) = e else{return Ok(None);};
    if !matches!(input.as_ref(),Scalar::Literal(_)|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::Boolean(_)){
        return Ok(None);
    }
    if !(integer_type(*t)||numeric_type(*t)||matches!(t,LogicalType::Boolean|LogicalType::Varchar|LogicalType::Interval)||
        super::relational::fixed_logical_join_type(*t)){return Ok(None);}
    if matches!(input.as_ref(),Scalar::Literal(None)){return Ok(Some((Value::Null,*t)));}
    let bound=bind(e,&[],&|_|Err(error("column in literal JOIN operand")))?;
    let Kind::Constant(lanes)=bound.kind else{return Ok(None);};
    let width=wide::width(&[*t]);
    if lanes.len()!=width||bound.ty!=*t{return Err(error("literal JOIN operand schema mismatch"));}
    let block=PredicateBlock::from_columns(1,lanes.into_iter().map(|v|Column::constant(v,1)).collect(),cache_limit()).map_err(QueryError::from)?;
    let value=super::wide_select::read_value_at(&block,*t,&Dictionary::default(),0,0);
    Ok(Some((value,*t)))
}
pub(super) fn aggregate_expression_type(a:Agg,e:&Scalar,types:&[LogicalType],resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<LogicalType,DatabaseError>{
    aggregate_type(a,aggregate_input(e,types,resolve)?.ty)
}
fn float_column(ty:LogicalType,c:Column)->FloatColumn{
    FloatColumn::from_coordinate( if ty==LogicalType::Float{FloatPrecision::Float}else{FloatPrecision::Double},c)
}
fn decimal_column(ty:LogicalType,lanes:Vec<Column>)->Result<DecimalColumn,QueryError>{
    let LogicalType::Decimal(d)=ty else{return Err(QueryError::InvalidBindings);};
    DecimalColumn::from_bound_lanes(d,lanes).map_err(|_|QueryError::InvalidBindings)
}
// Common supported scalar domain for list/array constructors.
// BIGINT is the existing homogeneous signed-integer list domain.
fn construct_common(a:LogicalType,b:LogicalType)->Result<LogicalType,DatabaseError>{
    if a==b{return Ok(a);}
    let num=|t:LogicalType|t.signed()||t.is_float()||t.is_decimal();
    if !num(a)||!num(b){return Err(error("sequence elements require a common type; use explicit CAST"));}
    if a.is_float()||b.is_float(){return Ok(LogicalType::Double);}
    let shape=|t:LogicalType|match t{
        LogicalType::Decimal(d)=>(d.width()-d.scale(),d.scale()),
        _=>(19,0),
    };
    let (aw,as_)=shape(a);let(bw,bs)=shape(b);
    let scale=as_.max(bs);
    Ok(LogicalType::Decimal(decimal_type(aw.max(bw)+scale,scale)?))
}
fn construct_cast(b:Bound,target:LogicalType)->Result<Bound,DatabaseError>{
    if b.ty==target{return Ok(b);}
    let kind=if target==LogicalType::BigInt&&b.ty.signed(){
        Kind::RoundedIntegerCast(Box::new(b),false)
    }else if target==LogicalType::Double&&b.ty==LogicalType::Float{
        Kind::WidenFloat(Box::new(b))
    }else if target.is_decimal()&&b.ty.is_decimal(){
        Kind::DecimalCast(Box::new(b),false)
    }else if target.is_float()&&b.ty.is_decimal(){
        Kind::RealNumericCast(Box::new(b),false)
    }else if (target.is_float()||target.is_decimal())&&b.ty.signed(){
        Kind::IntegerCast(Box::new(b),false)
    }else{return Err(error("unsupported sequence element conversion"));};
    Ok(Bound{ty:target,kind})
}
fn bind_boolean(e:&Scalar,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    if matches!(e,Scalar::Literal(None)){return Ok(Bound{ty:LogicalType::Boolean,kind:Kind::Constant(vec![None])});}
    let b=bind(e,types,resolve)?;
    if b.ty!=LogicalType::Boolean{return Err(error("BOOLEAN expression required"));}
    Ok(b)
}
fn compare_coordinates(at:LogicalType,a:&[Column],bt:LogicalType,b:&[Column],i:usize,dictionary:&Dictionary)->Result<Option<std::cmp::Ordering>,QueryError>{
    let (Some(x),Some(y))=(a[0].get(i),b[0].get(i))else{return Ok(None);};
    let exact=|t:LogicalType,lanes:&[Column],h:i64|->Result<Decimal,QueryError>{
        if let LogicalType::Decimal(d)=t{
            numeric::decode_decimal(d,h,lanes.get(1).and_then(|c|c.get(i))).ok_or(QueryError::InvalidBindings)
        }else if t.signed(){
            Decimal::from_scaled(DecimalType::new(19,0).map_err(|_|QueryError::InvalidBindings)?,i128::from(h)).map_err(|_|QueryError::InvalidBindings)
        }else{Err(QueryError::InvalidBindings)}
    };
    Ok(Some(if at==bt&&is_enum_type(at){
        dictionary.get_blob(x).ok_or(QueryError::InvalidBindings)?.cmp(dictionary.get_blob(y).ok_or(QueryError::InvalidBindings)?)
    }else if at.is_float()&&bt.is_float(){
        numeric::logical_key(at,x).cmp(&numeric::logical_key(bt,y))
    }else if at==LogicalType::BitString&&bt==LogicalType::BitString{
        crate::bitstring::compare_encoded(dictionary.get_blob(x).ok_or(QueryError::InvalidBindings)?,dictionary.get_blob(y).ok_or(QueryError::InvalidBindings)?).ok_or(QueryError::InvalidBindings)?
    }else if at==LogicalType::Varchar&&bt==LogicalType::Varchar{
        dictionary.get(x).ok_or(QueryError::InvalidBindings)?.cmp(dictionary.get(y).ok_or(QueryError::InvalidBindings)?)
    }else if at==bt&&matches!(at,LogicalType::Boolean|LogicalType::Date|LogicalType::Time|
        LogicalType::Timestamp|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|
        LogicalType::TimestampTz){x.cmp(&y)}
    else{numeric::compare_decimal(exact(at,a,x)?,exact(bt,b,y)?)}))
}
fn charge(work:&mut usize,n:usize,width:usize)->Result<(),QueryError>{
    *work=work.checked_add(n.checked_mul(width).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
    if *work>MAX_EVAL_CELLS{return Err(QueryError::JoinOutputLimit);}
    Ok(())
}
// Convert the logical integer, never its biased or split storage key.
// Decimal scaling is exact; floating casts round directly in target precision.
fn integer_numeric_cast(v:wide::Integer,target:LogicalType)->Result<Vec<Option<i64>>,QueryError>{
    Ok(match target{
        LogicalType::Decimal(t)=>{
            let coeff=v.as_i128().ok_or(QueryError::Overflow)?
                .checked_mul(10i128.pow(u32::from(t.scale()))).ok_or(QueryError::Overflow)?;
            let d=Decimal::from_scaled(t,coeff).map_err(|_|QueryError::Overflow)?;
            if t.physical_lanes()==1{vec![Some(i64::try_from(d.coefficient()).map_err(|_|QueryError::Overflow)?)]}
            else{
                let (h,l)=wide::split(LogicalType::HugeInt,wide::Integer::Signed(d.coefficient()))
                    .ok_or(QueryError::Overflow)?;
                vec![Some(h),Some(l)]
            }
        }
        LogicalType::Float=>{
            let f=match v{wide::Integer::Signed(x)=>x as f32,wide::Integer::Unsigned(x)=>x as f32};
            if !f.is_finite(){return Err(QueryError::Overflow);}
            vec![Some(numeric::float_key(f))]
        }
        LogicalType::Double=>{
            let f=match v{wide::Integer::Signed(x)=>x as f64,wide::Integer::Unsigned(x)=>x as f64};
            vec![Some(numeric::double_key(f))]
        }
        _=>return Err(QueryError::InvalidBindings),
    })
}
// DuckDB rounds DECIMAL half away from zero and FLOAT/DOUBLE ties
// to even. Never use a saturating Rust float-to-integer cast unchecked.
fn decimal_rounded_integer(coefficient:i128,scale:u8)->Result<wide::Integer,QueryError>{
    let divisor=10i128.pow(u32::from(scale));
    let q=coefficient/divisor;
    let r=coefficient%divisor;
    let rounded=if scale!=0&&r.abs()>=divisor/2{
        q.checked_add(if coefficient<0{-1}else{1}).ok_or(QueryError::Overflow)?
    }else{q};
    Ok(wide::Integer::Signed(rounded))
}
fn float_rounded_integer(value:f64)->Result<wide::Integer,QueryError>{
    if !value.is_finite(){return Err(QueryError::Overflow);}
    // floor is exact for integral binary64 numbers; subtraction only
    // distinguishes half ties while a fractional part is representable.
    let lo=value.floor();
    let fraction=value-lo;
    let v=if fraction>0.5||(fraction==0.5&&lo%2.0!=0.0){lo+1.0}else{lo};
    if v<0.0{
        if v<(i128::MIN as f64){return Err(QueryError::Overflow);}
        Ok(wide::Integer::Signed(v as i128))
    }else{
        // u128::MAX rounds to 2^128 in binary64, an exclusive bound.
        if v>=u128::MAX as f64{return Err(QueryError::Overflow);}
        Ok(wide::Integer::Unsigned(v as u128))
    }
}
fn rounded_integer_at(ty:LogicalType,lanes:&[Column],i:usize)->Result<Option<wide::Integer>,QueryError>{
    let high=lanes.first().ok_or(QueryError::InvalidBindings)?.get(i);
    let Some(h)=high else{return Ok(None);};
    let value=match ty{
        LogicalType::Decimal(t)=>{
            let low=if ty.is_wide(){lanes.get(1).ok_or(QueryError::InvalidBindings)?.get(i)}else{None};
            let v=numeric::decode_decimal(t,h,low).ok_or(QueryError::InvalidBindings)?;
            decimal_rounded_integer(v.coefficient(),t.scale())?
        }
        LogicalType::Float=>float_rounded_integer(f64::from(numeric::float_from_key(h)))?,
        LogicalType::Double=>float_rounded_integer(numeric::double_from_key(h))?,
        LogicalType::HugeInt|LogicalType::UHugeInt=>{
            let l=lanes.get(1).and_then(|c|c.get(i)).ok_or(QueryError::InvalidBindings)?;
            wide::combine(ty,h,l).ok_or(QueryError::InvalidBindings)?
        }
        _ if integer_type(ty)||ty==LogicalType::Boolean=>wide::Integer::Signed(ty.decode(h)),
        _=>return Err(QueryError::InvalidBindings),
    };
    Ok(Some(value))
}
// Floating-to-decimal uses binary64 scaling and half-away rounding,
// as in DuckDB's fixed-width numeric conversion. Check the actual
// integer coefficient as well as the floating width boundary.
fn float_to_decimal(value:f64,t:DecimalType)->Result<Vec<Option<i64>>,QueryError>{
    let scale=10i128.pow(u32::from(t.scale())) as f64;
    let limit=10i128.pow(u32::from(t.width())) as f64;
    let coefficient=(value*scale).round();
    if !coefficient.is_finite()||coefficient<=-limit||coefficient>=limit{
        return Err(QueryError::Overflow);
    }
    let d=Decimal::from_scaled(t,coefficient as i128).map_err(|_|QueryError::Overflow)?;
    if t.physical_lanes()==1{
        Ok(vec![Some(i64::try_from(d.coefficient()).map_err(|_|QueryError::Overflow)?)])
    }else{
        let (h,l)=wide::split(LogicalType::HugeInt,wide::Integer::Signed(d.coefficient()))
            .ok_or(QueryError::Overflow)?;
        Ok(vec![Some(h),Some(l)])
    }
}
fn real_numeric_at(source:LogicalType,target:LogicalType,lanes:&[Column],i:usize)->Result<Vec<Option<i64>>,QueryError>{
    let Some(h)=lanes.first().ok_or(QueryError::InvalidBindings)?.get(i) else{
        return Ok(vec![None;wide::width(&[target])]);
    };
    if let LogicalType::Decimal(t)=source{
        let low=if source.is_wide(){lanes.get(1).ok_or(QueryError::InvalidBindings)?.get(i)}else{None};
        let decimal=numeric::decode_decimal(t,h,low).ok_or(QueryError::InvalidBindings)?;
        if !target.is_float(){return Err(QueryError::InvalidBindings);}
        // Parse the exact fixed-point spelling directly in the target
        // precision, avoiding separate rounding of coefficient and scale.
        return numeric::literal_key(target,&decimal.to_string()).map(|k|vec![Some(k)])
            .map_err(|_|QueryError::Overflow);
    }
    let value=match source{
        LogicalType::Float=>f64::from(numeric::float_from_key(h)),
        LogicalType::Double=>numeric::double_from_key(h),
        _=>return Err(QueryError::InvalidBindings),
    };
    match target{
        LogicalType::Decimal(t)=>float_to_decimal(value,t),
        LogicalType::Float=>{
            let f=value as f32;
            if value.is_finite()&&!f.is_finite(){return Err(QueryError::Overflow);}
            Ok(vec![Some(numeric::float_key(f))])
        }
        LogicalType::Double=>Ok(vec![Some(numeric::double_key(value))]),
        _=>Err(QueryError::InvalidBindings),
    }
}
// Parse a decimal/exponent spelling into an integer magnitude without
// converting through binary floating point. Round discarded digits away
// from zero at a half tie. Bound input length and exponent before work.
fn text_integer(text:&str)->Option<wide::Integer>{
    let text=text.trim();
    if text.is_empty()||text.len()>256{return None;}
    let (neg,s)=if let Some(s)=text.strip_prefix('-'){(true,s)}
        else if let Some(s)=text.strip_prefix('+'){(false,s)}else{(false,text)};
    let (mantissa,exponent)=match s.find(|c|c=='e'||c=='E'){
        Some(i)=>(&s[..i],s[i+1..].parse::<i32>().ok()?),
        None=>(s,0),
    };
    let mut digits=Vec::new();let mut point=None;
    for b in mantissa.bytes(){
        if b==b'.'&&point.is_none(){point=Some(digits.len());}
        else if b.is_ascii_digit(){digits.push(b-b'0');}
        else{return None;}
    }
    if digits.is_empty(){return None;}
    let split=point.unwrap_or(digits.len()) as i64+i64::from(exponent);
    if digits.iter().all(|&d|d==0)||split<0{return Some(wide::Integer::Signed(0));}
    let first=digits.iter().position(|&d|d!=0)? as i64;
    if split-first>39{return None;}
    let mut magnitude=0u128;
    for i in first..split{
        magnitude=magnitude.checked_mul(10)?.checked_add(u128::from(*digits.get(i as usize).unwrap_or(&0)))?;
    }
    if digits.get(split as usize).is_some_and(|&d|d>=5){magnitude=magnitude.checked_add(1)?;}
    if neg{
        if magnitude==1u128<<127{Some(wide::Integer::Signed(i128::MIN))}
        else{Some(wide::Integer::Signed(-i128::try_from(magnitude).ok()?))}
    }else{Some(wide::Integer::Unsigned(magnitude))}
}
fn parse_text_numeric(text:&str,target:LogicalType)->Result<Vec<Option<i64>>,QueryError>{
    match target{
        LogicalType::Uuid=>crate::uuid::encode(text).map_err(|_|QueryError::Overflow),
        LogicalType::Interval=>crate::temporal::Interval::parse(text).map(|v|{let(h,l)=v.lanes();vec![Some(h),Some(l)]}).map_err(|_|QueryError::Overflow),
        t if t.is_temporal()=>crate::temporal::parse_coordinate(t,text).map(|d|vec![Some(d)]).map_err(|_|QueryError::Overflow),
        LogicalType::Decimal(t)=>numeric::encode_decimal(t,text.trim()).map_err(|_|QueryError::Overflow),
        LogicalType::Float|LogicalType::Double=>numeric::literal_key(target,text).map(|k|vec![Some(k)]).map_err(|_|QueryError::Overflow),
        _ if integer_type(target)=>wide::encode_value(target,Some(text_integer(text).ok_or(QueryError::Overflow)?)).ok_or(QueryError::Overflow),
        _=>Err(QueryError::InvalidBindings),
    }
}
fn numeric_text_at(source:LogicalType,lanes:&[Column],i:usize)->Result<Option<String>,QueryError>{
    let Some(h)=lanes.first().ok_or(QueryError::InvalidBindings)?.get(i)else{return Ok(None);};
    let text=match source{
        LogicalType::Decimal(t)=>{
            let l=if source.is_wide(){lanes.get(1).ok_or(QueryError::InvalidBindings)?.get(i)}else{None};
            numeric::decode_decimal(t,h,l).ok_or(QueryError::InvalidBindings)?.to_string()
        }
        LogicalType::Float=>{let v=numeric::float_from_key(h);if v.is_finite()&&v.fract()==0.0{format!("{v:.1}")}else{v.to_string().to_ascii_lowercase()}},
        LogicalType::Double=>{let v=numeric::double_from_key(h);if v.is_finite()&&v.fract()==0.0{format!("{v:.1}")}else{v.to_string().to_ascii_lowercase()}},
        LogicalType::Boolean=>(h!=0).to_string(),
        LogicalType::Date=>crate::temporal::format_date(i32::try_from(h).map_err(|_|QueryError::InvalidBindings)?),
        LogicalType::Time=>crate::temporal::format_time(h),
        LogicalType::Timestamp=>crate::temporal::format_timestamp(h),
        LogicalType::TimestampTz=>crate::temporal::format_timestamp_tz(h),
        LogicalType::TimeTz=>crate::temporal::format_time_tz(h),
        LogicalType::Uuid=>crate::uuid::format(crate::uuid::decode(h,lanes.get(1).and_then(|c|c.get(i)).ok_or(QueryError::InvalidBindings)?)),
        t if t.timestamp_units().is_some()=>crate::temporal::format_precise_timestamp(t,h),
        LogicalType::Interval=>crate::temporal::Interval::from_lanes(h,lanes.get(1).and_then(|c|c.get(i)).ok_or(QueryError::InvalidBindings)?).format(),
        LogicalType::HugeInt|LogicalType::UHugeInt=>{
            let l=lanes.get(1).and_then(|c|c.get(i)).ok_or(QueryError::InvalidBindings)?;
            wide::combine(source,h,l).ok_or(QueryError::InvalidBindings)?.to_string()
        }
        _ if integer_type(source)=>source.decode(h).to_string(),
        _=>return Err(QueryError::InvalidBindings),
    };
    Ok(Some(text))
}
// Preserve affine blocks when an interval certificate proves that every
// coordinate is finite and representable. Otherwise use checked row evaluation.
fn temporal_binary_columns(op:Arithmetic,a:LogicalType,b:LogicalType,l:&Column,r:&Column,n:usize)->Result<Column,QueryError>{
    if n==0{return Ok(Column::constant(None,0));}
    let param=|c:&Column|->Option<(i64,i64)>{
        if c.validity_words().is_some(){return None;}
        let (lo,hi)=c.range()?;
        if lo==hi{Some((lo,0))}else{c.affine_parameters()}
    };
    if let (Some((la,lb)),Some((ra,rb)),Some((l0,l1)),Some((r0,r1)))=(param(l),param(r),l.range(),r.range()){
        if let Some((x,y))=crate::temporal::affine_binary_certificate(op,a,b,(l0,l1),(r0,r1),(la,lb),(ra,rb)){
            if let Ok(c)=Column::affine(x,y,n){return Ok(c);}
        }
    }
    let values=(0..n).map(|i|match (l.get(i),r.get(i)){
        (Some(x),Some(y))=>crate::temporal::binary_coordinate(op,a,b,x,y).map(Some).map_err(|_|QueryError::Overflow),
        _=>Ok(None),
    }).collect::<Result<Vec<_>,_>>()?;
    Ok(crate::representation::choose(values))
}
impl Bound{
    fn eval(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        charge(work,n,width)?;
        match &self.kind{
            Kind::Input(..)|Kind::Constant(..)|Kind::IntegerExpression(..)|Kind::WidenFloat(..)|Kind::IntegerCast(..)|Kind::RoundedIntegerCast(..)|Kind::RealNumericCast(..)|Kind::TemporalCall(..)=>self.eval_group_0(block,selected,n,work,dictionary),
            Kind::TemporalDiff(..)|Kind::TemporalPart(..)|Kind::CalendarInterval(..)|Kind::TimestampDifference(..)|Kind::IntervalBinary(..)|Kind::TemporalBinary(..)|Kind::TemporalCast(..)|Kind::StringLiteral(..)=>self.eval_group_1(block,selected,n,work,dictionary),
            Kind::DecimalSequenceCast(..)|Kind::DecimalSequenceCall(..)|Kind::FloatSequenceCast(..)|Kind::FloatSequenceCall(..)|Kind::BoolSequenceCall(..)|Kind::SequenceSearch(..)|Kind::Comparison(..)|Kind::IsNull(..)=>self.eval_group_2(block,selected,n,work,dictionary),
            Kind::BooleanNot(..)|Kind::BooleanLogic(..)|Kind::SequenceQuantiles(..)|Kind::SequenceQuantile(..)|Kind::SequenceBitFold(..)|Kind::SequenceEndpoint(..)|Kind::SequenceStringAgg(..)|Kind::SequenceFrequency(..)=>self.eval_group_3(block,selected,n,work,dictionary),
            Kind::SequenceStatistic(..)|Kind::SequenceBitStringAgg(..)|Kind::UnsignedSequenceCall(..)|Kind::RecursiveAggregate(..)|Kind::RecursiveKeyOp(..)|Kind::RecursiveSetOp(..)|Kind::RecursiveSelection(..)|Kind::RecursiveSequence(..)=>self.eval_group_4(block,selected,n,work,dictionary),
            Kind::EnumQuery(..)|Kind::JsonCast(..)|Kind::JsonTransform(..)|Kind::JsonStructural(..)|Kind::JsonMultiPath(..)|Kind::JsonQuery(..)|Kind::EnumCast(..)|Kind::UnionConstruct(..)|Kind::UnionCast(..)=>self.eval_group_5(block,selected,n,work,dictionary),
            Kind::UnionProject(..)|Kind::RecursiveArrayCast(..)|Kind::StructPack(..)|Kind::RecursiveConstruct(..)|Kind::StructProject(..)|Kind::StructExtract(..)|Kind::MapEntries(..)|Kind::MapAccess(..)|Kind::MapOperation(..)=>self.eval_group_6(block,selected,n,work,dictionary),
            Kind::SequenceApproxCountDistinct(..)|Kind::SequenceCount(..)|Kind::SequenceOrder(..)|Kind::SequenceConstruct(..)|Kind::IntegerRange(..)|Kind::LambdaReduce(..)|Kind::LambdaTransform(..)|Kind::SequenceResize(..)=>self.eval_group_7(block,selected,n,work,dictionary),
            Kind::SequenceSelect(..)|Kind::VectorCross(..)|Kind::VectorFold(..)|Kind::SequenceSet(..)|Kind::SequencePush(..)|Kind::SequenceEdit(..)|Kind::TextSequenceCall(..)|Kind::ArrayCast(..)=>self.eval_group_8(block,selected,n,work,dictionary),
            Kind::ListCall(..)|Kind::BinaryCall(..)|Kind::BlobLiteral(..)|Kind::BitScalar(..)|Kind::BitStringCast(..)|Kind::BlobCast(..)|Kind::TextCast(..)|Kind::DecimalCast(..)=>self.eval_group_9(block,selected,n,work,dictionary),
            Kind::Binary(..)=>self.eval_group_10(block,selected,n,work,dictionary),
            Kind::ForeignScalar(callback,args)=>eval_foreign_scalar(self.ty,callback.as_ref(),args,block,selected,n,work,dictionary),
        }
    }
    #[inline(never)]
    fn eval_group_0(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::Input(start)=>{
                (0..width).map(|i|{
                    let c=block.column(start+i).ok_or(QueryError::InvalidBindings)?;
                    match selected{None=>Ok(c.clone()),Some(rows)=>{
                        if rows.last().zip(rows.first()).is_some_and(|(&last,&first)|last-first+1==rows.len()){
                            Ok(c.slice(rows[0],rows[rows.len()-1]+1)?)
                        }else{Ok(c.take(rows)?)}
                    }}
                }).collect::<Result<Vec<_>,QueryError>>()?
            }
            Kind::Constant(values)=>values.iter().map(|&v|Column::constant(v,n)).collect(),
            Kind::IntegerExpression(p)=>{
                charge(work,n,p.instruction_count())?;
                p.execute(block,selected)?
            },
            Kind::WidenFloat(b)=>{
                let mut lanes=b.eval(block,selected,n,work,dictionary)?;
                let c=lanes.pop().ok_or(QueryError::InvalidBindings)?;
                vec![crate::representation::choose((0..n).map(|i|c.get(i).map(|k|numeric::logical_key(b.ty,k))).collect())]
            }
            Kind::IntegerCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let width=wide::width(&[self.ty]);
                let mut out:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let high=input.first().ok_or(QueryError::InvalidBindings)?.get(i);
                    let value=if matches!(b.ty,LogicalType::HugeInt|LogicalType::UHugeInt){
                        let low=input.get(1).ok_or(QueryError::InvalidBindings)?.get(i);
                        match (high,low){
                            (None,None)=>None,
                            (Some(h),Some(l))=>Some(wide::combine(b.ty,h,l).ok_or(QueryError::InvalidBindings)?),
                            _=>return Err(QueryError::InvalidBindings),
                        }
                    }else{high.map(|v|wide::Integer::Signed(b.ty.decode(v)))};
                    let encoded=value.map(|v|integer_numeric_cast(v,self.ty)).transpose();
                    match encoded{
                        Ok(Some(lanes))=>{
                            if lanes.len()!=width{return Err(QueryError::InvalidBindings);}
                            for (col,lane) in out.iter_mut().zip(lanes){col.push(lane);}
                        }
                        Ok(None)=>for col in &mut out{col.push(None);},
                        Err(_) if *try_cast=>for col in &mut out{col.push(None);},
                        Err(e)=>return Err(e),
                    }
                }
                out.into_iter().map(crate::representation::choose).collect()
            }
            Kind::RoundedIntegerCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let mut out:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let encoded=rounded_integer_at(b.ty,&input,i)
                        .and_then(|v|wide::encode_value(self.ty,v).ok_or(QueryError::Overflow));
                    match encoded{
                        Ok(lanes)=>{
                            if lanes.len()!=width{return Err(QueryError::InvalidBindings);}
                            for (col,lane) in out.iter_mut().zip(lanes){col.push(lane);}
                        }
                        Err(QueryError::Overflow) if *try_cast=>for col in &mut out{col.push(None);},
                        Err(e)=>return Err(e),
                    }
                }
                out.into_iter().map(crate::representation::choose).collect()
            }
            Kind::RealNumericCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let mut out:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    match real_numeric_at(b.ty,self.ty,&input,i){
                        Ok(lanes)=>{
                            if lanes.len()!=width{return Err(QueryError::InvalidBindings);}
                            for (col,lane) in out.iter_mut().zip(lanes){col.push(lane);}
                        }
                        Err(QueryError::Overflow) if *try_cast=>for col in &mut out{col.push(None);},
                        Err(e)=>return Err(e),
                    }
                }
                out.into_iter().map(crate::representation::choose).collect()
            }
            Kind::TemporalCall(f,args)=>{
                use crate::temporal::CalendarCall as C;
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                if f.is_clock(){
                    let value=f.clock_value(super::session_timestamp()?).map_err(QueryError::ScalarData)?;
                    return Ok(vec![Column::constant(Some(value),n)]);
                }
                if *f==C::Age{
                    let current=if args.len()==1{
                        let t=super::session_timestamp()?;
                        Some(t.div_euclid(crate::temporal::MICROS_PER_DAY)*crate::temporal::MICROS_PER_DAY)
                    }else{None};
                    let mut high=Vec::with_capacity(n);
                    let mut low=Vec::with_capacity(n);
                    let mut cache=BTreeMap::new();
                    for i in 0..n{
                        let pair=if let Some(t)=current{(Some(t),inputs[0][0].get(i))}else{(inputs[0][0].get(i),inputs[1][0].get(i))};
                        let result=match pair{
                            (Some(a),Some(b))=>{
                                if let Some(&v)=cache.get(&(a,b)){v}else{
                                    let v=crate::temporal::calendar_age(a,b).map_err(QueryError::ScalarData)?.map(|v|v.lanes());
                                    if cache.len()<1024{cache.insert((a,b),v);}
                                    v
                                }
                            }
                            _=>None,
                        };
                        high.push(result.map(|v|v.0));
                        low.push(result.map(|v|v.1));
                    }
                    return Ok(vec![crate::representation::choose(high),crate::representation::choose(low)]);
                }
                if matches!(f,C::Epoch|C::EpochMs|C::EpochUs|C::EpochNs)&&args[0].ty==LogicalType::Interval{
                    let h=inputs[0].first().ok_or(QueryError::InvalidBindings)?;
                    let l=inputs[0].get(1).ok_or(QueryError::InvalidBindings)?;
                    let values=(0..n).map(|i|match(h.get(i),l.get(i)){
                        (None,None)=>Ok(None),
                        (Some(h),Some(l))=>f.interval_epoch(crate::temporal::Interval::from_lanes(h,l)).map(Some).map_err(QueryError::ScalarData),
                        _=>Err(QueryError::InvalidBindings),
                    }).collect::<Result<Vec<_>,QueryError>>()?;
                    return Ok(vec![crate::representation::choose(values)]);
                }
                if *f==C::TimezoneConvert{
                    let mut values=Vec::with_capacity(n);
                    let mut checked=std::collections::BTreeSet::new();
                    for i in 0..n{
                        let value=match(inputs[0][0].get(i),inputs[1][0].get(i)){
                            (Some(zone),Some(value))=>{
                                if !checked.contains(&zone){
                                    let name=dictionary.get(zone).ok_or(QueryError::InvalidBindings)?;
                                    crate::temporal::require_utc_zone(name).map_err(QueryError::ScalarData)?;
                                    if checked.len()<64{checked.insert(zone);}
                                }
                                Some(value)
                            }
                            _=>None,
                        };
                        values.push(value);
                    }
                    return Ok(vec![crate::representation::choose(values)]);
                }
                if *f==C::TimeBucket{
                    use crate::temporal::{BucketAnchor,BucketWidth,Interval};
                    let mut cache=BTreeMap::<(i64,i64),BucketWidth>::new();
                    let mut values=Vec::with_capacity(n);
                    let data_error=|e:String|QueryError::ScalarData(e);
                    for i in 0..n{
                        if inputs.iter().any(|lanes|lanes.first().and_then(|c|c.get(i)).is_none()){
                            values.push(None);continue;
                        }
                        let hi=inputs[0][0].get(i).ok_or(QueryError::InvalidBindings)?;
                        let lo=inputs[0].get(1).and_then(|c|c.get(i)).ok_or(QueryError::InvalidBindings)?;
                        let key=(hi,lo);
                        let width=if let Some(&v)=cache.get(&key){v}else{
                            let v=BucketWidth::new(Interval::from_lanes(hi,lo)).map_err(data_error)?;
                            if cache.len()<1024{cache.insert(key,v);}v
                        };
                        let value=inputs[1][0].get(i).ok_or(QueryError::InvalidBindings)?;
                        let anchor=if args.len()==2{BucketAnchor::Default}else{
                            let h=inputs[2][0].get(i).ok_or(QueryError::InvalidBindings)?;
                            if args[2].ty==LogicalType::Interval{
                                let l=inputs[2].get(1).and_then(|c|c.get(i)).ok_or(QueryError::InvalidBindings)?;
                                BucketAnchor::Offset(Interval::from_lanes(h,l))
                            }else if args[2].ty==LogicalType::Varchar{
                                let name=dictionary.get(h).ok_or(QueryError::InvalidBindings)?;
                                crate::temporal::require_utc_zone(name).map_err(data_error)?;
                                BucketAnchor::Default
                            }else{BucketAnchor::Origin(h)}
                        };
                        values.push(width.evaluate(self.ty,value,anchor).map_err(data_error)?);
                    }
                    return Ok(vec![crate::representation::choose(values)]);
                }
                if matches!(f,C::ToInterval(_)|C::ToTimestamp|C::NormalizedInterval){
                    use crate::temporal::{self,Interval,Part};
                    let mut out:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                    let data_error=|e:String|QueryError::ScalarData(e);
                    for i in 0..n{
                        let value=if let Some(h)=inputs[0][0].get(i){
                            match f{
                                C::ToTimestamp=>{
                                    let micros=temporal::scaled_epoch_micros(numeric::double_from_key(h),1_000_000.0).map_err(data_error)?;
                                    if micros==i64::MIN||micros==i64::MAX{return Err(QueryError::ScalarData("TIMESTAMP overflow".into()));}
                                    vec![Some(micros)]
                                }
                                C::ToInterval(unit)=>{
                                    let v=if matches!(unit,Part::Second|Part::Millisecond){
                                        temporal::interval_from_fraction(*unit,numeric::double_from_key(h))
                                    }else{
                                        temporal::interval_from_integer(*unit,h)
                                    }.map_err(data_error)?;
                                    let (hi,lo)=v.lanes();vec![Some(hi),Some(lo)]
                                }
                                C::NormalizedInterval=>{
                                    let l=inputs[0].get(1).and_then(|c|c.get(i)).ok_or(QueryError::InvalidBindings)?;
                                    let (hi,lo)=Interval::from_lanes(h,l).normalized().map_err(data_error)?.lanes();
                                    vec![Some(hi),Some(lo)]
                                }
                                _=>return Err(QueryError::InvalidBindings),
                            }
                        }else{vec![None;width]};
                        if value.len()!=width{return Err(QueryError::InvalidBindings);}
                        for (lane,v) in out.iter_mut().zip(value){lane.push(v);}
                    }
                    return Ok(out.into_iter().map(crate::representation::choose).collect());
                }
                if f.is_dynamic(){
                    use crate::temporal::{Part,Interval};
                    let source=args[1].ty;
                    let truncate=*f==C::DynamicTrunc;
                    let difference=matches!(f,C::DynamicDiff|C::DynamicSub);
                    let mut cache=BTreeMap::<i64,Part>::new();
                    let mut out:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                    let infinite=|v:i64|match source{
                        LogicalType::Date=>v==i64::from(i32::MIN)||v==i64::from(i32::MAX),
                        LogicalType::Timestamp|LogicalType::TimestampTz|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs=>v==i64::MIN||v==i64::MAX,
                        _=>false,
                    };
                    for i in 0..n{
                        let value=(||->Result<Vec<Option<i64>>,QueryError>{
                            let null=||vec![None;width];
                            if inputs.iter().any(|lanes|lanes.first().and_then(|c|c.get(i)).is_none()){return Ok(null());}
                            let unit=inputs[0][0].get(i).ok_or(QueryError::InvalidBindings)?;
                            let v=inputs[1][0].get(i).ok_or(QueryError::InvalidBindings)?;
                            let rhs=if difference{Some(inputs[2][0].get(i).ok_or(QueryError::InvalidBindings)?)}else{None};
                            if !truncate&&(infinite(v)||rhs.is_some_and(infinite)){return Ok(null());}
                            let part=if let Some(&part)=cache.get(&unit){part}else{
                                let name=dictionary.get(unit).ok_or(QueryError::InvalidBindings)?;
                                charge(work,name.len().checked_add(1).ok_or(QueryError::Overflow)?,1)?;
                                let part=if truncate||difference{Part::parse_difference(name)}else{Part::parse(name)}
                                    .ok_or_else(||QueryError::ScalarData(format!("unsupported date unit: {name}")))?;
                                if cache.len()<1024{cache.insert(unit,part);}
                                part
                            };
                            let data_error=|e:String|QueryError::ScalarData(e);
                            if let Some(rhs)=rhs{
                                return Ok(vec![part.difference(source,v,rhs,*f==C::DynamicSub).map_err(data_error)?]);
                            }
                            if part.output_type(source,truncate)!=Some(self.ty){
                                return Err(QueryError::ScalarData("date unit is not supported for input type".into()));
                            }
                            if source==LogicalType::Interval{
                                let low=inputs[1].get(1).and_then(|c|c.get(i)).ok_or(QueryError::InvalidBindings)?;
                                let interval=Interval::from_lanes(v,low);
                                if truncate{
                                    let (h,l)=part.truncate_interval(interval).map_err(data_error)?.lanes();
                                    Ok(vec![Some(h),Some(l)])
                                }else{Ok(vec![Some(part.interval_part(interval).map_err(data_error)?)])}
                            }else{Ok(vec![part.evaluate(source,v,truncate).map_err(data_error)?])}
                        })()?;
                        if value.len()!=width{return Err(QueryError::InvalidBindings);}
                        for (lane,v) in out.iter_mut().zip(value){lane.push(v);}
                    }
                    return Ok(out.into_iter().map(crate::representation::choose).collect());
                }
                if matches!(f,C::DayName|C::MonthName){
                    let names:&[&str]=if *f==C::DayName{
                        &["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"]
                    }else{
                        &["January","February","March","April","May","June","July","August","September","October","November","December"]
                    };
                    let mut keys=vec![None;names.len()];
                    let mut values=Vec::with_capacity(n);
                    for i in 0..n{
                        let idx=if let Some(v)=inputs[0][0].get(i){f.unary(args[0].ty,v).map_err(|_|QueryError::Overflow)?}else{None};
                        let key=if let Some(idx)=idx{
                            let j=usize::try_from(idx).map_err(|_|QueryError::InvalidBindings)?;
                            let name=names.get(j).ok_or(QueryError::InvalidBindings)?;
                            if keys[j].is_none(){keys[j]=Some(dictionary.intern(name).map_err(|_|QueryError::JoinOutputLimit)?);}
                            keys[j]
                        }else{None};
                        values.push(key);
                    }
                    return Ok(vec![crate::representation::choose(values)]);
                }
                let calculate=|i:usize|->Result<Option<i64>,QueryError>{
                    if inputs.iter().any(|lanes|lanes.first().and_then(|c|c.get(i)).is_none()){return Ok(None);}
                    if !f.is_constructor(){
                        let v=inputs[0][0].get(i).ok_or(QueryError::InvalidBindings)?;
                        return f.unary(args[0].ty,v).map_err(|_|QueryError::Overflow);
                    }
                    let mut ints=Vec::with_capacity(args.len());
                    let seconds=f.has_seconds(args.len());
                    for (j,a) in args.iter().enumerate(){
                        if seconds&&j+1==args.len(){break;}
                        let value=rounded_integer_at(a.ty,&inputs[j],i)?.and_then(|v|v.as_i128()).ok_or(QueryError::Overflow)?;
                        ints.push(i64::try_from(value).map_err(|_|QueryError::Overflow)?);
                    }
                    let secs=if seconds{
                        let j=args.len()-1;let a=&args[j];
                        let h=inputs[j][0].get(i).ok_or(QueryError::InvalidBindings)?;
                        Some(match a.ty{
                            LogicalType::Float=>f64::from(numeric::float_from_key(h)),
                            LogicalType::Double=>numeric::double_from_key(h),
                            LogicalType::Decimal(d)=>{
                                let l=inputs[j].get(1).and_then(|c|c.get(i));
                                numeric::decode_decimal(d,h,l).ok_or(QueryError::InvalidBindings)?.to_string().parse::<f64>().map_err(|_|QueryError::Overflow)?
                            }
                            _=>rounded_integer_at(a.ty,&inputs[j],i)?.ok_or(QueryError::InvalidBindings)?.to_string().parse::<f64>().map_err(|_|QueryError::Overflow)?,
                        })
                    }else{None};
                    f.construct(&ints,secs).map(Some).map_err(|_|QueryError::Overflow)
                };
                if n>0&&inputs.iter().flatten().all(|c|c.validity_words().is_none()&&c.range().is_some_and(|(lo,hi)|lo==hi)){
                    vec![Column::constant(calculate(0)?,n)]
                }else{
                    let values=(0..n).map(calculate).collect::<Result<Vec<_>,_>>()?;
                    vec![crate::representation::choose(values)]
                }
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_1(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::TemporalDiff(part,a,b,complete)=>{
                let left=a.eval(block,selected,n,work,dictionary)?;
                let right=b.eval(block,selected,n,work,dictionary)?;
                let l=left.first().ok_or(QueryError::InvalidBindings)?;
                let r=right.first().ok_or(QueryError::InvalidBindings)?;
                let calculate=|x:Option<i64>,y:Option<i64>|match(x,y){
                    (Some(x),Some(y))=>part.difference(a.ty,x,y,*complete).map_err(|_|QueryError::Overflow),
                    _=>Ok(None),
                };
                if n>0&&l.validity_words().is_none()&&r.validity_words().is_none()&&
                    l.range().is_some_and(|(lo,hi)|lo==hi)&&r.range().is_some_and(|(lo,hi)|lo==hi){
                    vec![Column::constant(calculate(l.get(0),r.get(0))?,n)]
                }else{
                    let values=(0..n).map(|i|calculate(l.get(i),r.get(i))).collect::<Result<Vec<_>,_>>()?;
                    vec![crate::representation::choose(values)]
                }
            }
            Kind::TemporalPart(part,b,truncate)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let c=input.first().ok_or(QueryError::InvalidBindings)?;
                if b.ty==LogicalType::Interval{
                    let low=input.get(1).ok_or(QueryError::InvalidBindings)?;
                    if *truncate{
                        let mut high_out=Vec::with_capacity(n);
                        let mut low_out=Vec::with_capacity(n);
                        let mut cache=BTreeMap::new();
                        for i in 0..n{
                            let (h,l)=match(c.get(i),low.get(i)){
                                (None,None)=>(None,None),
                                (Some(h),Some(l))=>{
                                    let key=(h,l);
                                    let pair=if let Some(v)=cache.get(&key){*v}else{
                                        let v=part.truncate_interval(crate::temporal::Interval::from_lanes(h,l))
                                            .map_err(|_|QueryError::InvalidBindings)?.lanes();
                                        if cache.len()<1024{cache.insert(key,v);}
                                        v
                                    };
                                    (Some(pair.0),Some(pair.1))
                                }
                                _=>return Err(QueryError::InvalidBindings),
                            };
                            high_out.push(h);low_out.push(l);
                        }
                        return Ok(vec![crate::representation::choose(high_out),crate::representation::choose(low_out)]);
                    }
                    let mut cache=BTreeMap::new();
                    let mut values=Vec::with_capacity(n);
                    for i in 0..n{
                        let value=match(c.get(i),low.get(i)){
                            (None,None)=>None,
                            (Some(h),Some(l))=>{
                                let key=(h,l);
                                let v=if let Some(v)=cache.get(&key){*v}else{
                                    let v=part.interval_part(crate::temporal::Interval::from_lanes(h,l)).map_err(|_|QueryError::InvalidBindings)?;
                                    if cache.len()<1024{cache.insert(key,v);}
                                    v
                                };
                                Some(v)
                            }
                            _=>return Err(QueryError::InvalidBindings),
                        };
                        values.push(value);
                    }
                    return Ok(vec![crate::representation::choose(values)]);
                }
                let transform=|v:i64|part.evaluate(b.ty,v,*truncate).map_err(|_|QueryError::Overflow);
                if n>0&&c.validity_words().is_none()&&c.range().is_some_and(|(lo,hi)|lo==hi){
                    vec![Column::constant(transform(c.get(0).ok_or(QueryError::InvalidBindings)?)?,n)]
                }else{
                    let values=(0..n).map(|i|match c.get(i){Some(v)=>transform(v),None=>Ok(None)})
                        .collect::<Result<Vec<_>,_>>()?;
                    vec![crate::representation::choose(values)]
                }
            }
            Kind::CalendarInterval(op,a,b)=>{
                let (calendar,delta)=if a.ty==LogicalType::Interval{(b,a)}else{(a,b)};
                let source=calendar.eval(block,selected,n,work,dictionary)?;
                let interval=delta.eval(block,selected,n,work,dictionary)?;
                let v=source.first().ok_or(QueryError::InvalidBindings)?;
                let h=interval.first().ok_or(QueryError::InvalidBindings)?;
                let l=interval.get(1).ok_or(QueryError::InvalidBindings)?;
                let values=(0..n).map(|i|{
                    match (v.get(i),h.get(i),l.get(i)){
                        (Some(v),Some(h),Some(l))=>crate::temporal::apply_interval(calendar.ty,v,crate::temporal::Interval::from_lanes(h,l),*op==Arithmetic::Subtract)
                            .map(Some).map_err(|_|QueryError::Overflow),
                        (_,None,None)|(None,Some(_),Some(_))=>Ok(None),
                        _=>Err(QueryError::InvalidBindings),
                    }
                }).collect::<Result<Vec<_>,_>>()?;
                vec![crate::representation::choose(values)]
            }
            Kind::TimestampDifference(a,b)=>{
                let left=a.eval(block,selected,n,work,dictionary)?;
                let right=b.eval(block,selected,n,work,dictionary)?;
                let a=left.first().ok_or(QueryError::InvalidBindings)?;
                let b=right.first().ok_or(QueryError::InvalidBindings)?;
                let mut high=Vec::with_capacity(n);let mut low=Vec::with_capacity(n);
                for i in 0..n{
                    let value=match(a.get(i),b.get(i)){
                        (Some(a),Some(b))=>Some(crate::temporal::timestamp_difference(a,b).map_err(|_|QueryError::Overflow)?.lanes()),
                        _=>None,
                    };
                    high.push(value.map(|v|v.0));low.push(value.map(|v|v.1));
                }
                vec![crate::representation::choose(high),crate::representation::choose(low)]
            }
            Kind::IntervalBinary(op,a,b)=>{
                let left=a.eval(block,selected,n,work,dictionary)?;
                let right=b.eval(block,selected,n,work,dictionary)?;
                let mut high=Vec::with_capacity(n);let mut low=Vec::with_capacity(n);
                for i in 0..n{
                    let get=|v:&[Column]|->Result<Option<crate::temporal::Interval>,QueryError>{
                        match (v.first().ok_or(QueryError::InvalidBindings)?.get(i),v.get(1).ok_or(QueryError::InvalidBindings)?.get(i)){
                            (Some(h),Some(l))=>Ok(Some(crate::temporal::Interval::from_lanes(h,l))),
                            (None,None)=>Ok(None),_=>Err(QueryError::InvalidBindings),
                        }
                    };
                    let result=if *op==Arithmetic::Multiply{
                        match(get(&left)?,right.first().ok_or(QueryError::InvalidBindings)?.get(i)){
                            (Some(v),Some(k))=>{
                                let scaled=if b.ty==LogicalType::BigInt{v.scale_integer(k)}
                                    else{v.scale_float(numeric::double_from_key(k))};
                                Some(scaled.map_err(QueryError::ScalarData)?.lanes())
                            }
                            _=>None,
                        }
                    }else{
                        match (get(&left)?,get(&right)?){
                            (Some(a),Some(b))=>Some(a.arithmetic(b,*op==Arithmetic::Subtract).ok_or(QueryError::Overflow)?.lanes()),
                            _=>None,
                        }
                    };
                    high.push(result.map(|v|v.0));low.push(result.map(|v|v.1));
                }
                vec![crate::representation::choose(high),crate::representation::choose(low)]
            }
            Kind::TemporalBinary(op,a,b)=>{
                let left=a.eval(block,selected,n,work,dictionary)?;
                let right=b.eval(block,selected,n,work,dictionary)?;
                let l=left.first().ok_or(QueryError::InvalidBindings)?;
                let r=right.first().ok_or(QueryError::InvalidBindings)?;
                vec![temporal_binary_columns(*op,a.ty,b.ty,l,r,n)?]
            }
            Kind::TemporalCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let c=input.first().ok_or(QueryError::InvalidBindings)?;
                let values=(0..n).map(|i|match c.get(i){
                    None=>Ok(None),
                    Some(v)=>match crate::temporal::cast_coordinate(b.ty,self.ty,v){
                        Ok(v)=>Ok(Some(v)),Err(_) if *try_cast=>Ok(None),Err(_)=>Err(QueryError::Overflow),
                    }
                }).collect::<Result<Vec<_>,_>>()?;
                vec![crate::representation::choose(values)]
            }
            Kind::StringLiteral(s)=>{
                vec![Column::constant(s.as_deref().map(|s|dictionary.intern(s).map_err(|_|QueryError::JoinOutputLimit)).transpose()?,n)]
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_2(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::DecimalSequenceCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let c=input.first().ok_or(QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=c.get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),1)?;
                    let v=match crate::list::decimal_convert(b.ty,self.ty,bytes){
                        Some(bytes)=>Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?),
                        None if *try_cast=>None,None=>return Err(QueryError::Overflow),
                    };
                    cache.insert(id,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::DecimalSequenceCall(f,args)=>{
                let input=args.iter().map(|b|b.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<(i64,Option<i64>),Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=input[0][0].get(i)else{for v in &mut values{v.push(None);}continue;};
                    let arg=input.get(1).and_then(|lanes|lanes[0].get(i));
                    let key=(id,arg);
                    let lanes=if let Some(v)=cache.get(&key){v.clone()}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                        if !matches!(f,crate::list::Function::Length|crate::list::Function::Extract){
                            let factor=if matches!(f,crate::list::Function::Sort|crate::list::Function::Distinct){
                                (usize::BITS-bytes.len().max(1).leading_zeros())as usize
                            }else{1};
                            charge(work,bytes.len(),factor)?;
                        }
                        let result=if matches!(f,crate::list::Function::Sum|crate::list::Function::Avg){
                            crate::list::decimal_aggregate(*f,args[0].ty,bytes).map_err(|e|match e{
                                crate::numeric::NumericError::Overflow=>QueryError::Overflow,
                                _=>QueryError::InvalidBindings,
                            })?
                        }else{crate::list::decimal_apply(*f,args[0].ty,bytes,arg).ok_or(QueryError::InvalidBindings)?};
                        let v=match result{
                            crate::list::Output::Scalar(v)=>vec![v],
                            crate::list::Output::Wide(v)=>{
                                if width==1{vec![v.map(i64::try_from).transpose().map_err(|_|QueryError::Overflow)?]}
                                else{wide::encode_value(LogicalType::HugeInt,v.map(wide::Integer::Signed)).ok_or(QueryError::Overflow)?}
                            }
                            crate::list::Output::List(Some(bytes))=>vec![Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?)],
                            crate::list::Output::List(None)=>vec![None],
                        };
                        if v.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(key,v.clone());v
                    };
                    for (v,k) in values.iter_mut().zip(lanes){v.push(k);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::FloatSequenceCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let c=input.first().ok_or(QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=c.get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),1)?;
                    let converted=crate::list::float_convert(b.ty,self.ty,bytes);
                    let v=match converted{
                        Some(bytes)=>Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?),
                        None if *try_cast=>None,None=>return Err(QueryError::Overflow),
                    };
                    cache.insert(id,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::FloatSequenceCall(f,args)=>{
                let input=args.iter().map(|b|b.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<(i64,Option<i64>),Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=input[0][0].get(i)else{values.push(None);continue;};
                    let arg=input.get(1).and_then(|lanes|lanes[0].get(i));
                    let key=(id,arg);
                    if let Some(v)=cache.get(&key){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    if !matches!(f,crate::list::Function::Length|crate::list::Function::Extract){
                        let factor=if matches!(f,crate::list::Function::Sort|crate::list::Function::Distinct){
                            (usize::BITS-bytes.len().max(1).leading_zeros())as usize
                        }else{1};
                        charge(work,bytes.len(),factor)?;
                    }
                    let result=crate::list::float_apply(*f,args[0].ty,bytes,arg).ok_or(QueryError::InvalidBindings)?;
                    let v=match result{
                        crate::list::Output::Scalar(v)=>v,
                        crate::list::Output::List(Some(bytes))=>Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?),
                        _=>return Err(QueryError::InvalidBindings),
                    };
                    cache.insert(key,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::BoolSequenceCall(f,args)=>{
                let input=args.iter().map(|b|b.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<(i64,Option<i64>),Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=input[0][0].get(i)else{values.push(None);continue;};
                    let arg=input.get(1).and_then(|lanes|lanes[0].get(i));
                    let key=(id,arg);
                    if let Some(v)=cache.get(&key){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),4)?;
                    let result=crate::list::bool_apply(*f,bytes,arg).ok_or(QueryError::InvalidBindings)?;
                    let v=match result{
                        crate::list::Output::Scalar(v)=>v,
                        crate::list::Output::List(Some(bytes))=>Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?),
                        _=>return Err(QueryError::InvalidBindings),
                    };
                    cache.insert(key,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequenceSearch(f,list,element,domain)=>{
                let lists=list.eval(block,selected,n,work,dictionary)?;
                let elements=element.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<(i64,Option<i64>,Option<i64>),Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=lists[0].get(i)else{values.push(None);continue;};
                    let h=elements[0].get(i);
                    let lo=elements.get(1).and_then(|c|c.get(i));
                    let key=(id,h,lo);
                    if let Some(v)=cache.get(&key){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    let text=if element.ty==LogicalType::Varchar{
                        h.map(|id|dictionary.get(id).map(|s|s.as_ref()).ok_or(QueryError::InvalidBindings)).transpose()?
                    }else{None};
                    charge(work,bytes.len(),1)?;
                    if let Some(t)=text{charge(work,t.len(),1)?;}
                    let one=crate::list::sequence_singleton(*domain,h,lo,text).map_err(|_|QueryError::InvalidBindings)?;
                    let output=crate::list::sequence_search(*f,*domain,bytes,&one).map_err(|_|QueryError::InvalidBindings)?;
                    let crate::list::Output::Scalar(v)=output else{return Err(QueryError::InvalidBindings);};
                    cache.insert(key,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::Comparison(op,a,b)=>{
                use std::cmp::Ordering::{Less,Equal,Greater};
                use crate::predicate::Compare;
                let left=a.eval(block,selected,n,work,dictionary)?;
                let right=b.eval(block,selected,n,work,dictionary)?;
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let v=compare_coordinates(a.ty,&left,b.ty,&right,i,dictionary)?.map(|c|i64::from(match op{
                        Compare::Eq=>c==Equal,Compare::Ne=>c!=Equal,Compare::Lt=>c==Less,
                        Compare::Le=>c!=Greater,Compare::Gt=>c==Greater,Compare::Ge=>c!=Less,
                    }));
                    values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::IsNull(a,not)=>{
                let input=a.eval(block,selected,n,work,dictionary)?;
                vec![crate::representation::choose((0..n).map(|i|Some(i64::from(input[0].get(i).is_none()!=*not))).collect())]
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_3(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::BooleanNot(a)=>{
                let input=a.eval(block,selected,n,work,dictionary)?;
                vec![crate::representation::choose((0..n).map(|i|input[0].get(i).map(|v|i64::from(v==0))).collect())]
            }
            Kind::BooleanLogic(and,a,b)=>{
                let left=a.eval(block,selected,n,work,dictionary)?;
                let right=b.eval(block,selected,n,work,dictionary)?;
                let v=(0..n).map(|i|match(left[0].get(i),right[0].get(i)){
                    (Some(0),_)|(_,Some(0)) if *and=>Some(0),
                    (Some(1),_)|(_,Some(1)) if !*and=>Some(1),
                    (Some(x),Some(y))=>Some(if *and{x&y}else{x|y}),
                    _=>None,
                }).collect();
                vec![crate::representation::choose(v)]
            }
            Kind::SequenceQuantiles(input,qs,continuous)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    let factor=(usize::BITS-(qs.len().max(1)*2).leading_zeros())as usize;
                    charge(work,bytes.len(),factor.max(4))?;
                    charge(work,qs.len(),factor.max(1))?;
                    let result=crate::list::sequence_quantiles(input.ty,bytes,qs,*continuous).map_err(|_|QueryError::InvalidBindings)?;
                    let v=if let Some(bytes)=result{
                        charge(work,bytes.len(),1)?;
                        Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?)
                    }else{None};
                    cache.insert(id,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequenceQuantile(input,q,continuous)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{for lane in &mut values{lane.push(None);}continue;};
                    let v=if let Some(v)=cache.get(&id){v.clone()}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?.clone();
                        charge(work,bytes.len(),4)?;
                        let result=crate::list::sequence_quantile(input.ty,&bytes,*q,*continuous).map_err(|_|QueryError::InvalidBindings)?;
                        let v=match result{
                            crate::list::Output::Scalar(v)=>vec![v],
                            crate::list::Output::Wide(v)=>{
                                if width==1{vec![v.map(i64::try_from).transpose().map_err(|_|QueryError::Overflow)?]}
                                else{wide::encode_value(LogicalType::HugeInt,v.map(wide::Integer::Signed)).ok_or(QueryError::Overflow)?}
                            }
                            crate::list::Output::List(None)=>vec![None;width],
                            crate::list::Output::List(Some(single))=>{
                                let lanes=crate::list::lambda_input(input.ty,&single,dictionary).map_err(|_|QueryError::InvalidBindings)?;
                                if lanes.len()!=width||lanes.iter().any(|c|c.len()!=1){return Err(QueryError::InvalidBindings);}
                                lanes.iter().map(|c|c.get(0)).collect()
                            }
                        };
                        if v.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(id,v.clone());v
                    };
                    for (lane,v) in values.iter_mut().zip(v){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::SequenceBitFold(f,input)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),if input.ty.is_bool_sequence(){4}else{1})?;
                    let v=crate::list::sequence_bit_fold(*f,input.ty,bytes).map_err(|_|QueryError::InvalidBindings)?;
                    cache.insert(id,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequenceEndpoint(input,last,skip_null)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{for lane in &mut values{lane.push(None);}continue;};
                    let result=if let Some(v)=cache.get(&id){v.clone()}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                        charge(work,bytes.len(),if input.ty.is_bool_sequence(){4}else{1})?;
                        let single=if *skip_null{
                            crate::list::sequence_any_value(input.ty,bytes)
                        }else{crate::list::sequence_endpoint(input.ty,bytes,*last)}
                        .map_err(|_|QueryError::InvalidBindings)?;
                        let v=if let Some(single)=single{
                            let domain=crate::list::list_domain(input.ty).ok_or(QueryError::InvalidBindings)?;
                            let lanes=crate::list::lambda_input(domain,&single,dictionary).map_err(|_|QueryError::InvalidBindings)?;
                            if lanes.len()!=width||lanes.iter().any(|c|c.len()!=1){return Err(QueryError::InvalidBindings);}
                            lanes.iter().map(|c|c.get(0)).collect()
                        }else{vec![None;width]};
                        cache.insert(id,v.clone());v
                    };
                    for (lane,v) in values.iter_mut().zip(result){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::SequenceStringAgg(input,separator)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let (Some(id),Some(separator))=(ids[0].get(i),separator.as_deref())else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?.clone();
                    charge(work,bytes.len(),if input.ty.is_bool_sequence(){4}else{1})?;
                    let result=if input.ty.is_text_sequence(){
                        crate::list::sequence_string_agg(input.ty,&bytes,separator).map_err(|_|QueryError::InvalidBindings)?
                    }else{
                        // Use the same scalar-to-VARCHAR conversion as CAST.
                        // DECIMAL is formatted from its exact coefficients.
                        let child=crate::list::sequence_element(input.ty).ok_or(QueryError::InvalidBindings)?;
                        let lanes=crate::list::lambda_input(input.ty,&bytes,dictionary).map_err(|_|QueryError::InvalidBindings)?;
                        let count=lanes.first().ok_or(QueryError::InvalidBindings)?.len();
                        if input.ty.array_length().is_some_and(|n|n as usize!=count){return Err(QueryError::InvalidBindings);}
                        let mut out=String::new();let mut seen=false;
                        for j in 0..count{
                            if let Some(text)=numeric_text_at(child,&lanes,j)?{
                                crate::list::append_aggregate_text(&mut out,&mut seen,separator,&text).map_err(|_|QueryError::JoinOutputLimit)?;
                            }
                        }
                        seen.then_some(out)
                    };
                    let v=if let Some(text)=result{
                        charge(work,text.len(),1)?;
                        Some(dictionary.intern(&text).map_err(|_|QueryError::JoinOutputLimit)?)
                    }else{None};
                    cache.insert(id,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequenceFrequency(input,mode)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{for lane in &mut values{lane.push(None);}continue;};
                    let result=if let Some(v)=cache.get(&id){v.clone()}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?.clone();
                        // Account for ordered-key comparisons and packed
                        // BOOLEAN elements before building the frequency map.
                        let factor=(usize::BITS-bytes.len().max(1).leading_zeros())as usize;
                        charge(work,bytes.len(),factor.max(4))?;
                        let result=if *mode{
                            match crate::list::sequence_mode(input.ty,&bytes).map_err(|_|QueryError::InvalidBindings)?{
                                None=>vec![None;width],
                                Some(single)=>{
                                    let lanes=crate::list::lambda_input(input.ty,&single,dictionary).map_err(|_|QueryError::InvalidBindings)?;
                                    if lanes.len()!=width||lanes.iter().any(|c|c.len()!=1){return Err(QueryError::InvalidBindings);}
                                    lanes.iter().map(|c|c.get(0)).collect()
                                }
                            }
                        }else{
                            let h=crate::list::sequence_entropy(input.ty,&bytes).map_err(|_|QueryError::InvalidBindings)?;
                            vec![Some(numeric::double_key(h))]
                        };
                        cache.insert(id,result.clone());result
                    };
                    for (lane,v) in values.iter_mut().zip(result){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_4(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::SequenceStatistic(f,input)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{for lane in &mut values{lane.push(None);}continue;};
                    let v=if let Some(v)=cache.get(&id){v.clone()}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                        charge(work,bytes.len(),match f{crate::list::Function::Mad=>8,crate::list::Function::Median=>4,_=>1})?;
                        let v=match crate::list::sequence_statistic(*f,input.ty,bytes).map_err(|_|QueryError::InvalidBindings)?{
                            crate::list::Output::Scalar(v)=>vec![v],
                            crate::list::Output::Wide(v)=>{
                                if width==1{vec![v.map(i64::try_from).transpose().map_err(|_|QueryError::Overflow)?]}
                                else{wide::encode_value(LogicalType::HugeInt,v.map(wide::Integer::Signed)).ok_or(QueryError::Overflow)?}
                            }
                            _=>return Err(QueryError::InvalidBindings),
                        };
                        if v.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(id,v.clone());v
                    };
                    for (lane,v) in values.iter_mut().zip(v){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::SequenceBitStringAgg(input,bounds)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),if bounds.is_some(){2}else{4})?;
                    let result=crate::bitstring::aggregate_bigint(input.ty,bytes,*bounds).map_err(|_|QueryError::InvalidBindings)?;
                    let v=if let Some(bits)=result{
                        charge(work,bits.as_bytes().len(),1)?;
                        Some(dictionary.intern_blob(bits.as_bytes()).map_err(|_|QueryError::JoinOutputLimit)?)
                    }else{None};
                    cache.insert(id,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::UnsignedSequenceCall(f,args)=>{
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<(i64,Option<i64>),Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=inputs[0][0].get(i)else{for lane in &mut values{lane.push(None);}continue;};
                    let index=inputs.get(1).and_then(|c|c[0].get(i));
                    let key=(id,index);
                    let v=if let Some(v)=cache.get(&key){v.clone()}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                        charge(work,bytes.len(),if *f==crate::list::Function::Distinct{(usize::BITS-bytes.len().max(1).leading_zeros())as usize}else{1})?;
                        let result=crate::list::unsigned_apply(*f,Some(bytes),index).map_err(|_|QueryError::InvalidBindings)?;
                        let v=match result{
                            crate::list::Output::Scalar(v)=>vec![v],
                            crate::list::Output::Wide(v)=>wide::encode_value(LogicalType::HugeInt,v.map(wide::Integer::Signed)).ok_or(QueryError::Overflow)?,
                            crate::list::Output::List(v)=>vec![intern_map_result(v,work,dictionary)?],
                        };
                        cache.insert(key,v.clone());v
                    };
                    if v.len()!=width{return Err(QueryError::InvalidBindings);}
                    for (lane,v) in values.iter_mut().zip(v){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::RecursiveAggregate(input,f)=>{
                use crate::nested as ns;
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let schema=ns::catalog_schema(input.ty).map_err(|_|QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<i64,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{for lane in &mut values{lane.push(None);}continue;};
                    let result=if let Some(v)=cache.get(&id){v.clone()}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                        let factor=(usize::BITS-bytes.len().max(1).leading_zeros())as usize;
                        charge(work,bytes.len(),factor.max(4))?;
                        let v=ns::recursive_aggregate(&schema,bytes,*f).map_err(|_|QueryError::InvalidBindings)?;
                        let v=nested_to_coordinates(self.ty,v,dictionary,work)?;
                        if v.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(id,v.clone());v
                    };
                    for (lane,v) in values.iter_mut().zip(result){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::RecursiveKeyOp(input,f,descending,null_first)=>{
                use crate::nested::{self as ns,RecursiveKeyOutput as O};
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let schema=ns::catalog_schema(input.ty).map_err(|_|QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{out.push(None);continue;};
                    if let Some(v)=cache.get(&id){out.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    let factor=(usize::BITS-bytes.len().max(1).leading_zeros())as usize;
                    charge(work,bytes.len(),factor.max(1))?;
                    let result=ns::recursive_key_op(&schema,bytes,*f,*descending,*null_first).map_err(|_|QueryError::InvalidBindings)?;
                    let v=match result{
                        O::Null=>None,
                        O::Count(count)=>wide::encode_value(LogicalType::UBigInt,Some(wide::Integer::Unsigned(count as u128))).ok_or(QueryError::Overflow)?[0],
                        O::Grade(b)=>intern_map_result(Some(b),work,dictionary)?,
                        O::List(b) if self.ty.is_nested()=>intern_map_result(Some(b),work,dictionary)?,
                        O::List(b)=>{
                            let child=ns::sequence_child(&schema).ok_or(QueryError::InvalidBindings)?;
                            let v=ns::NestedType::List(Box::new(child.clone())).decode_value(&b).map_err(|_|QueryError::InvalidBindings)?;
                            nested_to_coordinates(self.ty,v,dictionary,work)?[0]
                        }
                    };
                    cache.insert(id,v);out.push(v);
                }
                vec![crate::representation::choose(out)]
            }
            Kind::RecursiveSetOp(f,a,b)=>{
                use crate::nested::{self as ns,RecursiveKeyOutput as O};
                let left=a.eval(block,selected,n,work,dictionary)?;
                let right=b.eval(block,selected,n,work,dictionary)?;
                let ls=ns::catalog_schema(a.ty).map_err(|_|QueryError::InvalidBindings)?;
                let rs=ns::catalog_schema(b.ty).map_err(|_|QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<(i64,i64),Option<i64>>::new();
                let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let (Some(l),Some(r))=(left[0].get(i),right[0].get(i))else{out.push(None);continue;};
                    if let Some(v)=cache.get(&(l,r)){out.push(*v);continue;}
                    // Specialized scalar sequences have a different codec.
                    // Normalize only these operands; nested values remain borrowed.
                    let result={
                        let lb=dictionary.get_blob(l).ok_or(QueryError::InvalidBindings)?;
                        let rb=dictionary.get_blob(r).ok_or(QueryError::InvalidBindings)?;
                        charge(work,lb.len(),4)?;charge(work,rb.len(),4)?;
                        let canonical=|t:LogicalType,schema:&ns::NestedType,bytes:&[u8]|->Result<Vec<u8>,QueryError>{
                            let v=crate::list::nested_sequence_value(t,bytes).map_err(|_|QueryError::InvalidBindings)?;
                            schema.encode_value(&v).map_err(|_|QueryError::InvalidBindings)
                        };
                        let lc=if a.ty.is_nested(){None}else{Some(canonical(a.ty,&ls,lb)?)};
                        let rc=if b.ty.is_nested(){None}else{Some(canonical(b.ty,&rs,rb)?)};
                        let lb=lc.as_deref().unwrap_or(lb);
                        let rb=rc.as_deref().unwrap_or(rb);
                        let total=lb.len().checked_add(rb.len()).ok_or(QueryError::Overflow)?;
                        let factor=(usize::BITS-total.max(1).leading_zeros())as usize;
                        charge(work,total,factor.max(1))?;
                        ns::recursive_set_op(&ls,lb,&rs,rb,*f).map_err(|_|QueryError::InvalidBindings)?
                    };
                    let v=match result{
                        O::Null=>None,
                        O::Count(b)=>Some(i64::try_from(b).map_err(|_|QueryError::Overflow)?),
                        O::List(bytes) if self.ty.is_nested()=>intern_map_result(Some(bytes),work,dictionary)?,
                        O::List(bytes)=>{
                            let child=ns::sequence_child(&ls).ok_or(QueryError::InvalidBindings)?;
                            let v=ns::NestedType::List(Box::new(child.clone())).decode_value(&bytes).map_err(|_|QueryError::InvalidBindings)?;
                            nested_to_coordinates(self.ty,v,dictionary,work)?[0]
                        }
                        O::Grade(_)=>return Err(QueryError::InvalidBindings),
                    };
                    cache.insert((l,r),v);out.push(v);
                }
                vec![crate::representation::choose(out)]
            }
            Kind::RecursiveSelection(f,args)=>{
                use crate::nested::{self as ns,RecursiveSelection as S};
                use crate::list::Function;
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let schema=ns::catalog_schema(args[0].ty).map_err(|_|QueryError::InvalidBindings)?;
                let child=ns::sequence_child(&schema).ok_or(QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<Vec<Option<i64>>,Option<i64>>::new();
                let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=inputs[0][0].get(i)else{out.push(None);continue;};
                    let key=inputs.iter().flat_map(|lanes|lanes.iter().map(|c|c.get(i))).collect::<Vec<_>>();
                    if let Some(v)=cache.get(&key){out.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),4)?;
                    let result=match f{
                        Function::Slice=>{
                            let step=if args.len()==4{inputs[3][0].get(i)}else{Some(1)};
                            ns::recursive_selection(&schema,bytes,S::Slice(inputs[1][0].get(i),inputs[2][0].get(i),step))
                        }
                        Function::Select|Function::Where=>{
                            let Some(idx)=inputs[1][0].get(i)else{out.push(None);continue;};
                            let indices=dictionary.get_blob(idx).ok_or(QueryError::InvalidBindings)?;
                            charge(work,indices.len(),1)?;
                            if *f==Function::Select{
                                let v=crate::list::decode(indices).ok_or(QueryError::InvalidBindings)?;
                                charge(work,v.len(),1)?;
                                ns::recursive_selection(&schema,bytes,S::Select(&v))
                            }else{
                                let v=crate::list::bool_decode(indices).ok_or(QueryError::InvalidBindings)?;
                                charge(work,v.len(),1)?;
                                ns::recursive_selection(&schema,bytes,S::Where(&v))
                            }
                        }
                        Function::Resize=>{
                            let size=inputs[1][0].get(i);
                            let count=usize::try_from(size.unwrap_or(0)).map_err(|_|QueryError::InvalidBindings)?;
                            if count>ns::MAX_ELEMENTS{return Err(QueryError::JoinOutputLimit);}
                            charge(work,count,1)?;
                            let v=nested_from_coordinates(args[2].ty,&inputs[2],i,dictionary,work)?;
                            let fill=child.encode_value(&v).map_err(|_|QueryError::InvalidBindings)?;
                            ns::recursive_selection(&schema,bytes,S::Resize(size,&fill))
                        }
                        _=>return Err(QueryError::InvalidBindings),
                    }.map_err(|_|QueryError::InvalidBindings)?;
                    let v=match result{
                        None=>None,
                        Some(bytes) if self.ty.is_nested()=>intern_map_result(Some(bytes),work,dictionary)?,
                        Some(bytes)=>{
                            let v=ns::NestedType::List(Box::new(child.clone())).decode_value(&bytes).map_err(|_|QueryError::InvalidBindings)?;
                            nested_to_coordinates(self.ty,v,dictionary,work)?[0]
                        }
                    };
                    cache.insert(key,v);out.push(v);
                }
                vec![crate::representation::choose(out)]
            }
            Kind::RecursiveSequence(f,args)=>{
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<Vec<Option<i64>>,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let key=inputs.iter().flat_map(|lanes|lanes.iter().map(|c|c.get(i))).collect::<Vec<_>>();
                    let v=if let Some(v)=cache.get(&key){v.clone()}else{
                        let children=args.iter().zip(&inputs).map(|(arg,lanes)|nested_from_coordinates(arg.ty,lanes,i,dictionary,work)).collect::<Result<Vec<_>,_>>()?;
                        let value=crate::nested::recursive_sequence(*f,children).map_err(|_|QueryError::InvalidBindings)?;
                        let v=nested_to_coordinates(self.ty,value,dictionary,work)?;
                        if v.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(key,v.clone());v
                    };
                    for (lane,v) in values.iter_mut().zip(v){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_5(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::EnumQuery(f,args,schema)=>{
                use crate::list::Function as F;
                use crate::nested::{self as ns,NestedValue as V};
                let ns::NestedType::Enum(labels)=schema else{return Err(QueryError::InvalidBindings);};
                if matches!(f,F::EnumFirst|F::EnumLast|F::EnumRange){
                    let v=if *f==F::EnumRange{
                        enum_range_coordinates(schema,None,None,dictionary,work)?
                    }else{
                        let label=if *f==F::EnumFirst{labels.first()}else{labels.last()}.ok_or(QueryError::InvalidBindings)?;
                        charge(work,label.len(),1)?;
                        Some(dictionary.intern(label).map_err(|_|QueryError::JoinOutputLimit)?)
                    };
                    vec![Column::constant(v,n)]
                }else{
                    let lanes=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                    let mut cache=BTreeMap::<(Option<i64>,Option<i64>),Option<i64>>::new();
                    let mut out=Vec::with_capacity(n);
                    for i in 0..n{
                        let key=(lanes[0][0].get(i),lanes.get(1).and_then(|v|v[0].get(i)));
                        if let Some(v)=cache.get(&key){out.push(*v);continue;}
                        let ordinal=|id:Option<i64>|->Result<Option<u16>,QueryError>{
                            id.map(|id|{
                                let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                                let V::Enum(v)=schema.decode_value(bytes).map_err(|_|QueryError::InvalidBindings)? else{return Err(QueryError::InvalidBindings);};
                                Ok(v)
                            }).transpose()
                        };
                        let lo=ordinal(key.0)?;
                        let v=if *f==F::EnumCode{lo.map(i64::from)}
                        else{
                            let hi=ordinal(key.1)?;
                            enum_range_coordinates(schema,lo,hi,dictionary,work)?
                        };
                        cache.insert(key,v);out.push(v);
                    }
                    vec![crate::representation::choose(out)]
                }
            }
            Kind::JsonCast(input,try_cast)=>{
                use crate::nested::NestedValue as V;
                let lanes=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=lanes[0].get(i)else{out.push(None);continue;};
                    if let Some(v)=cache.get(&id){out.push(*v);continue;}
                    let value=nested_from_coordinates(input.ty,&lanes,i,dictionary,work)?;
                    let value=match value{
                        V::Json(text)=>V::Text(text),
                        V::Text(text)=>{
                            match crate::json::parse(&text){
                                Ok(_)=>V::Json(text),
                                Err(crate::json::Error::Syntax) if *try_cast=>V::Null,
                                Err(_)=>return Err(QueryError::InvalidBindings),
                            }
                        }
                        _=>return Err(QueryError::InvalidBindings),
                    };
                    let v=nested_to_coordinates(self.ty,value,dictionary,work)?[0];
                    cache.insert(id,v);out.push(v);
                }
                vec![crate::representation::choose(out)]
            }
            Kind::JsonTransform(input,schema,strict)=>{
                use crate::nested::NestedValue as V;
                let lanes=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=lanes[0].get(i)else{for lane in &mut values{lane.push(None);}continue;};
                    let v=if let Some(v)=cache.get(&id){v.clone()}else{
                        let text=match nested_from_coordinates(input.ty,&lanes,i,dictionary,work)?{
                            V::Text(s)|V::Json(s)=>s,
                            _=>return Err(QueryError::InvalidBindings),
                        };
                        charge(work,text.len(),4)?;
                        let value=crate::json::transform(&text,schema,*strict).map_err(|e|if e==crate::json::Error::Limit{QueryError::JoinOutputLimit}else{QueryError::InvalidBindings})?;
                        let v=nested_to_coordinates(self.ty,value,dictionary,work)?;
                        if v.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(id,v.clone());v
                    };
                    for (lane,v) in values.iter_mut().zip(v){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::JsonStructural(f,args)=>{
                use crate::list::Function as F;
                use crate::nested::NestedValue as V;
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let schemas=args.iter().map(|a|crate::nested::catalog_schema(a.ty).map_err(|_|QueryError::InvalidBindings)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<Vec<Option<i64>>,Option<i64>>::new();
                let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let key=inputs.iter().flat_map(|lanes|lanes.iter().map(|c|c.get(i))).collect::<Vec<_>>();
                    if let Some(v)=cache.get(&key){out.push(*v);continue;}
                    let values=args.iter().zip(&inputs).map(|(a,lanes)|nested_from_coordinates(a.ty,lanes,i,dictionary,work)).collect::<Result<Vec<_>,_>>()?;
                    let json_error=|e|match e{crate::json::Error::Limit=>QueryError::JoinOutputLimit,_=>QueryError::InvalidBindings};
                    let result=if matches!(f,F::JsonObject|F::JsonArray){
                        let pairs=schemas.iter().cloned().zip(values).collect::<Vec<_>>();
                        V::Json(crate::json::construct(&pairs,*f==F::JsonObject).map_err(json_error)?)
                    }else if values.iter().any(|v|*v==V::Null){V::Null}
                    else if *f==F::ToJson{
                        V::Json(crate::json::to_json(&schemas[0],&values[0]).map_err(json_error)?)
                    }else{
                        let texts=values.iter().map(|v|match v{V::Json(t)|V::Text(t)=>Ok(t.as_str()),_=>Err(QueryError::InvalidBindings)}).collect::<Result<Vec<_>,_>>()?;
                        match f{
                            F::JsonStructure=>V::Json(crate::json::structure(texts[0]).map_err(json_error)?),
                            F::JsonContains=>{
                                charge(work,texts[0].len(),texts[1].len().max(1))?;
                                V::Boolean(crate::json::contains(texts[0],texts[1]).map_err(json_error)?)
                            }
                            F::JsonMergePatch=>{
                                let mut current=texts[0].to_owned();
                                for text in &texts[1..]{
                                    charge(work,current.len(),1)?;charge(work,text.len(),1)?;
                                    current=crate::json::merge_patch(&current,text).map_err(json_error)?;
                                }
                                V::Json(current)
                            }
                            _=>return Err(QueryError::InvalidBindings),
                        }
                    };
                    let v=nested_to_coordinates(self.ty,result,dictionary,work)?[0];
                    cache.insert(key,v);out.push(v);
                }
                vec![crate::representation::choose(out)]
            }
            Kind::JsonMultiPath(f,input,path,wildcard)=>{
                use crate::nested::{self as ns,NestedValue as V};
                let docs=input.eval(block,selected,n,work,dictionary)?;
                let paths=path.eval(block,selected,n,work,dictionary)?;
                let schema=ns::catalog_schema(self.ty).map_err(|_|QueryError::InvalidBindings)?;
                let child=ns::sequence_child(&schema).ok_or(QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<(i64,i64),Option<i64>>::new();
                let mut out=Vec::with_capacity(n);
                let json_error=|e|if e==crate::json::Error::Limit{QueryError::JoinOutputLimit}else{QueryError::InvalidBindings};
                for i in 0..n{
                    let (Some(d),Some(p))=(docs[0].get(i),paths[0].get(i))else{out.push(None);continue;};
                    if let Some(v)=cache.get(&(d,p)){out.push(*v);continue;}
                    let text=match nested_from_coordinates(input.ty,&docs,i,dictionary,work)?{V::Json(t)|V::Text(t)=>t,_=>return Err(QueryError::InvalidBindings)};
                    let root=crate::json::parse(&text).map_err(json_error)?;
                    charge(work,text.len(),4)?;
                    let path_values=nested_from_coordinates(path.ty,&paths,i,dictionary,work)?;
                    let nodes=if *wildcard{
                        let V::Text(p)=&path_values else{return Err(QueryError::InvalidBindings);};
                        charge(work,p.len(),1)?;
                        crate::json::locate_wildcard(&root,p).map_err(json_error)?.into_iter().map(Some).collect::<Vec<_>>()
                    }else{
                        let V::Sequence(v)=&path_values else{return Err(QueryError::InvalidBindings);};
                        let paths=v.iter().map(|p|match p{V::Text(t)=>Ok(Some(t.as_str())),V::Null=>Ok(None),_=>Err(QueryError::InvalidBindings)}).collect::<Result<Vec<_>,_>>()?;
                        charge(work,paths.len(),1)?;
                        crate::json::locate_paths(&root,&paths).map_err(json_error)?
                    };
                    let mut values=Vec::with_capacity(nodes.len());
                    let mut bytes=0usize;
                    for node in nodes{
                        let value=if let Some(node)=node{
                            charge(work,node.raw(&text).len(),1)?;
                            if *f==crate::list::Function::JsonExtractString{node.string_value(&text).map(V::Text).unwrap_or(V::Null)}
                            else{V::Json(node.compact(&text))}
                        }else{V::Null};
                        // Enforce cumulative encoded bounds before holding
                        // all repeated extracted fragments in memory.
                        let encoded=child.encode_value(&value).map_err(|_|QueryError::InvalidBindings)?;
                        bytes=bytes.checked_add(encoded.len()).ok_or(QueryError::Overflow)?;
                        if bytes>crate::text::MAX_BYTES{return Err(QueryError::JoinOutputLimit);}
                        values.push(value);
                    }
                    let v=nested_to_coordinates(self.ty,V::Sequence(values),dictionary,work)?[0];
                    cache.insert((d,p),v);out.push(v);
                }
                vec![crate::representation::choose(out)]
            }
            Kind::JsonQuery(f,args)=>{
                use crate::list::Function as F;
                use crate::nested::NestedValue as V;
                use crate::json::Kind as J;
                let lanes=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<(i64,Option<i64>),Option<i64>>::new();
                let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=lanes[0][0].get(i)else{out.push(None);continue;};
                    let path=lanes.get(1).and_then(|v|v[0].get(i));
                    if args.len()==2&&path.is_none(){out.push(None);continue;}
                    let key=(id,path);
                    if let Some(v)=cache.get(&key){out.push(*v);continue;}
                    let text=match nested_from_coordinates(args[0].ty,&lanes[0],i,dictionary,work)?{
                        V::Json(s)|V::Text(s)=>s,_=>return Err(QueryError::InvalidBindings),
                    };
                    let parsed=crate::json::parse(&text);
                    let value=if *f==F::JsonValid{
                        match parsed{Ok(_)=>V::Boolean(true),Err(crate::json::Error::Syntax)=>V::Boolean(false),Err(_)=>return Err(QueryError::JoinOutputLimit)}
                    }else{
                        let root=parsed.map_err(|_|QueryError::InvalidBindings)?;
                        let found=if let Some(path)=path{
                            let path=dictionary.get(path).ok_or(QueryError::InvalidBindings)?;
                            charge(work,path.len(),1)?;
                            crate::json::locate(&root,path).map_err(|_|QueryError::InvalidBindings)?
                        }else{Some(&root)};
                        if *f==F::JsonExists{V::Boolean(found.is_some())}
                        else if let Some(node)=found{
                            match f{
                                F::JsonParse|F::JsonExtract=>V::Json(node.compact(&text)),
                                F::JsonValue=>if matches!(&node.kind,J::Array(_)|J::Object(_)){V::Null}else{V::Json(node.compact(&text))},
                                F::JsonExtractString=>node.string_value(&text).map(V::Text).unwrap_or(V::Null),
                                F::JsonType=>V::Text(node.type_name(&text).to_owned()),
                                F::JsonArrayLength=>V::Integer(match &node.kind{J::Array(v)=>v.len() as i128,_=>0}),
                                F::JsonKeys=>V::Sequence(match &node.kind{J::Object(v)=>v.iter().map(|(k,_)|V::Text(k.clone())).collect(),_=>Vec::new()}),
                                _=>return Err(QueryError::InvalidBindings),
                            }
                        }else{V::Null}
                    };
                    let v=nested_to_coordinates(self.ty,value,dictionary,work)?[0];
                    cache.insert(key,v);out.push(v);
                }
                vec![crate::representation::choose(out)]
            }
            Kind::EnumCast(input,try_cast)=>{
                use crate::nested::{self as ns,NestedValue as V};
                let lanes=input.eval(block,selected,n,work,dictionary)?;
                let src=ns::catalog_schema(input.ty).map_err(|_|QueryError::InvalidBindings)?;
                let dst=ns::catalog_schema(self.ty).map_err(|_|QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=lanes[0].get(i)else{out.push(None);continue;};
                    if let Some(v)=cache.get(&id){out.push(*v);continue;}
                    let value=nested_from_coordinates(input.ty,&lanes,i,dictionary,work)?;
                    let label=match &value{
                        V::Text(s)=>s.as_str(),
                        V::Enum(index)=>ns::enum_label(&src,*index).map_err(|_|QueryError::InvalidBindings)?,
                        _=>return Err(QueryError::InvalidBindings),
                    };
                    let result=if self.ty==LogicalType::Varchar{
                        V::Text(label.to_owned())
                    }else{
                        let ns::NestedType::Enum(labels)=&dst else{return Err(QueryError::InvalidBindings);};
                        charge(work,labels.len(),1)?;
                        match ns::enum_index(&dst,label){
                            Ok(index)=>V::Enum(index),
                            Err(ns::NestedError::UnknownField) if *try_cast=>V::Null,
                            Err(_)=>return Err(QueryError::InvalidBindings),
                        }
                    };
                    let v=nested_to_coordinates(self.ty,result,dictionary,work)?[0];
                    cache.insert(id,v);out.push(v);
                }
                vec![crate::representation::choose(out)]
            }
            Kind::UnionConstruct(input)|Kind::UnionCast(input,_,_)=>{
                use crate::nested::NestedValue as V;
                let lanes=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<Vec<Option<i64>>,Option<i64>>::new();
                let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let key=lanes.iter().map(|c|c.get(i)).collect::<Vec<_>>();
                    if let Some(v)=cache.get(&key){out.push(*v);continue;}
                    let value=nested_from_coordinates(input.ty,&lanes,i,dictionary,work)?;
                    let value=match &self.kind{
                        Kind::UnionConstruct(_)=>V::Union(0,Box::new(value)),
                        Kind::UnionCast(_,plan,source_union)=>{
                            match value{
                                V::Null=>V::Null,
                                V::Union(tag,v) if *source_union=>V::Union(*plan.get(tag as usize).ok_or(QueryError::InvalidBindings)?,v),
                                v if !*source_union=>V::Union(*plan.first().ok_or(QueryError::InvalidBindings)?,Box::new(v)),
                                _=>return Err(QueryError::InvalidBindings),
                            }
                        }
                        _=>return Err(QueryError::InvalidBindings),
                    };
                    let v=nested_to_coordinates(self.ty,value,dictionary,work)?[0];
                    cache.insert(key,v);out.push(v);
                }
                vec![crate::representation::choose(out)]
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_6(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::UnionProject(input,index)=>{
                use crate::nested::{self as ns,NestedValue as V};
                let lanes=input.eval(block,selected,n,work,dictionary)?;
                let schema=ns::catalog_schema(input.ty).map_err(|_|QueryError::InvalidBindings)?;
                let ns::NestedType::Union(fields)=schema else{return Err(QueryError::InvalidBindings);};
                let mut cache=BTreeMap::<i64,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=lanes[0].get(i)else{for lane in &mut values{lane.push(None);}continue;};
                    let v=if let Some(v)=cache.get(&id){v.clone()}else{
                        let value=nested_from_coordinates(input.ty,&lanes,i,dictionary,work)?;
                        let value=match value{
                            V::Union(tag,v)=>match index{
                                Some(j) if *j==tag as usize=>*v,
                                Some(_)=>V::Null,
                                None=>{
                                    fields.get(tag as usize).ok_or(QueryError::InvalidBindings)?;
                                    V::Enum(u16::from(tag))
                                }
                            },
                            V::Null=>V::Null,
                            _=>return Err(QueryError::InvalidBindings),
                        };
                        let v=nested_to_coordinates(self.ty,value,dictionary,work)?;
                        if v.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(id,v.clone());v
                    };
                    for (lane,v) in values.iter_mut().zip(v){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::RecursiveArrayCast(input,try_cast)=>{
                let lanes=input.eval(block,selected,n,work,dictionary)?;
                let schema=crate::nested::catalog_schema(self.ty).map_err(|_|QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=lanes[0].get(i)else{out.push(None);continue;};
                    let value=if let Some(v)=cache.get(&id){*v}else{
                        let v=nested_from_coordinates(input.ty,&lanes,i,dictionary,work)?;
                        let result=match schema.encode_value(&v){
                            Ok(b)=>intern_map_result(Some(b),work,dictionary)?,
                            Err(crate::nested::NestedError::DimensionMismatch) if *try_cast=>None,
                            Err(_)=>return Err(QueryError::InvalidBindings),
                        };
                        cache.insert(id,result);result
                    };
                    out.push(value);
                }
                vec![crate::representation::choose(out)]
            }
            Kind::StructPack(args)|Kind::RecursiveConstruct(args)=>{
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let schema=crate::nested::catalog_schema(self.ty).map_err(|_|QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<Vec<Option<i64>>,i64>::new();let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let key=inputs.iter().flat_map(|lanes|lanes.iter().map(|c|c.get(i))).collect::<Vec<_>>();
                    let id=if let Some(v)=cache.get(&key){*v}else{
                        let children=args.iter().zip(&inputs).map(|(arg,lanes)|nested_from_coordinates(arg.ty,lanes,i,dictionary,work)).collect::<Result<Vec<_>,_>>()?;
                        let v=if matches!(&self.kind,Kind::RecursiveConstruct(_)){crate::nested::NestedValue::Sequence(children)}else{crate::nested::NestedValue::Struct(children)};
                        let bytes=schema.encode_value(&v).map_err(|_|QueryError::InvalidBindings)?;
                        let v=intern_map_result(Some(bytes),work,dictionary)?.ok_or(QueryError::InvalidBindings)?;
                        cache.insert(key,v);v
                    };
                    out.push(Some(id));
                }
                vec![crate::representation::choose(out)]
            }
            Kind::StructProject(args,plan)=>{
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let schema=crate::nested::catalog_schema(self.ty).map_err(|_|QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<Vec<Option<i64>>,i64>::new();let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let key=inputs.iter().flat_map(|lanes|lanes.iter().map(|c|c.get(i))).collect::<Vec<_>>();
                    let id=if let Some(v)=cache.get(&key){*v}else{
                        let children=args.iter().zip(&inputs).map(|(arg,lanes)|nested_from_coordinates(arg.ty,lanes,i,dictionary,work)).collect::<Result<Vec<_>,_>>()?;
                        charge(work,plan.len(),1)?;
                        let v=crate::nested::struct_project(&children,plan).map_err(|_|QueryError::InvalidBindings)?;
                        let b=schema.encode_value(&v).map_err(|_|QueryError::InvalidBindings)?;
                        let id=intern_map_result(Some(b),work,dictionary)?.ok_or(QueryError::InvalidBindings)?;
                        cache.insert(key,id);id
                    };
                    out.push(Some(id));
                }
                vec![crate::representation::choose(out)]
            }
            Kind::StructExtract(input,index)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let schema=crate::nested::catalog_schema(input.ty).map_err(|_|QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<i64,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{for lane in &mut values{lane.push(None);}continue;};
                    let v=if let Some(v)=cache.get(&id){v.clone()}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                        charge(work,bytes.len(),4)?;
                        let value=schema.extract_at(bytes,*index).map_err(|_|QueryError::InvalidBindings)?;
                        let v=nested_to_coordinates(self.ty,value,dictionary,work)?;
                        if v.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(id,v.clone());v
                    };
                    for (lane,v) in values.iter_mut().zip(v){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::MapEntries(input,reverse)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let src=crate::nested::catalog_schema(input.ty).map_err(|_|QueryError::InvalidBindings)?;
                let dst=crate::nested::catalog_schema(self.ty).map_err(|_|QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<i64,i64>::new();let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{out.push(None);continue;};
                    let v=if let Some(v)=cache.get(&id){*v}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                        charge(work,bytes.len(),8)?;
                        let value=if *reverse{
                            let entries=src.decode_value(bytes).map_err(|_|QueryError::InvalidBindings)?;
                            // Entry field names are not significant in the
                            // inverse conversion; their two child types are.
                            dst.map_from_entries(&entries)
                        }else{src.map_entries(bytes)}.map_err(|_|QueryError::InvalidBindings)?;
                        let b=dst.encode_value(&value).map_err(|_|QueryError::InvalidBindings)?;
                        let v=intern_map_result(Some(b),work,dictionary)?.ok_or(QueryError::InvalidBindings)?;
                        cache.insert(id,v);v
                    };
                    out.push(Some(v));
                }
                vec![crate::representation::choose(out)]
            }
            Kind::MapAccess(f,args)=>{
                use crate::list::Function as F;
                use crate::nested::NestedValue as V;
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<Vec<Option<i64>>,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let key=inputs.iter().flat_map(|lanes|lanes.iter().map(|c|c.get(i))).collect::<Vec<_>>();
                    let v=if let Some(v)=cache.get(&key){v.clone()}else{
                        let result=if *f==F::MapConcat{
                            let mut maps=Vec::with_capacity(key.len());
                            for id in &key{
                                let b=id.map(|id|dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)).transpose()?;
                                if let Some(b)=b{charge(work,b.len(),16)?;}
                                maps.push(b.map(|b|b.as_ref()));
                            }
                            let out=crate::nested::catalog_map_concat(self.ty,&maps).map_err(|_|QueryError::InvalidBindings)?;
                            vec![intern_map_result(out,work,dictionary)?]
                        }else if let Some(id)=key[0]{
                            let map_type=args[0].ty;
                            use crate::nested as ns;
                            let schema=ns::catalog_schema(map_type).map_err(|_|QueryError::InvalidBindings)?;
                            let ns::NestedType::Map(k,v)=&schema else{return Err(QueryError::InvalidBindings);};
                            let kt=ns::catalog_type(k).map_err(|_|QueryError::InvalidBindings)?;
                            let vt=ns::catalog_type(v).map_err(|_|QueryError::InvalidBindings)?;
                            let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                            charge(work,bytes.len(),16)?;
                            match f{
                                F::MapKeys|F::MapValues=>{
                                    let seq=if *f==F::MapKeys{schema.map_keys(bytes)}else{schema.map_values(bytes)}.map_err(|_|QueryError::InvalidBindings)?;
                                    nested_to_coordinates(self.ty,seq,dictionary,work)?
                                }
                                F::MapContains|F::MapContainsValue=>{
                                    let values=*f==F::MapContainsValue;
                                    let needle=nested_from_coordinates(if values{vt}else{kt},&inputs[1],i,dictionary,work)?;
                                    vec![schema.map_contains_child(bytes,&needle,values).map_err(|_|QueryError::InvalidBindings)?.map(i64::from)]
                                }
                                F::MapContainsEntry=>{
                                    let k=nested_from_coordinates(kt,&inputs[1],i,dictionary,work)?;
                                    let v=nested_from_coordinates(vt,&inputs[2],i,dictionary,work)?;
                                    vec![schema.map_contains_entry(bytes,&k,&v).map_err(|_|QueryError::InvalidBindings)?.map(i64::from)]
                                }
                                F::MapExtract|F::MapExtractValue=>{
                                    let needle=nested_from_coordinates(kt,&inputs[1],i,dictionary,work)?;
                                    let found=schema.map_lookup(bytes,&needle).map_err(|_|QueryError::InvalidBindings)?;
                                    match f{
                                        F::MapExtractValue=>nested_to_coordinates(self.ty,found.unwrap_or(V::Null),dictionary,work)?,
                                        _=>nested_to_coordinates(self.ty,V::Sequence(found.into_iter().collect()),dictionary,work)?
                                    }
                                }
                                _=>return Err(QueryError::InvalidBindings),
                            }
                        }else{vec![None;width]};
                        if result.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(key,result.clone());result
                    };
                    for (lane,v) in values.iter_mut().zip(v){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::MapOperation(f,args)=>{
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<Vec<i64>,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(key)=inputs.iter().map(|c|c[0].get(i)).collect::<Option<Vec<_>>>()else{values.push(None);continue;};
                    if let Some(v)=cache.get(&key){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(key[0]).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),16)?;
                    let v=if *f==crate::list::Function::MapCardinality{
                        let count=crate::nested::catalog_map_cardinality(args[0].ty,bytes).map_err(|_|QueryError::InvalidBindings)?;
                        Some((count as i128-crate::types::UNSIGNED_BIAS)as i64)
                    }else{
                        let result=if *f==crate::list::Function::Histogram{
                            let (schema,value)=crate::list::sequence_histogram(args[0].ty,bytes).map_err(|_|QueryError::InvalidBindings)?;
                            if value==crate::nested::NestedValue::Null{None}else{Some(schema.encode_value(&value).map_err(|_|QueryError::InvalidBindings)?)}
                        }else{
                            let other=dictionary.get_blob(key[1]).ok_or(QueryError::InvalidBindings)?;
                            charge(work,other.len(),16)?;
                            if args[0].ty.is_nested()||args[1].ty.is_nested()||self.ty.is_nested(){
                                let schema=crate::nested::catalog_schema(self.ty).map_err(|_|QueryError::InvalidBindings)?;
                                let keys=nested_from_coordinates(args[0].ty,&inputs[0],i,dictionary,work)?;
                                let values=nested_from_coordinates(args[1].ty,&inputs[1],i,dictionary,work)?;
                                let map=schema.map_from_sequences(&keys,&values).map_err(|_|QueryError::InvalidBindings)?;
                                Some(schema.encode_value(&map).map_err(|_|QueryError::InvalidBindings)?)
                            }else{Some(crate::list::map_from_lists(args[0].ty,bytes,args[1].ty,other).map_err(|_|QueryError::InvalidBindings)?)}
                        };
                        if let Some(result)=result{
                            charge(work,result.len(),1)?;
                            Some(dictionary.intern_blob(&result).map_err(|_|QueryError::JoinOutputLimit)?)
                        }else{None}
                    };
                    cache.insert(key,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_7(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::SequenceApproxCountDistinct(input)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(Some(*v));continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),if input.ty.is_bool_sequence(){4}else{1})?;
                    charge(work,64,1)?;
                    let v=crate::list::sequence_approx_count_distinct(input.ty,bytes).map_err(|_|QueryError::InvalidBindings)?;
                    cache.insert(id,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequenceCount(input,unique)=>{
                let ids=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=ids[0].get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(Some(*v));continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),if *unique{4}else{1})?;
                    let count=crate::list::sequence_count(input.ty,bytes,*unique).map_err(|_|QueryError::InvalidBindings)?;
                    let v=if *unique{
                        wide::encode_value(LogicalType::UBigInt,Some(wide::Integer::Unsigned(count as u128))).ok_or(QueryError::Overflow)?[0].ok_or(QueryError::InvalidBindings)?
                    }else{count as i64};
                    cache.insert(id,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequenceOrder(input,descending,null_first,grade)=>{
                let values=input.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,i64>::new();
                let mut out=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=values[0].get(i)else{out.push(None);continue;};
                    if let Some(v)=cache.get(&id){out.push(Some(*v));continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    // Charge by encoded length and a conservative logarithmic
                    // comparison factor before allocating the permutation.
                    let factor=(usize::BITS-bytes.len().max(1).leading_zeros())as usize;
                    charge(work,bytes.len(),factor.max(1))?;
                    let result=crate::list::sequence_order(input.ty,bytes,*descending,*null_first,*grade).map_err(|_|QueryError::InvalidBindings)?;
                    charge(work,result.len(),1)?;
                    let v=dictionary.intern_blob(&result).map_err(|_|QueryError::JoinOutputLimit)?;
                    cache.insert(id,v);out.push(Some(v));
                }
                vec![crate::representation::choose(out)]
            }
            Kind::SequenceConstruct(args)=>{
                let inputs=args.iter().map(|b|b.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let element=crate::list::sequence_element(self.ty).ok_or(QueryError::InvalidBindings)?;
                let width=wide::width(&[element]);
                let mut cache=BTreeMap::<Vec<Option<i64>>,i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let mut key=Vec::with_capacity(args.len()*width);
                    for lanes in &inputs{
                        if lanes.len()!=width{return Err(QueryError::InvalidBindings);}
                        key.extend(lanes.iter().map(|c|c.get(i)));
                    }
                    if let Some(v)=cache.get(&key){values.push(Some(*v));continue;}
                    charge(work,args.len(),width)?;
                    let cols=(0..width).map(|k|crate::representation::choose(key.chunks_exact(width).map(|v|v[k]).collect())).collect::<Vec<_>>();
                    let bytes=crate::list::lambda_output(self.ty,&cols,args.len(),dictionary).map_err(|_|QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),1)?;
                    let v=dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?;
                    cache.insert(key,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            }
            Kind::IntegerRange(args,inclusive)=>{
                let input=args.iter().map(|b|b.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<(i64,i64,i64),i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let (Some(a),Some(b),Some(step))=(input[0][0].get(i),input[1][0].get(i),input[2][0].get(i))else{values.push(None);continue;};
                    let key=(a,b,step);
                    if let Some(v)=cache.get(&key){values.push(Some(*v));continue;}
                    let count=crate::list::range_count(a,b,step,*inclusive).map_err(|_|QueryError::JoinOutputLimit)?;
                    charge(work,count,9)?;
                    let bytes=crate::list::range_encode(a,b,step,*inclusive).map_err(|_|QueryError::InvalidBindings)?;
                    let v=dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?;
                    cache.insert(key,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            }
            Kind::LambdaReduce(list,body,initial,index)=>{
                let lists=list.eval(block,selected,n,work,dictionary)?;
                let initial=initial.as_ref().map(|b|b.eval(block,selected,n,work,dictionary)).transpose()?;
                let mut cache=BTreeMap::<(i64,Vec<Option<i64>>),Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let Some(id)=lists[0].get(i)else{
                        for lane in &mut values{lane.push(None);}
                        continue;
                    };
                    let start=initial.as_ref().map(|lanes|lanes.iter().map(|c|c.get(i)).collect::<Vec<_>>());
                    let key=(id,start.clone().unwrap_or_default());
                    let result=if let Some(v)=cache.get(&key){v.clone()}else{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?.clone();
                        charge(work,bytes.len(),1)?;
                        let child=lambda_input_native(list.ty,&bytes,dictionary,work)?;
                        let count=child.first().ok_or(QueryError::InvalidBindings)?.len();
                        let (mut acc,offset)=if let Some(v)=start{(v,0)}else{
                            if count==0{return Err(QueryError::InvalidBindings);}
                            (child.iter().map(|c|c.get(0)).collect(),1)
                        };
                        if acc.len()!=width{return Err(QueryError::InvalidBindings);}
                        for j in offset..count{
                            let mut lanes=acc.iter().map(|&v|Column::constant(v,1)).collect::<Vec<_>>();
                            lanes.extend(child.iter().map(|c|Column::constant(c.get(j),1)));
                            if *index{lanes.push(Column::constant(Some(j as i64+1),1));}
                            charge(work,1,lanes.len())?;
                            let row=PredicateBlock::from_columns(1,lanes,cache_limit()).map_err(QueryError::from)?;
                            let out=body.eval(&row,None,1,work,dictionary)?;
                            if out.len()!=width{return Err(QueryError::InvalidBindings);}
                            acc=out.iter().map(|c|c.get(0)).collect();
                        }
                        cache.insert(key,acc.clone());acc
                    };
                    for (lane,v) in values.iter_mut().zip(result){lane.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::LambdaTransform(list,body,index,filter)=>{
                let lists=list.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=lists[0].get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(Some(*v));continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?.clone();
                    charge(work,bytes.len(),1)?;
                    let mut lanes=lambda_input_native(list.ty,&bytes,dictionary,work)?;
                    let count=lanes.first().ok_or(QueryError::InvalidBindings)?.len();
                    if *index{lanes.push(crate::representation::choose((1..=count).map(|i|Some(i as i64)).collect()));}
                    let output=if count==0{
                        (0..wide::width(&[body.ty])).map(|_|Column::constant(None,0)).collect::<Vec<_>>()
                    }else{
                        let children=PredicateBlock::from_columns(count,lanes,cache_limit()).map_err(QueryError::from)?;
                        body.eval(&children,None,count,work,dictionary)?
                    };
                    let v=if *filter&&list.ty.is_nested(){
                        let schema=crate::nested::catalog_schema(list.ty).map_err(|_|QueryError::InvalidBindings)?;
                        let out=crate::nested::recursive_lambda_filter(&schema,&bytes,output.first().ok_or(QueryError::InvalidBindings)?)
                            .map_err(|_|QueryError::InvalidBindings)?;
                        if self.ty.is_nested(){intern_map_result(Some(out),work,dictionary)?}
                        else{
                            let child=crate::nested::sequence_child(&schema).ok_or(QueryError::InvalidBindings)?;
                            let v=crate::nested::NestedType::List(Box::new(child.clone())).decode_value(&out).map_err(|_|QueryError::InvalidBindings)?;
                            nested_to_coordinates(self.ty,v,dictionary,work)?[0]
                        }
                    }else{
                        let out=if *filter{
                            crate::list::lambda_filter(self.ty,&bytes,output.first().ok_or(QueryError::InvalidBindings)?).map_err(|_|QueryError::InvalidBindings)?
                        }else{lambda_output_native(self.ty,body.ty,&output,count,dictionary,work)?};
                        intern_map_result(Some(out),work,dictionary)?
                    }.ok_or(QueryError::InvalidBindings)?;
                    cache.insert(id,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequenceResize(list,size,fill)=>{
                let lists=list.eval(block,selected,n,work,dictionary)?;
                let sizes=size.eval(block,selected,n,work,dictionary)?;
                let fills=fill.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<(i64,Option<i64>,Option<i64>,Option<i64>),i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=lists[0].get(i)else{values.push(None);continue;};
                    let size=sizes[0].get(i);
                    let h=fills[0].get(i);let lo=fills.get(1).and_then(|c|c.get(i));
                    let key=(id,size,h,lo);
                    if let Some(v)=cache.get(&key){values.push(Some(*v));continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    let text=if fill.ty==LogicalType::Varchar{
                        h.map(|id|dictionary.get(id).map(|s|s.as_ref()).ok_or(QueryError::InvalidBindings)).transpose()?
                    }else{None};
                    charge(work,bytes.len(),1)?;
                    if let Some(t)=text{charge(work,t.len(),1)?;}
                    let count=usize::try_from(size.unwrap_or(0)).map_err(|_|QueryError::InvalidBindings)?;
                    if count>crate::list::MAX_ELEMENTS{return Err(QueryError::JoinOutputLimit);}
                    charge(work,count,1)?;
                    let one=crate::list::sequence_singleton(self.ty,h,lo,text).map_err(|_|QueryError::InvalidBindings)?;
                    let out=crate::list::sequence_resize(self.ty,bytes,size,&one).map_err(|_|QueryError::InvalidBindings)?;
                    charge(work,out.len(),1)?;
                    let v=dictionary.intern_blob(&out).map_err(|_|QueryError::JoinOutputLimit)?;
                    cache.insert(key,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_8(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::SequenceSelect(list,indices,mask)=>{
                let lists=list.eval(block,selected,n,work,dictionary)?;
                let indices=indices.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<(i64,i64),i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let (Some(a),Some(b))=(lists[0].get(i),indices[0].get(i))else{values.push(None);continue;};
                    let key=(a,b);
                    if let Some(v)=cache.get(&key){values.push(Some(*v));continue;}
                    let bytes=dictionary.get_blob(a).ok_or(QueryError::InvalidBindings)?;
                    let idx=dictionary.get_blob(b).ok_or(QueryError::InvalidBindings)?;
                    charge(work,bytes.len(),1)?;charge(work,idx.len(),1)?;
                    let out=if *mask{crate::list::sequence_where(self.ty,bytes,idx)}
                        else{crate::list::sequence_select(self.ty,bytes,idx)}
                        .map_err(|_|QueryError::InvalidBindings)?;
                    charge(work,out.len(),1)?;
                    let v=dictionary.intern_blob(&out).map_err(|_|QueryError::JoinOutputLimit)?;
                    cache.insert(key,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            }
            Kind::VectorCross(a,b)=>{
                let left=a.eval(block,selected,n,work,dictionary)?;
                let right=b.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<(i64,i64),i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let (Some(x),Some(y))=(left[0].get(i),right[0].get(i))else{values.push(None);continue;};
                    let key=(x,y);
                    if let Some(v)=cache.get(&key){values.push(Some(*v));continue;}
                    let x=dictionary.get_blob(x).ok_or(QueryError::InvalidBindings)?;
                    let y=dictionary.get_blob(y).ok_or(QueryError::InvalidBindings)?;
                    charge(work,x.len(),1)?;charge(work,y.len(),1)?;
                    let bytes=crate::list::vector_cross(a.ty,x,b.ty,y,self.ty).map_err(|_|QueryError::InvalidBindings)?;
                    let v=dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?;
                    cache.insert(key,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            }
            Kind::VectorFold(f,a,b)=>{
                let left=a.eval(block,selected,n,work,dictionary)?;
                let right=b.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<(i64,i64),Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let (Some(x),Some(y))=(left[0].get(i),right[0].get(i))else{values.push(None);continue;};
                    let key=(x,y);
                    if let Some(v)=cache.get(&key){values.push(*v);continue;}
                    let x=dictionary.get_blob(x).ok_or(QueryError::InvalidBindings)?;
                    let y=dictionary.get_blob(y).ok_or(QueryError::InvalidBindings)?;
                    let factor=if matches!(f,crate::list::Function::CosineSimilarity|crate::list::Function::CosineDistance){2}else{1};
                    charge(work,x.len(),factor)?;charge(work,y.len(),factor)?;
                    let v=crate::list::vector_fold(*f,a.ty,x,b.ty,y,self.ty).map_err(|_|QueryError::InvalidBindings)?;
                    cache.insert(key,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequenceSet(f,a,b,domain)=>{
                let a=a.eval(block,selected,n,work,dictionary)?;
                let b=b.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<(i64,i64),Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let (Some(a),Some(b))=(a[0].get(i),b[0].get(i))else{values.push(None);continue;};
                    let key=(a,b);
                    if let Some(v)=cache.get(&key){values.push(*v);continue;}
                    let left=dictionary.get_blob(a).ok_or(QueryError::InvalidBindings)?;
                    let right=dictionary.get_blob(b).ok_or(QueryError::InvalidBindings)?;
                    charge(work,left.len(),4)?;charge(work,right.len(),4)?;
                    let output=crate::list::sequence_set(*f,*domain,left,right).map_err(|_|QueryError::InvalidBindings)?;
                    let v=match output{
                        crate::list::Output::Scalar(v)=>v,
                        crate::list::Output::List(Some(v))=>Some(dictionary.intern_blob(&v).map_err(|_|QueryError::JoinOutputLimit)?),
                        _=>return Err(QueryError::InvalidBindings),
                    };
                    cache.insert(key,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequencePush(list,element,prepend)=>{
                let lists=list.eval(block,selected,n,work,dictionary)?;
                let elements=element.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<(Option<i64>,Option<i64>,Option<i64>),i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let id=lists[0].get(i);
                    let h=elements[0].get(i);
                    let lo=elements.get(1).and_then(|c|c.get(i));
                    let key=(id,h,lo);
                    if let Some(v)=cache.get(&key){values.push(Some(*v));continue;}
                    let bytes=id.map(|id|dictionary.get_blob(id).map(|s|s.as_ref()).ok_or(QueryError::InvalidBindings)).transpose()?;
                    let text=if element.ty==LogicalType::Varchar{
                        h.map(|id|dictionary.get(id).map(|s|s.as_ref()).ok_or(QueryError::InvalidBindings)).transpose()?
                    }else{None};
                    if let Some(b)=bytes{charge(work,b.len(),1)?;}
                    if let Some(t)=text{charge(work,t.len(),1)?;}
                    let one=crate::list::sequence_singleton(self.ty,h,lo,text).map_err(|_|QueryError::InvalidBindings)?;
                    let parts=if *prepend{[Some(one.as_slice()),bytes]}else{[bytes,Some(one.as_slice())]};
                    let out=crate::list::sequence_concat(self.ty,&parts,false).map_err(|_|QueryError::InvalidBindings)?
                        .ok_or(QueryError::InvalidBindings)?;
                    let v=dictionary.intern_blob(&out).map_err(|_|QueryError::JoinOutputLimit)?;
                    cache.insert(key,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            }
            Kind::SequenceEdit(f,args)=>{
                use crate::list::Function;
                let inputs=args.iter().map(|b|b.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<Vec<Option<i64>>,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let key=inputs.iter().map(|lanes|lanes[0].get(i)).collect::<Vec<_>>();
                    if let Some(v)=cache.get(&key){values.push(*v);continue;}
                    let count=if *f==Function::Slice{1}else{args.len()};
                    let mut bytes=Vec::with_capacity(count);
                    for id in &key[..count]{
                        let b=id.map(|id|dictionary.get_blob(id).map(|s|s.as_ref()).ok_or(QueryError::InvalidBindings)).transpose()?;
                        if let Some(b)=b{charge(work,b.len(),1)?;}
                        bytes.push(b);
                    }
                    let out=if *f==Function::Slice{
                        if key.len()==4{crate::list::sequence_slice_step(self.ty,bytes[0],key[1],key[2],key[3])}
                        else{crate::list::sequence_slice(self.ty,bytes[0],key[1],key[2])}
                    }else{crate::list::sequence_concat(self.ty,&bytes,*f==Function::StrictConcat)}
                        .map_err(|_|QueryError::InvalidBindings)?;
                    let v=out.map(|b|dictionary.intern_blob(&b).map_err(|_|QueryError::JoinOutputLimit)).transpose()?;
                    cache.insert(key,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::TextSequenceCall(f,args)=>{
                let input=args.iter().map(|b|b.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<(i64,Option<i64>),Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=input[0][0].get(i)else{values.push(None);continue;};
                    let index=input.get(1).and_then(|lanes|lanes[0].get(i));
                    let key=(id,index);
                    if let Some(v)=cache.get(&key){values.push(*v);continue;}
                    let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                    use crate::list::{Function,TextOutput};
                    let factor=if matches!(f,Function::Sort|Function::Distinct){
                        (usize::BITS-bytes.len().max(1).leading_zeros())as usize
                    }else{1};
                    charge(work,bytes.len(),factor)?;
                    let needle=if *f==Function::Contains{
                        index.map(|id|dictionary.get(id).map(|s|s.as_ref()).ok_or(QueryError::InvalidBindings)).transpose()?
                    }else{None};
                    let output=crate::list::text_apply(*f,bytes,index,needle).map_err(|_|QueryError::InvalidBindings)?;
                    let v=match output{
                        TextOutput::Scalar(v)=>v,
                        TextOutput::Text(v)=>v.as_deref().map(|s|dictionary.intern(s).map_err(|_|QueryError::JoinOutputLimit)).transpose()?,
                        TextOutput::List(bytes)=>Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?),
                    };
                    cache.insert(key,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::ArrayCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let c=input.first().ok_or(QueryError::InvalidBindings)?;
                if self.ty.array_length().is_none(){vec![c.clone()]}else{
                    let mut cache=BTreeMap::<i64,Option<i64>>::new();
                    let mut values=Vec::with_capacity(n);
                    for i in 0..n{
                        let Some(id)=c.get(i)else{values.push(None);continue;};
                        if let Some(v)=cache.get(&id){values.push(*v);continue;}
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                        let v=if crate::list::valid_binary_for(self.ty,bytes){Some(id)}
                            else if *try_cast{None}else{return Err(QueryError::InvalidBindings);};
                        cache.insert(id,v);values.push(v);
                    }
                    vec![crate::representation::choose(values)]
                }
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_9(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::ListCall(f,args)=>{
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<Vec<Option<i64>>,Vec<Option<i64>>>::new();
                let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                for i in 0..n{
                    let key=inputs.iter().map(|lanes|lanes[0].get(i)).collect::<Vec<_>>();
                    let lanes=if let Some(v)=cache.get(&key){v.clone()}else{
                        let mut list_bytes=Vec::new();
                        for (j,id) in key.iter().enumerate(){
                            if f.input_type(j)==LogicalType::BigIntList{
                                list_bytes.push(id.map(|id|dictionary.get_blob(id).map(|s|s.as_ref()).ok_or(QueryError::InvalidBindings)).transpose()?);
                            }
                        }
                        // Charge actual element work for distinct inputs,
                        // including the comparison cost of sorting.
                        if !matches!(f,crate::list::Function::Length|crate::list::Function::Extract){
                            for bytes in list_bytes.iter().flatten(){
                                let elements=bytes.len()/9;
                                let factor=if matches!(f,crate::list::Function::Sort|crate::list::Function::Distinct){
                                    (usize::BITS-elements.max(1).leading_zeros())as usize
                                }else{1};
                                charge(work,elements,factor)?;
                            }
                        }
                        let result=f.apply(&list_bytes,&key).map_err(|_|QueryError::InvalidBindings)?;
                        let v=match result{
                            crate::list::Output::Scalar(v)=>vec![v],
                            crate::list::Output::Wide(v)=>wide::encode_value(LogicalType::HugeInt,v.map(wide::Integer::Signed)).ok_or(QueryError::Overflow)?,
                            crate::list::Output::List(None)=>vec![None],
                            crate::list::Output::List(Some(bytes))=>vec![Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?)],
                        };
                        if v.len()!=width{return Err(QueryError::InvalidBindings);}
                        cache.insert(key,v.clone());v
                    };
                    for (out,v) in values.iter_mut().zip(lanes){out.push(v);}
                }
                values.into_iter().map(crate::representation::choose).collect()
            }
            Kind::BinaryCall(f,args)=>{
                if effect_function(*f){
                    return eval_effect(*f,self.ty,args,block,selected,n,work,dictionary);
                }
                if conditional_function(*f){
                    return eval_conditional(*f,self.ty,args,block,selected,n,work,dictionary);
                }
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                if advanced_predicate(*f){
                    eval_advanced_predicate(*f,args,&inputs,n,work,dictionary)?
                }else if let crate::blob::Function::Math(math)=f{
                    let mut out:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                    let mut cache=BTreeMap::<Vec<Option<i64>>,Vec<Option<i64>>>::new();
                    for i in 0..n{
                        let key=inputs.iter().flat_map(|lanes|lanes.iter().map(|c|c.get(i))).collect::<Vec<_>>();
                        let value=if let Some(v)=cache.get(&key){v.clone()}else{
                            let v=eval_math(*math,self.ty,args,&inputs,i)?;
                            if cache.len()<1024{cache.insert(key,v.clone());}
                            v
                        };
                        if value.len()!=width{return Err(QueryError::InvalidBindings);}
                        for (col,lane) in out.iter_mut().zip(value){col.push(lane);}
                    }
                    out.into_iter().map(crate::representation::choose).collect()
                }else if f.string_kernel(){
                    // Every argument has a fixed bound type. A tuple
                    // of lane values therefore identifies this exact
                    // invocation within the current execution block.
                    let mut cache=BTreeMap::<Vec<Option<i64>>,Option<i64>>::new();
                    let mut values=Vec::with_capacity(n);
                    for i in 0..n{
                        let key=inputs.iter().map(|c|c[0].get(i)).collect::<Vec<_>>();
                        if let Some(v)=cache.get(&key){values.push(*v);continue;}
                        let result={
                            use crate::blob::StringArg;
                            let arguments=key.iter().enumerate().map(|(j,&v)|{
                                match v{
                                    None=>Ok(StringArg::Null),
                                    Some(v) if f.score_arg(j)=>Ok(StringArg::Score(crate::numeric::double_from_key(v))),
                                    Some(v) if f.numeric_arg(j)=>Ok(StringArg::Int(v)),
                                    Some(v)=>dictionary.get(v).map(|s|StringArg::Text(s.as_ref())).ok_or(QueryError::InvalidBindings),
                                }
                            }).collect::<Result<Vec<_>,QueryError>>()?;
                            charge(work,f.similarity_work(&arguments).ok_or(QueryError::Overflow)?,1)?;
                            f.apply_string(&arguments).map_err(|_|QueryError::InvalidBindings)?
                        };
                        let value=match result{
                            None=>None,
                            Some(crate::blob::Output::Text(s))=>Some(dictionary.intern(&s).map_err(|_|QueryError::JoinOutputLimit)?),
                            Some(crate::blob::Output::Bytes(bytes))=>Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?),
                            Some(crate::blob::Output::Length(n))=>Some(n),
                        };
                        cache.insert(key,value);values.push(value);
                    }
                    vec![crate::representation::choose(values)]
                }else{
                let mut cache=BTreeMap::<(i64,Option<i64>),i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(a)=inputs[0][0].get(i)else{values.push(None);continue;};
                    let b=if inputs.len()==2{match inputs[1][0].get(i){Some(b)=>Some(b),None=>{values.push(None);continue;}}}else{None};
                    let key=(a,b);
                    if let Some(v)=cache.get(&key){values.push(Some(*v));continue;}
                    let bytes=|j:usize,id:i64|->Result<&[u8],QueryError>{
                        if args[j].ty==LogicalType::Blob{dictionary.get_blob(id).map(|s|s.as_ref()).ok_or(QueryError::InvalidBindings)}
                        else{dictionary.get(id).map(|s|s.as_bytes()).ok_or(QueryError::InvalidBindings)}
                    };
                    let left=bytes(0,a)?;
                    let right=b.map(|b|bytes(1,b)).transpose()?;
                    let result=f.apply(left,right).map_err(|_|QueryError::InvalidBindings)?;
                    let v=match result{
                        crate::blob::Output::Bytes(bytes)=>dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?,
                        crate::blob::Output::Text(s)=>dictionary.intern(&s).map_err(|_|QueryError::JoinOutputLimit)?,
                        crate::blob::Output::Length(n)=>n,
                    };
                    cache.insert(key,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
                }
            }
            Kind::BlobLiteral(key)=>{
                vec![Column::constant(key.as_deref().map(|k|dictionary.intern_blob(k).map_err(|_|QueryError::JoinOutputLimit)).transpose()?,n)]
            }
            Kind::BitScalar(f,args)=>{
                let inputs=args.iter().map(|a|a.eval(block,selected,n,work,dictionary)).collect::<Result<Vec<_>,_>>()?;
                let mut cache=BTreeMap::<Vec<i64>,i64>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(key)=inputs.iter().map(|c|c[0].get(i)).collect::<Option<Vec<_>>>()else{values.push(None);continue;};
                    if let Some(v)=cache.get(&key){values.push(Some(*v));continue;}
                    let a=dictionary.get_blob(key[0]).ok_or(QueryError::InvalidBindings)?;
                    let (b,x,y)=if crate::bitstring::numeric_arg(*f,1){
                        (None,key.get(1).copied(),key.get(2).copied())
                    }else{
                        (key.get(1).map(|id|dictionary.get_blob(*id).map(|v|v.as_ref()).ok_or(QueryError::InvalidBindings)).transpose()?,None,None)
                    };
                    charge(work,a.len(),if *f==crate::list::Function::BitPosition{8}else{1})?;
                    if let Some(b)=b{charge(work,b.len(),8)?;}
                    if *f==crate::list::Function::BitPad{
                        let bits=usize::try_from(x.ok_or(QueryError::InvalidBindings)?).map_err(|_|QueryError::Overflow)?;
                        charge(work,bits,1)?;
                    }
                    let out=crate::bitstring::scalar_apply(*f,a,b,x,y).map_err(|_|QueryError::InvalidBindings)?;
                    let v=match out{
                        crate::bitstring::ScalarOutput::Number(v)=>v,
                        crate::bitstring::ScalarOutput::Bits(v)=>{
                            charge(work,v.as_bytes().len(),1)?;
                            dictionary.intern_blob(v.as_bytes()).map_err(|_|QueryError::JoinOutputLimit)?
                        }
                    };
                    cache.insert(key,v);values.push(Some(v));
                }
                vec![crate::representation::choose(values)]
            }
            Kind::BitStringCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=input[0].get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(*v);continue;}
                    let v=if b.ty==LogicalType::BitString{
                        let bytes=dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?;
                        charge(work,bytes.len(),8)?;
                        let text=crate::bitstring::format_encoded(bytes).map_err(|_|QueryError::InvalidBindings)?;
                        Some(dictionary.intern(&text).map_err(|_|QueryError::JoinOutputLimit)?)
                    }else{
                        let text=dictionary.get(id).ok_or(QueryError::InvalidBindings)?;
                        charge(work,text.len(),1)?;
                        match crate::bitstring::BitString::parse(text){
                            Ok(bits)=>Some(dictionary.intern_blob(bits.as_bytes()).map_err(|_|QueryError::JoinOutputLimit)?),
                            Err(_) if *try_cast=>None,Err(_)=>return Err(QueryError::Overflow),
                        }
                    };
                    cache.insert(id,v);values.push(v);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::BlobCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let c=input.first().ok_or(QueryError::InvalidBindings)?;
                let mut cache=BTreeMap::<i64,Option<i64>>::new();
                let mut values=Vec::with_capacity(n);
                for i in 0..n{
                    let Some(id)=c.get(i)else{values.push(None);continue;};
                    if let Some(v)=cache.get(&id){values.push(*v);continue;}
                    let value=if b.ty==LogicalType::Blob{
                        let text=crate::blob::format(dictionary.get_blob(id).ok_or(QueryError::InvalidBindings)?);
                        Some(dictionary.intern(&text).map_err(|_|QueryError::JoinOutputLimit)?)
                    }else{
                        match crate::blob::parse(dictionary.get(id).ok_or(QueryError::InvalidBindings)?){
                            Ok(bytes)=>Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?),
                            Err(_) if *try_cast=>None,Err(_)=>return Err(QueryError::Overflow),
                        }
                    };
                    cache.insert(id,value);values.push(value);
                }
                vec![crate::representation::choose(values)]
            }
            Kind::TextCast(b,try_cast)=>{
                let input=b.eval(block,selected,n,work,dictionary)?;
                let mut out:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(n)).collect();
                // Only selected dictionary IDs are parsed, at most once
                // per expression/block; unused invalid values cannot fail CAST.
                let mut cache=BTreeMap::<i64,Vec<Option<i64>>>::new();
                for i in 0..n{
                    let lanes=if b.ty==LogicalType::Varchar{
                        match input[0].get(i){
                            None=>vec![None;width],
                            Some(id)=>{
                                if let Some(v)=cache.get(&id){v.clone()}else{
                                    let text=dictionary.get(id).ok_or(QueryError::InvalidBindings)?;
                                    let v=match parse_text_numeric(text,self.ty){
                                        Ok(v)=>v,
                                        Err(QueryError::Overflow) if *try_cast=>vec![None;width],
                                        Err(QueryError::Overflow)=>return Err(QueryError::ScalarData("invalid numeric text cast".into())),
                                        Err(e)=>return Err(e),
                                    };
                                    cache.insert(id,v.clone());v
                                }
                            }
                        }
                    }else{
                        let text=numeric_text_at(b.ty,&input,i)?;
                        // Query-local dictionary shares source IDs; never
                        // mutate the persisted table dictionary during SELECT.
                        vec![text.as_deref().map(|t|dictionary.intern(t).map_err(|_|QueryError::JoinOutputLimit)).transpose()?]
                    };
                    if lanes.len()!=width{return Err(QueryError::InvalidBindings);}
                    for (col,lane) in out.iter_mut().zip(lanes){col.push(lane);}
                }
                out.into_iter().map(crate::representation::choose).collect()
            }
            Kind::DecimalCast(b,try_cast)=>{
                let c=decimal_column(b.ty,b.eval(block,selected,n,work,dictionary)?)?;
                let LogicalType::Decimal(t)=self.ty else{return Err(QueryError::InvalidBindings);};
                let values=(0..n).map(|i|{
                    let Some(v)=c.get(i)else{return Ok(None);};
                    match Decimal::parse_rounded(t,&v.to_string()){
                        Ok(v)=>Ok(Some(v.coefficient())),Err(_) if *try_cast=>Ok(None),Err(_)=>Err(QueryError::Overflow),
                    }
                }).collect::<Result<Vec<_>,_>>()?;
                DecimalColumn::from_scaled(t,&values).map_err(|_|QueryError::Overflow)?.lanes().to_vec()
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
    #[inline(never)]
    fn eval_group_10(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        Ok(match &self.kind{
            Kind::Binary(op,a,b)=>{
                let left=a.eval(block,selected,n,work,dictionary)?;let right=b.eval(block,selected,n,work,dictionary)?;
                if integer_type(self.ty){
                    let mut out=vec![Vec::with_capacity(n);width];
                    for i in 0..n{
                        let value=if left[0].get(i).is_none()||right[0].get(i).is_none(){vec![None;width]}
                        else{
                            let x=math_integer(a.ty,&left,i)?;let y=math_integer(b.ty,&right,i)?;
                            let v=if self.ty.unsigned()||self.ty==LogicalType::UHugeInt{
                                let x=x.as_u128().ok_or(QueryError::Overflow)?;let y=y.as_u128().ok_or(QueryError::Overflow)?;
                                wide::Integer::Unsigned(match op{Arithmetic::Add=>x.checked_add(y),Arithmetic::Subtract=>x.checked_sub(y),Arithmetic::Multiply=>x.checked_mul(y)}.ok_or(QueryError::Overflow)?)
                            }else{
                                let x=x.as_i128().ok_or(QueryError::Overflow)?;let y=y.as_i128().ok_or(QueryError::Overflow)?;
                                wide::Integer::Signed(match op{Arithmetic::Add=>x.checked_add(y),Arithmetic::Subtract=>x.checked_sub(y),Arithmetic::Multiply=>x.checked_mul(y)}.ok_or(QueryError::Overflow)?)
                            };
                            wide::encode_value(self.ty,Some(v)).ok_or(QueryError::Overflow)?
                        };
                        for (dst,v) in out.iter_mut().zip(value){dst.push(v);}
                    }
                    out.into_iter().map(crate::representation::choose).collect()
                }else if let LogicalType::Decimal(t)=self.ty{
                    let a=decimal_column(a.ty,left)?;let b=decimal_column(b.ty,right)?;
                    a.arithmetic(&b,*op,t).map_err(|_|QueryError::Overflow)?.lanes().to_vec()
                }else{
                    let a=float_column(a.ty,left.into_iter().next().ok_or(QueryError::InvalidBindings)?);
                    let b=float_column(b.ty,right.into_iter().next().ok_or(QueryError::InvalidBindings)?);
                    vec![a.arithmetic(&b,*op).map_err(|_|QueryError::InvalidBindings)?.coordinates().clone()]
                }
            },
            _=>return Err(QueryError::InvalidBindings),
        })
    }
}
// Newton basis: p(i)=a+b*i+c*C(i,2). All admitted coefficients,
// scale changes and magnitude bounds are exact. A failure to certify
// is not a query failure: use the existing typed evaluation instead.
#[derive(Clone,Copy,Debug)]
struct Polynomial{a:i128,b:i128,c:i128,bound:i128}
impl Polynomial{
    fn scale(self,f:i128)->Option<Self>{
        Some(Self{a:self.a.checked_mul(f)?,b:self.b.checked_mul(f)?,
            c:self.c.checked_mul(f)?,bound:self.bound.checked_mul(f.checked_abs()?)?})
    }
    fn add(self,rhs:Self,subtract:bool)->Option<Self>{
        let combine=|a:i128,b:i128|if subtract{a.checked_sub(b)}else{a.checked_add(b)};
        Some(Self{a:combine(self.a,rhs.a)?,b:combine(self.b,rhs.b)?,
            c:combine(self.c,rhs.c)?,bound:self.bound.checked_add(rhs.bound)?})
    }
    fn multiply(self,rhs:Self)->Option<Self>{
        let bound=self.bound.checked_mul(rhs.bound)?;
        if self.b==0&&self.c==0{return rhs.scale(self.a).map(|p|Self{bound,..p});}
        if rhs.b==0&&rhs.c==0{return self.scale(rhs.a).map(|p|Self{bound,..p});}
        if self.c!=0||rhs.c!=0{return None;}
        let bd=self.b.checked_mul(rhs.b)?;
        Some(Self{a:self.a.checked_mul(rhs.a)?,
            b:self.a.checked_mul(rhs.b)?.checked_add(self.b.checked_mul(rhs.a)?)?.checked_add(bd)?,
            c:bd.checked_mul(2)?,bound})
    }
    fn sum(self,m:(i128,i128,i128))->Option<i128>{
        self.a.checked_mul(m.0)?.checked_add(self.b.checked_mul(m.1)?)?
            .checked_add(self.c.checked_mul(m.2)?)
    }
}
impl Bound{
    // Certify a polynomial on the original block, not on a gathered
    // selection. Mask moments then remove the need to gather products.
    fn polynomial(&self,block:&PredicateBlock,work:&mut usize)->Result<Option<Polynomial>,QueryError>{
        let LogicalType::Decimal(t)=self.ty else{return Ok(None);};
        charge(work,1,wide::width(&[self.ty]))?;
        let result=match &self.kind{
            Kind::Input(start) if !self.ty.is_wide()=>{
                let col=block.column(*start).ok_or(QueryError::InvalidBindings)?;
                if col.validity_words().is_some(){return Ok(None);}
                let Some((lo,hi))=col.range()else{return Ok(None);};
                let bound=(lo as i128).abs().max((hi as i128).abs());
                if lo==hi{Some(Polynomial{a:lo as i128,b:0,c:0,bound})}
                else if let Some((a,b,c))=col.quadratic_parameters(){Some(Polynomial{a:a as i128,b:b as i128,c:c as i128,bound})}
                else{col.affine_parameters().map(|(a,b)|Polynomial{a:a as i128,b:b as i128,c:0,bound})}
            }
            Kind::Constant(values)=>{
                values.first().copied().flatten().and_then(|h|
                    numeric::decode_decimal(t,h,values.get(1).copied().flatten())).map(|v|{
                        let a=v.coefficient();Polynomial{a,b:0,c:0,bound:a.abs()}
                    })
            }
            Kind::Binary(op,l,r)=>{
                let (LogicalType::Decimal(a),LogicalType::Decimal(b))=(l.ty,r.ty)else{return Ok(None);};
                let (Some(x),Some(y))=(l.polynomial(block,work)?,r.polynomial(block,work)?)else{return Ok(None);};
                match op{
                    Arithmetic::Multiply=>x.multiply(y),
                    Arithmetic::Add|Arithmetic::Subtract=>{
                        let fx=10i128.pow(u32::from(t.scale()-a.scale()));
                        let fy=10i128.pow(u32::from(t.scale()-b.scale()));
                        x.scale(fx).and_then(|x|y.scale(fy).and_then(|y|x.add(y,*op==Arithmetic::Subtract)))
                    }
                }
            }
            _=>None,
        };
        // Prove the result and all recursive intermediate nodes fit
        // their declared precision and checked i128 arithmetic.
        Ok(result.filter(|p|p.bound>=0&&p.bound<10i128.pow(u32::from(t.width()))))
    }
}
pub(super) fn aggregate_type(a:Agg,ty:LogicalType)->Result<LogicalType,DatabaseError>{
    Ok(match a{
        Agg::Count=>LogicalType::BigInt,
        Agg::Avg=>match ty{
            LogicalType::Varchar|LogicalType::UHugeInt|LogicalType::Boolean|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::Interval|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz|LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)=>return Err(error("AVG requires supported numeric input")),
            _=>LogicalType::Double,
        },
        Agg::Min|Agg::Max=>ty,
        Agg::Sum=>match ty{
            LogicalType::Decimal(t)=>LogicalType::Decimal(decimal_type(38,t.scale())?),
            t if t.is_float()=>LogicalType::Double,
            LogicalType::Varchar|LogicalType::UHugeInt|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::Interval|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz|LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)=>return Err(error("SUM not supported for this type")),
            _=>LogicalType::HugeInt,
        },
    })
}
pub(super) struct AggregateBound{kind:Agg,input:Option<Bound>}
pub(super) struct AggregateState{value:Value,count:u64}
impl AggregateBound{
    // A relational visitor supplies already-decoded logical values.
    pub(super) fn value_only(kind:Agg)->Self{Self{kind,input:None}}
    pub(super) fn initial(&self)->AggregateState{AggregateState{value:if self.kind==Agg::Count{Value::Count(0)}else{Value::Null},count:0}}
    pub(super) fn fold(&self,state:&mut AggregateState,value:Value)->Result<(),QueryError>{
        if self.kind==Agg::Avg{
            if value==Value::Null{return Ok(());}
            let n=state.count.checked_add(1).ok_or(QueryError::Overflow)?;
            super::wide_select::accumulate_value(&mut state.value,Agg::Sum,value)?;
            state.count=n;Ok(())
        }else{super::wide_select::accumulate_value(&mut state.value,self.kind,value)}
    }
    pub(super) fn finish(&self,state:AggregateState)->Result<Value,QueryError>{
        if self.kind!=Agg::Avg{return Ok(state.value);}
        if state.count==0{return Ok(Value::Null);}
        let result=match state.value{
            Value::Integer(n)=>numeric::scaled_mean(n,state.count,0),
            Value::Decimal(d)=>numeric::scaled_mean(d.coefficient(),state.count,d.ty().scale()),
            Value::Float(k)=>Some(numeric::double_from_key(k)/state.count as f64),
            _=>return Err(QueryError::InvalidBindings),
        }.ok_or(QueryError::Overflow)?;
        Ok(Value::float(result))
    }
    fn add_count(state:&mut Value,n:usize)->Result<(),QueryError>{
        let Value::Count(c)=state else{return Err(QueryError::InvalidBindings);};
        *c=c.checked_add(n as u128).ok_or(QueryError::Overflow)?;Ok(())
    }
    fn polynomial_sum(&self,state:&mut AggregateState,block:&PredicateBlock,selection:Selection<'_>,
        moments:&mut Option<(i128,i128,i128)>,work:&mut usize)->Result<bool,QueryError>{
        if !matches!(self.kind,Agg::Sum|Agg::Avg){return Ok(false);}
        let Some(input)=&self.input else{return Ok(false);};
        let decimal=match input.ty{LogicalType::Decimal(t)=>Some(t),_=>None};
        let p=if decimal.is_some(){input.polynomial(block,work)?}
            else if self.kind==Agg::Avg&&!input.ty.is_wide()&&!input.ty.is_float()&&input.ty!=LogicalType::Varchar&&input.ty!=LogicalType::Boolean&&!input.ty.is_temporal(){
                // Integer input coordinates are exact; UBIGINT carries
                // a fixed bias which must be added to the constant term.
                if let Kind::Input(start)=&input.kind{
                    charge(work,1,1)?;
                    let c=block.column(*start).ok_or(QueryError::InvalidBindings)?;
                    if c.validity_words().is_some(){None}else if let Some((lo,hi))=c.range(){
                        let bound=input.ty.decode(lo).abs().max(input.ty.decode(hi).abs());
                        let p=if lo==hi{Some((lo,0,0))}else{c.quadratic_parameters().or_else(||c.affine_parameters().map(|(a,b)|(a,b,0)))};
                        p.map(|(a,b,c)|Polynomial{a:input.ty.decode(a),b:b as i128,c:c as i128,bound})
                    }else{None}
                }else{None}
            }else{None};
        let Some(p)=p else{return Ok(false);};
        let n=selection.selected_count() as i128;
        if n==0{return Ok(true);}
        let target=decimal.map(|t|DecimalType::new(38,t.scale()).expect("validated scale"));
        let prior=match &state.value{
            Value::Null=>0,
            Value::Decimal(d) if Some(d.ty())==target=>d.coefficient(),
            Value::Integer(v) if target.is_none()=>*v,
            _=>return Err(QueryError::InvalidBindings)
        };
        let limit=if target.is_some(){10i128.pow(38)-1}else{i128::MAX};
        // Bound every intermediate prefix, not merely the final sum.
        // Fall back on an inconclusive guard so checked SUM behavior
        // (including overflow before subsequent cancellation) survives.
        let safe=p.bound.checked_mul(n).and_then(|v|prior.checked_abs()?.checked_add(v)).is_some_and(|v|v<=limit);
        if !safe{return Ok(false);}
        let m=if let Some(m)=*moments{m}else{
            charge(work,(block.row_count()+63)/64,1)?;
            let m=selection.polynomial_moments();*moments=Some(m);m
        };
        let Some(delta)=p.sum(m)else{return Ok(false);};
        let Some(total)=prior.checked_add(delta)else{return Ok(false);};
        let count=if self.kind==Agg::Avg{state.count.checked_add(n as u64).ok_or(QueryError::Overflow)?}else{state.count};
        state.value=if let Some(target)=target{Value::Decimal(Decimal::from_scaled(target,total).map_err(|_|QueryError::Overflow)?)}else{Value::Integer(total)};
        state.count=count;Ok(true)
    }
}
#[derive(Clone,Copy)]
enum AggregateOutput{Key(usize),Agg(usize)}
#[derive(PartialEq,Eq,Hash)]
pub(super) enum AggregateDistinctKey{Interval(i128),Other(Value)}
impl AggregateDistinctKey{
    pub(super) fn from_value(v:&Value)->Self{
        match v{
            Value::Interval(i)=>Self::Interval(super::set_ops::interval_key(i)),
            _=>Self::Other(v.clone()),
        }
    }
}
type TypedDistinctSupport=Option<std::collections::HashSet<AggregateDistinctKey>>;

// Fixed-domain logical equality is canonical for the admitted scalar
// types. NULL never contributes to an aggregate DISTINCT support.
fn fold_typed_distinct(op:&AggregateBound,state:&mut AggregateState,support:&mut TypedDistinctSupport,
    value:Value,cells:&mut usize)->Result<(),QueryError>{
    if let Some(seen)=support{
        if value==Value::Null{return Ok(());}
        let key=AggregateDistinctKey::from_value(&value);
        if seen.contains(&key){return Ok(());}
        let width=op.input.as_ref().map_or(1,|b|wide::width(&[b.ty]));
        // Charge key and hash-entry overhead before growing the support.
        *cells=cells.checked_add(width+4).ok_or(QueryError::Overflow)?;
        if *cells>MAX_GROUP_CELLS{return Err(QueryError::GroupLimit);}
        seen.insert(key);
    }
    op.fold(state,value)
}
impl Database{
    pub(super) fn select_typed_aggregates(&mut self,s:&Select,types:&[LogicalType],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,filter:Option<&Predicate>)->Result<ResultSet,DatabaseError>{
        let group:Vec<usize>=s.groups.iter().map(|n|resolve(n).map(|c|c.column)).collect::<Result<_,_>>()?;
        let mut headings=Vec::new();let mut outputs=Vec::new();let mut ops=Vec::new();
        let mut distinct_ops=Vec::new();
        let col=|c:usize|Bound{ty:types[c],kind:Kind::Input(wide::start(types,c))};
        for (i,(item,alias)) in s.items.iter().zip(&s.aliases).enumerate(){
            let (kind,input,arg)=match item{
                Item::Column(n)=>{
                    let c=resolve(n)?.column;
                    let key=group.iter().position(|&i|i==c).ok_or_else(||error("column must appear in GROUP BY"))?;
                    headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                    outputs.push(AggregateOutput::Key(key));continue;
                }
                Item::Aggregate(a,n)=>(*a,n.as_ref().map(|n|resolve(n).map(|c|col(c.column))).transpose()?,
                    n.as_ref().map_or_else(||"*".into(),|n|n.column.clone())),
                Item::AggregateExpression(a,e)=>(*a,Some(aggregate_input(e,types,resolve)?),e.label()),
                _=>return Err(error("typed aggregate projection requires grouping columns or aggregates")),
            };
            if let Some(b)=&input{aggregate_type(kind,b.ty)?;}else if kind!=Agg::Count{return Err(error("missing aggregate argument"));}
            let distinct=s.distinct_args.get(i).copied().unwrap_or(false);
            if distinct{
                let b=input.as_ref().ok_or_else(||error("DISTINCT requires an aggregate argument"))?;
                // Variable-sized text keys retain the existing named-
                // column support; the typed quotient is bounded and
                // restricted to fixed-size logical values.
                if !(integer_type(b.ty)||numeric_type(b.ty)||matches!(b.ty,LogicalType::Boolean|LogicalType::Interval)||
                    super::relational::fixed_logical_join_type(b.ty)){
                    return Err(error("typed DISTINCT requires a supported fixed-size logical argument"));
                }
            }
            let label=match kind{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
            headings.push(alias.clone().unwrap_or_else(||format!("{label}({}{arg})",if distinct{"DISTINCT "}else{""})));
            outputs.push(AggregateOutput::Agg(ops.len()));ops.push(AggregateBound{kind,input});
            // MIN and MAX are idempotent and need no stored quotient.
            distinct_ops.push(distinct&&!matches!(kind,Agg::Min|Agg::Max));
        }
        let order=bind_order(&s.order,&headings,|n|{
            let c=resolve(n)?.column;
            let key=group.iter().position(|&i|i==c).ok_or_else(||error("ORDER BY column must appear in GROUP BY"))?;
            if let Some(i)=outputs.iter().position(|o|matches!(o,AggregateOutput::Key(k) if *k==key)){return Ok(i);}
            let i=outputs.len();outputs.push(AggregateOutput::Key(key));Ok(i)
        })?;
        let group_fields=super::wide_select::group_key_fields(types,&group);
        let group_width=group.iter().map(|&c|wide::width(&[types[c]])).sum::<usize>();
        let state_width=group_width.checked_add(ops.len().checked_mul(if distinct_ops.iter().any(|&v|v){7}else{3}).ok_or(QueryError::Overflow)?)
            .ok_or(QueryError::Overflow)?.max(1);
        let cap=self.limits.max_groups.min(MAX_GROUP_CELLS/state_width);
        let max=self.limits.max_result_rows;
        let entry=self.catalog.get_mut(&s.relations[0].table).ok_or_else(||error("unknown typed input"))?;
        let mut dictionary=entry.dictionary.clone();
        let program=filter.map(|p|FilterProgram::compile(entry.table.column_count(),p)).transpose().map_err(QueryError::from)?;
        let supports=||distinct_ops.iter().map(|&v|v.then(std::collections::HashSet::new)).collect::<Vec<TypedDistinctSupport>>();
        let mut groups=BTreeMap::<Vec<Option<i64>>,(Vec<Value>,Vec<AggregateState>,Vec<TypedDistinctSupport>)>::new();
        let mut state_cells=0usize;
        if group.is_empty(){
            if cap==0{return Err(QueryError::GroupLimit.into());}
            state_cells=state_width;
            groups.insert(Vec::new(),(Vec::new(),ops.iter().map(AggregateBound::initial).collect(),supports()));
        }
        let mut work=0;
        entry.table.visit_indexed(program.as_ref(),|_,block,selection|{
            let n=selection.selected_count();if n==0{return Ok(());}
            if group.is_empty(){
                let (_,state,supports)=groups.get_mut(&Vec::new()).expect("global aggregate");
                let mut moments=None;
                let mut gathered=None;
                for ((op,state),support) in ops.iter().zip(state.iter_mut()).zip(supports){
                    let Some(input)=&op.input else{AggregateBound::add_count(&mut state.value,n)?;continue;};
                    if support.is_none()&&op.polynomial_sum(state,block,selection,&mut moments,&mut work)?{continue;}
                    let selected=if n==block.row_count(){None}else{
                        Some(gathered.get_or_insert_with(||selection.rows().collect::<Vec<_>>()).as_slice())
                    };
                    let lanes=input.eval(block,selected,n,&mut work,&mut dictionary)?;
                    if op.kind==Agg::Count&&support.is_none(){
                        let valid=if lanes[0].range().is_none(){0}else{
                            lanes[0].validity_words().map_or(n,|w|w.iter().map(|x|x.count_ones() as usize).sum())
                        };
                        AggregateBound::add_count(&mut state.value,valid)?;continue;
                    }
                    let computed=PredicateBlock::from_columns(n,lanes,cache_limit())?;
                    for i in 0..n{
                        let v=super::wide_select::read_value_at(&computed,input.ty,&dictionary,0,i);
                        fold_typed_distinct(op,state,support,v,&mut state_cells)?;
                    }
                }
                return Ok(());
            }
            let selected=(n!=block.row_count()).then(||selection.rows().collect::<Vec<_>>());
            let mut computed=Vec::new();
            for op in &ops{
                computed.push(op.input.as_ref().map(|input|{
                    let lanes=input.eval(block,selected.as_deref(),n,&mut work,&mut dictionary)?;
                    Ok::<_,QueryError>(PredicateBlock::from_columns(n,lanes,cache_limit())?)
                }).transpose()?);
            }
            for (i,row) in selection.rows().enumerate(){
                let key=super::wide_select::group_key(block,&group_fields,row);
                if !groups.contains_key(&key){
                    if groups.len()>=cap{return Err(QueryError::GroupLimit);}
                    state_cells=state_cells.checked_add(state_width).ok_or(QueryError::Overflow)?;
                    if state_cells>MAX_GROUP_CELLS{return Err(QueryError::GroupLimit);}
                    let values=group.iter().map(|&c|super::wide_select::read_value_at(block,types[c],&dictionary,wide::start(types,c),row)).collect();
                    groups.insert(key.clone(),(values,ops.iter().map(AggregateBound::initial).collect(),supports()));
                }
                let (_,state,supports)=groups.get_mut(&key).expect("bound group");
                for (((op,computed),dst),support) in ops.iter().zip(&computed).zip(state).zip(supports){
                    let v=match (&op.input,computed){
                        (Some(input),Some(block))=>super::wide_select::read_value_at(block,input.ty,&dictionary,0,i),
                        (None,None)=>Value::Integer(1),
                        _=>return Err(QueryError::InvalidBindings),
                    };
                    fold_typed_distinct(op,dst,support,v,&mut state_cells)?;
                }
            }
            Ok(())
        })?;
        let mut rows=Vec::with_capacity(groups.len());
        for (keys,states,_) in groups.into_values(){
            let values=ops.iter().zip(states).map(|(op,state)|op.finish(state)).collect::<Result<Vec<_>,_>>()?;
            rows.push(outputs.iter().map(|o|match o{
                AggregateOutput::Key(i)=>keys[*i].clone(),AggregateOutput::Agg(i)=>values[*i].clone()
            }).collect());
        }
        finish_rows(rows,headings,&order,s.offset,s.limit,max)
    }

    pub(super) fn select_typed_arithmetic(&mut self,s:&Select,schema:&[String],types:&[LogicalType],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,filter:Option<&Predicate>)->Result<ResultSet,DatabaseError>{
        if !s.groups.is_empty()||s.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..))){
            return self.select_typed_aggregates(s,types,resolve,filter);
        }
        let mut headings=Vec::new();let mut outputs=Vec::new();
        let col=|c:usize|Bound{ty:types[c],kind:Kind::Input(wide::start(types,c))};
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{headings.extend(schema.iter().cloned());outputs.extend((0..types.len()).map(col));}
                Item::Column(n)=>{headings.push(alias.clone().unwrap_or_else(||n.column.clone()));outputs.push(col(resolve(n)?.column));}
                Item::Expression(e)=>{headings.push(alias.clone().unwrap_or_else(||e.label()));outputs.push(bind(e,types,resolve)?);}
                _=>return Err(error("typed arithmetic currently supports scalar projections, not aggregate expressions")),
            }
        }
        let order=bind_order(&s.order,&headings,|n|{
            let c=resolve(n)?.column;let lane=wide::start(types,c);
            if let Some(i)=outputs.iter().position(|b|matches!(&b.kind,Kind::Input(i) if *i==lane)){return Ok(i);}
            let i=outputs.len();outputs.push(col(c));Ok(i)
        })?;
        let output_types:Vec<_>=outputs.iter().map(|b|b.ty).collect();
        if wide::width(&output_types)>256{return Err(error("typed arithmetic physical width limit"));}
        let entry=self.catalog.get_mut(&s.relations[0].table).ok_or_else(||error("unknown typed input"))?;
        let mut dictionary=entry.dictionary.clone();
        let program=filter.map(|p|FilterProgram::compile(entry.table.column_count(),p)).transpose().map_err(QueryError::from)?;
        let mut rows=Vec::new();let mut work=0;
        let max=self.limits.max_result_rows;let bound=self.limits.max_table_rows;
        let mut skip=s.offset;
        let limit=s.limit.unwrap_or(usize::MAX);
        entry.table.visit_indexed(program.as_ref(),|_,block,selection|{
            let n=selection.selected_count();
            if n==0|| (order.is_empty()&&rows.len()>=limit){return Ok(());}
            let selected=(n!=block.row_count()).then(||selection.rows().collect::<Vec<_>>());
            let mut lanes=Vec::new();
            for out in &outputs{lanes.extend(out.eval(block,selected.as_deref(),n,&mut work,&mut dictionary)?);}
            let computed=PredicateBlock::from_columns(n,lanes,cache_limit())?;
            for i in 0..n{
                if order.is_empty(){
                    if skip>0{skip-=1;continue;}
                    if rows.len()>=limit{break;}
                    if rows.len()>=max{return Err(QueryError::JoinOutputLimit);}
                }else if rows.len()>=bound{return Err(QueryError::JoinOutputLimit);}
                rows.push(output_types.iter().enumerate().map(|(c,&ty)|
                    super::wide_select::read_value_at(&computed,ty,&dictionary,wide::start(&output_types,c),i)).collect());
            }
            Ok(())
        })?;
        if order.is_empty(){return Ok(ResultSet::Rows{columns:headings,rows});}
        finish_rows(rows,headings,&order,s.offset,s.limit,max)
    }
}


#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn polynomial_product_negative_scale_and_moments(){
        let a=Polynomial{a:100,b:10,c:0,bound:1370};
        let b=Polynomial{a:200,b:20,c:0,bound:2740};
        let p=a.multiply(b).unwrap();
        assert_eq!((p.a,p.b,p.c),(20000,4200,400));
        let p=p.scale(-3).unwrap();
        assert!(p.bound>=0);
        let ix=[0i128,2,7,127];
        let m=(ix.len() as i128,ix.iter().sum(),ix.iter().map(|i|i*(i-1)/2).sum());
        assert_eq!(p.sum(m),Some(ix.iter().map(|i|-3*(100+10*i)*(200+20*i)).sum()));
    }
    #[test]
    fn bound_polynomial_certifies_original_coordinates_without_evaluation(){
        let t=LogicalType::Decimal(DecimalType::new(6,2).unwrap());
        let target=LogicalType::Decimal(DecimalType::new(12,4).unwrap());
        let b=Bound{ty:target,kind:Kind::Binary(Arithmetic::Multiply,
            Box::new(Bound{ty:t,kind:Kind::Input(0)}),Box::new(Bound{ty:t,kind:Kind::Input(1)}))};
        let block=PredicateBlock::from_columns(128,vec![Column::affine(100,10,128).unwrap(),
            Column::affine(200,20,128).unwrap()],cache_limit()).unwrap();
        let mut work=0;
        let p=b.polynomial(&block,&mut work).unwrap().unwrap();
        assert_eq!(work,3);
        assert_eq!(p.sum((128,128*127/2,128*127*126/6)),
            Some((0i128..128).map(|i|(100+10*i)*(200+20*i)).sum()));
    }
    #[test]
    fn decimal_affine_product_keeps_quadratic_codec(){
        let t=DecimalType::new(6,2).unwrap();
        let a=DecimalColumn::from_bound_lanes(t,vec![Column::affine(100,10,128).unwrap()]).unwrap();
        let b=DecimalColumn::from_bound_lanes(t,vec![Column::affine(200,20,128).unwrap()]).unwrap();
        let c=a.arithmetic(&b,Arithmetic::Multiply,DecimalType::new(12,4).unwrap()).unwrap();
        assert_eq!(c.lanes()[0].quadratic_parameters(),Some((20000,4200,400)));
        assert_eq!(c.get(2).unwrap().coefficient(),28800);
    }
    #[test]
    fn floating_uniform_block_evaluates_to_constant(){
        let a=float_column(LogicalType::Double,Column::constant(Some(numeric::double_key(1.25)),128));
        let b=float_column(LogicalType::Double,Column::constant(Some(numeric::double_key(2.0)),128));
        let c=a.arithmetic(&b,Arithmetic::Multiply).unwrap();
        assert_eq!(c.get(127),Some(2.5));
        assert_eq!(c.coordinates().encoding(),crate::predicate::Encoding::Constant);
    }
}

#[cfg(test)]
mod integer_numeric_cast_tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn dec(w:u8,s:u8,text:&str)->Value{
        Value::Decimal(Decimal::parse_exact(DecimalType::new(w,s).unwrap(),text).unwrap())
    }
    #[test]
    fn integer_casts_use_logical_values_and_target_precision(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, a BIGINT, b UBIGINT, c HUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,16777217,18446744073709551615,-100000000000000000000),(2,NULL,NULL,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(a AS FLOAT),CAST(a AS DOUBLE),CAST(b AS DECIMAL(20,0)),CAST(c AS DECIMAL(30,2)) FROM t ORDER BY id").unwrap()),
            vec![vec![Value::float(16777216.0),Value::float(16777217.0),dec(20,0,"18446744073709551615"),dec(30,2,"-100000000000000000000.00")],
                vec![Value::Null,Value::Null,Value::Null,Value::Null]]);
        db.execute("CREATE TABLE out AS SELECT CAST(a AS DOUBLE) AS x FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Double][..]));
    }
    #[test]
    fn integer_to_decimal_overflow_is_row_local_only_for_try_cast(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, n UHUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,12),(2,340282366920938463463374607431768211455),(3,NULL)").unwrap();
        assert!(db.execute("SELECT CAST(n AS DECIMAL(5,2)) FROM t").is_err());
        assert_eq!(rows(db.execute("SELECT TRY_CAST(n AS DECIMAL(5,2)) FROM t ORDER BY id").unwrap()),
            vec![vec![dec(5,2,"12.00")],vec![Value::Null],vec![Value::Null]]);
        assert_eq!(rows(db.execute("SELECT CAST(n AS DECIMAL(5,2)) FROM t WHERE id=1").unwrap()),vec![vec![dec(5,2,"12.00")]]);
        assert_eq!(rows(db.execute("SELECT CAST(n AS DOUBLE) FROM t WHERE id=2").unwrap()),vec![vec![Value::float(u128::MAX as f64)]]);
    }
}

#[cfg(test)]
mod rounded_integer_cast_tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn duckdb_numeric_rounding_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, a DECIMAL(12,2), f FLOAT, d DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,2.50,2.5,2.5),(2,-2.50,-2.5,-2.5),(3,3.50,3.5,3.5),(4,NULL,NULL,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(a AS BIGINT),CAST(f AS BIGINT),CAST(d AS BIGINT) FROM t ORDER BY id").unwrap()),
            vec![vec![Value::Integer(3),Value::Integer(2),Value::Integer(2)],
            vec![Value::Integer(-3),Value::Integer(-2),Value::Integer(-2)],
            vec![Value::Integer(4),Value::Integer(4),Value::Integer(4)],
            vec![Value::Null,Value::Null,Value::Null]]);
        db.execute("CREATE TABLE out AS SELECT CAST(a AS INTEGER) AS x FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Integer][..]));
    }
    #[test]
    fn try_cast_preserves_selected_rows_and_rejects_overflow(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, a DECIMAL(38,1), d DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,127.4,127.5),(2,127.5,255.5),(3,-0.5,-0.5),(4,NULL,NULL)").unwrap();
        assert!(db.execute("SELECT CAST(a AS TINYINT) FROM t").is_err());
        assert_eq!(rows(db.execute("SELECT TRY_CAST(a AS TINYINT),TRY_CAST(d AS TINYINT) FROM t ORDER BY id").unwrap()),
            vec![vec![Value::Integer(127),Value::Null],vec![Value::Null,Value::Null],
            vec![Value::Integer(-1),Value::Integer(0)],vec![Value::Null,Value::Null]]);
        assert_eq!(rows(db.execute("SELECT CAST(a AS TINYINT) FROM t WHERE id=1").unwrap()),vec![vec![Value::Integer(127)]]);
    }
    #[test]
    fn wide_float_and_decimal_boundaries(){
        assert_eq!(float_rounded_integer(i128::MIN as f64).unwrap(),wide::Integer::Signed(i128::MIN));
        assert!(float_rounded_integer(u128::MAX as f64).is_err());
        assert!(float_rounded_integer(f64::INFINITY).is_err());
        assert!(float_rounded_integer(f64::NAN).is_err());
        let v=float_rounded_integer(2f64.powi(127)).unwrap();
        assert!(wide::encode_value(LogicalType::HugeInt,Some(v)).is_none());
        assert!(wide::encode_value(LogicalType::UHugeInt,Some(v)).is_some());
        assert_eq!(decimal_rounded_integer(-25,1).unwrap(),wide::Integer::Signed(-3));
        assert_eq!(decimal_rounded_integer(25,1).unwrap(),wide::Integer::Signed(3));
        assert_eq!(decimal_rounded_integer(25,0).unwrap(),wide::Integer::Signed(25));
    }
}

#[cfg(test)]
mod real_numeric_cast_tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn dec(w:u8,s:u8,text:&str)->Value{
        Value::Decimal(Decimal::parse_exact(DecimalType::new(w,s).unwrap(),text).unwrap())
    }
    #[test]
    fn decimal_to_target_float_and_double(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, a DECIMAL(38,2))").unwrap();
        db.execute("INSERT INTO t VALUES (1,16777217.00),(2,0.10),(3,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(a AS FLOAT),CAST(a AS DOUBLE) FROM t ORDER BY id").unwrap()),
            vec![vec![Value::float(16777216.0),Value::float(16777217.0)],
            vec![Value::float(f64::from(0.1f32)),Value::float(0.1)],
            vec![Value::Null,Value::Null]]);
        db.execute("CREATE TABLE out AS SELECT CAST(a AS FLOAT) AS f FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Float][..]));
    }
    #[test]
    fn floating_decimal_rounding_and_try_cast(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, f FLOAT, d DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.25,1.25),(2,-1.25,-1.25),(3,100,100),(4,NULL,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT TRY_CAST(f AS DECIMAL(3,1)),TRY_CAST(d AS DECIMAL(3,1)) FROM t ORDER BY id").unwrap()),
            vec![vec![dec(3,1,"1.3"),dec(3,1,"1.3")],vec![dec(3,1,"-1.3"),dec(3,1,"-1.3")],
            vec![Value::Null,Value::Null],vec![Value::Null,Value::Null]]);
        assert!(db.execute("SELECT CAST(d AS DECIMAL(3,1)) FROM t").is_err());
        assert_eq!(rows(db.execute("SELECT CAST(1.25e0 AS DECIMAL(3,1)) FROM t WHERE id=1").unwrap()),vec![vec![dec(3,1,"1.3")]]);
    }
    #[test]
    fn narrowing_float_overflow_and_special_values(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, d DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,16777217),(2,1e100),(3,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT TRY_CAST(d AS FLOAT) FROM t ORDER BY id").unwrap()),
            vec![vec![Value::float(16777216.0)],vec![Value::Null],vec![Value::Null]]);
        assert!(db.execute("SELECT CAST(d AS FLOAT) FROM t").is_err());
        let t=DecimalType::new(38,5).unwrap();
        assert!(float_to_decimal(f64::NAN,t).is_err());
        assert!(float_to_decimal(f64::INFINITY,t).is_err());
        assert!(float_to_decimal(1e100,t).is_err());
    }
}

#[cfg(test)]
mod text_numeric_cast_tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn text_integer_exact_rounding_and_boundaries(){
        assert_eq!(text_integer(" -2.5 "),Some(wide::Integer::Signed(-3)));
        assert_eq!(text_integer("1.25e2"),Some(wide::Integer::Unsigned(125)));
        assert_eq!(text_integer("0.5"),Some(wide::Integer::Unsigned(1)));
        assert_eq!(text_integer("-0.05"),Some(wide::Integer::Signed(0)));
        assert_eq!(text_integer("340282366920938463463374607431768211455"),Some(wide::Integer::Unsigned(u128::MAX)));
        assert_eq!(text_integer("-170141183460469231731687303715884105728"),Some(wide::Integer::Signed(i128::MIN)));
        assert!(text_integer("340282366920938463463374607431768211456").is_none());
        assert!(text_integer("1e2147483647").is_none());
        assert!(text_integer("1.2.3").is_none());
    }
    #[test]
    fn selected_text_dictionary_values_and_try_cast(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'2.5'),(2,'bad'),(3,'2.5'),(4,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT TRY_CAST(s AS BIGINT) FROM t ORDER BY id").unwrap()),
            vec![vec![Value::Integer(3)],vec![Value::Null],vec![Value::Integer(3)],vec![Value::Null]]);
        assert!(db.execute("SELECT CAST(s AS BIGINT) FROM t").is_err());
        assert_eq!(rows(db.execute("SELECT CAST(s AS DOUBLE) FROM t WHERE id=1").unwrap()),vec![vec![Value::float(2.5)]]);
        assert_eq!(rows(db.execute("SELECT CAST(CAST(s AS BIGINT) AS VARCHAR) FROM t WHERE id=1").unwrap()),vec![vec![Value::Text("3".into())]]);
    }
    #[test]
    fn numeric_string_projection_does_not_change_source_dictionary(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, a DECIMAL(20,2), s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,12.30,'keep'),(2,NULL,'12.30')").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(a AS VARCHAR),s FROM t ORDER BY id").unwrap()),
            vec![vec![Value::Text("12.30".into()),Value::Text("keep".into())],vec![Value::Null,Value::Text("12.30".into())]]);
        db.execute("CREATE TABLE out AS SELECT CAST(a AS VARCHAR) AS s FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Varchar][..]));
    }
}

#[cfg(test)]
mod temporal_binary_tests{
    use super::*;
    #[test]
    fn sql_date_arithmetic_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, a DATE, b DATE, h TIME, d INTEGER)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'2000-02-28','2000-03-01','12:00:00',1),(2,NULL,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a+1,1+a,b-d,b-a,a+h,h+a FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let stamp=crate::temporal::parse_timestamp("2000-02-28 12:00:00").unwrap();
        assert_eq!(rows,vec![vec![Value::Date(11016),Value::Date(11016),Value::Date(11016),Value::Integer(2),Value::Timestamp(stamp),Value::Timestamp(stamp)],vec![Value::Null;6]]);
        db.execute("CREATE TABLE out AS SELECT a+d AS next_day,b-a AS distance,a+h AS moment FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Date,LogicalType::BigInt,LogicalType::Timestamp][..]));
    }
    #[test]
    fn affine_temporal_arithmetic_retains_codec(){
        let l=Column::affine(0,1,128).unwrap();
        let r=Column::constant(Some(2),128);
        let c=temporal_binary_columns(Arithmetic::Add,LogicalType::Date,LogicalType::Integer,&l,&r,128).unwrap();
        assert_eq!(c.affine_parameters(),Some((2,1)));
        let c=temporal_binary_columns(Arithmetic::Subtract,LogicalType::Date,LogicalType::Date,&l,&l,128).unwrap();
        assert_eq!(c.range(),Some((0,0)));
    }
}

#[cfg(test)]
mod calendar_interval_sql_tests{
    use super::*;
    use crate::temporal::{Interval,parse_timestamp};
    #[test]
    fn calendar_interval_columns_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, a DATE, b TIMESTAMP, i INTERVAL)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'2000-01-31','2000-03-31 12:30:00','1 month'),(2,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a+i,i+a,b-i,b+i FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let stamp=|s|Value::Timestamp(parse_timestamp(s).unwrap());
        assert_eq!(rows,vec![vec![stamp("2000-02-29"),stamp("2000-02-29"),stamp("2000-02-29 12:30:00"),stamp("2000-04-30 12:30:00")],vec![Value::Null;4]]);
        db.execute("CREATE TABLE out AS SELECT b-i AS x FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Timestamp][..]));
    }
    #[test]
    fn difference_preserves_signed_components(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(a TIMESTAMP,b TIMESTAMP)").unwrap();
        db.execute("INSERT INTO t VALUES ('1969-12-31 23:59:59.999999','1970-01-02'),(NULL,'1970-01-01')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a-b FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Interval(Interval{months:0,days:-1,micros:-1})],vec![Value::Null]]);
        db.execute("CREATE TABLE out AS SELECT a-b AS i FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Interval][..]));
    }
}

#[cfg(test)]
mod temporal_part_sql_tests{
    use super::*;
    #[test]
    fn literal_and_calendar_functions(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,d DATE,ts TIMESTAMP)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'2000-02-29','2000-02-29 12:34:56.123456'),(2,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT EXTRACT(year FROM d),DATE_PART('microsecond',ts),DATE_TRUNC('month',ts),d+INTERVAL '1 year' FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let stamp=|s|Value::Timestamp(crate::temporal::parse_timestamp(s).unwrap());
        assert_eq!(rows,vec![vec![Value::Integer(2000),Value::Integer(56_123_456),stamp("2000-02-01"),stamp("2001-02-28")],vec![Value::Null;4]]);
        db.execute("CREATE TABLE out AS SELECT DATE '2024-02-29' AS d, TRY_CAST('bad' AS DATE) AS n FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Date,LogicalType::Date][..]));
    }
}

#[cfg(test)]
mod temporal_difference_sql_tests{
    use super::*;
    #[test]
    fn difference_projection_and_iso_functions(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,a DATE,b DATE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'2021-01-01','2021-02-01'),(2,'2024-01-31','2024-02-01'),(3,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT DATE_DIFF('month',a,b),DATE_SUB('month',a,b),EXTRACT(week FROM a),EXTRACT(isoyear FROM a) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(1),Value::Integer(53),Value::Integer(2020)],vec![Value::Integer(1),Value::Integer(0),Value::Integer(5),Value::Integer(2024)],vec![Value::Null;4]]);
        db.execute("CREATE TABLE out AS SELECT DATE_DIFF('day',a,b) AS n FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt][..]));
    }
}

#[cfg(test)]
mod calendar_constructor_sql_tests{
    use super::*;
    #[test]
    fn calendar_functions_projection_and_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,y INTEGER,m INTEGER,d INTEGER,ts TIMESTAMP)").unwrap();
        db.execute("INSERT INTO t VALUES (1,2024,2,29,'1970-01-01 00:00:00.500001'),(2,NULL,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT MAKE_DATE(y,m,d),MAKE_TIME(12,34,56.125),MAKE_TIMESTAMP(y,m,d,0,0,0),LAST_DAY(MAKE_DATE(y,m,1)),EPOCH(ts),EPOCH_MS(ts),EPOCH_US(ts),EPOCH_NS(ts) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let day=crate::temporal::parse_date("2024-02-29").unwrap();
        assert_eq!(rows,vec![vec![Value::Date(day),Value::Time(45_296_125_000),Value::Timestamp(crate::temporal::date_to_timestamp(day).unwrap()),
            Value::Date(day),Value::float(0.500001),Value::Integer(500),Value::Integer(500001),Value::Integer(500001000)],
            vec![Value::Null,Value::Time(45_296_125_000),Value::Null,Value::Null,Value::Null,Value::Null,Value::Null,Value::Null]]);
        db.execute("CREATE TABLE out AS SELECT MAKE_DATE(y,m,d) AS d,EPOCH(ts) AS e FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Date,LogicalType::Double][..]));
    }
}

#[cfg(test)]
mod timestamp_precision_sql_tests{
    use super::*;
    #[test]
    fn timestamp_precisions_cast_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,s TIMESTAMP_S,m TIMESTAMP_MS,n TIMESTAMP_NS)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'1970-01-01 00:00:01','1970-01-01 00:00:00.123','1970-01-01 00:00:00.123456789'),(2,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT s,m,n,CAST(n AS TIMESTAMP),CAST(m AS TIMESTAMP_NS),CAST(n AS VARCHAR) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::TimestampS(1),Value::TimestampMs(123),Value::TimestampNs(123456789),Value::Timestamp(123457),Value::TimestampNs(123000000),Value::Text("1970-01-01 00:00:00.123456789".into())],vec![Value::Null;6]]);
        db.execute("CREATE TABLE out AS SELECT n AS n FROM t WHERE n > '1970-01-01'").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::TimestampNs][..]));
    }
}

#[cfg(test)]
mod timestamptz_sql_tests{
    use super::*;
    #[test]
    fn utc_coordinates_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,a TIMESTAMP WITH TIME ZONE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'1970-01-01 01:00:00+01'),(2,'1969-12-31 19:00:00-05:00'),(3,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a,CAST(a AS TIMESTAMP),CAST(a AS VARCHAR) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let row=vec![Value::TimestampTz(0),Value::Timestamp(0),Value::Text("1970-01-01 00:00:00+00".into())];
        assert_eq!(rows,vec![row.clone(),row,vec![Value::Null;3]]);
        db.execute("CREATE TABLE out AS SELECT a FROM t WHERE a='1970-01-01T00:00:00Z'").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::TimestampTz][..]));
        assert!(db.execute("INSERT INTO t VALUES (4,'1970-01-01 00:00:00 Europe/Berlin')").is_err());
    }
}

#[cfg(test)]
mod timetz_sql_tests{
    use super::*;
    #[test]
    fn time_zone_order_filter_cast_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,a TIME WITH TIME ZONE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'11:00:00-01'),(2,'13:00:00+01'),(3,'12:00:00+00'),(4,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,CAST(a AS VARCHAR) FROM t ORDER BY a").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Text("13:00:00+01".into())],vec![Value::Integer(3),Value::Text("12:00:00+00".into())],vec![Value::Integer(1),Value::Text("11:00:00-01".into())],vec![Value::Integer(4),Value::Null]]);
        db.execute("CREATE TABLE out AS SELECT a FROM t WHERE a='13:00:00+01'").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::TimeTz][..]));
        assert!(db.execute("INSERT INTO t VALUES (5,'12:00:00+16')").is_err());
    }
}

#[cfg(test)]
mod binary_function_sql_tests{
    use super::*;
    #[test]
    fn nested_binary_functions_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,b BLOB)").unwrap();
        db.execute(r"INSERT INTO t VALUES (1,'A\x00\xFF'),(2,NULL),(3,'')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT HEX(b),OCTET_LENGTH(b),HEX(FROM_BASE64(BASE64(b))),HEX(b || UNHEX('AB')),DECODE(ENCODE('ü')) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let text=|s:&str|Value::Text(s.into());
        assert_eq!(rows,vec![vec![text("4100FF"),Value::Integer(3),text("4100FF"),text("4100FFAB"),text("ü")],
            vec![Value::Null,Value::Null,Value::Null,Value::Null,text("ü")],
            vec![text(""),Value::Integer(0),text(""),text("AB"),text("ü")]]);
        db.execute("CREATE TABLE out AS SELECT UNHEX(HEX(b)) AS b FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Blob][..]));
    }
}

#[cfg(test)]
mod list_function_sql_tests{
    use super::*;
    #[test]
    fn list_operations_projection(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[4,NULL,6]),(2,[]),(3,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT length(l),list_extract(l,-1),l[1],list_contains(l,6),list_slice(l,2,3),list_concat(l,[9]),l || [9] FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let l=|v:Vec<Option<i64>>|Value::BigIntList(v.into());
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(6),Value::Integer(4),Value::Boolean(true),l(vec![None,Some(6)]),l(vec![Some(4),None,Some(6),Some(9)]),l(vec![Some(4),None,Some(6),Some(9)])],
            vec![Value::Integer(0),Value::Null,Value::Null,Value::Boolean(false),l(vec![]),l(vec![Some(9)]),l(vec![Some(9)])],
            vec![Value::Null,Value::Null,Value::Null,Value::Null,Value::Null,l(vec![Some(9)]),Value::Null]]);
    }
}

#[cfg(test)]
mod list_aggregate_sql_tests{
    use super::*;
    #[test]
    fn wide_sum_mean_and_list_ordering(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[9223372036854775807,9223372036854775807,NULL]),(2,[]),(3,NULL),(4,[2,1,2,NULL])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_sum(l),list_avg(l),list_min(l),list_max(l),list_sort(l),list_distinct(l),list_reverse(l) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0][0],Value::Integer(2*i128::from(i64::MAX)));
        assert_eq!(rows[1][0],Value::Null);
        assert_eq!(rows[2],vec![Value::Null;7]);
        assert_eq!(rows[3],vec![Value::Integer(5),Value::float(5.0/3.0),Value::Integer(1),Value::Integer(2),
            Value::BigIntList(vec![Some(1),Some(2),Some(2),None].into()),
            Value::BigIntList(vec![Some(1),Some(2)].into()),Value::BigIntList(vec![None,Some(2),Some(1),Some(2)].into())]);
        db.execute("CREATE TABLE out AS SELECT list_sum(l) AS s,list_avg(l) AS a FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::HugeInt,LogicalType::Double][..]));
    }
}

#[cfg(test)]
mod numeric_list_aggregate_sql_tests{
    use super::*;
    #[test]
    fn aggregates_and_output_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,f FLOAT[],d DOUBLE[],c DECIMAL(8,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1.5,NULL,2.5],[1.5,2.5],[1.01,2.02]),(2,[],[],[]),(3,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_sum(f),list_avg(d),list_sum(c),list_avg(c) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let ty=crate::numeric::DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![Value::float(4.0),Value::float(2.0),Value::Decimal(crate::numeric::Decimal::from_scaled(ty,303).unwrap()),Value::float(1.515)]);
        assert_eq!(rows[1],vec![Value::Null;4]);assert_eq!(rows[2],vec![Value::Null;4]);
        db.execute("CREATE TABLE out AS SELECT list_sum(f) AS f,list_sum(c) AS c,list_avg(c) AS a FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Double,LogicalType::Decimal(ty),LogicalType::Double][..]));
    }
}

#[cfg(test)]
mod text_list_extended_sql_tests{
    use super::*;
    #[test]
    fn varchar_list_functions_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l VARCHAR[],a VARCHAR[2])").unwrap();
        db.execute("INSERT INTO t VALUES (1,['z',NULL,'a','z'],['z','a']),(2,[],[NULL,NULL]),(3,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_contains(l,'a'),list_min(l),list_max(a),list_sort(l),list_distinct(l),list_reverse(a) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let list=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|x|x.map(std::sync::Arc::<str>::from)).collect::<Vec<_>>().into());
        assert_eq!(rows[0],vec![Value::Boolean(true),Value::Text("a".into()),Value::Text("z".into()),list(vec![Some("a"),Some("z"),Some("z"),None]),list(vec![Some("a"),Some("z")]),list(vec![Some("a"),Some("z")])]);
        assert_eq!(rows[1],vec![Value::Boolean(false),Value::Null,Value::Null,list(vec![]),list(vec![]),list(vec![None,None])]);
        assert_eq!(rows[2],vec![Value::Null;6]);
        db.execute("CREATE TABLE sorted AS SELECT list_sort(a) AS l FROM t").unwrap();
        assert_eq!(db.column_types("sorted"),Some(&[LogicalType::TextList][..]));
    }
}

#[cfg(test)]
mod typed_sequence_edit_sql_tests{
    use super::*;
    #[test]
    fn typed_concat_slice_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l VARCHAR[],a VARCHAR[2],b BOOLEAN[],d DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,['a',NULL],['b','c'],[true,NULL],[1.01,2.02]),(2,NULL,['b','c'],NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_concat(l,a),l || a,list_slice(a,-1,-1),list_concat(b,[false]),list_slice(d,2,2) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let list=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|v|v.map(std::sync::Arc::<str>::from)).collect::<Vec<_>>().into());
        let d=crate::numeric::DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![list(vec![Some("a"),None,Some("b"),Some("c")]),list(vec![Some("a"),None,Some("b"),Some("c")]),list(vec![Some("c")]),Value::BoolList(vec![Some(true),None,Some(false)].into()),Value::DecimalList(vec![Some(Decimal::from_scaled(d,202).unwrap())].into())]);
        assert_eq!(rows[1],vec![list(vec![Some("b"),Some("c")]),Value::Null,list(vec![Some("c")]),Value::BoolList(vec![Some(false)].into()),Value::Null]);
        db.execute("CREATE TABLE out AS SELECT list_concat(l,a) AS l,list_slice(d,1,1) AS d FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::TextList,LogicalType::DecimalList(d)][..]));
    }
}

#[cfg(test)]
mod typed_sequence_push_sql_tests{
    use super::*;
    #[test]
    fn append_prepend_and_alias_order(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l VARCHAR[],b BOOLEAN[2],f FLOAT[],d DECIMAL(38,2)[],v DECIMAL(38,2))").unwrap();
        db.execute("INSERT INTO t VALUES (1,['a',NULL],[true,false],[1.25],[1.01],999999999999999999999999999999999999.99),(2,NULL,NULL,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_append(l,'z'),list_prepend('z',l),array_push_front(l,'z'),list_append(b,NULL),list_append(f,2.5),list_append(d,v) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let text=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|x|x.map(std::sync::Arc::<str>::from)).collect::<Vec<_>>().into());
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![
            text(vec![Some("a"),None,Some("z")]),text(vec![Some("z"),Some("a"),None]),text(vec![Some("z"),Some("a"),None]),
            Value::BoolList(vec![Some(true),Some(false),None].into()),
            Value::FloatList(vec![Some(numeric::double_key(1.25)),Some(numeric::double_key(2.5))].into()),
            Value::DecimalList(vec![Some(Decimal::from_scaled(d,101).unwrap()),Some(Decimal::from_scaled(d,10i128.pow(38)-1).unwrap())].into()),
        ]);
        assert_eq!(rows[1],vec![text(vec![Some("z")]),text(vec![Some("z")]),text(vec![Some("z")]),Value::BoolList(vec![None].into()),Value::FloatList(vec![Some(numeric::double_key(2.5))].into()),Value::DecimalList(vec![None].into())]);
        db.execute("CREATE TABLE out AS SELECT list_append(b,true) AS b,list_append(d,v) AS d FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BoolList,LogicalType::DecimalList(d)][..]));
    }
}

#[cfg(test)]
mod typed_sequence_set_sql_tests{
    use super::*;
    #[test]
    fn positions_sets_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l VARCHAR[],r VARCHAR[3],a BIGINT[],b BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,['b',NULL,'a','b'],['a','b',NULL],[2,1,2,NULL],[1,2,NULL]),(2,NULL,['a','b',NULL],[],[NULL]),(3,[],[NULL,NULL,NULL],NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_position(l,'b'),list_position(l,NULL),list_has_all(l,r),list_has_any(l,r),list_intersect(l,r),list_intersect(a,b),list_has_all(a,b) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let text=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|x|x.map(std::sync::Arc::<str>::from)).collect::<Vec<_>>().into());
        assert_eq!(rows[0],vec![Value::Integer(1),Value::Integer(2),Value::Boolean(true),Value::Boolean(true),text(vec![Some("b"),Some("a")]),Value::BigIntList(vec![Some(2),Some(1)].into()),Value::Boolean(true)]);
        assert_eq!(rows[1],vec![Value::Null,Value::Null,Value::Null,Value::Null,Value::Null,Value::BigIntList(vec![].into()),Value::Boolean(true)]);
        assert_eq!(rows[2],vec![Value::Null,Value::Null,Value::Boolean(true),Value::Boolean(false),text(vec![]),Value::Null,Value::Null]);
        db.execute("CREATE TABLE out AS SELECT list_intersect(l,r) AS l FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::TextList][..]));
    }
}

#[cfg(test)]
mod vector_fold_sql_tests{
    use super::*;
    #[test]
    fn vector_projection_types_and_failures(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,a FLOAT[2],b FLOAT[2],x DOUBLE[],y DOUBLE[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[3,4],[0,4],[3,4],[0,4]),(2,NULL,[0,4],NULL,[0,4])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT array_inner_product(a,b),array_distance(a,b),list_dot_product(x,y),list_negative_inner_product(x,y),list_distance(x,y),list_cosine_similarity(x,y),list_cosine_distance(x,y) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(&rows[0][..5],&[Value::float(16.0),Value::float(3.0),Value::float(16.0),Value::float(-16.0),Value::float(3.0)]);
        assert!((rows[0][5].as_float().unwrap()-0.8).abs()<1e-12);
        assert!((rows[0][6].as_float().unwrap()-0.2).abs()<1e-12);
        assert_eq!(rows[1],vec![Value::Null;7]);
        db.execute("CREATE TABLE out AS SELECT array_distance(a,b) AS f,list_distance(x,y) AS d FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Float,LogicalType::Double][..]));
        assert!(db.execute("SELECT list_distance(x,[1]) FROM t").is_err());
        assert!(db.execute("SELECT list_distance(x,[NULL,1]) FROM t").is_err());
    }
}

#[cfg(test)]
mod vector_cross_sql_tests{
    use super::*;
    #[test]
    fn cross_product_fixed_result_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,a FLOAT[3],b FLOAT[3],x DOUBLE[3],y DOUBLE[3])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1,2,3],[4,5,6],[1,2,3],[4,5,6]),(2,NULL,[4,5,6],NULL,[4,5,6])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT array_cross_product(a,b),array_cross_product(x,y),array_cross_product(a,y) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let expected=Value::FloatList([-3.0,6.0,-3.0].iter().map(|&x|Some(numeric::double_key(x))).collect::<Vec<_>>().into());
        assert_eq!(rows[0],vec![expected;3]);
        assert_eq!(rows[1],vec![Value::Null;3]);
        db.execute("CREATE TABLE out AS SELECT array_cross_product(a,b) AS f,array_cross_product(x,y) AS d FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::FloatArray(3),LogicalType::DoubleArray(3)][..]));
        assert!(db.execute("SELECT array_cross_product(x,[1,2]) FROM t").is_err());
        assert!(db.execute("SELECT array_cross_product(x,[1,NULL,3]) FROM t").is_err());
    }
}

#[cfg(test)]
mod sequence_gather_sql_tests{
    use super::*;
    #[test]
    fn resize_and_select_projection(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l VARCHAR[2],s BIGINT,idx BIGINT[],d DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,['a',NULL],4,[2,1,0,-1,1],[1.01]),(2,['b','c'],NULL,[],[2.02]),(3,NULL,4,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_resize(l,s,'x'),list_select(l,idx),list_resize(d,2),list_resize(l,1) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let text=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|x|x.map(std::sync::Arc::<str>::from)).collect::<Vec<_>>().into());
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![text(vec![Some("a"),None,Some("x"),Some("x")]),text(vec![None,Some("a"),None,None,Some("a")]),Value::DecimalList(vec![Some(Decimal::from_scaled(d,101).unwrap()),None].into()),text(vec![Some("a")])]);
        assert_eq!(rows[1],vec![text(vec![]),text(vec![]),Value::DecimalList(vec![Some(Decimal::from_scaled(d,202).unwrap()),None].into()),text(vec![Some("b")])]);
        assert_eq!(rows[2],vec![Value::Null;4]);
        assert!(db.execute("SELECT list_select(l,[NULL]) FROM t").is_err());
        assert!(db.execute("SELECT list_resize(l,-1) FROM t").is_err());
        db.execute("CREATE TABLE out AS SELECT list_resize(l,3) AS l,list_select(d,[1]) AS d FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::TextList,LogicalType::DecimalList(d)][..]));
    }
}

#[cfg(test)]
mod sequence_mask_sql_tests{
    use super::*;
    #[test]
    fn where_masks_projection_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l VARCHAR[3],m BOOLEAN[],d DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,['a','b',NULL],[true,false,true,true],[1.01,2.02]),(2,['a','b','c'],[],[]),(3,NULL,[true],NULL),(4,['a','b','c'],NULL,[1.01])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_where(l,m),list_where(d,m),list_where(l,[]) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let text=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|x|x.map(std::sync::Arc::<str>::from)).collect::<Vec<_>>().into());
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![text(vec![Some("a"),None,None]),Value::DecimalList(vec![Some(Decimal::from_scaled(d,101).unwrap()),None,None].into()),text(vec![])]);
        assert_eq!(rows[1],vec![text(vec![]),Value::DecimalList(vec![].into()),text(vec![])]);
        assert_eq!(rows[2],vec![Value::Null;3]);
        assert_eq!(rows[3],vec![Value::Null,Value::Null,text(vec![])]);
        assert!(db.execute("SELECT list_where(l,[NULL]) FROM t").is_err());
        assert!(db.execute("SELECT list_where(l,[1]) FROM t").is_err());
        db.execute("CREATE TABLE out AS SELECT list_where(l,m) AS l,list_where(d,m) AS d FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::TextList,LogicalType::DecimalList(d)][..]));
    }
}

#[cfg(test)]
mod lambda_transform_sql_tests{
    use super::*;
    #[test]
    fn scoped_lambda_transform_and_index(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],b BOOLEAN[],s VARCHAR[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1,NULL,3],[true,false,NULL],['a',NULL]),(2,[],[],[]),(3,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_transform(l,lambda x: x*x),list_transform(l,lambda x,i: x+i),list_apply(b,lambda x: NOT x),list_transform(s,lambda x: x) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let ints=|v:Vec<Option<i64>>|Value::BigIntList(v.into());
        let texts=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|x|x.map(std::sync::Arc::<str>::from)).collect::<Vec<_>>().into());
        assert_eq!(rows[0],vec![ints(vec![Some(1),None,Some(9)]),ints(vec![Some(2),None,Some(6)]),Value::BoolList(vec![Some(false),Some(true),None].into()),texts(vec![Some("a"),None])]);
        assert_eq!(rows[1],vec![ints(vec![]),ints(vec![]),Value::BoolList(vec![].into()),texts(vec![])]);
        assert_eq!(rows[2],vec![Value::Null;4]);
        assert!(db.execute("SELECT list_transform(l,lambda x: id) FROM t").is_err());
        assert!(db.execute("SELECT list_transform(l,lambda x,x: x) FROM t").is_err());
        db.execute("CREATE TABLE out AS SELECT list_transform(l,lambda x: x+1) AS l FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigIntList][..]));
    }
    #[test]
    fn floating_and_decimal_lambda_identity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(f FLOAT[],d DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES ([1.25,NULL],[999999999999999999999999999999999999.99,NULL])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT f,d,list_transform(f,lambda x: x),list_transform(d,lambda x: x) FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows[0][0],rows[0][2]);assert_eq!(rows[0][1],rows[0][3]);
    }
}

#[cfg(test)]
mod lambda_filter_sql_tests{
    use super::*;
    #[test]
    fn predicate_comparison_and_exact_filter(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],s VARCHAR[],d DECIMAL(38,2)[],f DOUBLE[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1,NULL,3,4],['a',NULL,'z'],[1.01,999999999999999999999999999999999999.99],[1.5,NULL,3.5]),(2,[],[],[],[]),(3,NULL,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_filter(l,lambda x: x>2 AND x<4),list_filter(l,lambda x,i: i=2 OR x=4),list_filter(s,lambda x: x IS NULL OR x='z'),list_filter(d,lambda x: x>1.01),list_filter(f,lambda x: x>=2.0) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let ints=|v:Vec<Option<i64>>|Value::BigIntList(v.into());
        let texts=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|x|x.map(std::sync::Arc::<str>::from)).collect::<Vec<_>>().into());
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![ints(vec![Some(3)]),ints(vec![None,Some(4)]),texts(vec![None,Some("z")]),Value::DecimalList(vec![Some(Decimal::from_scaled(d,10i128.pow(38)-1).unwrap())].into()),Value::FloatList(vec![Some(numeric::double_key(3.5))].into())]);
        assert_eq!(rows[1],vec![ints(vec![]),ints(vec![]),texts(vec![]),Value::DecimalList(vec![].into()),Value::FloatList(vec![].into())]);
        assert_eq!(rows[2],vec![Value::Null;5]);
        db.execute("CREATE TABLE out AS SELECT list_filter(l,lambda x: x IS NOT NULL) AS l FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigIntList][..]));
        assert!(db.execute("SELECT list_filter(l,lambda x: x) FROM t").is_err());
    }
}

#[cfg(test)]
mod lambda_reduce_sql_tests{
    use super::*;
    #[test]
    fn ordered_reduce_seed_index_and_empty(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],seed BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,[2,3,4],10),(2,[7],20),(3,NULL,30)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_reduce(l,lambda a,x: a-x),list_reduce(l,lambda a,x: a+x,seed),list_reduce(l,lambda a,x,i: a+x*i,seed) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(-5),Value::Integer(19),Value::Integer(30)]);
        assert_eq!(rows[1],vec![Value::Integer(7),Value::Integer(27),Value::Integer(27)]);
        assert_eq!(rows[2],vec![Value::Null;3]);
        db.execute("INSERT INTO t VALUES (4,[],40)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_reduce(l,lambda a,x: a+x,seed) FROM t WHERE id=4").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(40)]);
        assert!(db.execute("SELECT list_reduce(l,lambda a,x: a+x) FROM t").is_err());
    }
    #[test]
    fn reduce_typed_identity_and_null(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(b BOOLEAN[],s VARCHAR[],f DOUBLE[],d DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES ([true,NULL,false],['a','b'],[1.25,2.5],[1.01,2.02])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_reduce(b,lambda a,x: a OR x),list_reduce(s,lambda a,x: x),list_reduce(f,lambda a,x: a+x),list_reduce(d,lambda a,x: x) FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Boolean(true),Value::Text("b".into()),Value::float(3.75),Value::Decimal(Decimal::from_scaled(DecimalType::new(38,2).unwrap(),202).unwrap())]);
    }
}

#[cfg(test)]
mod integer_range_sql_tests{
    use super::*;
    #[test]
    fn scalar_range_series_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,a BIGINT,b BIGINT,s BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,5,2),(2,5,1,-2),(3,NULL,5,1),(4,1,5,0)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT range(a,b,s),generate_series(a,b,s),range(b),generate_series(a,b) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let list=|v:Vec<i64>|Value::BigIntList(v.into_iter().map(Some).collect::<Vec<_>>().into());
        assert_eq!(rows[0],vec![list(vec![1,3]),list(vec![1,3,5]),list(vec![0,1,2,3,4]),list(vec![1,2,3,4,5])]);
        assert_eq!(rows[1],vec![list(vec![5,3]),list(vec![5,3,1]),list(vec![0]),list(vec![])]);
        assert_eq!(rows[2],vec![Value::Null,Value::Null,list(vec![0,1,2,3,4]),Value::Null]);
        assert_eq!(rows[3],vec![list(vec![]),list(vec![]),list(vec![0,1,2,3,4]),list(vec![1,2,3,4,5])]);
        db.execute("CREATE TABLE out AS SELECT range(a,b,s) AS l FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigIntList][..]));
        assert!(db.execute("SELECT range(65537) FROM t").is_err());
    }
}

#[cfg(test)]
mod sequence_constructor_sql_tests{
    use super::*;
    #[test]
    fn dynamic_list_and_array_values(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,a BIGINT,b BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,2,3),(2,NULL,4)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_value(a,b,a+b,NULL),array_value(a,b),list_value(),list_pack(NULL,NULL) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let list=|v:Vec<Option<i64>>|Value::BigIntList(v.into());
        assert_eq!(rows[0],vec![list(vec![Some(2),Some(3),Some(5),None]),list(vec![Some(2),Some(3)]),list(vec![]),list(vec![None,None])]);
        assert_eq!(rows[1],vec![list(vec![None,Some(4),None,None]),list(vec![None,Some(4)]),list(vec![]),list(vec![None,None])]);
        db.execute("CREATE TABLE out AS SELECT array_value(a,b) AS a,list_value(a,b) AS l FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigIntArray(2),LogicalType::BigIntList][..]));
        assert!(db.execute("SELECT array_value() FROM t").is_err());
    }
    #[test]
    fn exact_decimal_and_text_constructor_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(a DECIMAL(20,2),b DECIMAL(20,4),s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1.01,2.0202,'ü')").unwrap();
        db.execute("CREATE TABLE out AS SELECT array_value(a,b,NULL) AS d,list_value(s,'x',NULL) AS s FROM t").unwrap();
        let d=DecimalType::new(22,4).unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::DecimalArray(d,3),LogicalType::TextList][..]));
        let ResultSet::Rows{rows,..}=db.execute("SELECT d,s FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows[0][0],Value::DecimalList(vec![Some(Decimal::from_scaled(d,10100).unwrap()),Some(Decimal::from_scaled(d,20202).unwrap()),None].into()));
        assert_eq!(rows[0][1],Value::TextList(vec![Some("ü".into()),Some("x".into()),None].into()));
    }
}

#[cfg(test)]
mod sequence_order_sql_tests{
    use super::*;
    #[test]
    fn grade_sort_options_and_persistent_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],s VARCHAR[3])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[2,NULL,1,2],['z',NULL,'a']),(2,[],NULL),(3,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_sort(l),list_sort(l,'DESC','NULLS FIRST'),list_reverse_sort(l),list_grade_up(l,'ASC','NULLS FIRST'),list_sort(s,'DESC','NULLS LAST') FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let list=|v:Vec<Option<i64>>|Value::BigIntList(v.into());
        assert_eq!(rows[0],vec![list(vec![Some(1),Some(2),Some(2),None]),list(vec![None,Some(2),Some(2),Some(1)]),list(vec![Some(2),Some(2),Some(1),None]),list(vec![Some(2),Some(3),Some(1),Some(4)]),Value::TextList(vec![Some("z".into()),Some("a".into()),None].into())]);
        assert_eq!(rows[1],vec![list(vec![]),list(vec![]),list(vec![]),list(vec![]),Value::Null]);
        assert_eq!(rows[2],vec![Value::Null;5]);
        db.execute("CREATE TABLE out AS SELECT list_grade_up(s) AS g,list_reverse_sort(s,'NULLS FIRST') AS s FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigIntList,LogicalType::TextList][..]));
        assert!(db.execute("SELECT list_sort(l,'invalid') FROM t").is_err());
        assert!(db.execute("SELECT list_reverse_sort(l,'DESC') FROM t").is_err());
    }
}

#[cfg(test)]
mod stride_aggregate_sql_tests{
    use super::*;
    #[test]
    fn stride_unique_and_named_aggregates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],s BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1,NULL,3,1,3],-2),(2,[],1),(3,NULL,1),(4,[1],NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_slice(l,-1,1,s),list_unique(l),list_count(l),list_aggregate(l,'sum'),list_aggregate(l,'min'),list_aggregate(l,'max'),list_aggregate(l,'avg'),list_aggregate(l,'count') FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let list=|v:Vec<Option<i64>>|Value::BigIntList(v.into());
        assert_eq!(rows[0],vec![list(vec![Some(3),Some(3),Some(1)]),Value::Integer(2),Value::Integer(4),Value::Integer(8),Value::Integer(1),Value::Integer(3),Value::float(2.0),Value::Integer(4)]);
        assert_eq!(rows[1],vec![list(vec![]),Value::Integer(0),Value::Integer(0),Value::Null,Value::Null,Value::Null,Value::Null,Value::Integer(0)]);
        assert_eq!(rows[2],vec![Value::Null;8]);
        assert_eq!(rows[3][0],Value::Null);
        db.execute("CREATE TABLE out AS SELECT list_unique(l) AS u,list_count(l) AS c FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::UBigInt,LogicalType::BigInt][..]));
        assert!(db.execute("SELECT list_slice(l,1,2,0) FROM t").is_err());
        assert!(db.execute("SELECT list_aggregate(l,'unsupported') FROM t").is_err());
    }
}

#[cfg(test)]
mod sequence_statistics_sql_tests{
    use super::*;
    #[test]
    fn numeric_statistics_and_result_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],f FLOAT[],d DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1,2,NULL,3,4],[1.25,2.25],[1.01,2.03]),(2,[],[],[]),(3,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_product(l),list_median(l),list_var_pop(l),list_stddev_pop(l),list_aggregate(l,'variance'),list_median(f),list_median(d) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(&rows[0][..3],&[Value::float(24.0),Value::float(2.5),Value::float(1.25)]);
        assert!((rows[0][3].as_float().unwrap()-1.25f64.sqrt()).abs()<1e-12);
        assert!((rows[0][4].as_float().unwrap()-5.0/3.0).abs()<1e-12);
        assert_eq!(rows[0][5],Value::float(1.75));
        assert_eq!(rows[0][6],Value::Decimal(Decimal::from_scaled(d,152).unwrap()));
        assert_eq!(rows[1],vec![Value::Null;7]);assert_eq!(rows[2],vec![Value::Null;7]);
        db.execute("CREATE TABLE out AS SELECT list_median(f) AS f,list_median(d) AS d,list_var_samp(l) AS v FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Float,LogicalType::Decimal(d),LogicalType::Double][..]));
    }
}

#[cfg(test)]
mod frequency_aggregate_sql_tests{
    use super::*;
    #[test]
    fn mode_entropy_and_materialized_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],s VARCHAR[5],d DECIMAL(38,2)[],b BOOLEAN[],f FLOAT[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[9,1,NULL,1,9],['ü','a',NULL,'a','ü'],[1.01,2.02,2.02],[true,false,true],[1.25,2.5,2.5]),(2,[],NULL,[],[],[]),(3,[NULL],NULL,[NULL],[NULL],[NULL]),(4,NULL,NULL,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_mode(l),list_entropy(l),list_mode(s),list_mode(d),list_mode(b),list_mode(f),list_aggregate(l,'entropy'),list_aggregate(l,'mode') FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![Value::Integer(9),Value::float(1.0),Value::Text("ü".into()),Value::Decimal(Decimal::from_scaled(d,202).unwrap()),Value::Boolean(true),Value::float(2.5),Value::float(1.0),Value::Integer(9)]);
        let empty=vec![Value::Null,Value::float(0.0),Value::Null,Value::Null,Value::Null,Value::Null,Value::float(0.0),Value::Null];
        assert_eq!(rows[1],empty);assert_eq!(rows[2],empty);
        assert_eq!(rows[3],vec![Value::Null;8]);
        db.execute("CREATE TABLE out AS SELECT list_mode(s) AS s,list_mode(d) AS d,list_mode(f) AS f,list_entropy(b) AS h FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Varchar,LogicalType::Decimal(d),LogicalType::Float,LogicalType::Double][..]));
    }
}

#[cfg(test)]
mod higher_statistic_sql_tests{
    use super::*;
    #[test]
    fn higher_statistics_and_mad_projection(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],f FLOAT[],d DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1,2,NULL,3,4],[1,2,3,4],[1.00,2.00,3.00,4.00]),(2,[1,1,1,1],[],[]),(3,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_skewness(l),list_kurtosis(l),list_kurtosis_pop(l),list_mad(l),list_mad(f),list_aggregate(d,'mad') FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let d=DecimalType::new(38,2).unwrap();
        assert!(rows[0][0].as_float().unwrap().abs()<1e-12);
        assert!((rows[0][1].as_float().unwrap()+1.2).abs()<1e-12);
        assert!((rows[0][2].as_float().unwrap()+1.36).abs()<1e-12);
        assert_eq!(rows[0][3],Value::float(1.0));assert_eq!(rows[0][4],Value::float(1.0));
        assert_eq!(rows[0][5],Value::Decimal(Decimal::from_scaled(d,100).unwrap()));
        assert_eq!(rows[1],vec![Value::Null,Value::Null,Value::Null,Value::float(0.0),Value::Null,Value::Null]);
        assert_eq!(rows[2],vec![Value::Null;6]);
        db.execute("CREATE TABLE out AS SELECT list_mad(f) AS f,list_mad(d) AS d,list_kurtosis(l) AS k FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Float,LogicalType::Decimal(d),LogicalType::Double][..]));
    }
}

#[cfg(test)]
mod quantile_aggregate_sql_tests{
    use super::*;
    #[test]
    fn named_quantile_scalar_parameters(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],s VARCHAR[],d DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[10,20,NULL,30,40],['z','a','b'],[1.00,2.00]),(2,[],[],[]),(3,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_aggregate(l,'quantile_cont',0.25),list_aggregate(l,'quantile_disc',0.5),list_aggregate(l,'quantile_disc',-0.25),list_aggregate(s,'quantile_disc',0.5),list_aggregate(d,'quantile_cont',0.25) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![Value::float(17.5),Value::Integer(20),Value::Integer(40),Value::Text("b".into()),Value::Decimal(Decimal::from_scaled(d,125).unwrap())]);
        assert_eq!(rows[1],vec![Value::Null;5]);assert_eq!(rows[2],vec![Value::Null;5]);
        db.execute("CREATE TABLE out AS SELECT list_aggregate(l,'quantile_disc',0.5) AS i,list_aggregate(s,'quantile_disc',0.5) AS s,list_aggregate(d,'quantile_cont',0.5) AS d FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::Varchar,LogicalType::Decimal(d)][..]));
        assert!(db.execute("SELECT list_aggregate(l,'quantile_cont',1.1) FROM t").is_err());
        assert!(db.execute("SELECT list_aggregate(l,'quantile_disc',NULL) FROM t").is_err());
    }
}

#[cfg(test)]
mod sequence_bit_fold_sql_tests{
    use super::*;
    #[test]
    fn bit_and_boolean_aggregates_and_result_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],b BOOLEAN[],a BIGINT[3],m BOOLEAN[2])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[3,3,9,NULL],[true,NULL,false],[3,3,9],[true,NULL]),(2,[],[],NULL,NULL),(3,[NULL],[NULL],NULL,NULL),(4,NULL,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_bit_and(l),list_bit_or(l),list_bit_xor(l),list_bool_and(b),list_bool_or(b),list_aggregate(a,'bit_xor'),list_aggregate(m,'bool_and') FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(1),Value::Integer(11),Value::Integer(9),Value::Boolean(false),Value::Boolean(true),Value::Integer(9),Value::Boolean(true)]);
        for row in &rows[1..]{assert_eq!(*row,vec![Value::Null;7]);}
        db.execute("CREATE TABLE out AS SELECT list_bit_and(a) AS x,list_bool_or(m) AS b FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::Boolean][..]));
        assert!(db.execute("SELECT list_bit_and(b) FROM t").is_err());
        assert!(db.execute("SELECT list_bool_and(l) FROM t").is_err());
    }
}

#[cfg(test)]
mod multi_quantile_sql_tests{
    use super::*;
    #[test]
    fn multi_quantile_projection_and_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],s VARCHAR[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[40,10,NULL,30,20],['z','a','b']),(2,[],[]),(3,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_aggregate(l,'quantile_disc',[0.75,0.0,0.25]),list_aggregate(l,'quantile_cont',[0.25,0.75]),list_aggregate(s,'quantile',[1,0]),list_aggregate(l,'quantile_disc',[-0.25,0.0]) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::BigIntList(vec![Some(30),Some(10),Some(10)].into()),Value::FloatList(vec![Some(numeric::double_key(17.5)),Some(numeric::double_key(32.5))].into()),Value::TextList(vec![Some("z".into()),Some("a".into())].into()),Value::BigIntList(vec![Some(40),Some(40)].into())]);
        assert_eq!(rows[1],vec![Value::Null;4]);assert_eq!(rows[2],vec![Value::Null;4]);
        db.execute("CREATE TABLE out AS SELECT list_aggregate(l,'quantile_cont',[0.25,0.75]) AS q,list_aggregate(s,'quantile_disc',[1,0]) AS s FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::DoubleList,LogicalType::TextList][..]));
        assert!(db.execute("SELECT list_aggregate(l,'quantile_disc',[-0.5,0.5]) FROM t").is_err());
        assert!(db.execute("SELECT list_aggregate(l,'quantile_disc',[NULL]) FROM t").is_err());
    }
}

#[cfg(test)]
mod endpoint_sem_string_sql_tests{
    use super::*;
    #[test]
    fn positional_sem_and_string_aggregate_projection(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],s VARCHAR[],d DECIMAL(38,2)[2])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[NULL,1,2],['',NULL,'ü'],[1.01,2.02]),(2,[1,NULL],[],NULL),(3,[],[NULL],NULL),(4,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_first(l),list_last(l),list_string_agg(s),list_aggregate(s,'string_agg','|'),list_string_agg(l),list_aggregate(d,'last'),list_string_agg(d) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![Value::Null,Value::Integer(2),Value::Text(",ü".into()),Value::Text("|ü".into()),Value::Text("1,2".into()),Value::Decimal(Decimal::from_scaled(d,202).unwrap()),Value::Text("1.01,2.02".into())]);
        assert_eq!(rows[1],vec![Value::Integer(1),Value::Null,Value::Null,Value::Null,Value::Text("1".into()),Value::Null,Value::Null]);
        assert_eq!(rows[2],vec![Value::Null;7]);assert_eq!(rows[3],vec![Value::Null;7]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_sem(l),list_aggregate(l,'sem'),list_string_agg(l,NULL),list_aggregate(s,'group_concat','') FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert!((rows[0][0].as_float().unwrap()-0.5/2.0f64.sqrt()).abs()<1e-14);
        assert_eq!(rows[0][0],rows[0][1]);assert_eq!(rows[0][2],Value::Null);assert_eq!(rows[0][3],Value::Text("ü".into()));
        assert_eq!(rows[1][0],Value::float(0.0));assert_eq!(rows[2][0],Value::Null);assert_eq!(rows[3][0],Value::Null);
        db.execute("CREATE TABLE out AS SELECT list_last(d) AS d,list_sem(l) AS e,list_string_agg(s) AS s FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Decimal(d),LogicalType::Double,LogicalType::Varchar][..]));
    }
}

#[cfg(test)]
mod compensated_any_value_sql_tests{
    use super::*;
    #[test]
    fn compensated_aggregates_and_any_value_projection(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l DOUBLE[],s VARCHAR[3],d DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[10000000000000000,1,NULL,-10000000000000000],[NULL,'','x'],[NULL,1.23]),(2,[],NULL,[]),(3,[NULL],[NULL,NULL,NULL],[NULL]),(4,NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_fsum(l),list_favg(l),list_aggregate(l,'fsum'),list_any_value(s),list_first(s),list_aggregate(d,'any_value') FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![Value::float(1.0),Value::float(1.0/3.0),Value::float(1.0),Value::Text("".into()),Value::Null,Value::Decimal(Decimal::from_scaled(d,123).unwrap())]);
        for row in &rows[1..]{assert_eq!(*row,vec![Value::Null;6]);}
        db.execute("CREATE TABLE out AS SELECT list_fsum(l) AS f,list_favg(l) AS a,list_any_value(d) AS d FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Double,LogicalType::Double,LogicalType::Decimal(d)][..]));
    }
}

#[cfg(test)]
mod approximate_cardinality_sql_tests{
    use super::*;
    #[test]
    fn cardinality_projection_and_result_type(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],s VARCHAR[3])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[NULL,9,9],['ü',NULL,'ü']),(2,[],NULL),(3,[NULL],[NULL,NULL,NULL]),(4,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_approx_count_distinct(l),list_aggregate(l,'approx_count_distinct'),list_approx_count_distinct(s) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(1);3]);
        assert_eq!(rows[1],vec![Value::Integer(0),Value::Integer(0),Value::Null]);
        assert_eq!(rows[2],vec![Value::Integer(0);3]);
        assert_eq!(rows[3],vec![Value::Null;3]);
        db.execute("CREATE TABLE out AS SELECT list_approx_count_distinct(s) AS c FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt][..]));
    }
}


#[cfg(test)]
mod bitstring_scalar_sql_tests{
    use super::*;
    #[test]
    fn projection_operators_and_index_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(b BIT,c BIT,i INTEGER)").unwrap();
        db.execute("INSERT INTO t VALUES ('10101','10001',2),(NULL,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT bit_count(b),bit_length(b),length(b),octet_length(b),get_bit(b,i),bit_position(CAST('01' AS BIT),b),CAST(set_bit(b,i,0) AS VARCHAR),CAST(b & c AS VARCHAR),CAST(b | c AS VARCHAR),CAST(xor(b,c) AS VARCHAR),CAST(~b AS VARCHAR),CAST(b << 2 AS VARCHAR),CAST(b >> 2 AS VARCHAR),CAST(bitstring(b,7) AS VARCHAR) FROM t").unwrap()else{panic!("rows")};
        let t=|s:&str|Value::Text(s.into());
        assert_eq!(rows[0],vec![Value::Integer(3),Value::Integer(5),Value::Integer(5),Value::Integer(1),Value::Integer(1),Value::Integer(2),t("10001"),t("10001"),t("10101"),t("00100"),t("01010"),t("10100"),t("00101"),t("0010101")]);
        assert_eq!(rows[1],vec![Value::Null;14]);
        assert!(db.execute("SELECT get_bit(b,5) FROM t").is_err());
        assert!(db.execute("SELECT set_bit(b,0,2) FROM t").is_err());
        assert!(db.execute("SELECT b & CAST('1' AS BIT) FROM t").is_err());
        db.execute("CREATE TABLE out AS SELECT set_bit(b,0,0) AS b,get_bit(b,0) AS i FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BitString,LogicalType::Integer][..]));
    }
}


fn intern_map_result(bytes:Option<Vec<u8>>,work:&mut usize,dictionary:&mut Dictionary)->Result<Option<i64>,QueryError>{
    if let Some(bytes)=bytes{
        charge(work,bytes.len(),1)?;
        Ok(Some(dictionary.intern_blob(&bytes).map_err(|_|QueryError::JoinOutputLimit)?))
    }else{Ok(None)}
}
fn bind_map_child(e:&Scalar,target:LogicalType,types:&[LogicalType],resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    if matches!(e,Scalar::Literal(None)){
        return Ok(Bound{ty:target,kind:Kind::Constant(vec![None;wide::width(&[target])])});
    }
    let b=bind(e,types,resolve)?;
    if b.ty==target{return Ok(b);}
    if (integer_type(b.ty)&&integer_type(target))||(literal_text(e).is_some()&&(integer_type(target)||target.is_decimal()||target.is_float())){
        let b=bind(&Scalar::Cast(Box::new(e.clone()),target,false),types,resolve)?;
        if b.ty==target{return Ok(b);}
    }
    Err(error("MAP child type mismatch; use explicit CAST"))
}
fn map_scalar_from_coordinates(t:LogicalType,lanes:&[Column],i:usize,dictionary:&Dictionary)->Result<crate::nested::NestedValue,QueryError>{
    use crate::nested::NestedValue as V;
    let Some(h)=lanes.first().ok_or(QueryError::InvalidBindings)?.get(i)else{return Ok(V::Null);};
    Ok(match t{
        LogicalType::BigInt|LogicalType::UBigInt=>V::Integer(t.decode(h)),
        LogicalType::Boolean=>match h{0=>V::Boolean(false),1=>V::Boolean(true),_=>return Err(QueryError::InvalidBindings)},
        LogicalType::Varchar=>V::Text(dictionary.get(h).ok_or(QueryError::InvalidBindings)?.to_string()),
        LogicalType::Float|LogicalType::Double=>V::FloatKey(h),
        LogicalType::Decimal(d)=>V::Decimal(numeric::decode_decimal(d,h,lanes.get(1).and_then(|c|c.get(i))).ok_or(QueryError::InvalidBindings)?.coefficient()),
        _=>return Err(QueryError::InvalidBindings),
    })
}
fn map_scalar_to_coordinates(t:LogicalType,v:crate::nested::NestedValue,dictionary:&mut Dictionary)->Result<Vec<Option<i64>>,QueryError>{
    use crate::nested::NestedValue as V;
    Ok(match (t,v){
        (t,V::Null)=>vec![None;wide::width(&[t])],
        (LogicalType::BigInt,V::Integer(v))=>vec![Some(i64::try_from(v).map_err(|_|QueryError::Overflow)?)],
        (LogicalType::UBigInt,V::Integer(v))=>wide::encode_value(t,Some(wide::Integer::Unsigned(u64::try_from(v).map_err(|_|QueryError::Overflow)? as u128))).ok_or(QueryError::Overflow)?,
        (LogicalType::Boolean,V::Boolean(v))=>vec![Some(i64::from(v))],
        (LogicalType::Varchar,V::Text(v))=>vec![Some(dictionary.intern(&v).map_err(|_|QueryError::JoinOutputLimit)?)],
        (LogicalType::Float|LogicalType::Double,V::FloatKey(v))=>vec![Some(v)],
        (LogicalType::Decimal(d),V::Decimal(v))=>{
            if d.physical_lanes()==1{vec![Some(i64::try_from(v).map_err(|_|QueryError::Overflow)?)]}
            else{wide::encode_value(LogicalType::HugeInt,Some(wide::Integer::Signed(v))).ok_or(QueryError::Overflow)?}
        }
        _=>return Err(QueryError::InvalidBindings),
    })
}
#[cfg(test)]
mod map_access_sql_tests{
    use super::*;
    #[test]
    fn map_lookup_null_missing_and_merge(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,k BIGINT[],v VARCHAR[],q BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,[3,1],['a',NULL],1),(2,[3,1],['a',NULL],9),(3,[],[],NULL),(4,NULL,NULL,1)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT map_extract(map(k,v),q),map_extract_value(map(k,v),q),map_contains(map(k,v),q),map_keys(map(k,v)),map_values(map(k,v)),map_values(map_concat(map(k,v),map([3,2],['z','c']),NULL)) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let texts=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|v|v.map(Into::into)).collect::<Vec<_>>().into());
        let keys=|v:Vec<i64>|Value::BigIntList(v.into_iter().map(Some).collect::<Vec<_>>().into());
        assert_eq!(rows[0],vec![texts(vec![None]),Value::Null,Value::Boolean(true),keys(vec![3,1]),texts(vec![Some("a"),None]),texts(vec![Some("z"),None,Some("c")])]);
        assert_eq!(rows[1][0],texts(vec![]));assert_eq!(rows[1][1],Value::Null);assert_eq!(rows[1][2],Value::Boolean(false));
        assert_eq!(rows[2][0],texts(vec![]));assert_eq!(rows[2][1],Value::Null);assert_eq!(rows[2][3],keys(vec![]));
        assert_eq!(&rows[3][..5],&[Value::Null,Value::Null,Value::Null,Value::Null,Value::Null]);
        assert_eq!(rows[3][5],texts(vec![Some("z"),Some("c")]));
        db.execute("CREATE TABLE out AS SELECT map_extract_value(list_histogram(k),3) AS n,map_keys(list_histogram(k)) AS k FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::UBigInt,LogicalType::BigIntList][..]));
        let ResultSet::Rows{rows,..}=db.execute("SELECT n FROM out WHERE n IS NOT NULL").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)],vec![Value::Integer(1)]]);
    }
    #[test]
    fn wide_decimal_map_lookup(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(k DECIMAL(38,2)[],v DECIMAL(38,2)[],q DECIMAL(38,2))").unwrap();
        db.execute("INSERT INTO t VALUES ([0.01,2.00],[999999999999999999999999999999999999.99,NULL],0.01)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT map_extract_value(map(k,v),q),map_contains(map(k,v),q) FROM t").unwrap()else{panic!("rows")};
        let d=DecimalType::new(38,2).unwrap();
        assert_eq!(rows[0],vec![Value::Decimal(Decimal::from_scaled(d,10i128.pow(38)-1).unwrap()),Value::Boolean(true)]);
    }
}


#[cfg(test)]
mod unsigned_list_sql_tests{
    use super::*;
    #[test]
    fn unsigned_projection_histogram_and_persistence_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(u UBIGINT[],a UBIGINT[2],k BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES ([0,18446744073709551615,NULL],[9223372036854775808,0],[1,1,2])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_min(u),list_max(u),list_extract(a,1),map_values(list_histogram(k)),map_extract(list_histogram(k),1),list_sort(u) FROM t").unwrap()else{panic!("rows")};
        let list=|v:Vec<Option<u64>>|Value::UBigIntList(v.into());
        assert_eq!(rows[0],vec![Value::Integer(0),Value::Integer(i128::from(u64::MAX)),Value::Integer(1i128<<63),list(vec![Some(2),Some(1)]),list(vec![Some(2)]),list(vec![Some(0),Some(u64::MAX),None])]);
        db.execute("CREATE TABLE out AS SELECT map_values(list_histogram(k)) AS c,CAST(a AS UBIGINT[]) AS a FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::UBigIntList,LogicalType::UBigIntList][..]));
        assert!(db.execute("INSERT INTO t VALUES ([-1],[0,1],[1])").is_err());
        db.execute("CREATE TABLE bounds AS SELECT list_min(u) AS lo,list_max(u) AS hi,list_extract(a,1) AS first FROM t").unwrap();
        assert_eq!(db.column_types("bounds"),Some(&[LogicalType::UBigInt;3][..]));
    }
}


#[cfg(test)]
mod unsigned_list_persistence_tests{
    use super::*;
    #[test]
    fn snapshot_and_unsigned_sum_roundtrip(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(u UBIGINT[],a UBIGINT[2])").unwrap();
        db.execute("INSERT INTO t VALUES ([18446744073709551615,18446744073709551615],[0,NULL]),([],NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_sum(u) FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(2*i128::from(u64::MAX))],vec![Value::Null]]);
        let path=std::env::temp_dir().join(format!("rustedduck-unsigned-list-{}-{:?}.db",std::process::id(),std::thread::current().id()));
        db.checkpoint(&path).unwrap();
        let mut restored=Database::open(&path,crate::database::Limits::default()).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(restored.column_types("t"),Some(&[LogicalType::UBigIntList,LogicalType::UBigIntArray(2)][..]));
        assert_eq!(restored.execute("SELECT u,a FROM t").unwrap(),db.execute("SELECT u,a FROM t").unwrap());
    }
}


#[cfg(test)]
mod map_entry_sql_tests{
    use super::*;
    #[test]
    fn map_subscripts_and_membership(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,k BIGINT[],v VARCHAR[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1,2],['a',NULL]),(2,[],[]),(3,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT map(k,v)[1],map(k,v)[9],map_contains_entry(map(k,v),2,NULL),map_contains_entry(map(k,v),1,NULL),map_contains_value(map(k,v),'a'),map_contains_value(map(k,v),NULL),map_contains(map(k,v),NULL),k[-1] FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Text("a".into()),Value::Null,Value::Boolean(true),Value::Boolean(false),Value::Boolean(true),Value::Null,Value::Null,Value::Integer(2)]);
        assert_eq!(rows[1],vec![Value::Null,Value::Null,Value::Boolean(false),Value::Boolean(false),Value::Boolean(false),Value::Boolean(false),Value::Boolean(false),Value::Null]);
        assert_eq!(rows[2],vec![Value::Null;8]);
        db.execute("CREATE TABLE out AS SELECT list_histogram(k)[1] AS n FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::UBigInt][..]));
    }
    #[test]
    fn exact_decimal_pair_membership_and_unsigned_histogram(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(k DECIMAL(38,2)[],v DECIMAL(38,2)[])").unwrap();
        db.execute("INSERT INTO t VALUES ([0.01],[999999999999999999999999999999999999.99])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT map_contains_entry(map(k,v),0.01,999999999999999999999999999999999999.99),map_contains_value(map(k,v),999999999999999999999999999999999999.98),map_contains_entry(list_histogram(k),0.01,1) FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Boolean(true),Value::Boolean(false),Value::Boolean(true)]);
    }
}


fn nested_from_coordinates(t:LogicalType,lanes:&[Column],i:usize,dictionary:&Dictionary,work:&mut usize)->Result<crate::nested::NestedValue,QueryError>{
    use crate::nested::NestedValue as V;
    let Some(h)=lanes.first().ok_or(QueryError::InvalidBindings)?.get(i)else{return Ok(V::Null);};
    if t.is_nested()||t.is_map()||t.is_sequence()||t==LogicalType::Blob{
        let b=dictionary.get_blob(h).ok_or(QueryError::InvalidBindings)?;
        charge(work,b.len(),4)?;
        if t==LogicalType::Blob{return Ok(V::Blob(b.to_vec()));}
        if t.is_sequence(){return crate::list::nested_sequence_value(t,b).map_err(|_|QueryError::InvalidBindings);}
        return crate::nested::catalog_schema(t).and_then(|s|s.decode_value(b)).map_err(|_|QueryError::InvalidBindings);
    }
    if t.signed()||t.unsigned(){return Ok(V::Integer(t.decode(h)));}
    if t==LogicalType::Varchar{charge(work,dictionary.get(h).ok_or(QueryError::InvalidBindings)?.len(),1)?;}
    map_scalar_from_coordinates(t,lanes,i,dictionary)
}
fn nested_to_coordinates(t:LogicalType,v:crate::nested::NestedValue,dictionary:&mut Dictionary,work:&mut usize)->Result<Vec<Option<i64>>,QueryError>{
    use crate::nested::NestedValue as V;
    if v==V::Null{return Ok(vec![None;wide::width(&[t])]);}
    if t.is_nested()||t.is_map(){
        let bytes=crate::nested::catalog_schema(t).and_then(|s|s.encode_value(&v)).map_err(|_|QueryError::InvalidBindings)?;
        return Ok(vec![intern_map_result(Some(bytes),work,dictionary)?]);
    }
    if t.is_sequence(){
        let V::Sequence(seq)=v else{return Err(QueryError::InvalidBindings);};
        let child=crate::list::sequence_element(t).ok_or(QueryError::InvalidBindings)?;
        let b=crate::list::map_child_list(child,&seq).map_err(|_|QueryError::InvalidBindings)?;
        if !crate::list::valid_binary_for(t,&b){return Err(QueryError::InvalidBindings);}
        return Ok(vec![intern_map_result(Some(b),work,dictionary)?]);
    }
    if t==LogicalType::Blob{
        let V::Blob(b)=v else{return Err(QueryError::InvalidBindings);};
        return Ok(vec![intern_map_result(Some(b),work,dictionary)?]);
    }
    if t.signed()||t.unsigned(){
        let V::Integer(x)=v else{return Err(QueryError::InvalidBindings);};
        return Ok(vec![t.convert(Some(x)).ok_or(QueryError::Overflow)?]);
    }
    map_scalar_to_coordinates(t,v,dictionary)
}
#[cfg(test)]
mod native_struct_sql_tests{
    use super::*;
    #[test]
    fn struct_pack_extract_and_map_entry_roundtrip(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, name VARCHAR,k BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,'a',[1,1,2]),(2,NULL,[])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT struct_extract(struct_pack(id:=id,name:=name),'ID'),struct_extract(struct_pack(id:=id,name:=name),'name'),map_extract_value(map_from_entries(map_entries(list_histogram(k))),1) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(1),Value::Text("a".into()),Value::Integer(2)]);
        assert_eq!(rows[1],vec![Value::Integer(2),Value::Null,Value::Null]);
        db.execute("CREATE TABLE out AS SELECT struct_pack(id:=id,name:=name) AS s,map_entries(list_histogram(k)) AS e FROM t").unwrap();
        let types=db.column_types("out").unwrap();
        assert!(types.iter().all(|t|t.is_nested()));
        assert!(db.execute("SELECT struct_pack(a:=id,a:=name) FROM t").is_err());
    }
    #[test]
    fn nested_struct_extract_and_declared_schema(){
        let mut db=Database::default();
        db.execute("CREATE TABLE out(s STRUCT(id BIGINT,child STRUCT(name VARCHAR)))").unwrap();
        db.execute("CREATE TABLE t(id BIGINT,n VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (7,'x')").unwrap();
        db.execute("INSERT INTO out SELECT struct_pack(id:=id,child:=struct_pack(name:=n)) FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT struct_extract(struct_extract(s,'child'),'name') FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Text("x".into())]]);
    }
}


#[cfg(test)]
mod native_struct_snapshot_tests{
    use super::*;
    #[test]
    fn struct_and_entries_snapshot_roundtrip(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,k BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1,1,2]),(2,[])").unwrap();
        db.execute("CREATE TABLE out AS SELECT struct_pack(id:=id,entries:=map_entries(list_histogram(k))) AS s FROM t").unwrap();
        let path=std::env::temp_dir().join(format!("rustedduck-struct-{}-{:?}.db",std::process::id(),std::thread::current().id()));
        db.checkpoint(&path).unwrap();
        let mut restored=Database::open(&path,crate::database::Limits::default()).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(restored.column_types("out"),db.column_types("out"));
        let sql="SELECT struct_extract(s,'id'),map_extract_value(map_from_entries(struct_extract(s,'entries')),1) FROM out";
        let ResultSet::Rows{rows:a,..}=db.execute(sql).unwrap()else{panic!("rows")};
        let ResultSet::Rows{rows:b,..}=restored.execute(sql).unwrap()else{panic!("rows")};
        assert_eq!(a,b);
        assert_eq!(b,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(2),Value::Null]]);
    }
}


#[cfg(test)]
mod native_struct_edit_sql_tests{
    use super::*;
    #[test]
    fn update_insert_concat_and_postfix(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,n VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (7,'x'),(8,NULL)").unwrap();
        let sql="SELECT (struct_update(struct_pack(a:=id,b:=n),a:=n,c:=id)).a,struct_insert(struct_pack(a:=id),b:=n)['b'],struct_extract_at(struct_concat(struct_pack(a:=id),struct_pack(b:=n)),1),struct_extract(struct_concat(CAST(NULL AS STRUCT(a BIGINT)),struct_pack(b:=id)),'a') FROM t ORDER BY id";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Text("x".into()),Value::Text("x".into()),Value::Integer(7),Value::Null],vec![Value::Null,Value::Null,Value::Integer(8),Value::Null]]);
        assert!(db.execute("SELECT struct_insert(struct_pack(a:=id),a:=n) FROM t").is_err());
        assert!(db.execute("SELECT struct_concat(struct_pack(a:=id),struct_pack(a:=n)) FROM t").is_err());
        assert!(db.execute("SELECT struct_update(struct_pack(a:=id),a:=n,a:=id) FROM t").is_err());
        db.execute("CREATE TABLE out AS SELECT struct_update(struct_pack(a:=id),a:=n) AS s FROM t").unwrap();
        let schema=crate::nested::catalog_schema(db.column_types("out").unwrap()[0]).unwrap();
        assert_eq!(schema.field("a").unwrap().1,&crate::nested::NestedType::Scalar(LogicalType::Varchar));
    }
}


#[cfg(test)]
mod native_tuple_sql_tests{
    use super::*;
    #[test]
    fn row_constructor_and_positional_fields(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,n VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (7,'x'),(8,NULL)").unwrap();
        let sql="SELECT row(id,n)[1],struct_extract(row(id,n),2),(id,n)[1],(id,)[1],(id),struct_extract(struct_concat(row(),row(id),row(n)),2) FROM t ORDER BY id";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7),Value::Text("x".into()),Value::Integer(7),Value::Integer(7),Value::Integer(7),Value::Text("x".into())],vec![Value::Integer(8),Value::Null,Value::Integer(8),Value::Integer(8),Value::Integer(8),Value::Null]]);
        assert!(db.execute("SELECT row(id,n)[0] FROM t").is_err());
        assert!(db.execute("SELECT row(id,n)[3] FROM t").is_err());
        assert!(db.execute("SELECT struct_extract(row(id,n),'name') FROM t").is_err());
        assert!(db.execute("SELECT struct_concat(row(id),struct_pack(a:=id)) FROM t").is_err());
    }
    #[test]
    fn tuple_declared_type_snapshot_roundtrip(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,n VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (7,'x'),(8,NULL)").unwrap();
        db.execute("CREATE TABLE out(r TUPLE(BIGINT,VARCHAR),e TUPLE)").unwrap();
        db.execute("INSERT INTO out SELECT row(id,n),() FROM t").unwrap();
        db.execute("INSERT INTO out VALUES (NULL,NULL)").unwrap();
        let path=std::env::temp_dir().join(format!("rustedduck-tuple-{}-{:?}.db",std::process::id(),std::thread::current().id()));
        db.checkpoint(&path).unwrap();
        let mut restored=Database::open(&path,crate::database::Limits::default()).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(db.column_types("out"),restored.column_types("out"));
        let sql="SELECT struct_extract(r,1),struct_extract(r,2),e FROM out";
        let ResultSet::Rows{rows:a,..}=db.execute(sql).unwrap()else{panic!("rows")};
        let ResultSet::Rows{rows:b,..}=restored.execute(sql).unwrap()else{panic!("rows")};
        assert_eq!(a,b);
        assert_eq!(b[2],vec![Value::Null;3]);
    }
}


#[cfg(test)]
mod recursive_list_sql_tests{
    use super::*;
    #[test]
    fn nested_literals_and_map_entry_lists(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,k BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES (7,[1,1,2]),(8,[])").unwrap();
        let sql="SELECT [[1,2],[3,4]][2][1],list_count([row(id),NULL]),list_extract(list_reverse([row(id),row(10)]),1)[1],struct_extract(map_entries(list_histogram(k))[1],'value') FROM t ORDER BY id";
        // Explicit BIGINT for the second ROW keeps both element schemas equal.
        let sql=sql.replace("row(10)","row(CAST(10 AS BIGINT))");
        let ResultSet::Rows{rows,..}=db.execute(&sql).unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(1),Value::Integer(10),Value::Integer(2)],vec![Value::Integer(3),Value::Integer(1),Value::Integer(10),Value::Null]]);
    }
    #[test]
    fn recursive_array_cast_and_schema(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        db.execute("CREATE TABLE out AS SELECT CAST([row(id),row(id)] AS TUPLE(BIGINT)[2]) AS a,[[1],[2,3]] AS b FROM t").unwrap();
        let types=db.column_types("out").unwrap();
        assert!(types.iter().all(|t|t.is_nested()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT a[2][1],length(b),list_position(b,[2,3]),TRY_CAST(b AS BIGINT[][3]) FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7),Value::Integer(2),Value::Integer(2),Value::Null]]);
    }
}


#[cfg(test)]
mod recursive_key_sql_tests{
    use super::*;
    #[test]
    fn sort_grade_distinct_and_unique_nested_sql(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        let sql="SELECT list_sort([[3],[1],[2],[1],NULL])[1][1],list_reverse_sort([[3],[1],[2]])[1][1],list_grade_up([[3],[1],[2],[1],NULL]),list_unique([[3],[1],[2],[1],NULL]),length(list_distinct([[3],[1],[2],[1],NULL])) FROM t";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(3),Value::BigIntList(vec![Some(2),Some(4),Some(3),Some(1),Some(5)].into()),Value::Integer(3),Value::Integer(3)]]);
        db.execute("CREATE TABLE out AS SELECT list_sort([row(id),row(id),NULL]) AS r FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT r[1][1],list_unique(r),list_sort(r,'ASC','NULLS FIRST')[1] FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7),Value::Integer(1),Value::Null]]);
    }
}


#[cfg(test)]
mod recursive_set_sql_tests{
    use super::*;
    #[test]
    fn recursive_list_set_operations(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7),(8)").unwrap();
        let sql="SELECT list_has_any([[1],[2],NULL],[[2],[3]]),list_has_all([[1],[2],NULL],[[2],[2],NULL]),list_has_all([[1]],[[2]]),length(list_intersect([[2],[1],[2],NULL],[[1],[2],NULL])),list_intersect([[2],[1],[2]],[[1],[2]])[1][1],list_has_any([[1]],NULL),list_has_all(NULL,[[1]]) FROM t";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        let expected=vec![Value::Boolean(true),Value::Boolean(true),Value::Boolean(false),Value::Integer(2),Value::Integer(2),Value::Null,Value::Null];
        assert_eq!(rows,vec![expected.clone(),expected]);
        db.execute("CREATE TABLE out AS SELECT list_intersect([row(id),row(id),NULL],[row(id)]) AS r FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT length(r),r[1][1] FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(7)],vec![Value::Integer(1),Value::Integer(8)]]);
    }
}


#[cfg(test)]
mod recursive_selection_sql_tests{
    use super::*;
    #[test]
    fn nested_selection_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7),(8)").unwrap();
        let sql="SELECT list_slice([[1],[2],[3]],3,1,-2)[1][1],list_select([[1],[2]],[2,1,0,-1])[1][1],list_select([[1],[2]],[0])[1],list_where([[1],[2]],[false,true,true])[1][1],list_resize([[1]],3,[9])[3][1],length(list_resize([[1]],NULL)),list_slice([[1]],NULL,1) FROM t";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        let expected=vec![Value::Integer(3),Value::Integer(2),Value::Null,Value::Integer(2),Value::Integer(9),Value::Integer(0),Value::Null];
        assert_eq!(rows,vec![expected.clone(),expected]);
        assert!(db.execute("SELECT list_select([[1]],[NULL]) FROM t").is_err());
        assert!(db.execute("SELECT list_where([[1]],[NULL]) FROM t").is_err());
        assert!(db.execute("SELECT list_slice([[1]],1,1,0) FROM t").is_err());
        db.execute("CREATE TABLE out AS SELECT list_resize([row(id)],2,row(id)) AS r FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT r[2][1],length(r) FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7),Value::Integer(2)],vec![Value::Integer(8),Value::Integer(2)]]);
    }
}


/// Reuse the scalar expression binder for children of recursively typed
/// sequences. Flat list codecs retain their existing specialized route.
fn lambda_child_type(t:LogicalType)->Option<LogicalType>{
    if let Some(t)=crate::list::sequence_element(t){return Some(t);}
    let schema=crate::nested::catalog_schema(t).ok()?;
    crate::nested::catalog_type(crate::nested::sequence_child(&schema)?).ok()
}
fn lambda_result_list(t:LogicalType)->Option<LogicalType>{
    if let Some(t)=crate::list::lambda_output_domain(t){return Some(t);}
    let child=crate::nested::catalog_schema(t).ok()?;
    crate::nested::catalog_type(&crate::nested::NestedType::List(Box::new(child))).ok()
}
fn lambda_input_native(t:LogicalType,bytes:&[u8],dictionary:&mut Dictionary,work:&mut usize)->Result<Vec<Column>,QueryError>{
    if !t.is_nested(){return crate::list::lambda_input(t,bytes,dictionary).map_err(|_|QueryError::InvalidBindings);}
    use crate::nested as ns;
    let schema=ns::catalog_schema(t).map_err(|_|QueryError::InvalidBindings)?;
    let child=ns::sequence_child(&schema).ok_or(QueryError::InvalidBindings)?;
    let ty=ns::catalog_type(child).map_err(|_|QueryError::InvalidBindings)?;
    let factor=(usize::BITS-bytes.len().max(1).leading_zeros())as usize;
    charge(work,bytes.len(),factor.max(1))?;
    let cells=ns::recursive_cells(&schema,bytes).map_err(|_|QueryError::InvalidBindings)?.ok_or(QueryError::InvalidBindings)?;
    let width=wide::width(&[ty]);
    charge(work,cells.len(),width)?;
    let mut values:Vec<Vec<Option<i64>>>=(0..width).map(|_|Vec::with_capacity(cells.len())).collect();
    let mut cache=BTreeMap::<&[u8],Vec<Option<i64>>>::new();
    for cell in cells{
        let coordinates=if let Some(v)=cache.get(cell){v.clone()}else{
            let v=child.decode_value(cell).map_err(|_|QueryError::InvalidBindings)?;
            let v=nested_to_coordinates(ty,v,dictionary,work)?;
            if v.len()!=width{return Err(QueryError::InvalidBindings);}
            cache.insert(cell,v.clone());v
        };
        for (lane,v) in values.iter_mut().zip(coordinates){lane.push(v);}
    }
    Ok(values.into_iter().map(crate::representation::choose).collect())
}
fn lambda_output_native(t:LogicalType,element:LogicalType,lanes:&[Column],count:usize,dictionary:&Dictionary,work:&mut usize)->Result<Vec<u8>,QueryError>{
    if !t.is_nested(){return crate::list::lambda_output(t,lanes,count,dictionary).map_err(|_|QueryError::InvalidBindings);}
    use crate::nested as ns;
    let schema=ns::catalog_schema(t).map_err(|_|QueryError::InvalidBindings)?;
    let child=ns::catalog_schema(element).map_err(|_|QueryError::InvalidBindings)?;
    if ns::sequence_child(&schema)!=Some(&child)||count>ns::MAX_ELEMENTS||
        lanes.len()!=wide::width(&[element])||lanes.iter().any(|c|c.len()!=count){return Err(QueryError::InvalidBindings);}
    charge(work,count,lanes.len())?;
    let mut writer=ns::RecursiveListWriter::new(&schema).map_err(|_|QueryError::InvalidBindings)?;
    for i in 0..count{
        let value=nested_from_coordinates(element,lanes,i,dictionary,work)?;
        writer.push(&value).map_err(|_|QueryError::InvalidBindings)?;
    }
    writer.finish().map_err(|_|QueryError::InvalidBindings)
}

#[cfg(test)]
mod recursive_lambda_sql_tests{
    use super::*;
    #[test]
    fn nested_transform_filter_and_reduce(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7),(8)").unwrap();
        let sql="SELECT list_transform([[1],[2,3]],lambda x: length(x)),list_transform([[1],[2]],lambda x,i: list_append(x,i))[2][2],list_filter([[1],[2,3],NULL],lambda x: length(x)>1)[1][2],list_reduce([[1],[2,3]],lambda a,x: list_concat(a,x))[3],list_reduce([[1],[2]],lambda a,x: a+length(x),CAST(0 AS BIGINT)),list_transform([1,2],lambda x: row(x))[2][1] FROM t";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        let expected=vec![Value::BigIntList(vec![Some(1),Some(2)].into()),Value::Integer(2),Value::Integer(3),Value::Integer(3),Value::Integer(2),Value::Integer(2)];
        assert_eq!(rows,vec![expected.clone(),expected]);
        db.execute("CREATE TABLE out AS SELECT list_transform([row(id),row(id)],lambda x: x) AS r FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT r[2][1],length(list_filter(r,lambda x: NULL)) FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7),Value::Integer(0)],vec![Value::Integer(8),Value::Integer(0)]]);
    }
    #[test]
    fn recursive_lambda_rejects_mismatched_accumulator(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        assert!(db.execute("SELECT list_reduce([[1],[2]],lambda a,x: length(x)) FROM t").is_err());
        assert!(db.execute("SELECT list_filter([[1]],lambda x: x) FROM t").is_err());
    }
}


#[cfg(test)]
mod recursive_aggregate_sql_tests{
    use super::*;
    #[test]
    fn recursive_aggregates_and_histogram_entries(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7),(8)").unwrap();
        let sql="SELECT list_min([[2],[1],NULL])[1],list_max([[1],[2]])[1],list_mode([[2],[1],[1],[2]])[1],list_entropy([[1],[2],[1],[2],NULL]),struct_extract(map_entries(list_aggregate([[2],[1],[1]],'histogram'))[1],'value'),list_aggregate([[1],[2]],'max')[1] FROM t";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        let expected=vec![Value::Integer(1),Value::Integer(2),Value::Integer(2),Value::float(1.0),Value::Integer(2),Value::Integer(2)];
        assert_eq!(rows,vec![expected.clone(),expected]);
        db.execute("CREATE TABLE out AS SELECT list_histogram([row(id),row(id)]) AS h FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT struct_extract(map_entries(h)[1],'value') FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(2)],vec![Value::Integer(2)]]);
    }
}


#[cfg(test)]
mod recursive_map_sql_tests{
    use super::*;
    #[test]
    fn nested_map_construction_projection_and_merge(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7),(8)").unwrap();
        db.execute("CREATE TABLE out AS SELECT map([[1],[2]],[[3],[4]]) AS m FROM t").unwrap();
        let sql="SELECT cardinality(m),map_extract_value(m,[1])[1],map_extract(m,[2])[1][1],map_contains(m,[1]),map_contains_value(m,[4]),map_contains_entry(m,[2],[4]),map_keys(m)[2][1],map_values(m)[1][1],m[CAST([1] AS BIGINT[])][1],map_extract_value(map_concat(m,map([[1]],[[9]])),[1])[1],length(map_extract(m,[9])) FROM out";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        let expected=vec![Value::Integer(2),Value::Integer(3),Value::Integer(4),Value::Boolean(true),Value::Boolean(true),Value::Boolean(true),Value::Integer(2),Value::Integer(3),Value::Integer(3),Value::Integer(9),Value::Integer(0)];
        assert_eq!(rows,vec![expected.clone(),expected]);
        assert!(db.execute("SELECT map([[1],[1]],[[2],[3]]) FROM t").is_err());
        assert!(db.execute("SELECT map([[1],NULL],[[2],[3]]) FROM t").is_err());
        assert!(db.execute("SELECT map([[1],[2]],[[3]]) FROM t").is_err());
    }
}


#[cfg(test)]
mod union_sql_tests{
    use super::*;
    #[test]
    fn union_projection_cast_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        db.execute("CREATE TABLE out AS SELECT CAST(union_value(num := id) AS UNION(txt VARCHAR,num BIGINT)) AS u FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT union_extract(u,'num'),union_extract(u,'txt'),CAST(union_tag(u) AS VARCHAR),CAST(union_tag(union_value(x := CAST(NULL AS BIGINT))) AS VARCHAR) FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7),Value::Null,Value::Text("num".into()),Value::Text("x".into())]]);
        assert!(db.execute("SELECT CAST(id AS UNION(a BIGINT,b BIGINT)) FROM t").is_err());
        assert!(db.execute("SELECT union_extract(union_value(x := id),'y') FROM t").is_err());
    }
}


#[cfg(test)]
mod enum_sql_tests{
    use super::*;
    #[test]
    fn enum_insert_cast_order_and_union_tag_identity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,e ENUM('z','a','A','it''s'))").unwrap();
        db.execute("INSERT INTO t VALUES (1,'a'),(2,'z'),(3,NULL),(4,'it''s')").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (5,'missing')").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(e AS VARCHAR),CAST(CAST(e AS ENUM('a','z','A','it''s')) AS VARCHAR),TRY_CAST('missing' AS ENUM('a','z')) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Text("a".into()),Value::Text("a".into()),Value::Null]);
        assert_eq!(rows[1],vec![Value::Text("z".into()),Value::Text("z".into()),Value::Null]);
        assert_eq!(rows[2],vec![Value::Null;3]);
        assert_eq!(rows[3],vec![Value::Text("it's".into()),Value::Text("it's".into()),Value::Null]);
        db.execute("CREATE TABLE out AS SELECT e,union_tag(CAST(union_value(num := id) AS UNION(txt VARCHAR,num BIGINT))) AS tag FROM t").unwrap();
        let types=db.column_types("out").unwrap();
        assert_eq!(crate::nested::catalog_schema(types[1]),Ok(crate::nested::NestedType::Enum(vec!["txt".into(),"num".into()])));
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(tag AS VARCHAR) FROM out").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Text("num".into())];4]);
    }
}


fn is_enum_type(t:LogicalType)->bool{
    t.is_nested()&&matches!(crate::nested::catalog_schema(t),Ok(crate::nested::NestedType::Enum(_)))
}
fn enum_range_coordinates(schema:&crate::nested::NestedType,lo:Option<u16>,hi:Option<u16>,dictionary:&mut Dictionary,work:&mut usize)->Result<Option<i64>,QueryError>{
    let labels=crate::nested::enum_range_labels(schema,lo,hi).map_err(|_|QueryError::InvalidBindings)?;
    charge(work,labels.len(),1)?;
    let mut bytes=Vec::new();
    for label in labels{
        charge(work,label.len(),1)?;
        let id=dictionary.intern(label).map_err(|_|QueryError::JoinOutputLimit)?;
        let cell=crate::list::sequence_singleton(LogicalType::TextList,Some(id),None,Some(label)).map_err(|_|QueryError::InvalidBindings)?;
        if cell.len()>crate::text::MAX_BYTES.saturating_sub(bytes.len()){return Err(QueryError::JoinOutputLimit);}
        bytes.extend(cell);
    }
    intern_map_result(Some(bytes),work,dictionary)
}
#[cfg(test)]
mod enum_query_sql_tests{
    use super::*;
    #[test]
    fn introspection_and_ordinal_vs_lexical_comparison(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,e ENUM('z','a','m'))").unwrap();
        db.execute("INSERT INTO t VALUES (1,'z'),(2,'a'),(3,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT enum_code(e),enum_first(e),enum_last(e),enum_range(e),enum_range_boundary(NULL,e),e < CAST('a' AS ENUM('z','a','m')),e < 'a' FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let texts=|v:&[&str]|Value::TextList(v.iter().map(|s|Some(std::sync::Arc::<str>::from(*s))).collect::<Vec<_>>().into());
        assert_eq!(rows[0],vec![Value::Integer(0),Value::Text("z".into()),Value::Text("m".into()),texts(&["z","a","m"]),texts(&["z"]),Value::Boolean(true),Value::Boolean(false)]);
        assert_eq!(rows[1],vec![Value::Integer(1),Value::Text("z".into()),Value::Text("m".into()),texts(&["z","a","m"]),texts(&["z","a"]),Value::Boolean(false),Value::Boolean(false)]);
        assert_eq!(rows[2],vec![Value::Null,Value::Text("z".into()),Value::Text("m".into()),texts(&["z","a","m"]),texts(&["z","a","m"]),Value::Null,Value::Null]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM t WHERE e > 'a'").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM t WHERE e = 'missing'").unwrap()else{panic!("rows")};
        assert!(rows.is_empty());
    }
}


fn is_json_type(t:LogicalType)->bool{
    t.is_nested()&&matches!(crate::nested::catalog_schema(t),Ok(crate::nested::NestedType::Json))
}
#[cfg(test)]
mod json_sql_tests{
    use super::*;
    #[test]
    fn json_cast_paths_and_persistence(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,j JSON)").unwrap();
        db.execute(r#"INSERT INTO t VALUES (1,'{ "a": [1,null,"x"], "n":123456789012345678901234567890 }'),(2,NULL)"#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT json_valid(j),json_extract_string(j,'$.a[2]'),json_exists(j,'/a/1'),json_exists(j,'/absent'),json_type(j,'/a/1'),json_array_length(j,'/a'),CAST(json_extract(j,'/n') AS VARCHAR),json_extract_string(j,'/a/1'),json_valid('bad'),CAST(TRY_CAST('bad' AS JSON) AS VARCHAR) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Boolean(true),Value::Text("x".into()),Value::Boolean(true),Value::Boolean(false),Value::Text("NULL".into()),Value::Integer(3),Value::Text("123456789012345678901234567890".into()),Value::Null,Value::Boolean(false),Value::Null]);
        assert_eq!(rows[1],vec![Value::Null,Value::Null,Value::Null,Value::Null,Value::Null,Value::Null,Value::Null,Value::Null,Value::Boolean(false),Value::Null]);
        db.execute("CREATE TABLE copied AS SELECT j FROM t").unwrap();
        assert!(is_json_type(db.column_types("copied").unwrap()[0]));
        assert!(db.execute("INSERT INTO t VALUES (3,'bad')").is_err());
    }
}


#[cfg(test)]
mod json_structural_sql_tests{
    use super::*;
    #[test]
    fn typed_creation_structure_and_patch(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        let sql=r#"SELECT CAST(to_json(struct_pack(id:=id,items:=[1,2])) AS VARCHAR),CAST(json_array(id,'x',NULL) AS VARCHAR),CAST(json_object('id',id,'null',NULL) AS VARCHAR),CAST(json_structure('[1,2]') AS VARCHAR),json_contains('[1,2,3]','2'),CAST(json_merge_patch('{"a":1,"b":2}','{"a":null,"c":3}') AS VARCHAR) FROM t"#;
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Text(r#"{"id":7,"items":[1,2]}"#.into()),Value::Text(r#"[7,"x",null]"#.into()),Value::Text(r#"{"id":7,"null":null}"#.into()),Value::Text(r#"["UBIGINT"]"#.into()),Value::Boolean(true),Value::Text(r#"{"b":2,"c":3}"#.into())]]);
    }
}


#[cfg(test)]
mod json_transform_sql_tests{
    use super::*;
    #[test]
    fn transform_schema_binding_and_local_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,j JSON)").unwrap();
        db.execute(r#"INSERT INTO t VALUES (1,'{"a":7,"b":[1,"bad",3],"p":1.005}'),(2,NULL)"#).unwrap();
        db.execute(r#"CREATE TABLE out AS SELECT id,from_json(j,'{"a":"BIGINT","b":["BIGINT"],"p":"DECIMAL(18,2)"}') AS v FROM t"#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT struct_extract(v,'a'),struct_extract(v,'b')[2],struct_extract(v,'b')[3],CAST(struct_extract(v,'p') AS VARCHAR) FROM out ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(7),Value::Null,Value::Integer(3),Value::Text("1.01".into())]);
        assert_eq!(rows[1],vec![Value::Null;4]);
        assert!(db.execute(r#"SELECT from_json_strict(j,'{"b":["BIGINT"]}') FROM t"#).is_err());
        assert!(db.execute("SELECT json_transform(j,j) FROM t").is_err());
    }
}


#[cfg(test)]
mod json_multi_path_sql_tests{
    use super::*;
    #[test]
    fn path_lists_wildcards_and_arrows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,j JSON,p VARCHAR[])").unwrap();
        db.execute(r#"INSERT INTO t VALUES (1,'{"a":["x",null,"y"],"b":7}',['$.a[2]','$.a[0]','$.a[2]','$.missing',NULL]),(2,NULL,[])"#).unwrap();
        let sql="SELECT json_extract_string(j,p),json_extract_string(j,'$.a[*]'),(j->'a')->>2,CAST(json_extract(j,['/b','/a/0'])[1] AS VARCHAR),CAST(json_extract(j,'$.a[*]')[2] AS VARCHAR) FROM t ORDER BY id";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};
        let texts=|v:Vec<Option<&str>>|Value::TextList(v.into_iter().map(|v|v.map(Into::into)).collect::<Vec<_>>().into());
        assert_eq!(rows[0],vec![texts(vec![Some("y"),Some("x"),Some("y"),None,None]),texts(vec![Some("x"),None,Some("y")]),Value::Text("y".into()),Value::Text("7".into()),Value::Text("null".into())]);
        assert_eq!(rows[1],vec![Value::Null;5]);
    }
}


/// Decode a materialized sequence or STRUCT using its admitted logical
/// type. For flat lists retain the original native numeric domain.
pub(super) fn unnest_input_value(t:LogicalType,v:&Value)->Result<crate::nested::NestedValue,DatabaseError>{
    use crate::nested::NestedValue as V;
    Ok(match v{
        Value::Null=>V::Null,
        Value::Nested(schema,bytes)=>{
            if !matches!(t,LogicalType::Nested(expected) if expected==*schema){return Err(error("UNNEST schema mismatch"));}
            crate::nested::NestedType::decode_schema(schema).and_then(|s|s.decode_value(bytes)).map_err(|_|error("invalid UNNEST payload"))?
        }
        Value::BigIntList(v)=>V::Sequence(v.iter().map(|x|x.map_or(V::Null,|x|V::Integer(i128::from(x)))).collect()),
        Value::UBigIntList(v)=>V::Sequence(v.iter().map(|x|x.map_or(V::Null,|x|V::Integer(i128::from(x)))).collect()),
        Value::BoolList(v)=>V::Sequence(v.iter().map(|x|x.map_or(V::Null,V::Boolean)).collect()),
        Value::TextList(v)=>V::Sequence(v.iter().map(|x|x.as_ref().map_or(V::Null,|x|V::Text(x.to_string()))).collect()),
        Value::DecimalList(v)=>V::Sequence(v.iter().map(|x|x.map_or(V::Null,|x|V::Decimal(x.coefficient()))).collect()),
        Value::FloatList(v)=>{
            let child=crate::list::sequence_element(t).ok_or_else(||error("UNNEST float element type"))?;
            V::Sequence(v.iter().map(|x|x.map_or(V::Null,|k|V::FloatKey(if child==LogicalType::Float{numeric::float_key(numeric::double_from_key(k) as f32)}else{k}))).collect())
        }
        _=>return Err(error("UNNEST requires LIST, ARRAY or STRUCT")),
    })
}
pub(super) fn unnest_output_value(t:LogicalType,v:crate::nested::NestedValue,dictionary:&mut Dictionary,work:&mut usize)->Result<Value,DatabaseError>{
    let lanes=nested_to_coordinates(t,v,dictionary,work)?;
    let columns=lanes.into_iter().map(|v|crate::representation::choose(vec![v])).collect();
    let block=PredicateBlock::from_columns(1,columns,cache_limit()).map_err(QueryError::from)?;
    Ok(super::wide_select::read_value_at(&block,t,dictionary,0,0))
}


// Native numeric SQL binding. Keep exact values and return domains
// distinct from the encoded FLOAT/DOUBLE order coordinates.
fn bind_math(f:numeric::MathFunction,args:&[Scalar],types:&[LogicalType],
    resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    use numeric::MathFunction::*;
    use LogicalType::*;
    if !f.accepts_arity(args.len()){return Err(error("invalid numeric function arity"));}
    if f==Pi{return Ok(Bound{ty:Double,kind:Kind::Constant(vec![Some(numeric::double_key(std::f64::consts::PI))])});}
    if f==Divide{
        let left=bind(&args[0],types,resolve)?;
        if left.ty==Interval{
            let right=bind(&args[1],types,resolve)?;
            if !integer_type(right.ty)&&!numeric_type(right.ty)&&!matches!(&args[1],Scalar::Literal(None)){
                return Err(error("INTERVAL divisor must be numeric"));
            }
            let right=conditional_cast(right,&args[1],Double,types,resolve)?;
            return Ok(Bound{ty:Interval,kind:Kind::BinaryCall(crate::blob::Function::Math(f),vec![left,right])});
        }
    }
    let mut bound=Vec::with_capacity(args.len());
    for (i,e) in args.iter().enumerate(){
        let b=match e{
            Scalar::Literal(None)=>Bound{ty:if i==1&&matches!(f,Round|RoundEven){BigInt}else{Double},kind:Kind::Constant(vec![None])},
            Scalar::Literal(Some(v))=>{
                let ty=if i32::try_from(*v).is_ok(){Integer}else{BigInt};
                Bound{ty,kind:Kind::Constant(wide::encode_value(ty,Some(wide::Integer::Signed(i128::from(*v)))).ok_or_else(||error("numeric literal overflow"))?)}
            }
            Scalar::WideLiteral(v)=>{
                let ty=if v.as_i128().is_some(){HugeInt}else{UHugeInt};
                Bound{ty,kind:Kind::Constant(wide::encode_value(ty,Some(*v)).ok_or_else(||error("numeric literal overflow"))?)}
            }
            _=>bind(e,types,resolve)?,
        };
        let temporal_overload=matches!(f,IsFinite|IsInf|Greatest|Least)&&
            (b.ty==Date||b.ty.timestamp_units().is_some()||b.ty==TimestampTz||
                (matches!(f,Greatest|Least)&&b.ty==Time));
        if !integer_type(b.ty)&&!numeric_type(b.ty)&&!temporal_overload{return Err(error("numeric or supported temporal argument required"));}
        bound.push(b);
    }
    if matches!(f,IsFinite|IsInf)&&bound[0].ty.is_temporal(){
        return Ok(Bound{ty:Boolean,kind:Kind::BinaryCall(crate::blob::Function::Math(f),bound)});
    }
    if matches!(f,Greatest|Least)&&bound.iter().any(|b|b.ty.is_temporal()){
        let domains=bound.iter().enumerate()
            .filter(|(i,_)|!matches!(&args[*i],Scalar::Literal(None)))
            .map(|(_,b)|b.ty).collect::<Vec<_>>();
        let target=temporal_common_domain(&domains).ok_or_else(||error("incompatible temporal extrema arguments"))?;
        for (i,b) in bound.iter_mut().enumerate(){
            if matches!(&args[i],Scalar::Literal(None)){*b=conditional_null(target);}
            else if b.ty!=target{
                let old=std::mem::replace(b,conditional_null(target));
                *b=Bound{ty:target,kind:Kind::TemporalCast(Box::new(old),false)};
            }
        }
        // Physical coordinates are monotonically ordered, including
        // the reserved infinity endpoints. The existing extrema reducer
        // therefore needs no alternate comparison kernel.
        return Ok(Bound{ty:target,kind:Kind::BinaryCall(crate::blob::Function::Math(f),bound)});
    }
    if f==BitCount{
        if !bound[0].ty.signed()&&!bound[0].ty.unsigned()&&bound[0].ty!=HugeInt{
            return Err(error("BIT_COUNT requires an admitted integer type"));
        }
        return Ok(Bound{ty:TinyInt,kind:Kind::BinaryCall(crate::blob::Function::Math(f),bound)});
    }
    if let IntBit(_)=f{
        let non_null=args.iter().zip(&bound).filter(|(e,_)|!matches!(e,Scalar::Literal(None))).collect::<Vec<_>>();
        if non_null.iter().any(|(_,b)|!integer_type(b.ty)){
            return Err(error("integer bitwise operations require integral arguments"));
        }
        let literal=|e:&Scalar|match e{
            Scalar::Literal(Some(v))=>Some(wide::Integer::Signed(i128::from(*v))),
            Scalar::WideLiteral(v)=>Some(*v),
            _=>None,
        };
        let explicit=non_null.iter().filter(|(e,_)|literal(e).is_none()).map(|(_,b)|b.ty).collect::<Vec<_>>();
        let all=non_null.iter().map(|(_,b)|b.ty).collect::<Vec<_>>();
        let target=if explicit.is_empty(){math_common_domain(&all)?}else{
            let candidate=math_common_domain(&explicit)?;
            if non_null.iter().all(|(e,_)|literal(e).map_or(true,|v|wide::encode_value(candidate,Some(v)).is_some())){
                candidate
            }else{math_common_domain(&all)?}
        };
        if !integer_type(target){return Err(error("integer bitwise operation requires integral common type"));}
        for (i,b) in bound.iter_mut().enumerate(){
            if matches!(&args[i],Scalar::Literal(None)){
                *b=conditional_null(target);
            }else if let Some(v)=literal(&args[i]){
                *b=Bound{ty:target,kind:Kind::Constant(wide::encode_value(target,Some(v)).ok_or_else(||error("bitwise integer literal overflow"))?)};
            }else if b.ty!=target{
                *b=bind(&Scalar::Cast(Box::new(args[i].clone()),target,false),types,resolve)?;
            }
        }
        return Ok(Bound{ty:target,kind:Kind::BinaryCall(crate::blob::Function::Math(f),bound)});
    }
    let is_null=|i:usize|matches!(args.get(i),Some(Scalar::Literal(None)));
    if matches!(f,Divide|IntDivide|Mod|Fdiv|Fmod|NextAfter|Greatest|Least){
        let domains=bound.iter().enumerate().filter(|(i,_)|!is_null(*i)).map(|(_,b)|b.ty).collect::<Vec<_>>();
        let common=math_common_domain(&domains)?;
        let target=match f{
            Fdiv|Fmod=>Double,
            Divide=>if common==Float{Float}else{Double},
            NextAfter=>if common==Float{Float}else{Double},
            IntDivide if common.is_decimal()=>Double,
            _=>common,
        };
        for (i,b) in bound.iter_mut().enumerate(){
            if is_null(i){*b=Bound{ty:target,kind:Kind::Constant(vec![None;wide::width(&[target])])};}
            else if b.ty!=target{
                *b=bind(&Scalar::Cast(Box::new(args[i].clone()),target,false),types,resolve)?;
            }
        }
        return Ok(Bound{ty:target,kind:Kind::BinaryCall(crate::blob::Function::Math(f),bound)});
    }
    if f.integer_only(){
        let target=if f==Factorial||bound.iter().any(|b|matches!(b.ty,HugeInt|UBigInt|UHugeInt)){HugeInt}else{BigInt};
        for (i,b) in bound.iter_mut().enumerate(){
            if is_null(i){*b=Bound{ty:target,kind:Kind::Constant(vec![None;wide::width(&[target])])};continue;}
            if !integer_type(b.ty)||b.ty==UHugeInt{return Err(error("supported integral arguments required"));}
            if b.ty!=target{
                *b=bind(&Scalar::Cast(Box::new(args[i].clone()),target,false),types,resolve)?;
            }
        }
        let ty=target;
        return Ok(Bound{ty,kind:Kind::BinaryCall(crate::blob::Function::Math(f),bound)});
    }
    if matches!(f,Round|RoundEven)&&args.len()==2{
        if !integer_type(bound[1].ty){return Err(error("rounding precision must be integral"));}
        if bound[1].ty!=BigInt{
            bound[1]=bind(&Scalar::Cast(Box::new(args[1].clone()),BigInt,false),types,resolve)?;
        }
    }
    let source=bound[0].ty;
    let ty=if f==Sign{TinyInt}
    else if f.classification(){Boolean}
    else if f.preserves_numeric(){
        if let Decimal(d)=source{
            match f{
                Abs=>source,
                Ceil|Floor|Trunc|Round|RoundEven=>{
                    // Fixed-point precision is bound once, never chosen
                    // from an arbitrary row. Keep a carry digit where
                    // possible, and reject overflow at the width limit.
                    let places=if matches!(f,Round|RoundEven)&&args.len()==2{
                        match &args[1]{
                            Scalar::Literal(Some(v))=>*v,
                            Scalar::Literal(None)=>0,
                            _=>return Err(error("DECIMAL rounding requires constant integral precision")),
                        }
                    }else{0};
                    let scale=places.clamp(0,i64::from(d.scale())) as u8;
                    let width=if scale==d.scale(){d.width()}else{
                        (u16::from(d.width()-d.scale())+u16::from(scale)+1).min(38).max(1) as u8
                    };
                    Decimal(decimal_type(width,scale)?)
                }
                _=>return Err(error("unsupported DECIMAL operation")),
            }
        }else{source}
    }else{Double};
    if !f.preserves_numeric()&&!f.classification(){
        for (i,b) in bound.iter_mut().enumerate(){
            if is_null(i){*b=Bound{ty:Double,kind:Kind::Constant(vec![None])};}
            else if b.ty!=Double{
                *b=bind(&Scalar::Cast(Box::new(args[i].clone()),Double,false),types,resolve)?;
            }
        }
    }
    Ok(Bound{ty,kind:Kind::BinaryCall(crate::blob::Function::Math(f),bound)})
}
fn math_integer(ty:LogicalType,lanes:&[Column],i:usize)->Result<wide::Integer,QueryError>{
    let h=lanes.first().and_then(|v|v.get(i)).ok_or(QueryError::InvalidBindings)?;
    if matches!(ty,LogicalType::HugeInt|LogicalType::UHugeInt){
        wide::combine(ty,h,lanes.get(1).and_then(|v|v.get(i)).ok_or(QueryError::InvalidBindings)?)
            .ok_or(QueryError::InvalidBindings)
    }else if ty.unsigned(){Ok(wide::Integer::Unsigned(u128::try_from(ty.decode(h)).map_err(|_|QueryError::Overflow)?))}
    else if ty.signed(){Ok(wide::Integer::Signed(ty.decode(h)))}
    else{Err(QueryError::InvalidBindings)}
}
fn math_decimal(ty:DecimalType,coeff:i128)->Result<Vec<Option<i64>>,QueryError>{
    let d=Decimal::from_scaled(ty,coeff).map_err(|_|QueryError::Overflow)?;
    if ty.physical_lanes()==1{Ok(vec![Some(i64::try_from(d.coefficient()).map_err(|_|QueryError::Overflow)?)])}
    else{
        let (h,l)=wide::split(LogicalType::HugeInt,wide::Integer::Signed(d.coefficient())).ok_or(QueryError::Overflow)?;
        Ok(vec![Some(h),Some(l)])
    }
}
fn eval_math(f:numeric::MathFunction,target:LogicalType,args:&[Bound],inputs:&[Vec<Column>],i:usize)
    ->Result<Vec<Option<i64>>,QueryError>{
    use numeric::MathFunction::*;
    use LogicalType::*;
    let null=||vec![None;wide::width(&[target])];
    if matches!(f,Greatest|Least){
        // All operands share a logical type. Its physical coordinates
        // are ordered, including the low biased lane of wide values.
        // NULL operands are ignored; all-NULL returns NULL.
        let mut best:Option<Vec<Option<i64>>>=None;
        for lanes in inputs{
            if lanes[0].get(i).is_none(){continue;}
            let key=lanes.iter().map(|c|c.get(i)).collect::<Vec<_>>();
            if key.iter().any(Option::is_none){return Err(QueryError::InvalidBindings);}
            if best.as_ref().map_or(true,|old|if f==Greatest{&key>old}else{&key<old}){
                best=Some(key);
            }
        }
        return Ok(best.unwrap_or_else(null));
    }
    if inputs.iter().any(|lanes|lanes.first().and_then(|c|c.get(i)).is_none()){return Ok(null());}
    let encode=|v:wide::Integer|wide::encode_value(target,Some(v)).ok_or(QueryError::Overflow);
    let signed=|v:i128|encode(wide::Integer::Signed(v));
    let source=args[0].ty;
    if matches!(f,IsFinite|IsInf)&&source.is_temporal(){
        let h=inputs[0][0].get(i).ok_or(QueryError::InvalidBindings)?;
        let infinite=crate::temporal::infinity_coordinate(source,h).ok_or(QueryError::InvalidBindings)?;
        return signed(i128::from(if f==IsInf{infinite}else{!infinite}));
    }
    if f==Divide&&source==Interval{
        let divisor=numeric::double_from_key(inputs[1][0].get(i).ok_or(QueryError::InvalidBindings)?);
        if divisor==0.0{return Ok(null());}
        let h=inputs[0][0].get(i).ok_or(QueryError::InvalidBindings)?;
        let l=inputs[0].get(1).and_then(|c|c.get(i)).ok_or(QueryError::InvalidBindings)?;
        let (h,l)=crate::temporal::Interval::from_lanes(h,l).scale_float(1.0/divisor)
            .map_err(QueryError::ScalarData)?.lanes();
        return Ok(vec![Some(h),Some(l)]);
    }
    let places=if matches!(f,Round|RoundEven)&&args.len()==2{
        let v=math_integer(args[1].ty,&inputs[1],i)?.as_i128().ok_or(QueryError::Overflow)?;
        i64::try_from(v).map_err(|_|QueryError::Overflow)?
    }else{0};
    let h=inputs[0][0].get(i).ok_or(QueryError::InvalidBindings)?;
    if let Decimal(d)=source{
        let value=numeric::decode_decimal(d,h,inputs[0].get(1).and_then(|c|c.get(i))).ok_or(QueryError::InvalidBindings)?;
        let x=value.coefficient();
        if f==Sign{return signed(x.signum());}
        if f.classification(){return signed(if f==IsFinite||(f==Signbit&&x<0){1}else{0});}
        let Decimal(out)=target else{return Err(QueryError::InvalidBindings);};
        if f==Mod{
            let other=numeric::decode_decimal(d,inputs[1][0].get(i).ok_or(QueryError::InvalidBindings)?,
                inputs[1].get(1).and_then(|c|c.get(i))).ok_or(QueryError::InvalidBindings)?.coefficient();
            if other==0{return Ok(null());}
            return math_decimal(out,x.checked_rem(other).ok_or(QueryError::Overflow)?);
        }
        let result=if f==Abs{x.checked_abs().ok_or(QueryError::Overflow)?}
        else{
            let drop=(i128::from(d.scale())-i128::from(places)).max(0).min(39) as u32;
            let q=numeric::rounded_coefficient(x,drop,f).ok_or(QueryError::Overflow)?;
            let restore=if places<0{i128::from(places).abs().min(39) as u32}else{0};
            if q==0{0}else{q.checked_mul(10i128.checked_pow(restore).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?}
        };
        return math_decimal(out,result);
    }
    if integer_type(source){
        let value=math_integer(source,&inputs[0],i)?;
        if f==BitCount{
            let n=if source.unsigned(){
                value.as_u128().ok_or(QueryError::Overflow)?.count_ones()
            }else{
                let width=match source{TinyInt=>8,SmallInt=>16,Integer=>32,BigInt=>64,HugeInt=>128,_=>return Err(QueryError::InvalidBindings)};
                numeric::signed_bit_count(value.as_i128().ok_or(QueryError::Overflow)?,width).ok_or(QueryError::InvalidBindings)?
            };
            // DuckDB 1.5 exposes TINYINT, even for the 128-bit input.
            return signed(i128::from(n as i8));
        }
        if let IntBit(op)=f{
            let rhs=if args.len()==2{Some(math_integer(args[1].ty,&inputs[1],i)?)}else{None};
            let v=numeric::integer_bit_op(op,source,value,rhs).ok_or_else(||QueryError::ScalarData(format!("invalid {} operand or overflow",f.name())))?;
            return encode(v);
        }
        if f.classification(){return signed(if f==IsFinite||(f==Signbit&&matches!(value,wide::Integer::Signed(v) if v<0)){1}else{0});}
        if f==Sign{return signed(match value{wide::Integer::Signed(v)=>v.signum(),wide::Integer::Unsigned(v)=>i128::from(v!=0)});}
        if matches!(f,Ceil|Floor|Trunc)||matches!(f,Round|RoundEven)&&places>=0{return encode(value);}
        if f==Abs&&matches!(value,wide::Integer::Unsigned(_)){return encode(value);}
        if matches!(f,IntDivide|Mod)&&matches!(value,wide::Integer::Unsigned(_)){
            let a=value.as_u128().ok_or(QueryError::Overflow)?;
            let b=math_integer(args[1].ty,&inputs[1],i)?.as_u128().ok_or(QueryError::Overflow)?;
            if b==0{return Ok(null());}
            return encode(wide::Integer::Unsigned(if f==IntDivide{a/b}else{a%b}));
        }
        let a=value.as_i128().ok_or(QueryError::Overflow)?;
        if matches!(f,Round|RoundEven){
            let drop=places.unsigned_abs().min(39) as u32;
            let q=numeric::rounded_coefficient(a,drop,f).ok_or(QueryError::Overflow)?;
            return signed(if q==0{0}else{q.checked_mul(10i128.checked_pow(drop).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?});
        }
        let b=if args.len()==2{math_integer(args[1].ty,&inputs[1],i)?.as_i128().ok_or(QueryError::Overflow)?}else{0};
        // Legacy DuckDB 1.x integral modulo by zero returns NULL.
        if matches!(f,Mod|IntDivide)&&b==0{return Ok(null());}
        return signed(numeric::exact_math(f,a,b).ok_or_else(||QueryError::ScalarData(format!("{} argument or result out of range",f.name())))?)
            .map_err(|e|if e==QueryError::Overflow{QueryError::ScalarData(format!("{} result overflow",f.name()))}else{e});
    }
    let x=match source{Float=>f64::from(numeric::float_from_key(h)),Double=>numeric::double_from_key(h),_=>return Err(QueryError::InvalidBindings)};
    let y=if matches!(f,Pow|Atan2|Divide|IntDivide|Mod|Fdiv|Fmod|NextAfter){
        let k=inputs[1][0].get(i).ok_or(QueryError::InvalidBindings)?;
        if args[1].ty==Float{f64::from(numeric::float_from_key(k))}else{numeric::double_from_key(k)}
    }else{0.0};
    let v=if target==Float&&f==NextAfter{f64::from(libm::nextafterf(x as f32,y as f32))}
    else if target==Float&&matches!(f,Divide|IntDivide){f64::from((x as f32)/(y as f32))}
    else if target==Float&&f==Mod{f64::from((x as f32)%(y as f32))}
    else{f.float_value(x,y,places).map_err(|e|match e{
        numeric::NumericError::InvalidLiteral=>QueryError::ScalarData(format!("invalid {} argument",f.name())),
        _=>QueryError::InvalidBindings,
    })?};
    match target{
        Float=>Ok(vec![Some(numeric::float_key(v as f32))]),
        Double=>Ok(vec![Some(numeric::double_key(v))]),
        TinyInt|Boolean=>signed(v as i128),
        _=>Err(QueryError::InvalidBindings),
    }
}


// Conservative numeric common domain. Do not silently route exact
// mixed integer/decimal extrema or remainders through binary64.
pub(super) fn math_common_domain(types:&[LogicalType])->Result<LogicalType,DatabaseError>{
    use LogicalType::*;
    let Some(&first)=types.first()else{return Ok(Double);};
    if types.iter().all(|&t|t==first){return Ok(first);}
    if types.contains(&Double){return Ok(Double);}
    if types.contains(&Float){return Ok(Float);}
    let digits=|t:LogicalType|->Option<(u8,u8)>{
        Some(match t{
            TinyInt|UTinyInt=>(3,0),SmallInt|USmallInt=>(5,0),
            Integer|UInteger=>(10,0),BigInt=>(19,0),UBigInt=>(20,0),
            Decimal(d)=>(d.width()-d.scale(),d.scale()),
            _=>return None,
        })
    };
    if types.iter().any(|t|t.is_decimal()){
        let mut whole=0;let mut scale=0;
        for &t in types{
            let (w,s)=digits(t).ok_or_else(||error("exact common numeric type unavailable"))?;
            whole=whole.max(w);scale=scale.max(s);
        }
        return Ok(Decimal(decimal_type(whole+scale,scale)?));
    }
    let signed_rank=|t|match t{TinyInt=>Some(0),SmallInt=>Some(1),Integer=>Some(2),BigInt=>Some(3),HugeInt=>Some(4),_=>None};
    let unsigned_rank=|t|match t{UTinyInt=>Some(0),USmallInt=>Some(1),UInteger=>Some(2),UBigInt=>Some(3),UHugeInt=>Some(4),_=>None};
    let mut sr:Option<usize>=None;let mut ur:Option<usize>=None;
    for &t in types{
        if let Some(r)=signed_rank(t){sr=Some(sr.map_or(r,|v|v.max(r)));}
        else if let Some(r)=unsigned_rank(t){ur=Some(ur.map_or(r,|v|v.max(r)));}
        else{return Err(error("numeric domain required"));}
    }
    let signed=[TinyInt,SmallInt,Integer,BigInt,HugeInt];
    let unsigned=[UTinyInt,USmallInt,UInteger,UBigInt,UHugeInt];
    match (sr,ur){
        (Some(s),None)=>Ok(signed[s]),
        (None,Some(u))=>Ok(unsigned[u]),
        (Some(s),Some(u)) if u<4=>Ok(signed[s.max(u+1)]),
        _=>Err(error("mixed signed and unsigned 128-bit domain requires explicit cast")),
    }
}


// Conditional SQL expressions are intentionally outside the eager
// scalar memoization path. Row subsets preserve original coordinates,
// including when a parent expression already filtered the block.
fn conditional_function(f:crate::blob::Function)->bool{
    use crate::blob::Function::*;
    matches!(f,CaseWhen|CaseValue|If|Coalesce|IfNull|NullIf|TypeOf)
}
fn conditional_value(e:&Scalar,types:&[LogicalType],
    resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    match e{
        Scalar::Literal(Some(v))=>{
            let ty=if i32::try_from(*v).is_ok(){LogicalType::Integer}else{LogicalType::BigInt};
            Ok(Bound{ty,kind:Kind::Constant(wide::encode_value(ty,Some(wide::Integer::Signed(i128::from(*v)))).ok_or_else(||error("literal overflow"))?)})
        }
        Scalar::WideLiteral(v)=>{
            let ty=if v.as_i128().is_some(){LogicalType::HugeInt}else{LogicalType::UHugeInt};
            Ok(Bound{ty,kind:Kind::Constant(wide::encode_value(ty,Some(*v)).ok_or_else(||error("literal overflow"))?)})
        }
        _=>bind(e,types,resolve),
    }
}
fn conditional_null(ty:LogicalType)->Bound{
    Bound{ty,kind:Kind::Constant(vec![None;wide::width(&[ty])])}
}
// Shared common domain for ordered temporal expressions. Clock-only
// values remain separate from calendar timestamps.
fn temporal_common_domain(domains:&[LogicalType])->Option<LogicalType>{
    use LogicalType::*;
    let first=*domains.first()?;
    if first==Time&&domains.iter().all(|&t|t==Time){return Some(Time);}
    if !domains.iter().all(|&t|t==Date||t.timestamp_units().is_some()||t==TimestampTz){return None;}
    if domains.iter().all(|&t|t==first){return Some(first);}
    Some(if domains.contains(&TimestampTz){TimestampTz}
        else if domains.contains(&TimestampNs){TimestampNs}
        else if domains.contains(&Timestamp)||domains.contains(&Date){Timestamp}
        else if domains.contains(&TimestampMs){TimestampMs}
        else{TimestampS})
}
fn temporal_equality_domain(ty:LogicalType)->bool{
    ty==LogicalType::Date||ty==LogicalType::Time||
        ty==LogicalType::TimestampTz||ty.timestamp_units().is_some()
}
fn conditional_domain(domains:&[LogicalType])->Result<LogicalType,DatabaseError>{
    let Some(&first)=domains.first()else{return Ok(LogicalType::Integer);};
    if domains.iter().all(|&t|t==first){return Ok(first);}
    if domains.iter().all(|&t|integer_type(t)||numeric_type(t)){return math_common_domain(domains);}
    if let Some(ty)=temporal_common_domain(domains){return Ok(ty);}
    Err(error("conditional branches require a common type or explicit cast"))
}
fn conditional_cast(b:Bound,e:&Scalar,target:LogicalType,types:&[LogicalType],
    resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    if matches!(e,Scalar::Literal(None)){return Ok(conditional_null(target));}
    if b.ty==target{return Ok(b);}
    bind(&Scalar::Cast(Box::new(e.clone()),target,false),types,resolve)
}
fn bind_conditional(f:crate::blob::Function,args:&[Scalar],types:&[LogicalType],
    resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    use crate::blob::Function::*;
    if !f.accepts_arity(args.len()){return Err(error("invalid conditional argument count"));}
    if f==TypeOf{
        let name=if matches!(args[0],Scalar::Literal(None)){"\"NULL\"".to_owned()}
        else{
            let ty=conditional_value(&args[0],types,resolve)?.ty;
            conditional_type_name(ty).ok_or_else(||error("TYPEOF unsupported nested descriptor"))?
        };
        return Ok(Bound{ty:LogicalType::Varchar,kind:Kind::StringLiteral(Some(name))});
    }
    if f==CaseValue{
        // Bind comparison and result domains independently. NULL keys
        // never match, even if the selector itself is NULL.
        let key=|i:usize|i==0||(i+1<args.len()&&i%2==1);
        let mut keys=Vec::new();let mut results=Vec::new();let mut bound=Vec::with_capacity(args.len());
        for (i,e) in args.iter().enumerate(){
            let b=conditional_value(e,types,resolve)?;
            if !matches!(e,Scalar::Literal(None)){
                if key(i){keys.push(b.ty);}else{results.push(b.ty);}
            }
            bound.push(b);
        }
        let kt=conditional_domain(&keys)?;let ty=conditional_domain(&results)?;
        if !(integer_type(kt)||numeric_type(kt)||temporal_equality_domain(kt)||matches!(kt,LogicalType::Boolean|LogicalType::Varchar|LogicalType::Blob|LogicalType::Uuid)){
            return Err(error("simple CASE equality unsupported for this domain"));
        }
        let mut cast=Vec::with_capacity(args.len());
        for (i,b) in bound.into_iter().enumerate(){
            cast.push(conditional_cast(b,&args[i],if key(i){kt}else{ty},types,resolve)?);
        }
        return Ok(Bound{ty,kind:Kind::BinaryCall(f,cast)});
    }
    let case=matches!(f,CaseWhen|If);
    let is_condition=|i:usize|case&&i+1<args.len()&&i%2==0;
    let mut bound=Vec::with_capacity(args.len());
    let mut domains=Vec::new();
    for (i,e) in args.iter().enumerate(){
        let b=if is_condition(i){bind_boolean(e,types,resolve)?}
        else{conditional_value(e,types,resolve)?};
        if !is_condition(i)&&!matches!(e,Scalar::Literal(None)){domains.push(b.ty);}
        bound.push(b);
    }
    let ty=conditional_domain(&domains)?;
    if f==NullIf{
        // NULLIF must retain its first operand's type. When a
        // comparison would require widening that operand, decline
        // rather than silently change its output type or round RHS.
        let left=if matches!(args[0],Scalar::Literal(None)){ty}else{bound[0].ty};
        if left!=ty{return Err(error("NULLIF comparison requires an explicit common cast"));}
        if !(integer_type(ty)||numeric_type(ty)||temporal_equality_domain(ty)||matches!(ty,LogicalType::Boolean|LogicalType::Varchar|LogicalType::Blob|LogicalType::Uuid)){
            return Err(error("NULLIF equality unsupported for this domain"));
        }
    }
    let mut cast=Vec::with_capacity(args.len());
    for (i,b) in bound.into_iter().enumerate(){
        cast.push(if is_condition(i){b}else{conditional_cast(b,&args[i],ty,types,resolve)?});
    }
    Ok(Bound{ty,kind:Kind::BinaryCall(f,cast)})
}
fn conditional_type_name(ty:LogicalType)->Option<String>{
    use LogicalType::*;
    let decimal=|d:DecimalType|format!("DECIMAL({},{})",d.width(),d.scale());
    Some(match ty{
        BigInt=>"BIGINT".into(),TinyInt=>"TINYINT".into(),SmallInt=>"SMALLINT".into(),Integer=>"INTEGER".into(),
        UTinyInt=>"UTINYINT".into(),USmallInt=>"USMALLINT".into(),UInteger=>"UINTEGER".into(),UBigInt=>"UBIGINT".into(),
        HugeInt=>"HUGEINT".into(),UHugeInt=>"UHUGEINT".into(),Boolean=>"BOOLEAN".into(),Varchar=>"VARCHAR".into(),
        Float=>"FLOAT".into(),Double=>"DOUBLE".into(),Decimal(d)=>decimal(d),Date=>"DATE".into(),Time=>"TIME".into(),
        Timestamp=>"TIMESTAMP".into(),TimestampS=>"TIMESTAMP_S".into(),TimestampMs=>"TIMESTAMP_MS".into(),
        TimestampNs=>"TIMESTAMP_NS".into(),TimestampTz=>"TIMESTAMP WITH TIME ZONE".into(),TimeTz=>"TIME WITH TIME ZONE".into(),
        Interval=>"INTERVAL".into(),Uuid=>"UUID".into(),Blob=>"BLOB".into(),BitString=>"BIT".into(),
        BigIntList=>"BIGINT[]".into(),UBigIntList=>"UBIGINT[]".into(),TextList=>"VARCHAR[]".into(),BoolList=>"BOOLEAN[]".into(),
        FloatList=>"FLOAT[]".into(),DoubleList=>"DOUBLE[]".into(),DecimalList(d)=>format!("{}[]",decimal(d)),
        BigIntArray(n)=>format!("BIGINT[{n}]"),UBigIntArray(n)=>format!("UBIGINT[{n}]"),TextArray(n)=>format!("VARCHAR[{n}]"),
        BoolArray(n)=>format!("BOOLEAN[{n}]"),FloatArray(n)=>format!("FLOAT[{n}]"),DoubleArray(n)=>format!("DOUBLE[{n}]"),
        DecimalArray(d,n)=>format!("{}[{n}]",decimal(d)),
        Map(k,v)=>format!("MAP({}, {})",conditional_type_name(LogicalType::map_child_from_code(k)?)?,
            conditional_type_name(LogicalType::map_child_from_code(v)?)?),
        Nested(_)=>return None,
    })
}
fn conditional_rows(selected:Option<&[usize]>,positions:&[usize])->Vec<usize>{
    positions.iter().map(|&i|selected.map_or(i,|rows|rows[i])).collect()
}
fn eval_conditional_subset(b:&Bound,block:&PredicateBlock,selected:Option<&[usize]>,positions:&[usize],
    work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
    charge(work,positions.len(),1)?;
    let rows=conditional_rows(selected,positions);
    b.eval(block,Some(&rows),rows.len(),work,dictionary)
}
fn conditional_scatter(out:&mut [Vec<Option<i64>>],lanes:&[Column],positions:&[usize])->Result<(),QueryError>{
    if out.len()!=lanes.len(){return Err(QueryError::InvalidBindings);}
    for (dst,src) in out.iter_mut().zip(lanes){
        for (j,&i) in positions.iter().enumerate(){dst[i]=src.get(j);}
    }
    Ok(())
}
fn eval_conditional(f:crate::blob::Function,ty:LogicalType,args:&[Bound],block:&PredicateBlock,
    selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
    use crate::blob::Function::*;
    let width=wide::width(&[ty]);
    let mut out=vec![vec![None;n];width];
    if n==0{return Ok(out.into_iter().map(crate::representation::choose).collect());}
    let mut remaining=(0..n).collect::<Vec<_>>();
    match f{
        CaseWhen|If=>{
            for pair in args[..args.len()-1].chunks_exact(2){
                if remaining.is_empty(){break;}
                let test=eval_conditional_subset(&pair[0],block,selected,&remaining,work,dictionary)?;
                let mut yes=Vec::new();let mut no=Vec::new();
                for (j,&i) in remaining.iter().enumerate(){
                    if test[0].get(j)==Some(1){yes.push(i);}else{no.push(i);}
                }
                if !yes.is_empty(){
                    let values=eval_conditional_subset(&pair[1],block,selected,&yes,work,dictionary)?;
                    conditional_scatter(&mut out,&values,&yes)?;
                }
                remaining=no;
            }
            if !remaining.is_empty(){
                let values=eval_conditional_subset(args.last().ok_or(QueryError::InvalidBindings)?,
                    block,selected,&remaining,work,dictionary)?;
                conditional_scatter(&mut out,&values,&remaining)?;
            }
        }
        CaseValue=>{
            let selector=args[0].eval(block,selected,n,work,dictionary)?;
            let mut default_rows=Vec::new();
            remaining.retain(|&i|{
                if selector[0].get(i).is_some(){true}else{default_rows.push(i);false}
            });
            for pair in args[1..args.len()-1].chunks_exact(2){
                if remaining.is_empty(){break;}
                let candidate=eval_conditional_subset(&pair[0],block,selected,&remaining,work,dictionary)?;
                let mut yes=Vec::new();let mut no=Vec::new();
                for (j,&i) in remaining.iter().enumerate(){
                    if candidate[0].get(j).is_some()&&selector.iter().zip(&candidate).all(|(a,b)|a.get(i)==b.get(j)){
                        yes.push(i);
                    }else{no.push(i);}
                }
                if !yes.is_empty(){
                    let values=eval_conditional_subset(&pair[1],block,selected,&yes,work,dictionary)?;
                    conditional_scatter(&mut out,&values,&yes)?;
                }
                remaining=no;
            }
            remaining.extend(default_rows);
            remaining.sort_unstable();
            if !remaining.is_empty(){
                let values=eval_conditional_subset(args.last().ok_or(QueryError::InvalidBindings)?,
                    block,selected,&remaining,work,dictionary)?;
                conditional_scatter(&mut out,&values,&remaining)?;
            }
        }
        Coalesce|IfNull=>{
            for arg in args{
                if remaining.is_empty(){break;}
                let values=eval_conditional_subset(arg,block,selected,&remaining,work,dictionary)?;
                conditional_scatter(&mut out,&values,&remaining)?;
                remaining=remaining.into_iter().enumerate().filter_map(|(j,i)|values[0].get(j).is_none().then_some(i)).collect();
            }
        }
        NullIf=>{
            let left=args[0].eval(block,selected,n,work,dictionary)?;
            conditional_scatter(&mut out,&left,&remaining)?;
            remaining.retain(|&i|left[0].get(i).is_some());
            if !remaining.is_empty(){
                let right=eval_conditional_subset(&args[1],block,selected,&remaining,work,dictionary)?;
                for (j,&i) in remaining.iter().enumerate(){
                    if right[0].get(j).is_some()&&left.iter().zip(&right).all(|(a,b)|a.get(i)==b.get(j)){
                        for col in &mut out{col[i]=None;}
                    }
                }
            }
        }
        _=>return Err(QueryError::InvalidBindings),
    }
    Ok(out.into_iter().map(crate::representation::choose).collect())
}


// Side-effecting functions are evaluated before any argument-tuple
// cache or algebraic constant shortcut. The session itself is scoped
// by Database::select. TRY catches only explicit row-local data errors.
fn effect_function(f:crate::blob::Function)->bool{
    use crate::blob::Function::*;
    matches!(f,Random|Setseed|RandomUuid|Try|SqlError)
}
fn contains_volatile(e:&Scalar)->bool{
    use crate::blob::Function::{Random,Setseed,RandomUuid};
    match e{
        Scalar::BinaryCall(f,args)=>matches!(f,Random|Setseed|RandomUuid)||args.iter().any(contains_volatile),
        Scalar::ListCall(_,args)|Scalar::TemporalCall(_,args)=>args.iter().any(contains_volatile),
        Scalar::Cast(a,..)|Scalar::Not(a)|Scalar::TemporalPart(_,a,_)=>contains_volatile(a),
        Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)|Scalar::TemporalDiff(_,a,b,_)=>contains_volatile(a)||contains_volatile(b),
        _=>false,
    }
}
fn bind_effect(f:crate::blob::Function,args:&[Scalar],types:&[LogicalType],
    resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    use crate::blob::Function::*;
    use LogicalType::*;
    if !f.accepts_arity(args.len()){return Err(error("invalid volatile or error function arity"));}
    let (ty,bound)=match f{
        Random=>(Double,Vec::new()),
        RandomUuid=>(Uuid,Vec::new()),
        Setseed=>{
            // A seed is a statement-level setting, not a row-dependent
            // column transform. Admit numeric literals only for now.
            if literal_text(&args[0]).is_none(){return Err(error("SETSEED requires a constant numeric literal"));}
            let b=bind(&Scalar::Cast(Box::new(args[0].clone()),Double,false),types,resolve)?;
            (Integer,vec![b])
        }
        Try=>{
            if contains_volatile(&args[0]){return Err(error("TRY does not support volatile expressions"));}
            let b=conditional_value(&args[0],types,resolve)?;
            (b.ty,vec![b])
        }
        SqlError=>{
            let b=if matches!(args[0],Scalar::Literal(None)){conditional_null(Varchar)}
                else{bind(&args[0],types,resolve)?};
            if b.ty!=Varchar{return Err(error("ERROR requires VARCHAR"));}
            (Integer,vec![b])
        }
        _=>return Err(error("unknown effect function")),
    };
    Ok(Bound{ty,kind:Kind::BinaryCall(f,bound)})
}
fn eval_effect(f:crate::blob::Function,ty:LogicalType,args:&[Bound],block:&PredicateBlock,
    selected:Option<&[usize]>,n:usize,work:&mut usize,dictionary:&mut Dictionary)->Result<Vec<Column>,QueryError>{
    use crate::blob::Function::*;
    let width=wide::width(&[ty]);
    match f{
        Random=>{
            let mut out=Vec::with_capacity(n);
            for _ in 0..n{out.push(Some(numeric::double_key(super::session_random()?)));}
            Ok(vec![crate::representation::choose(out)])
        }
        RandomUuid=>{
            let mut high=Vec::with_capacity(n);let mut low=Vec::with_capacity(n);
            for _ in 0..n{
                let bits=super::session_uuid()?;
                let (h,l)=wide::split(LogicalType::Uuid,wide::Integer::Unsigned(bits)).ok_or(QueryError::InvalidBindings)?;
                high.push(Some(h));low.push(Some(l));
            }
            Ok(vec![crate::representation::choose(high),crate::representation::choose(low)])
        }
        Setseed=>{
            if n==0{return Ok(vec![Column::constant(None,0)]);}
            if n!=1{return Err(QueryError::InvalidBindings);}
            let value=args[0].eval(block,selected,n,work,dictionary)?;
            if let Some(k)=value[0].get(0){super::session_setseed(numeric::double_from_key(k))?;}
            Ok(vec![Column::constant(None,n)])
        }
        SqlError=>{
            let value=args[0].eval(block,selected,n,work,dictionary)?;
            for i in 0..n{
                if let Some(id)=value[0].get(i){
                    let text=dictionary.get(id).ok_or(QueryError::InvalidBindings)?;
                    return Err(QueryError::ScalarData(text.to_string()));
                }
            }
            Ok(vec![Column::constant(None,n)])
        }
        Try=>{
            let mut out=vec![vec![None;n];width];
            for i in 0..n{
                // No speculative retry: exactly one evaluation per row,
                // using the original input coordinates and the SAME
                // work budget. Never reset resource accounting on error.
                match eval_conditional_subset(&args[0],block,selected,&[i],work,dictionary){
                    Ok(lanes)=>conditional_scatter(&mut out,&lanes,&[i])?,
                    Err(QueryError::ScalarData(_))=>{},
                    Err(e)=>return Err(e),
                }
            }
            Ok(out.into_iter().map(crate::representation::choose).collect())
        }
        _=>Err(QueryError::InvalidBindings),
    }
}


// Predicate operands are bound to a common domain once. Unlike
// rewriting BETWEEN or IN as multiple comparisons, this preserves
// single evaluation of the left operand, including volatile inputs.
fn advanced_predicate(f:crate::blob::Function)->bool{
    use crate::blob::Function::*;
    matches!(f,DistinctFrom(_)|Between(_)|TupleIn(_)|LikeMatch(..)|Quantified(..))
}
fn bind_advanced_predicate(f:crate::blob::Function,args:&[Scalar],types:&[LogicalType],
    resolve:&dyn Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    use crate::blob::Function::*;
    use LogicalType::*;
    if !f.accepts_arity(args.len()){return Err(error("invalid predicate arity"));}
    let mut bound=Vec::with_capacity(args.len());
    let mut domains=Vec::new();
    for e in args{
        let b=conditional_value(e,types,resolve)?;
        if !matches!(e,Scalar::Literal(None)){domains.push(b.ty);}
        bound.push(b);
    }
    let ty=if matches!(f,LikeMatch(..)){
        if domains.iter().any(|&t|t!=Varchar){return Err(error("LIKE requires VARCHAR operands"));}
        Varchar
    }else{
        let t=conditional_domain(&domains)?;
        if !(integer_type(t)||numeric_type(t)||matches!(t,Boolean|Varchar|Blob|Uuid|Date|Time|Timestamp|TimestampS|TimestampMs|TimestampNs|TimestampTz)){
            return Err(error("advanced comparison unsupported for this domain"));
        }
        t
    };
    let args=bound.into_iter().zip(args).map(|(b,e)|conditional_cast(b,e,ty,types,resolve))
        .collect::<Result<Vec<_>,_>>()?;
    Ok(Bound{ty:Boolean,kind:Kind::BinaryCall(f,args)})
}
fn advanced_compare(ty:LogicalType,a:&[Column],b:&[Column],i:usize,dictionary:&Dictionary)
    ->Result<Option<std::cmp::Ordering>,QueryError>{
    let (Some(x),Some(y))=(a[0].get(i),b[0].get(i))else{return Ok(None);};
    let order=match ty{
        LogicalType::Varchar=>dictionary.get(x).ok_or(QueryError::InvalidBindings)?
            .cmp(dictionary.get(y).ok_or(QueryError::InvalidBindings)?),
        LogicalType::Blob=>dictionary.get_blob(x).ok_or(QueryError::InvalidBindings)?
            .cmp(dictionary.get_blob(y).ok_or(QueryError::InvalidBindings)?),
        _=>{
            // Fixed common numeric/temporal domains use ordered
            // physical coordinates. Wide low lanes are biased.
            let mut cmp=x.cmp(&y);
            for (l,r) in a.iter().zip(b).skip(1){
                let l=l.get(i).ok_or(QueryError::InvalidBindings)?;
                let r=r.get(i).ok_or(QueryError::InvalidBindings)?;
                if cmp==std::cmp::Ordering::Equal{cmp=l.cmp(&r);}
            }
            cmp
        }
    };
    Ok(Some(order))
}
fn predicate_not(v:Option<bool>,neg:bool)->Option<bool>{v.map(|v|v!=neg)}
fn predicate_and(a:Option<bool>,b:Option<bool>)->Option<bool>{
    match (a,b){
        (Some(false),_)|(_,Some(false))=>Some(false),
        (Some(true),Some(true))=>Some(true),
        _=>None,
    }
}
fn eval_advanced_predicate(f:crate::blob::Function,args:&[Bound],inputs:&[Vec<Column>],
    n:usize,work:&mut usize,dictionary:&Dictionary)->Result<Vec<Column>,QueryError>{
    use crate::blob::Function::*;
    use std::cmp::Ordering::{Equal,Less,Greater};
    let ty=args[0].ty;
    if let Quantified(op,all,empty)=f{
        return eval_quantified(op,all,empty,ty,inputs,n,work,dictionary);
    }
    charge(work,n,inputs.len().checked_mul(wide::width(&[ty])).ok_or(QueryError::Overflow)?)?;
    let mut values=Vec::with_capacity(n);
    let mut patterns=BTreeMap::<(i64,Option<i64>),crate::text::PatternPlan>::new();
    let mut matches=BTreeMap::<(i64,i64,Option<i64>),bool>::new();
    for i in 0..n{
        let cmp=|j:usize|advanced_compare(ty,inputs[0].as_slice(),inputs[j].as_slice(),i,dictionary);
        let value=match f{
            DistinctFrom(not)=>{
                let a=inputs[0][0].get(i);let b=inputs[1][0].get(i);
                let same=match (a,b){
                    (None,None)=>true,(None,Some(_))|(Some(_),None)=>false,
                    _=>cmp(1)?==Some(Equal),
                };
                Some(if not{same}else{!same})
            }
            Between(neg)=>{
                let lo=cmp(1)?.map(|v|v!=Less);
                let hi=cmp(2)?.map(|v|v!=Greater);
                predicate_not(predicate_and(lo,hi),neg)
            }
            TupleIn(neg)=>{
                let mut found=false;let mut unknown=false;
                for j in 1..inputs.len(){
                    match cmp(j)?{
                        Some(Equal)=>{found=true;break;}
                        Some(_)=>{},
                        None=>unknown=true,
                    }
                }
                predicate_not(if found{Some(true)}else if unknown{None}else{Some(false)},neg)
            }
            LikeMatch(insensitive,neg)=>{
                let ids=(inputs[0][0].get(i),inputs[1][0].get(i));
                let esc=if inputs.len()==3{
                    match inputs[2][0].get(i){Some(v)=>Some(v),None=>{values.push(None);continue;}}
                }else{None};
                if let (Some(v),Some(p))=ids{
                    let key=(v,p,esc);
                    if let Some(&answer)=matches.get(&key){Some(answer!=neg)}
                    else{
                        let value=dictionary.get(v).ok_or(QueryError::InvalidBindings)?;
                        let pattern=dictionary.get(p).ok_or(QueryError::InvalidBindings)?;
                        if pattern.len()>4096{return Err(QueryError::JoinOutputLimit);}
                        let escape=if let Some(id)=esc{
                            let text=dictionary.get(id).ok_or(QueryError::InvalidBindings)?;
                            let mut chars=text.chars();let first=chars.next();
                            if chars.next().is_some(){return Err(QueryError::ScalarData("ESCAPE requires zero or one character".into()));}
                            first
                        }else{None};
                        let kind=if insensitive{crate::sql::PatternKind::ILike}else{crate::sql::PatternKind::Like};
                        charge(work,value.len().checked_add(1).ok_or(QueryError::Overflow)?,1)?;
                        if !patterns.contains_key(&(p,esc)){
                            // Bounded retained plans, no unbounded
                            // regex cache for high-cardinality patterns.
                            charge(work,pattern.len().checked_add(1).ok_or(QueryError::Overflow)?,16)?;
                            let plan=crate::text::PatternPlan::compile(kind,pattern,escape)
                                .map_err(|_|QueryError::InvalidBindings)?;
                            if patterns.len()>=8{patterns.clear();}
                            patterns.insert((p,esc),plan);
                        }
                        let answer=patterns.get(&(p,esc)).ok_or(QueryError::InvalidBindings)?.matches(value);
                        if matches.len()<1024{matches.insert(key,answer);}
                        Some(answer!=neg)
                    }
                }else{None}
            }
            _=>return Err(QueryError::InvalidBindings),
        };
        values.push(value.map(i64::from));
    }
    Ok(vec![crate::representation::choose(values)])
}


// The prepared RHS consists exclusively of statement constants.
// Convert to a common domain in the binder FIRST, then summarize;
// reducing before coercion could be wrong for mixed exact/float inputs.
fn eval_quantified(op:crate::predicate::Compare,all:bool,empty:bool,ty:LogicalType,
    inputs:&[Vec<Column>],n:usize,work:&mut usize,dictionary:&Dictionary)->Result<Vec<Column>,QueryError>{
    use crate::predicate::Compare::*;
    use std::cmp::Ordering::{Equal,Less,Greater};
    if n==0{return Ok(vec![Column::constant(None,0)]);}
    if empty{return Ok(vec![Column::constant(Some(i64::from(all)),n)]);}
    let width=wide::width(&[ty]);
    charge(work,inputs.len(),width.saturating_mul(16))?;
    charge(work,n,width.saturating_mul(16))?;
    let mut has_null=false;
    let mut keys=std::collections::BTreeSet::<Vec<i64>>::new();
    let mut extremum:Option<usize>=None;
    let ordered=matches!(op,Lt|Le|Gt|Ge);
    let want_min=matches!(op,Gt|Ge)!=all;
    for j in 1..inputs.len(){
        if inputs[j][0].get(0).is_none(){has_null=true;continue;}
        if ordered{
            if let Some(k)=extremum{
                let cmp=advanced_compare(ty,&inputs[j],&inputs[k],0,dictionary)?.ok_or(QueryError::InvalidBindings)?;
                if (want_min&&cmp==Less)||(!want_min&&cmp==Greater){extremum=Some(j);}
            }else{extremum=Some(j);}
        }else{
            let key=inputs[j].iter().map(|c|c.get(0).ok_or(QueryError::InvalidBindings)).collect::<Result<Vec<_>,_>>()?;
            keys.insert(key);
        }
    }
    let mut values=Vec::with_capacity(n);
    for i in 0..n{
        if inputs[0][0].get(i).is_none(){values.push(None);continue;}
        let decisive=if ordered{
            match extremum{
                None=>None,
                Some(j)=>{
                    let cmp=advanced_compare(ty,&inputs[0],&inputs[j],i,dictionary)?.ok_or(QueryError::InvalidBindings)?;
                    Some(match op{Lt=>cmp==Less,Le=>cmp!=Greater,Gt=>cmp==Greater,Ge=>cmp!=Less,_=>unreachable!()})
                }
            }
        }else if keys.is_empty(){None}else{
            let key=inputs[0].iter().map(|c|c.get(i).ok_or(QueryError::InvalidBindings)).collect::<Result<Vec<_>,_>>()?;
            let present=keys.contains(&key);
            Some(match (op,all){
                (Eq,false)=>present,(Eq,true)=>present&&keys.len()==1,
                (Ne,false)=>!present||keys.len()>1,(Ne,true)=>!present,
                _=>unreachable!(),
            })
        };
        // ANY is settled by TRUE; ALL is settled by FALSE. Otherwise
        // a NULL RHS leaves the answer unknown, including all-NULL sets.
        let result=if decisive==Some(!all){Some(!all)}
            else if has_null{None}else{Some(all)};
        values.push(result.map(i64::from));
    }
    Ok(vec![crate::representation::choose(values)])
}


#[cfg(test)]
mod typed_boolean_identity_tests {
    use super::*;
    #[test]
    fn typed_boolean_identity_and_null_keep_domain(){
        let mut db=Database::default();
        db.execute("CREATE TABLE tb(v DOUBLE, b BOOLEAN)").unwrap();
        db.execute("INSERT INTO tb VALUES (1.0,true),(2.0,false),(3.0,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(b AS BOOLEAN),CAST(NULL AS BOOLEAN) FROM tb ORDER BY v").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Boolean(true),Value::Null],vec![Value::Boolean(false),Value::Null],vec![Value::Null,Value::Null]]);
    }
}


#[cfg(test)]
mod interval_typed_aggregate_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn interval_distinct_aggregates_and_typed_group_share_equivalence(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x INTERVAL,n BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('1 month',1),('30 days',3),('26 days',4),('1 month -4 days',6),(NULL,8)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT x),COUNT(DISTINCT CAST(x AS INTERVAL)),COUNT(x) FROM a"),
            vec![vec![Value::Count(2),Value::Count(2),Value::Count(4)]]);
        let result=rows(&mut db,"SELECT x,AVG(n),COUNT(DISTINCT n) FROM a GROUP BY x ORDER BY x NULLS LAST");
        assert_eq!(result.len(),3);
        assert_eq!(&result[0][1..],&[Value::float(5.0),Value::Count(2)]);
        assert_eq!(&result[1][1..],&[Value::float(2.0),Value::Count(2)]);
        assert_eq!(&result[2][1..],&[Value::float(8.0),Value::Count(1)]);
    }
    #[test]
    fn uuid_and_timestamp_distinct_use_logical_values(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(u UUID,t TIMESTAMP)").unwrap();
        db.execute("INSERT INTO a VALUES ('00000000-0000-0000-0000-000000000001','1970-01-01 00:00:00'),('00000000-0000-0000-0000-000000000001','1970-01-01 00:00:01'),(NULL,NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT u),COUNT(DISTINCT t) FROM a"),vec![vec![Value::Count(1),Value::Count(2)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT u) FROM a WHERE t IS NULL"),vec![vec![Value::Count(0)]]);
    }
}


#[cfg(test)]
mod constant_join_operand_tests{
    use super::*;
    #[test]
    fn typed_constant_is_bound_once_with_original_domain(){
        let cast=|s:Scalar,t:LogicalType|Scalar::Cast(Box::new(s),t,false);
        assert_eq!(constant_join_operand(&cast(Scalar::Literal(Some(7)),LogicalType::BigInt)).unwrap(),Some((Value::Integer(7),LogicalType::BigInt)));
        assert_eq!(constant_join_operand(&cast(Scalar::Literal(None),LogicalType::Varchar)).unwrap(),Some((Value::Null,LogicalType::Varchar)));
        let v=cast(Scalar::TextLiteral("1969-12-31 23:59:59.999".into()),LogicalType::TimestampMs);
        assert_eq!(constant_join_operand(&v).unwrap(),Some((Value::TimestampMs(-1),LogicalType::TimestampMs)));
        let v=cast(Scalar::TextLiteral("1 month -4 days".into()),LogicalType::Interval);
        assert_eq!(constant_join_operand(&v).unwrap(),Some((Value::Interval(crate::temporal::Interval{months:1,days:-4,micros:0}),LogicalType::Interval)));
        let v=cast(Scalar::Column(Name{qualifier:None,column:"x".into()}),LogicalType::BigInt);
        assert!(constant_join_operand(&v).unwrap().is_none());
    }
}

#[cfg(test)]
mod fixed_width_bit_count_sql_tests{
    use super::*;
    #[test]
    fn signed_widths_and_bitstrings(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT bit_count(31),bit_count((-1)::TINYINT),bit_count((-1)::SMALLINT),bit_count((-1)::INTEGER),bit_count((-1)::BIGINT),bit_count('10101'::BIT),bit_count(NULL::BIGINT)").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(5),Value::Integer(8),Value::Integer(16),Value::Integer(32),Value::Integer(64),Value::Integer(3),Value::Null]]);
    }
}

#[cfg(test)]
mod integer_bit_operator_sql_tests{
    use super::*;
    #[test]
    fn integer_and_bitstring_dispatch_and_wide_values(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT 6 & 3, 6 | 3, xor(6,3), ~6, 1 << 10, (-8) >> 2, 1 >> 32, bit_count(255::UTINYINT),bit_count((-1)::HUGEINT)").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Integer(7),Value::Integer(5),Value::Integer(-7),Value::Integer(1024),Value::Integer(-2),Value::Integer(0),Value::Integer(8),Value::Integer(-128)]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT ~(0::UHUGEINT),1::UHUGEINT << 127,1::HUGEINT << 126,bit_count(1::HUGEINT << 126),6 & NULL").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Unsigned(u128::MAX),Value::Unsigned(1u128<<127),Value::Integer(1i128<<126),Value::Integer(1),Value::Null]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT bit_count('1010'::BIT << 1),bit_count('1010'::BIT >> 1)").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)]]);
        assert!(db.execute("SELECT 1::HUGEINT << 127").is_err());
        assert!(db.execute("SELECT (-1) << 1").is_err());
        assert!(db.execute("SELECT 1 << (-1)").is_err());
    }
    #[test]
    fn integer_bitwise_column_domain_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE bit_ops(id BIGINT, x UTINYINT, y UTINYINT)").unwrap();
        db.execute("INSERT INTO bit_ops VALUES (1,240,15),(2,NULL,3),(3,7,5)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x & y,x | y,xor(x,y),~x,x & 15 FROM bit_ops ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![
            vec![Value::Integer(0),Value::Integer(255),Value::Integer(255),Value::Integer(15),Value::Integer(0)],
            vec![Value::Null;5],
            vec![Value::Integer(5),Value::Integer(7),Value::Integer(2),Value::Integer(248),Value::Integer(7)],
        ]);
    }
}

#[cfg(test)]
mod extended_calendar_sql_tests{
    use super::*;
    #[test]
    fn epoch_constructor_roundtrips_and_calendar_names(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT epoch_ms(make_timestamp_ms(-123)),epoch_ms(epoch_ms(123::BIGINT)),epoch_ns(make_timestamp_ns(-123456789)),epoch_us(TIME '00:00:01.234567'),dayname(DATE '1970-01-01'),monthname(DATE '2024-02-29'),dayname(NULL::DATE),monthname(DATE 'infinity')").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(-123),Value::Integer(123),Value::Integer(-123456789),Value::Integer(1234567),Value::Text("Thursday".into()),Value::Text("February".into()),Value::Null,Value::Null]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT julian(DATE '1970-01-01') = 2440588.0,julian(TIMESTAMP '1970-01-01 12:00:00') = 2440588.5").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Boolean(true),Value::Boolean(true)]]);
        assert!(db.execute("SELECT make_timestamp_ms(9223372036854775807)").is_err());
    }
    #[test]
    fn calendar_names_on_nullable_columns(){
        let mut db=Database::default();
        db.execute("CREATE TABLE cal(id BIGINT, d DATE)").unwrap();
        db.execute("INSERT INTO cal VALUES (1,'2024-02-29'),(2,NULL),(3,'2024-03-01')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT dayname(d),monthname(d),dayofmonth(d) FROM cal ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("Thursday".into()),Value::Text("February".into()),Value::Integer(29)],vec![Value::Null;3],vec![Value::Text("Friday".into()),Value::Text("March".into()),Value::Integer(1)]]);
    }
}

#[cfg(test)]
mod extended_temporal_part_sql_tests{
    use super::*;
    #[test]
    fn exact_precision_and_calendar_parts(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT nanosecond(make_timestamp_ns(-1)),microsecond(make_timestamp_ns(-1)),year(make_timestamp_ns(-1)),century(DATE '2000-01-01'),century(DATE '2001-01-01'),millennium(DATE '2001-01-01'),decade(DATE '2024-01-01'),era(DATE '2024-01-01'),hour(DATE '2024-01-01'),year(NULL)").unwrap()else{panic!("rows");};
        let mut expected=vec![59_999_999_999,59_999_999,1969,20,21,3,202,1,0].into_iter().map(Value::Integer).collect::<Vec<_>>();
        expected.push(Value::Null);
        assert_eq!(rows,vec![expected]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(date_trunc('century',DATE '2024-06-02') AS VARCHAR),CAST(date_trunc('decade',DATE '2024-06-02') AS VARCHAR)").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("2000-01-01 00:00:00".into()),Value::Text("2020-01-01 00:00:00".into())]]);
    }
    #[test]
    fn interval_components_over_nullable_columns(){
        let mut db=Database::default();
        db.execute("CREATE TABLE intervals_parts(id BIGINT, v INTERVAL)").unwrap();
        db.execute("INSERT INTO intervals_parts VALUES (1,INTERVAL '14 months 3 days 3661234567 microseconds'),(2,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT year(v),month(v),day(v),hour(v),minute(v),microsecond(v),nanosecond(v) FROM intervals_parts ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![1,2,3,1,1,1234567,1234567000].into_iter().map(Value::Integer).collect::<Vec<_>>(),vec![Value::Null;7]]);
    }
}

#[cfg(test)]
mod extended_temporal_diff_trunc_sql_tests{
    use super::*;
    #[test]
    fn large_unit_boundaries_and_null_coercion(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT date_diff('century',DATE '1999-12-31',DATE '2000-01-01'),date_sub('century',DATE '1999-12-31',DATE '2000-01-01'),date_diff('millennium',DATE '1999-12-31',DATE '2000-01-01'),date_diff('decade',DATE '1999-12-31',DATE '2000-01-01'),date_sub('isoyear',DATE '2020-01-01',DATE '2021-01-01'),date_diff('epoch',make_timestamp_ms(0),make_timestamp_ms(2000)),date_diff('microsecond',make_timestamp_ns(0),make_timestamp_ns(1000)),date_diff('day',NULL,DATE '2020-01-01')").unwrap()else{panic!("rows");};
        let mut expected=vec![1,0,1,1,1,2,1].into_iter().map(Value::Integer).collect::<Vec<_>>();
        expected.push(Value::Null);assert_eq!(rows,vec![expected]);
    }
    #[test]
    fn interval_truncation_remains_two_lane_and_nullable(){
        let mut db=Database::default();
        db.execute("CREATE TABLE trunc_intervals(id BIGINT, v INTERVAL)").unwrap();
        db.execute("INSERT INTO trunc_intervals VALUES (1,INTERVAL '14 months 9 days 3661234567 microseconds'),(2,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT month(date_trunc('year',v)),year(date_trunc('year',v)),day(date_trunc('week',v)),hour(date_trunc('hour',v)),minute(date_trunc('hour',v)),typeof(date_trunc('day',v)) FROM trunc_intervals ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(&rows[0][..5],&[Value::Integer(0),Value::Integer(1),Value::Integer(7),Value::Integer(1),Value::Integer(0)]);
        assert_eq!(&rows[1][..5],&[const {Value::Null};5]);
    }
}

#[cfg(test)]
mod dynamic_temporal_unit_sql_tests{
    use super::*;
    #[test]
    fn varying_units_and_nulls_share_native_calendar_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE dynamic_dates(id BIGINT, u VARCHAR, d DATE, e DATE)").unwrap();
        db.execute("INSERT INTO dynamic_dates VALUES (1,'year','1999-12-31','2000-01-01'),(2,'month','2024-01-31','2024-02-29'),(3,NULL,'2024-01-01','2024-02-01'),(4,'day',NULL,'2024-01-01')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT date_part(u,d),date_diff(u,d,e),date_sub(u,d,e),year(date_trunc(u,d)) FROM dynamic_dates ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1999),Value::Integer(1),Value::Integer(0),Value::Integer(1999)],vec![Value::Integer(1),Value::Integer(1),Value::Integer(1),Value::Integer(2024)],vec![Value::Null;4],vec![Value::Null;4]]);
        assert!(db.execute("SELECT date_part(concat('bad','unit'),DATE '2024-01-01')").is_err());
    }
    #[test]
    fn computed_units_and_interval_truncation(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT date_part(concat('mo','nth'),DATE '2024-02-29'),date_diff(concat('da','y'),DATE '2024-01-01',DATE '2024-01-03'),day(date_trunc(concat('we','ek'),INTERVAL '9 days 1 hour')),date_part(NULL,DATE '2024-01-01'),date_diff(NULL,DATE '2024-01-01',DATE '2024-02-01')").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Integer(2),Value::Integer(7),Value::Null,Value::Null]]);
    }
}

#[cfg(test)]
mod interval_constructor_sql_tests{
    use super::*;
    #[test]
    fn interval_constructor_families_and_epoch_seconds(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT year(to_millennia(1)),year(to_centuries(1)),year(to_decades(1)),year(to_years(2)),month(to_quarters(2)),month(to_months(5)),day(to_weeks(2)),day(to_days(-3)),hour(to_hours(25)),minute(to_minutes(2)),microsecond(to_seconds(-1.25)),microsecond(to_milliseconds(1.25)),microsecond(to_microseconds(7)),epoch_us(to_timestamp(-1.25))").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![1000,100,10,2,6,5,14,-3,25,2,-1250000,1250,7,-1250000].into_iter().map(Value::Integer).collect::<Vec<_>>()]);
        assert!(db.execute("SELECT to_years(2147483647)").is_err());
        assert!(db.execute("SELECT to_hours(9223372036854775807)").is_err());
    }
    #[test]
    fn nullable_columns_normalize_and_keep_calendar_components(){
        let mut db=Database::default();
        db.execute("CREATE TABLE interval_quantity(id BIGINT, n BIGINT)").unwrap();
        db.execute("INSERT INTO interval_quantity VALUES (1,31),(2,NULL),(3,-31)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT month(normalized_interval(to_days(n))),day(normalized_interval(to_days(n))),day(to_days(n)),epoch_us(to_timestamp(n)) FROM interval_quantity ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(1),Value::Integer(31),Value::Integer(31000000)],vec![Value::Null;4],vec![Value::Integer(-1),Value::Integer(-1),Value::Integer(-31),Value::Integer(-31000000)]]);
    }
}

#[cfg(test)]
mod time_bucket_sql_tests{
    use super::*;
    #[test]
    fn date_and_timestamp_grids(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(time_bucket(INTERVAL '1 week',DATE '2000-01-02') AS VARCHAR),CAST(time_bucket(INTERVAL '2 months',DATE '2024-04-15') AS VARCHAR),CAST(time_bucket(INTERVAL '2 months',DATE '2024-04-15',DATE '2024-02-20') AS VARCHAR),epoch_us(time_bucket(INTERVAL '10 microseconds',make_timestamp(-1),make_timestamp(0))),epoch_us(time_bucket(INTERVAL '10 microseconds',make_timestamp(12),INTERVAL '3 microseconds'))").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("1999-12-27".into()),Value::Text("2024-03-01".into()),Value::Text("2024-04-01".into()),Value::Integer(-10),Value::Integer(3)]]);
        for q in ["SELECT time_bucket(INTERVAL '0 days',DATE '2024-01-01')","SELECT time_bucket(INTERVAL '1 month 1 day',DATE '2024-01-01')"]{
            assert!(db.execute(q).is_err());
        }
    }
    #[test]
    fn varying_widths_and_nullable_anchors(){
        let mut db=Database::default();
        db.execute("CREATE TABLE buckets(id BIGINT, w INTERVAL, d DATE, origin DATE)").unwrap();
        db.execute("INSERT INTO buckets VALUES (1,INTERVAL '1 month',DATE '2024-05-17',DATE '2024-01-01'),(2,INTERVAL '1 week',DATE '2024-05-17',DATE '2024-05-13'),(3,NULL,DATE '2024-05-17',DATE '2024-01-01'),(4,INTERVAL '1 day',DATE '2024-05-17',NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(time_bucket(w,d,origin) AS VARCHAR) FROM buckets ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("2024-05-01".into())],vec![Value::Text("2024-05-13".into())],vec![Value::Null],vec![Value::Null]]);
    }
}

#[cfg(test)]
mod utc_timestamp_sql_tests{
    use super::*;
    #[test]
    fn zoned_construction_extraction_and_grids(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT epoch_us(make_timestamptz(-1)),epoch_us(make_timestamptz(1970,1,1,0,0,0.25)),epoch_us(make_timestamptz(1970,1,1,0,0,0.25,'UTC')),year(TIMESTAMPTZ '2024-01-01 01:30:00+02'),hour(TIMESTAMPTZ '2024-01-01 01:30:00+02'),timezone(TIMESTAMPTZ '2024-01-01 01:30:00+02'),epoch_us(time_bucket(INTERVAL '1 hour',make_timestamptz(3700000000),'UTC')),epoch_us(date_trunc('hour',make_timestamptz(3700000000))),date_diff('hour',make_timestamptz(0),make_timestamptz(3700000000))").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![-1,250000,250000,2023,23,0,3600000000,3600000000,1].into_iter().map(Value::Integer).collect::<Vec<_>>()]);
    }
    #[test]
    fn zone_conversion_nulls_and_explicit_rejection(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT epoch_us(timezone('UTC',TIMESTAMP '1970-01-01 00:00:01')),epoch_us(TIMESTAMPTZ '1970-01-01 01:00:00+01' AT TIME ZONE 'UTC'),epoch_us(timezone(NULL,TIMESTAMP '1970-01-01')),epoch_us(time_bucket(INTERVAL '1 hour',make_timestamptz(1),NULL))").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1000000),Value::Integer(0),Value::Null,Value::Null]]);
        assert!(db.execute("SELECT timezone('Europe/Berlin',TIMESTAMP '2024-01-01')").is_err());
        assert!(db.execute("SELECT time_bucket(INTERVAL '1 day',make_timestamptz(0),'Europe/Berlin')").is_err());
    }
}

#[cfg(test)]
mod symbolic_age_sql_tests{
    use super::*;
    #[test]
    fn calendar_age_and_interval_epoch_overloads(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT month(age(DATE '2024-02-29',DATE '2024-01-31')),day(age(DATE '2024-02-29',DATE '2024-01-31')),day(age(DATE '2024-01-31',DATE '2024-02-29')),hour(age(TIMESTAMP '2024-02-29 12:00:00',TIMESTAMP '2024-01-31 13:00:00')),epoch_us(INTERVAL '12 months'),epoch_ms(INTERVAL '1 day -1 microseconds'),epoch_ns(INTERVAL '1 microsecond'),day(age(NULL,DATE '2024-01-01'))").unwrap()else{panic!("rows");};
        let mut expected=vec![0,29,-29,23,31104000000000,86400000,1000].into_iter().map(Value::Integer).collect::<Vec<_>>();
        expected.push(Value::Null);
        assert_eq!(rows,vec![expected]);
    }
    #[test]
    fn age_over_nullable_calendar_columns(){
        let mut db=Database::default();
        db.execute("CREATE TABLE age_dates(id BIGINT, a DATE, b DATE)").unwrap();
        db.execute("INSERT INTO age_dates VALUES (1,DATE '2025-03-01',DATE '2024-03-01'),(2,NULL,DATE '2024-03-01'),(3,DATE '2024-03-01',DATE '2024-03-01')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT year(age(a,b)),day(age(a,b)),epoch_us(age(a,b)) FROM age_dates ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(0),Value::Integer(31104000000000)],vec![Value::Null;3],vec![Value::Integer(0);3]]);
    }
}

#[cfg(test)]
mod stable_clock_sql_tests{
    use super::*;
    #[test]
    fn transaction_clock_aliases_and_unary_age(){
        let mut db=Database::default();
        db.execute("BEGIN").unwrap();
        let ResultSet::Rows{rows:before,..}=db.execute("SELECT epoch_us(now()),epoch_us(transaction_timestamp()),epoch_us(get_current_timestamp()),epoch_us(current_timestamp),epoch_us(localtimestamp),epoch_us(localtime),epoch_us(current_time),CAST(today() AS VARCHAR),CAST(current_date AS VARCHAR),year(age(current_date)),day(age(current_date)),epoch_us(age(current_date))").unwrap()else{panic!("rows");};
        let row=&before[0];
        assert!(row[..5].iter().all(|v|v==&row[0]));
        assert_eq!(row[5],row[6]);
        assert_eq!(row[7],row[8]);
        assert_eq!(&row[9..],&[const {Value::Integer(0)};3]);
        let ResultSet::Rows{rows:after,..}=db.execute("SELECT epoch_us(now())").unwrap()else{panic!("rows");};
        assert_eq!(after[0][0],row[0]);
        db.execute("COMMIT").unwrap();
    }
    #[test]
    fn clock_is_constant_across_rows_and_age_null_propagates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE clock_rows(id BIGINT, d DATE)").unwrap();
        db.execute("INSERT INTO clock_rows VALUES (1,DATE '2020-01-01'),(2,NULL),(3,DATE '2020-01-01')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT epoch_us(now()),epoch_us(age(d)),epoch_us(now()) FROM clock_rows ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows.len(),3);
        assert!(rows.iter().all(|r|r[0]==rows[0][0]&&r[2]==r[0]));
        assert_eq!(rows[1][1],Value::Null);
        assert_eq!(rows[0][1],rows[2][1]);
    }
}

#[cfg(test)]
mod interval_scale_sql_tests{
    use super::*;
    #[test]
    fn integer_and_fractional_scaling_and_division(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT month(INTERVAL '1 month' * 3),day(3 * INTERVAL '2 days'),day(INTERVAL '1 month' * 0.5),hour(INTERVAL '1 day' / 2),microsecond(INTERVAL '5 microseconds' * 0.5),day(-INTERVAL '2 days'),day(INTERVAL '2 days' / 0),day(INTERVAL '2 days' * NULL)").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(6),Value::Integer(15),Value::Integer(12),Value::Integer(2),Value::Integer(-2),Value::Null,Value::Null]]);
        assert!(db.execute("SELECT INTERVAL '2147483647 months' * 2").is_err());
    }
    #[test]
    fn nullable_columns_keep_two_lanes(){
        let mut db=Database::default();
        db.execute("CREATE TABLE interval_scaling(id BIGINT, v INTERVAL, n BIGINT)").unwrap();
        db.execute("INSERT INTO interval_scaling VALUES (1,INTERVAL '2 months 4 days',2),(2,NULL,3),(3,INTERVAL '2 months',NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT month(v*n),day(n*v),month(v/n) FROM interval_scaling ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(4),Value::Integer(8),Value::Integer(1)],vec![Value::Null;3],vec![Value::Null;3]]);
    }
}

#[cfg(test)]
mod temporal_extrema_and_infinity_sql_tests{
    use super::*;
    #[test]
    fn temporal_infinity_predicates_and_numeric_dispatch(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT isfinite(DATE '2024-01-01'),isinf(DATE 'infinity'),isinf(DATE '-infinity'),isfinite(TIMESTAMP 'infinity'),isinf(TIMESTAMP '2024-01-01'),isfinite(TIMESTAMPTZ '1970-01-01 00:00:00+00'),isinf(NULL::DATE),isfinite(1.0)").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Boolean(true),Value::Boolean(true),Value::Boolean(true),Value::Boolean(false),Value::Boolean(false),Value::Boolean(true),Value::Null,Value::Boolean(true)]]);
    }
    #[test]
    fn ordered_temporal_extrema_preserve_null_and_infinity(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(greatest(DATE '2024-01-01',NULL,DATE 'infinity') AS VARCHAR),CAST(least(DATE '2024-01-01',DATE '-infinity') AS VARCHAR),epoch_us(greatest(DATE '1970-01-01',TIMESTAMP '1970-01-01 00:00:01')),epoch_ns(least(make_timestamp_ns(3),make_timestamp_ns(2))),greatest(NULL::DATE,NULL::DATE)").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("infinity".into()),Value::Text("-infinity".into()),Value::Integer(1_000_000),Value::Integer(2),Value::Null]]);
        assert!(db.execute("SELECT greatest(DATE '2024-01-01',1)").is_err());
    }
    #[test]
    fn aliases_and_temporal_extrema_on_columns(){
        let mut db=Database::default();
        db.execute("CREATE TABLE temporal_bounds(id BIGINT, a DATE, b DATE)").unwrap();
        db.execute("INSERT INTO temporal_bounds VALUES (1,DATE '2024-02-29',DATE '2024-03-01'),(2,NULL,DATE '2024-01-01'),(3,DATE 'infinity',NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT date_part('YR',least(a,b)),date_part('mon',least(a,b)),date_diff('d',a,b),isinf(greatest(a,b)) FROM temporal_bounds ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2024),Value::Integer(2),Value::Integer(1),Value::Boolean(false)],vec![Value::Integer(2024),Value::Integer(1),Value::Null,Value::Boolean(false)],vec![Value::Null,Value::Null,Value::Null,Value::Boolean(true)]]);
    }
}

#[cfg(test)]
mod temporal_conditional_compatibility_tests{
    use super::*;
    #[test]
    fn temporal_common_domain_preserves_precision_and_disallows_unrelated_types(){
        use LogicalType::*;
        assert_eq!(temporal_common_domain(&[Date,Timestamp]),Some(Timestamp));
        assert_eq!(temporal_common_domain(&[TimestampMs,TimestampNs]),Some(TimestampNs));
        assert_eq!(temporal_common_domain(&[Date,TimestampTz]),Some(TimestampTz));
        assert_eq!(temporal_common_domain(&[Time,Time]),Some(Time));
        assert_eq!(temporal_common_domain(&[Date,Time]),None);
        assert_eq!(temporal_common_domain(&[Integer,Date]),None);
    }
    #[test]
    fn temporal_case_coalesce_and_nullif(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT epoch_us(coalesce(NULL::DATE,TIMESTAMP '1970-01-01 00:00:01')),epoch_us(CASE WHEN true THEN DATE '1970-01-02' ELSE TIMESTAMP '1970-01-01' END),CASE DATE '2024-01-01' WHEN TIMESTAMP '2024-01-01' THEN 1 ELSE 0 END,nullif(DATE '2024-01-01',DATE '2024-01-01'),epoch_ns(coalesce(NULL::TIMESTAMP_MS,make_timestamp_ns(7)))").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1000000),Value::Integer(86400000000),Value::Integer(1),Value::Null,Value::Integer(7)]]);
        assert!(db.execute("SELECT coalesce(DATE '2024-01-01',TIME '12:00:00')").is_err());
    }
}
