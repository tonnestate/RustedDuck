//! Typed numeric expression binding. No arithmetic on encoded float keys.
use super::{error,DatabaseError,Dictionary,LogicalType,Value,wide};
use crate::expression::Arithmetic;
use crate::numeric::{self,Decimal,DecimalType};
use crate::optimizer::ColumnRef;
use crate::predicate::PredicateBlock;
use crate::query::QueryError;
use crate::sql::{Item,Name,Scalar};

#[derive(Clone,PartialEq,Eq)]
enum Expr{
    Column(usize),Literal(Value),Cast(Box<Bound>,bool),
    Binary(Arithmetic,Box<Bound>,Box<Bound>),
}
#[derive(Clone,PartialEq,Eq)]
pub(super) struct Bound{pub ty:LogicalType,expr:Expr}

fn decimal_type(w:u8,s:u8)->Result<DecimalType,DatabaseError>{
    DecimalType::new(w,s).map_err(|_|error("decimal expression exceeds precision 38"))
}
fn literal(v:Value,ty:LogicalType)->Bound{Bound{ty,expr:Expr::Literal(v)}}
fn cast(input:Bound,ty:LogicalType,try_cast:bool)->Bound{
    if input.ty==ty{return input;}
    Bound{ty,expr:Expr::Cast(Box::new(input),try_cast)}
}
fn is_integer(t:LogicalType)->bool{
    t.signed()||t.unsigned()||matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt)
}
fn is_number(t:LogicalType)->bool{is_integer(t)||t.is_decimal()||t.is_float()}
fn integer_decimal(b:Bound)->Result<Bound,DatabaseError>{
    if b.ty.is_decimal(){return Ok(b);}
    let width=match &b.expr{
        Expr::Literal(Value::Integer(n))=>n.unsigned_abs().to_string().len() as u8,
        Expr::Literal(Value::Unsigned(n))=>n.to_string().len() as u8,
        _=>match b.ty{
            LogicalType::TinyInt|LogicalType::UTinyInt=>3,
            LogicalType::SmallInt|LogicalType::USmallInt=>5,
            LogicalType::Integer|LogicalType::UInteger=>10,
            LogicalType::BigInt=>19,LogicalType::UBigInt=>20,
            _=>return Err(error("wide integer requires explicit DECIMAL CAST")),
        }
    };
    Ok(cast(b,LogicalType::Decimal(decimal_type(width,0)?),false))
}
fn real(text:&str)->Result<Bound,DatabaseError>{
    if text.contains('e')||text.contains('E'){
        let k=numeric::literal_key(LogicalType::Double,text).map_err(DatabaseError::Sql)?;
        return Ok(literal(Value::Float(k),LogicalType::Double));
    }
    let raw=text.strip_prefix('-').or_else(||text.strip_prefix('+')).unwrap_or(text);
    let (a,b)=raw.split_once('.').unwrap_or((raw,""));
    let scale=u8::try_from(b.len()).map_err(|_|error("decimal literal scale"))?;
    let width=u8::try_from(a.trim_start_matches('0').len()+b.len()).map_err(|_|error("decimal literal width"))?.max(1);
    let ty=decimal_type(width,scale)?;
    let v=Decimal::parse_exact(ty,text).map_err(|_|error("invalid decimal literal"))?;
    Ok(literal(Value::Decimal(v),LogicalType::Decimal(ty)))
}
pub(super) fn requires(e:&Scalar)->bool{
    match e{
        Scalar::RealLiteral(_)=>true,
        Scalar::Cast(e,t,_)=>t.is_float()||t.is_decimal()||requires(e),
        Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)=>requires(a)||requires(b),
        Scalar::Not(a)=>requires(a),
        _=>false,
    }
}
pub(super) fn items_require(items:&[Item])->bool{
    items.iter().any(|i|match i{Item::Expression(e)|Item::AggregateExpression(_,e)=>requires(e),_=>false})
}
pub(super) fn bind(e:&Scalar,types:&[LogicalType],column:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    Ok(match e{
        Scalar::Column(n)=>{
            let i=column(n)?.column;Bound{ty:types[i],expr:Expr::Column(i)}
        }
        Scalar::Literal(n)=>literal(n.map_or(Value::Null,|n|Value::Integer(i128::from(n))),LogicalType::BigInt),
        Scalar::WideLiteral(n)=>match n{
            wide::Integer::Signed(n)=>literal(Value::Integer(*n),LogicalType::HugeInt),
            wide::Integer::Unsigned(n)=>literal(Value::Unsigned(*n),LogicalType::UHugeInt),
        },
        Scalar::RealLiteral(s)=>real(s)?,
        Scalar::Boolean(v)=>literal(Value::Boolean(*v),LogicalType::Boolean),
        Scalar::Cast(e,t,try_cast)=>{
            let b=bind(e,types,column)?;
            // No approximate float -> decimal/integer path is admitted.
            if b.ty!=*t&&!((is_number(b.ty)&&t.is_float())||
                ((is_integer(b.ty)||b.ty.is_decimal())&&(t.is_decimal()||is_integer(*t)))){
                return Err(error("unsupported numeric CAST"));
            }
            cast(b,*t,*try_cast)
        }
        Scalar::Binary(op,a,b)=>{
            let mut a=bind(a,types,column)?;let mut b=bind(b,types,column)?;
            if matches!(&a.expr,Expr::Literal(Value::Null)){a=literal(Value::Null,b.ty);}
            if matches!(&b.expr,Expr::Literal(Value::Null)){b=literal(Value::Null,a.ty);}
            if a.ty.is_float()||b.ty.is_float(){
                if !is_number(a.ty)||!is_number(b.ty){return Err(error("numeric operands required"));}
                if a.ty.is_decimal()||b.ty.is_decimal(){return Err(error("explicit CAST required for mixed floating/decimal arithmetic"));}
                let ty=if a.ty==LogicalType::Double||b.ty==LogicalType::Double{LogicalType::Double}else{LogicalType::Float};
                Bound{ty,expr:Expr::Binary(*op,Box::new(cast(a,ty,false)),Box::new(cast(b,ty,false)))}
            }else if a.ty.is_decimal()||b.ty.is_decimal(){
                if !is_number(a.ty)||!is_number(b.ty){return Err(error("numeric operands required"));}
                a=integer_decimal(a)?;b=integer_decimal(b)?;
                let (LogicalType::Decimal(l),LogicalType::Decimal(r))=(a.ty,b.ty)else{unreachable!()};
                let (w,s)=match op{
                    Arithmetic::Add|Arithmetic::Subtract=>{
                        let s=l.scale().max(r.scale());
                        ((l.width()-l.scale()).max(r.width()-r.scale())+s+1,s)
                    }
                    Arithmetic::Multiply=>(l.width()+r.width(),l.scale()+r.scale()),
                };
                let ty=LogicalType::Decimal(decimal_type(w,s)?);
                Bound{ty,expr:Expr::Binary(*op,Box::new(a),Box::new(b))}
            }else{
                // Preserve the established integer DAG rather than
                // introduce a competing integer coercion policy.
                return Err(error("integer-only arithmetic in numeric expression path requires explicit DECIMAL or FLOAT CAST"));
            }
        }
        _=>return Err(error("Boolean expressions in numeric projection not yet supported")),
    })
}
fn to_text(v:&Value)->Result<String,QueryError>{
    Ok(match v{
        Value::Integer(n)=>n.to_string(),Value::Unsigned(n)|Value::Count(n)=>n.to_string(),
        Value::Decimal(d)=>d.to_string(),
        _=>return Err(QueryError::InvalidBindings),
    })
}
fn convert(v:Value,t:LogicalType)->Result<Value,QueryError>{
    if v==Value::Null{return Ok(v);}
    if let LogicalType::Decimal(ty)=t{
        return Decimal::parse_rounded(ty,&to_text(&v)?).map(Value::Decimal).map_err(|_|QueryError::Overflow);
    }
    if t.is_float(){
        if let Some(n)=v.as_float(){
            return Ok(Value::float(if t==LogicalType::Float{f64::from(n as f32)}else{n}));
        }
        let k=numeric::literal_key(t,&to_text(&v)?).map_err(|_|QueryError::InvalidBindings)?;
        return Ok(Value::Float(numeric::logical_key(t,k)));
    }
    if is_integer(t){
        let n=match v{
            Value::Decimal(d)=>{
                let ty=DecimalType::new(38,0).expect("integer decimal");
                wide::Integer::Signed(Decimal::parse_rounded(ty,&d.to_string()).map_err(|_|QueryError::Overflow)?.coefficient())
            }
            Value::Integer(n)=>wide::Integer::Signed(n),
            Value::Unsigned(n)|Value::Count(n)=>wide::Integer::Unsigned(n),
            _=>return Err(QueryError::InvalidBindings),
        };
        if t==LogicalType::UHugeInt{return n.as_u128().map(Value::Unsigned).ok_or(QueryError::Overflow);}
        let n=n.as_i128().ok_or(QueryError::Overflow)?;
        let (lo,hi)=t.logical_bounds().ok_or(QueryError::InvalidBindings)?;
        if n<lo||n>hi{return Err(QueryError::Overflow);}
        return Ok(Value::Integer(n));
    }
    Err(QueryError::InvalidBindings)
}
impl Bound{
    pub(super) fn eval(&self,block:&PredicateBlock,types:&[LogicalType],dictionary:&Dictionary,row:usize)->Result<Value,QueryError>{
        Ok(match &self.expr{
            Expr::Column(c)=>super::wide_select::read_value_at(block,types[*c],dictionary,wide::start(types,*c),row),
            Expr::Literal(v)=>v.clone(),
            Expr::Cast(e,try_cast)=>match convert(e.eval(block,types,dictionary,row)?,self.ty){
                Ok(v)=>v,Err(_) if *try_cast=>Value::Null,Err(e)=>return Err(e),
            },
            Expr::Binary(op,a,b)=>{
                let a=a.eval(block,types,dictionary,row)?;let b=b.eval(block,types,dictionary,row)?;
                if a==Value::Null||b==Value::Null{return Ok(Value::Null);}
                if let LogicalType::Decimal(ty)=self.ty{
                    let (Value::Decimal(a),Value::Decimal(b))=(a,b)else{return Err(QueryError::InvalidBindings);};
                    Value::Decimal(a.arithmetic(b,*op,ty).map_err(|_|QueryError::Overflow)?)
                }else{
                    let a=a.as_float().ok_or(QueryError::InvalidBindings)?;
                    let b=b.as_float().ok_or(QueryError::InvalidBindings)?;
                    if self.ty==LogicalType::Float{
                        let (a,b)=(a as f32,b as f32);
                        Value::float(f64::from(match op{Arithmetic::Add=>a+b,Arithmetic::Subtract=>a-b,Arithmetic::Multiply=>a*b}))
                    }else{
                        Value::float(match op{Arithmetic::Add=>a+b,Arithmetic::Subtract=>a-b,Arithmetic::Multiply=>a*b})
                    }
                }
            }
        })
    }
}
pub(super) fn aggregate_type(a:crate::sql::Agg,t:LogicalType)->Result<LogicalType,DatabaseError>{
    use crate::sql::Agg;
    Ok(match a{
        Agg::Count=>LogicalType::BigInt,
        Agg::Sum if t.is_float()=>LogicalType::Double,
        Agg::Sum if t.is_decimal()=>{
            let LogicalType::Decimal(d)=t else{unreachable!()};
            LogicalType::Decimal(decimal_type(38,d.scale())?)
        }
        Agg::Sum if t!=LogicalType::Varchar&&t!=LogicalType::UHugeInt=>LogicalType::HugeInt,
        Agg::Sum=>return Err(error("unsupported SUM domain")),
        Agg::Min|Agg::Max=>t,
    })
}
