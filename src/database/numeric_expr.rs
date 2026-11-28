//! Typed numeric expression binding. No arithmetic on encoded float keys.
use super::{error,DatabaseError,Dictionary,LogicalType,Value,wide};
use crate::expression::Arithmetic;
use crate::numeric::{self,Decimal,DecimalType};
use crate::optimizer::ColumnRef;
use crate::predicate::{Column,PredicateBlock};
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
                // Reuse the narrow scalar binder's literal adoption and
                // common integer domain. No implicit mixed signed/wide type.
                if let Expr::Literal(Value::Integer(n))=&a.expr{
                    if b.ty!=LogicalType::Boolean&&b.ty.accepts_literal(Some(*n)){
                        a=literal(Value::Integer(*n),b.ty);
                    }
                }
                if let Expr::Literal(Value::Integer(n))=&b.expr{
                    if a.ty!=LogicalType::Boolean&&a.ty.accepts_literal(Some(*n)){
                        b=literal(Value::Integer(*n),a.ty);
                    }
                }
                let ty=a.ty.common(b.ty).ok_or_else(||error("unsupported integer arithmetic domain; use CAST"))?;
                Bound{ty,expr:Expr::Binary(*op,Box::new(cast(a,ty,false)),Box::new(cast(b,ty,false)))}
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
// Exact Newton coefficients on the original physical row coordinates.
fn polynomial(c:&Column)->Option<[i128;3]>{
    if c.validity_words().is_some(){return None;}
    if let Some(v)=c.constant_value(){return Some([i128::from(v),0,0]);}
    if let Some((a,b))=c.affine_parameters(){return Some([a.into(),b.into(),0]);}
    c.quadratic_parameters().map(|(a,b,d)|[a.into(),b.into(),d.into()])
}
fn coefficients(p:[i128;3],len:usize)->Option<Column>{
    if len==0{return Some(Column::constant(None,0));}
    if len==1{return Some(Column::constant(Some(i64::try_from(p[0]).ok()?),1));}
    Column::quadratic(i64::try_from(p[0]).ok()?,i64::try_from(p[1]).ok()?,i64::try_from(p[2]).ok()?,len).ok()
}
fn scale_column(c:Column,factor:i64)->Option<Column>{
    if factor==1||c.range().is_none(){return Some(c);}
    let p=polynomial(&c)?;
    coefficients([p[0].checked_mul(factor.into())?,p[1].checked_mul(factor.into())?,p[2].checked_mul(factor.into())?],c.len())
}
fn polynomial_binary(a:Column,b:Column,op:Arithmetic)->Option<Column>{
    if a.len()!=b.len(){return None;}
    if a.range().is_none()||b.range().is_none(){return Some(Column::constant(None,a.len()));}
    let (p,q)=(polynomial(&a)?,polynomial(&b)?);
    let result=match op{
        Arithmetic::Add=>[p[0].checked_add(q[0])?,p[1].checked_add(q[1])?,p[2].checked_add(q[2])?],
        Arithmetic::Subtract=>[p[0].checked_sub(q[0])?,p[1].checked_sub(q[1])?,p[2].checked_sub(q[2])?],
        Arithmetic::Multiply if p[1]==0&&p[2]==0=>return scale_column(b,i64::try_from(p[0]).ok()?),
        Arithmetic::Multiply if q[1]==0&&q[2]==0=>return scale_column(a,i64::try_from(q[0]).ok()?),
        Arithmetic::Multiply if p[2]==0&&q[2]==0=>{
            let bd=p[1].checked_mul(q[1])?;
            [p[0].checked_mul(q[0])?,
                p[0].checked_mul(q[1])?.checked_add(p[1].checked_mul(q[0])?)?.checked_add(bd)?,
                bd.checked_mul(2)?]
        }
        Arithmetic::Multiply=>return None,
    };
    coefficients(result,a.len())
}
fn narrow_scale(t:LogicalType)->Option<u8>{
    match t{
        LogicalType::Decimal(d) if d.physical_lanes()==1=>Some(d.scale()),
        _ if (t.signed()||t.unsigned())&&t!=LogicalType::UBigInt=>Some(0),
        _=>None,
    }
}
fn range_ok(c:&Column,t:LogicalType)->bool{
    match t{
        LogicalType::Decimal(d) if d.physical_lanes()==1=>c.range().map_or(true,|(a,b)|d.accepts(a.into())&&d.accepts(b.into())),
        _=>narrow_scale(t).is_some()&&t.accepts(c.range()),
    }
}
impl Bound{
    // Prove the complete block safe, including every intermediate.
    // Failure is NOT an error: evaluate only the selected rows instead.
    // Never use floating order coordinates or wide half-coordinates.
    pub(super) fn compressed(&self,block:&PredicateBlock,types:&[LogicalType])->Option<Column>{
        let target=narrow_scale(self.ty)?;
        let len=block.row_count();
        let c=match &self.expr{
            Expr::Column(c)=>block.column(wide::start(types,*c))?.clone(),
            Expr::Literal(v)=>{
                let value=match v{
                    Value::Null=>None,
                    Value::Integer(n)=>Some(i64::try_from(*n).ok()?),
                    Value::Decimal(d)=>Some(i64::try_from(d.coefficient()).ok()?),
                    _=>return None,
                };
                Column::constant(value,len)
            }
            Expr::Cast(e,_)=>{
                let source=narrow_scale(e.ty)?;
                if target<source{return None;}
                let input=e.compressed(block,types)?;
                scale_column(input,10i64.checked_pow(u32::from(target-source))?)?
            }
            Expr::Binary(op,a,b)=>{
                let (l,r)=(narrow_scale(a.ty)?,narrow_scale(b.ty)?);
                let mut left=a.compressed(block,types)?;let mut right=b.compressed(block,types)?;
                if *op!=Arithmetic::Multiply{
                    left=scale_column(left,10i64.checked_pow(u32::from(target.checked_sub(l)?))?)?;
                    right=scale_column(right,10i64.checked_pow(u32::from(target.checked_sub(r)?))?)?;
                }else if l.checked_add(r)?!=target{return None;}
                polynomial_binary(left,right,*op)?
            }
        };
        range_ok(&c,self.ty).then_some(c)
    }
    pub(super) fn read_compressed(&self,c:&Column,row:usize)->Result<Value,QueryError>{
        let Some(n)=c.get(row)else{return Ok(Value::Null);};
        if let LogicalType::Decimal(d)=self.ty{
            return Decimal::from_scaled(d,n.into()).map(Value::Decimal).map_err(|_|QueryError::Overflow);
        }
        Ok(Value::Integer(n.into()))
    }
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
                }else if is_integer(self.ty){
                    let (Value::Integer(a),Value::Integer(b))=(a,b)else{return Err(QueryError::InvalidBindings);};
                    let n=match op{Arithmetic::Add=>a.checked_add(b),Arithmetic::Subtract=>a.checked_sub(b),Arithmetic::Multiply=>a.checked_mul(b)}.ok_or(QueryError::Overflow)?;
                    let (lo,hi)=self.ty.logical_bounds().ok_or(QueryError::InvalidBindings)?;
                    if n<lo||n>hi{return Err(QueryError::Overflow);}
                    Value::Integer(n)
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
        Agg::Avg if super::mean::Mean::supports(t)=>LogicalType::Double,
        Agg::Avg=>return Err(error("unsupported AVG domain")),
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


#[cfg(test)]
mod compressed_tests{
    use super::*;
    fn ty(w:u8,s:u8)->LogicalType{LogicalType::Decimal(DecimalType::new(w,s).unwrap())}
    fn block(columns:Vec<Column>,n:usize)->PredicateBlock{
        PredicateBlock::from_columns(n,columns,super::super::cache_limit()).unwrap()
    }
    fn col(i:usize,t:LogicalType)->Bound{Bound{ty:t,expr:Expr::Column(i)}}
    #[test]
    fn affine_product_and_scale_alignment_preserve_polynomial_codecs(){
        let types=[ty(6,2),ty(6,2)];
        let b=block(vec![Column::affine(1,1,100).unwrap(),Column::affine(3,2,100).unwrap()],100);
        let prod=Bound{ty:ty(12,4),expr:Expr::Binary(Arithmetic::Multiply,Box::new(col(0,types[0])),Box::new(col(1,types[1])))};
        let c=prod.compressed(&b,&types).unwrap();
        assert_eq!(c.quadratic_parameters(),Some((3,7,4)));
        assert_eq!(c.get(10),Some(253));
        let one=literal(Value::Decimal(Decimal::parse_exact(DecimalType::new(1,0).unwrap(),"1").unwrap()),ty(1,0));
        let sum=Bound{ty:ty(13,4),expr:Expr::Binary(Arithmetic::Add,Box::new(prod),Box::new(one))};
        let c=sum.compressed(&b,&types).unwrap();
        assert_eq!(c.quadratic_parameters(),Some((10003,7,4)));
    }
    #[test]
    fn uncertified_cast_nullable_and_float_blocks_fall_back(){
        let types=[ty(3,0)];
        let b=block(vec![Column::affine(99,1,3).unwrap()],3);
        assert!(cast(col(0,types[0]),ty(2,0),false).compressed(&b,&types).is_none());
        let b=block(vec![Column::from_nullable(vec![Some(1),None,Some(3)])],3);
        let e=Bound{ty:ty(6,0),expr:Expr::Binary(Arithmetic::Multiply,Box::new(col(0,types[0])),Box::new(col(0,types[0])))};
        assert!(e.compressed(&b,&types).is_none());
        assert!(cast(col(0,types[0]),LogicalType::Double,false).compressed(&b,&types).is_none());
    }
}
