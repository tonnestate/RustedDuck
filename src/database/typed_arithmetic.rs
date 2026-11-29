//! Bound logical numeric operations over compressed block coordinates.
use super::{bind_order,cache_limit,error,finish_rows,Database,DatabaseError,LogicalType,ResultSet};
use crate::expression::Arithmetic;
use crate::numeric::{self,Decimal,DecimalColumn,DecimalType,FloatColumn,FloatPrecision};
use crate::optimizer::ColumnRef;
use crate::predicate::{Column,FilterProgram,Predicate,PredicateBlock};
use crate::query::QueryError;
use crate::sql::{Item,Name,Scalar,Select};
use crate::wide;

const MAX_EVAL_CELLS:usize=8_388_608;

fn numeric_type(t:LogicalType)->bool{t.is_float()||t.is_decimal()}
pub(super) fn schema_typed(types:&[LogicalType])->bool{types.iter().copied().any(numeric_type)}
pub(super) fn requires_typed(e:&Scalar)->bool{
    match e{
        Scalar::RealLiteral(_)=>true,
        Scalar::Cast(e,t,_)=>numeric_type(*t)||requires_typed(e),
        Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)=>requires_typed(a)||requires_typed(b),
        Scalar::Not(a)=>requires_typed(a),
        _=>false,
    }
}
pub(super) fn query_typed(s:&Select,types:&[LogicalType])->bool{
    s.items.iter().any(|i|match i{
        Item::Expression(e)|Item::AggregateExpression(_,e)=>schema_typed(types)||requires_typed(e),
        _=>false,
    })
}

struct Bound{ty:LogicalType,kind:Kind}
enum Kind{
    Input(usize),Constant(Vec<Option<i64>>),
    Binary(Arithmetic,Box<Bound>,Box<Bound>),
    WidenFloat(Box<Bound>),
    DecimalCast(Box<Bound>,bool),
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
fn widen(b:Bound)->Bound{
    if b.ty==LogicalType::Double{b}else{Bound{ty:LogicalType::Double,kind:Kind::WidenFloat(Box::new(b))}}
}
fn bind(e:&Scalar,types:&[LogicalType],resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<Bound,DatabaseError>{
    if let Some(text)=literal_text(e){
        let ty=text.as_deref().map(literal_type).transpose()?.unwrap_or(LogicalType::Decimal(decimal_type(1,0)?));
        return constant(ty,text.as_deref(),false);
    }
    Ok(match e{
        Scalar::Column(n)=>{
            let c=resolve(n)?.column;
            Bound{ty:types[c],kind:Kind::Input(wide::start(types,c))}
        }
        Scalar::Cast(input,target,try_cast)=>{
            if !numeric_type(*target){return Err(error("typed arithmetic CAST target must be FLOAT, DOUBLE or DECIMAL"));}
            if let Some(text)=literal_text(input){return constant(*target,text.as_deref(),*try_cast);}
            let b=bind(input,types,resolve)?;
            if b.ty==*target{return Ok(b);}
            if b.ty==LogicalType::Float&&*target==LogicalType::Double{return Ok(widen(b));}
            if b.ty.is_decimal()&&target.is_decimal(){
                Bound{ty:*target,kind:Kind::DecimalCast(Box::new(b),*try_cast)}
            }else{return Err(error("unsupported numeric CAST; use an admitted typed literal or DECIMAL rescale"));}
        }
        Scalar::Binary(op,a,b)=>{
            let mut l=bind(a,types,resolve)?;let mut r=bind(b,types,resolve)?;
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
pub(super) fn output_type(e:&Scalar,types:&[LogicalType],resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<LogicalType,DatabaseError>{
    Ok(bind(e,types,resolve)?.ty)
}

fn float_column(ty:LogicalType,c:Column)->FloatColumn{
    FloatColumn::from_coordinate( if ty==LogicalType::Float{FloatPrecision::Float}else{FloatPrecision::Double},c)
}
fn decimal_column(ty:LogicalType,lanes:Vec<Column>)->Result<DecimalColumn,QueryError>{
    let LogicalType::Decimal(d)=ty else{return Err(QueryError::InvalidBindings);};
    DecimalColumn::from_bound_lanes(d,lanes).map_err(|_|QueryError::InvalidBindings)
}
fn charge(work:&mut usize,n:usize,width:usize)->Result<(),QueryError>{
    *work=work.checked_add(n.checked_mul(width).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
    if *work>MAX_EVAL_CELLS{return Err(QueryError::JoinOutputLimit);}
    Ok(())
}
impl Bound{
    fn eval(&self,block:&PredicateBlock,selected:Option<&[usize]>,n:usize,work:&mut usize)->Result<Vec<Column>,QueryError>{
        let width=wide::width(&[self.ty]);
        charge(work,n,width)?;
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
            Kind::WidenFloat(b)=>{
                let mut lanes=b.eval(block,selected,n,work)?;
                let c=lanes.pop().ok_or(QueryError::InvalidBindings)?;
                vec![crate::representation::choose((0..n).map(|i|c.get(i).map(|k|numeric::logical_key(b.ty,k))).collect())]
            }
            Kind::DecimalCast(b,try_cast)=>{
                let c=decimal_column(b.ty,b.eval(block,selected,n,work)?)?;
                let LogicalType::Decimal(t)=self.ty else{return Err(QueryError::InvalidBindings);};
                let values=(0..n).map(|i|{
                    let Some(v)=c.get(i)else{return Ok(None);};
                    match Decimal::parse_rounded(t,&v.to_string()){
                        Ok(v)=>Ok(Some(v.coefficient())),Err(_) if *try_cast=>Ok(None),Err(_)=>Err(QueryError::Overflow),
                    }
                }).collect::<Result<Vec<_>,_>>()?;
                DecimalColumn::from_scaled(t,&values).map_err(|_|QueryError::Overflow)?.lanes().to_vec()
            }
            Kind::Binary(op,a,b)=>{
                let left=a.eval(block,selected,n,work)?;let right=b.eval(block,selected,n,work)?;
                if let LogicalType::Decimal(t)=self.ty{
                    let a=decimal_column(a.ty,left)?;let b=decimal_column(b.ty,right)?;
                    a.arithmetic(&b,*op,t).map_err(|_|QueryError::Overflow)?.lanes().to_vec()
                }else{
                    let a=float_column(a.ty,left.into_iter().next().ok_or(QueryError::InvalidBindings)?);
                    let b=float_column(b.ty,right.into_iter().next().ok_or(QueryError::InvalidBindings)?);
                    vec![a.arithmetic(&b,*op).map_err(|_|QueryError::InvalidBindings)?.coordinates().clone()]
                }
            }
        })
    }
}
impl Database{
    pub(super) fn select_typed_arithmetic(&mut self,s:&Select,schema:&[String],types:&[LogicalType],
        resolve:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,filter:Option<&Predicate>)->Result<ResultSet,DatabaseError>{
        if !s.groups.is_empty(){return Err(error("typed computed grouping not yet supported"));}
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
        let dictionary=&entry.dictionary;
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
            for out in &outputs{lanes.extend(out.eval(block,selected.as_deref(),n,&mut work)?);}
            let computed=PredicateBlock::from_columns(n,lanes,cache_limit())?;
            for i in 0..n{
                if order.is_empty(){
                    if skip>0{skip-=1;continue;}
                    if rows.len()>=limit{break;}
                    if rows.len()>=max{return Err(QueryError::JoinOutputLimit);}
                }else if rows.len()>=bound{return Err(QueryError::JoinOutputLimit);}
                rows.push(output_types.iter().enumerate().map(|(c,&ty)|
                    super::wide_select::read_value_at(&computed,ty,dictionary,wide::start(&output_types,c),i)).collect());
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
