//! SQL binding of scalar projections and aggregate arguments to the
//! existing immutable expression DAG; no parallel execution engine.
use super::{bind_order,cache_limit,error,finish_rows,typed_result,correct_unsigned_sums,Database,DatabaseError,ResultSet,Value,LogicalType};
use crate::expression::{Expression,ExpressionProgram};
use crate::optimizer::ColumnRef;
use crate::predicate::Predicate;
use crate::query::{Aggregate,QueryError};
use crate::sql::{Agg,Item,Name,Scalar,Select};
use std::collections::BTreeMap;

pub(super) fn bind_scalar(e:&Scalar,types:&[LogicalType],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)
    ->Result<(Expression,LogicalType),DatabaseError>
{
    if types.iter().any(|t|t.is_float()||t.is_decimal()){return Err(error("scalar expressions on FLOAT/DOUBLE/DECIMAL schemas not yet supported"));}
    Ok(match e{
        Scalar::Column(n)=>{let c=bind(n)?.column;(Expression::Column(c),types[c])},
        Scalar::Literal(v)=>(Expression::Literal(*v),LogicalType::BigInt),
        Scalar::WideLiteral(_)=>return Err(error("wide integer literal requires explicit supported CAST")),
        Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::TemporalPart(..)|Scalar::TemporalDiff(..)|Scalar::TemporalCall(..)|Scalar::BinaryCall(..)|Scalar::ListCall(..)=>return Err(error("literal or temporal function requires typed arithmetic binding")),
        Scalar::Boolean(v)=>(Expression::Literal(Some(if *v{1}else{0})),LogicalType::Boolean),
        Scalar::Cast(e,t,try_cast)=>{
            if t.is_wide()||t.is_float()||t.is_decimal()||*t==LogicalType::Varchar{return Err(error("wide CAST requires wide expression binding (not yet implemented)"));}
            if let Scalar::WideLiteral(v)=e.as_ref(){
                let physical=match crate::wide::encode_value(*t,Some(*v)).map(|lanes|lanes[0]){
                    Some(v)=>v,None if *try_cast=>None,None=>return Err(error("integer cast out of range")),
                };
                (Expression::Literal(physical),*t)
            }else{
                let (input,source)=bind_scalar(e,types,bind)?;
                (Expression::Recode{input:Box::new(input),source,target:*t,try_cast:*try_cast},*t)
            }
        }
        Scalar::Not(a)=>{
            let (input,ty)=bind_scalar(a,types,bind)?;
            if ty!=LogicalType::Boolean && !matches!(a.as_ref(),Scalar::Literal(None)){
                return Err(error("NOT requires BOOLEAN; use CAST"));
            }
            (Expression::Not(Box::new(input)),LogicalType::Boolean)
        }
        Scalar::Logic(and,a,b)=>{
            let (left,lt)=bind_scalar(a,types,bind)?;
            let (right,rt)=bind_scalar(b,types,bind)?;
            if (lt!=LogicalType::Boolean && !matches!(a.as_ref(),Scalar::Literal(None))) ||
                (rt!=LogicalType::Boolean && !matches!(b.as_ref(),Scalar::Literal(None))){
                return Err(error("AND/OR require BOOLEAN; use CAST"));
            }
            (Expression::Logic{conjunction:*and,left:Box::new(left),right:Box::new(right)},LogicalType::Boolean)
        }
        Scalar::Binary(op,a,b)=>{
            let (mut left,mut lt)=bind_scalar(a,types,bind)?;
            let (mut right,mut rt)=bind_scalar(b,types,bind)?;
            // Literal adoption must change the physical coordinate too.
            if let Scalar::Literal(v)=a.as_ref(){
                if rt!=LogicalType::Boolean && rt.accepts_literal(v.map(i128::from)){
                    lt=rt;left=Expression::Literal(rt.convert(v.map(i128::from)).expect("admitted literal"));
                }else if rt!=LogicalType::BigInt{return Err(error("explicit integer CAST required"));}
            }
            if let Scalar::Literal(v)=b.as_ref(){
                if lt!=LogicalType::Boolean && lt.accepts_literal(v.map(i128::from)){
                    rt=lt;right=Expression::Literal(lt.convert(v.map(i128::from)).expect("admitted literal"));
                }else if lt!=LogicalType::BigInt{return Err(error("explicit integer CAST required"));}
            }
            let target=lt.common(rt).ok_or_else(||error("unsupported arithmetic type combination; use CAST"))?;
            if target==LogicalType::UBigInt{
                if lt!=target{left=Expression::Recode{input:Box::new(left),source:lt,target,try_cast:false};}
                if rt!=target{right=Expression::Recode{input:Box::new(right),source:rt,target,try_cast:false};}
                (Expression::UnsignedBinary{op:*op,left:Box::new(left),right:Box::new(right)},target)
            }else{
                let result=Expression::Binary{op:*op,left:Box::new(left),right:Box::new(right)};
                (if target==LogicalType::BigInt{result}else{
                    Expression::Cast{input:Box::new(result),target,try_cast:false}
                },target)
            }
        }
    })
}
fn aggregate(a:Agg,c:Option<usize>)->Result<Aggregate,DatabaseError>{
    Ok(match (a,c){
        (Agg::Count,None)=>Aggregate::CountRows,(Agg::Count,Some(c))=>Aggregate::Count(c),
        (Agg::Sum,Some(c))=>Aggregate::Sum(c),(Agg::Min,Some(c))=>Aggregate::Min(c),
        (Agg::Max,Some(c))=>Aggregate::Max(c),_=>return Err(error("missing aggregate column")),
    })
}
fn agg_label(a:Agg,arg:&str)->String{
    let name=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
    format!("{name}({arg})")
}
fn column(expressions:&mut Vec<Expression>,slots:&mut BTreeMap<usize,usize>,c:usize)->usize{
    *slots.entry(c).or_insert_with(||{
        let slot=expressions.len();expressions.push(Expression::Column(c));slot
    })
}
impl Database{
    pub(super) fn select_scalar(&mut self,s:&Select,schema:&[String],types:&[LogicalType],
        bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,filter:Option<&Predicate>)
        ->Result<ResultSet,DatabaseError>
    {
        let group:Vec<usize>=s.groups.iter().map(|n|bind(n).map(|c|c.column)).collect::<Result<_,_>>()?;
        let aggregated=!group.is_empty() || s.items.iter().any(|i|
            matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..)));
        let mut expressions=Vec::new();
        let mut slots=BTreeMap::new();
        let keys:Vec<_>=group.iter().map(|&c|column(&mut expressions,&mut slots,c)).collect();
        let mut headings=Vec::new();let mut output_types=Vec::new();let mut unsigned_sums=Vec::new();
        let mut operations=Vec::new();
        // Nonaggregate output maps to computed columns. Aggregate output
        // maps to grouping positions or aggregate operation positions.
        let mut projection=Vec::new();
        let mut output=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Regex(_)|Item::TextTransform(_)|Item::Pattern(_)=>return Err(error("regex requires text projection path")),
                Item::Star=>{
                    if aggregated{return Err(error("star in aggregate projection"));}
                    for (c,n) in schema.iter().enumerate(){
                        projection.push(column(&mut expressions,&mut slots,c));headings.push(n.clone());
                        output_types.push(types[c]);
                    }
                }
                Item::Column(n)=>{
                    let c=bind(n)?.column;
                    headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                    output_types.push(types[c]);
                    if aggregated{
                        let key=group.iter().position(|&x|x==c).ok_or_else(||error("column must appear in GROUP BY"))?;
                        output.push((true,key));
                    }else{projection.push(column(&mut expressions,&mut slots,c));}
                }
                Item::Expression(e)=>{
                    if aggregated{return Err(error("computed GROUP BY projection not yet supported"));}
                    headings.push(alias.clone().unwrap_or_else(||e.label()));
                    projection.push(expressions.len());
                    let (expr,ty)=bind_scalar(e,types,bind)?;expressions.push(expr);
                    output_types.push(ty);
                }
                Item::Aggregate(a,n)=>{
                    let c=n.as_ref().map(|n|bind(n).map(|r|column(&mut expressions,&mut slots,r.column))).transpose()?;
                    let source=n.as_ref().map(|n|bind(n).map(|r|types[r.column])).transpose()?;
                    output_types.push(if matches!(a,Agg::Min|Agg::Max){source.unwrap_or(LogicalType::BigInt)}else{LogicalType::BigInt});
                    headings.push(alias.clone().unwrap_or_else(||agg_label(*a,n.as_ref().map_or("*",|n|n.column.as_str()))));
                    let slot=operations.len();output.push((false,slot));operations.push(aggregate(*a,c)?);
                    if *a==Agg::Sum && source==Some(LogicalType::UBigInt){
                        unsigned_sums.push((slot,operations.len()));operations.push(Aggregate::Count(c.expect("sum source")));
                    }
                }
                Item::AggregateExpression(a,e)=>{
                    let slot=expressions.len();let (expr,ty)=bind_scalar(e,types,bind)?;expressions.push(expr);
                    output_types.push(if matches!(a,Agg::Min|Agg::Max){ty}else{LogicalType::BigInt});
                    headings.push(alias.clone().unwrap_or_else(||agg_label(*a,&e.label())));
                    let index=operations.len();output.push((false,index));operations.push(aggregate(*a,Some(slot))?);
                    if *a==Agg::Sum && ty==LogicalType::UBigInt{
                        unsigned_sums.push((index,operations.len()));operations.push(Aggregate::Count(slot));
                    }
                }
            }
        }
        let order=bind_order(&s.order,&headings,|n|{
            let c=bind(n)?.column;
            if aggregated{
                let key=group.iter().position(|&x|x==c).ok_or_else(||error("ORDER BY column must appear in GROUP BY"))?;
                if let Some(i)=output.iter().position(|&(k,v)|k&&v==key){return Ok(i);}
                let i=output.len();output.push((true,key));Ok(i)
            }else{
                let slot=column(&mut expressions,&mut slots,c);
                if let Some(i)=projection.iter().position(|&x|x==slot){return Ok(i);}
                let i=projection.len();projection.push(slot);Ok(i)
            }
        })?;
        let program=ExpressionProgram::compile(schema.len(),&expressions).map_err(QueryError::from)?;
        let table=&mut self.catalog.get_mut(&s.relations[0].table).expect("bound table").table;
        let mut rows=Vec::new();
        if aggregated{
            for mut g in table.group_expressions(filter,&program,&keys,&operations,self.limits.max_groups,cache_limit())?{
                correct_unsigned_sums(&mut g.values,&unsigned_sums)?;
                rows.push(output.iter().map(|&(key,i)|if key{Value::from(g.keys[i])}
                    else{Value::from(g.values[i])}).collect());
            }
        }else if order.is_empty(){
            let mut skip=s.offset;
            let cap=s.limit.unwrap_or(usize::MAX);
            let max=self.limits.max_result_rows;
            table.visit_expressions(filter,&program,cache_limit(),|block|{
                for r in 0..block.row_count(){
                    if skip>0{skip-=1;continue;}
                    if rows.len()>=cap{break;}
                    if rows.len()>=max{return Err(QueryError::JoinOutputLimit);}
                    rows.push(projection.iter().map(|&i|Value::from(block.column(i).expect("bound column").get(r))).collect());
                }
                Ok(())
            })?;
            return Ok(typed_result(ResultSet::Rows{columns:headings,rows},&output_types));
        }else{
            let bound=self.limits.max_table_rows;
            table.visit_expressions(filter,&program,cache_limit(),|block|{
                if block.row_count()>bound.saturating_sub(rows.len()){return Err(QueryError::JoinOutputLimit);}
                for r in 0..block.row_count(){
                    rows.push(projection.iter().map(|&i|Value::from(block.column(i).expect("bound column").get(r))).collect());
                }
                Ok(())
            })?;
        }
        finish_rows(rows,headings,&order,s.offset,s.limit,self.limits.max_result_rows).map(|r|typed_result(r,&output_types))
    }
}
