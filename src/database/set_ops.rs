//! Exact bag algebra over logical projected tuples. Native constant
//! blocks contribute one run plus multiplicity; result rows are only
//! expanded after the final set operator and ORDER/LIMIT/OFFSET.
use super::{bind_order,compare_rows,error,mutation,wide_select,Database,DatabaseError,LogicalType,ResultSet,Value};
use crate::predicate::{Column,FilterProgram};
use crate::query::QueryError;
use crate::sql::{Item,Name,Select,SetKind,SetOp};
use crate::wide;
use std::collections::{HashMap,HashSet};

const MAX_RUN_CELLS:usize=8_388_608;
type Row=Vec<Value>;
struct Runs{width:usize,items:Vec<(Row,usize)>}
impl Runs{
    fn new(width:usize)->Self{Self{width,items:Vec::new()}}
    fn push(&mut self,row:Row,n:usize)->Result<(),QueryError>{
        if n==0{return Ok(());}
        if row.len()!=self.width{return Err(QueryError::InvalidBindings);}
        if let Some((last,count))=self.items.last_mut(){
            if *last==row{*count=count.checked_add(n).ok_or(QueryError::Overflow)?;return Ok(());}
        }
        if self.items.len()>=MAX_RUN_CELLS/(self.width+1){return Err(QueryError::JoinOutputLimit);}
        self.items.push((row,n));Ok(())
    }
}
pub(super) fn common_schema(left:&[LogicalType],right:&[LogicalType])->Result<Vec<LogicalType>,DatabaseError>{
    if left.len()!=right.len(){return Err(error("set operation column count mismatch"));}
    left.iter().zip(right).map(|(&a,&b)|common(a,b).ok_or_else(||
        error("set operation requires a lossless common type; use explicit CAST"))).collect()
}
fn common(a:LogicalType,b:LogicalType)->Option<LogicalType>{
    use LogicalType::*;
    if a==b{return Some(a);}
    if matches!(a,Varchar|Boolean)||matches!(b,Varchar|Boolean){return None;}
    if a==UHugeInt||b==UHugeInt{
        let other=if a==UHugeInt{b}else{a};
        return other.unsigned().then_some(UHugeInt);
    }
    let (a0,a1)=a.logical_bounds()?;let (b0,b1)=b.logical_bounds()?;
    let lo=a0.min(b0);let hi=a1.max(b1);
    // Keep unsigned-only combinations unsigned; otherwise widen to
    // a signed domain that covers BOTH entire declared domains.
    let candidates:&[LogicalType]=if lo>=0{&[UTinyInt,USmallInt,UInteger,UBigInt]}
        else{&[TinyInt,SmallInt,Integer,BigInt,HugeInt]};
    candidates.iter().copied().find(|t|{
        let (l,h)=t.logical_bounds().expect("integer bounds");l<=lo&&h>=hi
    })
}
fn normalize(value:Value,ty:LogicalType)->Result<Value,QueryError>{
    if value==Value::Null{return Ok(value);}
    match ty{
        LogicalType::Varchar=>if matches!(&value,Value::Text(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::Boolean=>if matches!(&value,Value::Boolean(_)){Ok(value)}else{Err(QueryError::InvalidBindings)},
        LogicalType::UHugeInt=>{
            let n=match value{Value::Count(n)|Value::Unsigned(n)=>n,
                Value::Integer(n)=>u128::try_from(n).map_err(|_|QueryError::Overflow)?,
                _=>return Err(QueryError::InvalidBindings)};
            Ok(Value::Unsigned(n))
        }
        _=>{
            let n=match value{Value::Integer(n)=>n,
                Value::Count(n)|Value::Unsigned(n)=>i128::try_from(n).map_err(|_|QueryError::Overflow)?,
                _=>return Err(QueryError::InvalidBindings)};
            let (lo,hi)=ty.logical_bounds().ok_or(QueryError::InvalidBindings)?;
            if n<lo||n>hi{return Err(QueryError::Overflow);}
            Ok(Value::Integer(n))
        }
    }
}
fn normalize_row(row:Row,types:&[LogicalType])->Result<Row,QueryError>{
    if row.len()!=types.len(){return Err(QueryError::InvalidBindings);}
    row.into_iter().zip(types).map(|(v,&t)|normalize(v,t)).collect()
}
fn constant(c:&Column)->bool{
    match c.range(){None=>true,Some((a,b))=>a==b&&c.validity_words().is_none()}
}
fn apply(op:SetOp,left:Runs,right:Runs)->Result<Runs,QueryError>{
    if left.width!=right.width{return Err(QueryError::InvalidBindings);}
    let mut out=Runs::new(left.width);
    match op.kind{
        SetKind::Union=>{
            if op.all{
                for (row,n) in left.items.into_iter().chain(right.items){out.push(row,n)?;}
            }else{
                let mut seen=HashSet::new();
                for (row,_) in left.items.into_iter().chain(right.items){
                    if seen.insert(row.clone()){out.push(row,1)?;}
                }
            }
        }
        SetKind::Intersect|SetKind::Except=>{
            let mut counts=HashMap::<Row,usize>::new();
            for (row,n) in right.items{
                let count=counts.entry(row).or_default();
                if op.all{*count=count.checked_add(n).ok_or(QueryError::Overflow)?;}else{*count=1;}
            }
            let mut emitted=HashSet::new();
            for (row,n) in left.items{
                if op.all{
                    let mut matched=0;
                    if let Some(count)=counts.get_mut(&row){matched=n.min(*count);*count-=matched;}
                    let keep=if op.kind==SetKind::Intersect{matched}else{n-matched};
                    out.push(row,keep)?;
                }else{
                    let present=counts.contains_key(&row);
                    if present==(op.kind==SetKind::Intersect)&&emitted.insert(row.clone()){
                        out.push(row,1)?;
                    }
                }
            }
        }
    }
    Ok(out)
}
fn finish(mut runs:Runs,headings:Vec<String>,order:&[super::SortKey],offset:usize,limit:Option<usize>,max:usize)
    ->Result<ResultSet,DatabaseError>
{
    if !order.is_empty(){runs.items.sort_unstable_by(|(a,_),(b,_)|compare_rows(a,b,order));}
    let mut rows=Vec::new();let mut skip=offset;
    let cap=limit.unwrap_or(usize::MAX);
    let cell_cap=MAX_RUN_CELLS/runs.width.max(1);
    for (row,n) in runs.items{
        let dropped=skip.min(n);skip-=dropped;
        let n=(n-dropped).min(cap.saturating_sub(rows.len()));
        if n>max.min(cell_cap).saturating_sub(rows.len()){return Err(QueryError::JoinOutputLimit.into());}
        rows.extend(std::iter::repeat(row).take(n));
        if rows.len()==cap{break;}
    }
    Ok(ResultSet::Rows{columns:headings,rows})
}
impl Database{
    // This path avoids the intermediate client-result-row limit for
    // simple scans. Complex admitted operands retain existing SELECT
    // execution and its bounds.
    fn set_operand(&mut self,s:Select,types:&[LogicalType])->Result<(Vec<String>,Runs),DatabaseError>{
        if !s.set_ops.is_empty()&&s.order.is_empty()&&s.limit.is_none()&&s.offset==0{
            // A nested INTERSECT term is still a bag, not a client
            // result. Preserve multiplicities across precedence levels.
            return self.set_runs(s,types);
        }
        let native=s.set_ops.is_empty()&&s.relations.len()==1&&s.groups.is_empty()&&s.distinct.is_none()
            &&s.order.is_empty()&&s.limit.is_none()&&s.offset==0
            &&s.items.iter().all(|i|matches!(i,Item::Star|Item::Column(_)));
        if !native{
            let ResultSet::Rows{columns,rows}=self.select(s)?else{return Err(error("set operation requires rows"));};
            let mut runs=Runs::new(types.len());
            for row in rows{runs.push(normalize_row(row,types)?,1)?;}
            return Ok((columns,runs));
        }
        let r=&s.relations[0];
        let entry=self.catalog.get_mut(&r.table).ok_or_else(||error("unknown set operand table"))?;
        let bind=|n:&Name|{
            if n.qualifier.as_ref().is_some_and(|q|q!=&r.alias){return Err(error("unknown set operand qualifier"));}
            entry.names.iter().position(|c|c==&n.column).ok_or_else(||error("unknown set operand column"))
        };
        let mut columns=Vec::new();let mut projection=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{columns.extend(entry.names.iter().cloned());projection.extend(0..entry.names.len());}
                Item::Column(n)=>{projection.push(bind(n)?);columns.push(alias.clone().unwrap_or_else(||n.column.clone()));}
                _=>return Err(error("invalid set projection")),
            }
        }
        if projection.len()!=types.len(){return Err(error("set projection width mismatch"));}
        let filter=s.filter.as_ref().map(|f|mutation::predicate(f,&r.alias,&entry.names,&entry.types,&entry.dictionary)).transpose()?;
        let program=filter.as_ref().map(|p|FilterProgram::compile(entry.table.column_count(),p))
            .transpose().map_err(QueryError::from)?;
        let source_types=&entry.types;let dictionary=&entry.dictionary;
        let mut runs=Runs::new(types.len());
        entry.table.visit_indexed(program.as_ref(),|_,block,selection|{
            let uniform=projection.iter().all(|&c|{
                let ty=source_types[c];let lane=wide::start(source_types,c);
                constant(block.column(lane).expect("bound column"))
                    &&(!ty.is_wide()||constant(block.column(lane+1).expect("bound wide column")))
            });
            let read=|row|->Result<Row,QueryError>{
                projection.iter().zip(types).map(|(&c,&target)|{
                    normalize(wide_select::read_value_at(block,source_types[c],dictionary,wide::start(source_types,c),row),target)
                }).collect()
            };
            if uniform{
                if let Some(row)=selection.rows().next(){runs.push(read(row)?,selection.selected_count())?;}
            }else{
                for row in selection.rows(){runs.push(read(row)?,1)?;}
            }
            Ok(())
        })?;
        Ok((columns,runs))
    }
    fn set_runs(&mut self,mut s:Select,types:&[LogicalType])->Result<(Vec<String>,Runs),DatabaseError>{
        let ops=std::mem::take(&mut s.set_ops);
        let (headings,mut result)=self.set_operand(s,types)?;
        for (op,rhs) in ops{
            let (_,right)=self.set_operand(rhs,types)?;
            result=apply(op,result,right)?;
        }
        Ok((headings,result))
    }
    pub(super) fn select_set(&mut self,mut s:Select)->Result<ResultSet,DatabaseError>{
        let types=self.ctas_types(&s)?;
        let order=std::mem::take(&mut s.order);let limit=s.limit.take();let offset=std::mem::take(&mut s.offset);
        let (headings,result)=self.set_runs(s,&types)?;
        let keys=bind_order(&order,&headings,|_|Err(error("set ORDER BY requires an output column")))?;
        finish(result,headings,&keys,offset,limit,self.limits.max_result_rows)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn large_constant_bags_do_not_expand_before_slice(){
        let mut a=Runs::new(1);let mut b=Runs::new(1);
        a.push(vec![Value::Null],1_000_000).unwrap();
        b.push(vec![Value::Null],999_997).unwrap();
        let r=apply(SetOp{kind:SetKind::Except,all:true},a,b).unwrap();
        assert_eq!(r.items,vec![(vec![Value::Null],3)]);
    }
}
