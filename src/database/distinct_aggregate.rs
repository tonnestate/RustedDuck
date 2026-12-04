//! Exact aggregate DISTINCT over native column coordinates.
//! A disjoint union of closed integer intervals represents the
//! observed narrow support; adjacency/overlap are merged exactly.
//! Wide coordinates retain complete joint tuples, never independent
//! per-lane sets. COUNT and SUM share the same observed support.
use super::{bind_order,compare_values,error,finish_rows,wide_select,Database,DatabaseError,
    LogicalType,ResultSet,Value};
use crate::optimizer::ColumnRef;
use crate::predicate::{Column,FilterProgram,Predicate,PredicateBlock};
use crate::query::{QueryError,Selection};
use crate::sql::{Agg,Item,Name,Select};
use crate::text::Dictionary;
use crate::wide::{self,Integer};
use std::cmp::Ordering;
use std::collections::{BTreeMap,BTreeSet};

const MAX_STATE_CELLS:usize=8_388_608;
type GroupKey=Vec<Option<i64>>;
#[derive(Default)]
struct Intervals(BTreeMap<i64,i64>);
impl Intervals{
    fn insert(&mut self,mut lo:i64,mut hi:i64){
        if let Some((&a,&b))=self.0.range(..=lo).next_back(){
            if b.saturating_add(1)>=lo{
                lo=a;hi=hi.max(b);self.0.remove(&a);
            }
        }
        while let Some((&a,&b))=self.0.range(lo..).next(){
            if a>hi.saturating_add(1){break;}
            hi=hi.max(b);self.0.remove(&a);
        }
        self.0.insert(lo,hi);
    }
    fn count(&self)->u128{
        self.0.iter().map(|(&lo,&hi)|(hi as i128-lo as i128+1) as u128).sum()
    }
    fn sum(&self,ty:LogicalType)->Result<Value,QueryError>{
        if self.0.is_empty(){return Ok(Value::Null);}
        let mut total=0i128;
        for (&lo,&hi) in &self.0{
            let n=hi as i128-lo as i128+1;
            let endpoints=ty.decode(lo).checked_add(ty.decode(hi)).ok_or(QueryError::Overflow)?;
            // Divide before multiplication, preserving exact parity.
            let part=if n%2==0{(n/2).checked_mul(endpoints)}
                else{n.checked_mul(endpoints/2)}.ok_or(QueryError::Overflow)?;
            total=total.checked_add(part).ok_or(QueryError::Overflow)?;
        }
        Ok(Value::Integer(total))
    }
}
enum Support{Narrow(Intervals),Wide(BTreeSet<(i64,i64)>)}
impl Support{
    fn new(ty:LogicalType)->Self{
        if ty.is_wide(){Self::Wide(BTreeSet::new())}else{Self::Narrow(Intervals::default())}
    }
    fn cells(&self)->usize{
        match self{Self::Narrow(v)=>v.0.len()*2,Self::Wide(v)=>v.len()*2}
    }
    fn row(&mut self,block:&PredicateBlock,lane:usize,row:usize){
        let Some(h)=block.column(lane).expect("bound column").get(row)else{return;};
        match self{
            Self::Narrow(v)=>v.insert(h,h),
            Self::Wide(v)=>{
                if let Some(l)=block.column(lane+1).expect("bound wide column").get(row){v.insert((h,l));}
            }
        }
    }
    fn observe(&mut self,block:&PredicateBlock,lane:usize,selection:Selection<'_>,cells:&mut usize)
        ->Result<(),QueryError>
    {
        let c=block.column(lane).expect("bound column");
        if c.range().is_none(){return Ok(());}
        if let Self::Narrow(v)=self{
            // A constant with at least one selected valid coordinate
            // contributes exactly one value, even with partial NULLs.
            let (lo,hi)=c.range().expect("nonempty range");
            if lo==hi{
                if selection.valid_count(c)!=0{
                    let before=v.0.len()*2;v.insert(lo,hi);adjust(cells,before,v.0.len()*2)?;
                }
                return Ok(());
            }
            // Unit-stride all-valid affine coordinates over a
            // contiguous selected row interval cover every integer
            // between the endpoints. Negative stride is symmetric.
            if c.validity_words().is_none()&&c.affine_parameters().is_some_and(|(_,s)|s==1||s== -1){
                if let (Some(first),Some(last))=(selection.rows().next(),selection.last_row()){
                    if last-first+1==selection.selected_count(){
                        let a=c.get(first).expect("valid endpoint");let b=c.get(last).expect("valid endpoint");
                        let before=v.0.len()*2;v.insert(a.min(b),a.max(b));adjust(cells,before,v.0.len()*2)?;
                        return Ok(());
                    }
                }
            }
        }
        // A wide constant tuple can be observed just once, but only
        // if both lanes really are constant across the selected rows.
        let single=matches!(self,Self::Wide(_))&&constant(c)
            &&constant(block.column(lane+1).expect("bound wide column"));
        for row in selection.rows().take(if single{1}else{usize::MAX}){
            let before=self.cells();self.row(block,lane,row);adjust(cells,before,self.cells())?;
        }
        Ok(())
    }
    fn count(&self)->u128{match self{Self::Narrow(v)=>v.count(),Self::Wide(v)=>v.len() as u128}}
    fn sum(&self,ty:LogicalType)->Result<Value,QueryError>{
        match self{
            Self::Narrow(v)=>v.sum(ty),
            Self::Wide(v)=>{
                if v.is_empty(){return Ok(Value::Null);}
                let mut total=0i128;
                for &(h,l) in v{
                    let Integer::Signed(n)=wide::combine(ty,h,l).ok_or(QueryError::InvalidBindings)?
                        else{return Err(QueryError::InvalidBindings);};
                    total=total.checked_add(n).ok_or(QueryError::Overflow)?;
                }
                Ok(Value::Integer(total))
            }
        }
    }
}
fn adjust(cells:&mut usize,before:usize,after:usize)->Result<(),QueryError>{
    *cells=cells.checked_sub(before).and_then(|n|n.checked_add(after)).ok_or(QueryError::Overflow)?;
    if *cells>MAX_STATE_CELLS{return Err(QueryError::GroupLimit);}
    Ok(())
}
fn constant(c:&Column)->bool{
    match c.range(){None=>true,Some((a,b))=>a==b&&c.validity_words().is_none()}
}
fn lanes(types:&[LogicalType],cols:&[usize])->Vec<usize>{
    let mut out=Vec::new();
    for &c in cols{
        let lane=wide::start(types,c);out.push(lane);
        if types[c].is_wide(){out.push(lane+1);}
    }
    out
}
#[derive(Clone,Copy)]
struct Ordinary{kind:Agg,column:Option<usize>}
#[derive(Clone,Copy)]
enum Output{Group(usize),Ordinary(usize),Distinct(usize,Agg)}
struct Group{keys:Vec<Value>,ordinary:Vec<Value>,supports:Vec<Support>}
fn initial(kind:Agg)->Value{if kind==Agg::Count{Value::Count(0)}else{Value::Null}}
fn update(dst:&mut Value,op:Ordinary,block:&PredicateBlock,types:&[LogicalType],dict:&Dictionary,row:usize)
    ->Result<(),QueryError>
{
    let v=op.column.map_or(Value::Integer(1),|c|wide_select::read_value_at(block,types[c],dict,wide::start(types,c),row));
    if v==Value::Null{return Ok(());}
    if op.kind==Agg::Count{
        let Value::Count(n)=dst else{return Err(QueryError::InvalidBindings);};
        *n=n.checked_add(1).ok_or(QueryError::Overflow)?;
    }else if op.kind==Agg::Sum{
        let n=match v{Value::Integer(n)=>n,Value::Boolean(v)=>i128::from(u8::from(v)),_=>return Err(QueryError::InvalidBindings)};
        let prior=match dst{Value::Null=>0,Value::Integer(n)=>*n,_=>return Err(QueryError::InvalidBindings)};
        *dst=Value::Integer(prior.checked_add(n).ok_or(QueryError::Overflow)?);
    }else if *dst==Value::Null||compare_values(&v,dst,op.kind==Agg::Max,false)==Ordering::Less{
        *dst=v;
    }
    Ok(())
}
fn group<'a>(groups:&'a mut BTreeMap<GroupKey,Group>,key:GroupKey,values:impl FnOnce()->Vec<Value>,
    ordinary:&[Ordinary],distinct:&[usize],types:&[LogicalType],cap:usize,cells:&mut usize)
    ->Result<&'a mut Group,QueryError>
{
    let count=groups.len();
    match groups.entry(key){
        std::collections::btree_map::Entry::Occupied(e)=>Ok(e.into_mut()),
        std::collections::btree_map::Entry::Vacant(e)=>{
            if count>=cap{return Err(QueryError::GroupLimit);}
            let keys=values();
            adjust(cells,0,e.key().len()+keys.len()+ordinary.len()+distinct.len()+1)?;
            Ok(e.insert(Group{keys,ordinary:ordinary.iter().map(|o|initial(o.kind)).collect(),
                supports:distinct.iter().map(|&c|Support::new(types[c])).collect()}))
        }
    }
}
impl Database{
    pub(super) fn select_distinct_aggregates(&mut self,s:&Select,types:&[LogicalType],
        bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,filter:Option<&Predicate>)
        ->Result<ResultSet,DatabaseError>
    {
        let groups=s.groups.iter().map(|n|bind(n).map(|c|c.column)).collect::<Result<Vec<_>,_>>()?;
        let group_lanes=lanes(types,&groups);
        let mut distinct=Vec::new();let mut ordinary=Vec::new();
        let mut headings=Vec::new();let mut output=Vec::new();
        for (i,(item,alias)) in s.items.iter().zip(&s.aliases).enumerate(){
            match item{
                Item::Column(n)=>{
                    let c=bind(n)?.column;
                    let k=groups.iter().position(|&x|x==c).ok_or_else(||error("column must appear in GROUP BY"))?;
                    output.push(Output::Group(k));headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                }
                Item::Aggregate(kind,n)=>{
                    let c=n.as_ref().map(|n|bind(n).map(|c|c.column)).transpose()?;
                    if c.is_none()&&*kind!=Agg::Count{return Err(error("aggregate requires column"));}
                    if *kind==Agg::Sum&&c.is_some_and(|c|matches!(types[c],LogicalType::Varchar|LogicalType::UHugeInt)){
                        return Err(error("SUM not supported for this type"));
                    }
                    let is_distinct=s.distinct_args[i];
                    let label=match kind{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
                    headings.push(alias.clone().unwrap_or_else(||format!("{label}({}{})",
                        if is_distinct{"DISTINCT "}else{""},n.as_ref().map_or("*",|n|n.column.as_str()))));
                    if *kind==Agg::Avg{
                        if !is_distinct{return Err(error("ordinary AVG mixed with DISTINCT aggregates not yet supported"));}
                        if !c.is_some_and(|c|types[c].signed()||types[c].unsigned()||types[c]==LogicalType::HugeInt){
                            return Err(error("AVG DISTINCT currently requires integer input"));
                        }
                    }
                    if is_distinct&&matches!(kind,Agg::Count|Agg::Sum|Agg::Avg){
                        let c=c.ok_or_else(||error("DISTINCT requires column"))?;
                        let slot=if let Some(i)=distinct.iter().position(|&x|x==c){i}else{distinct.push(c);distinct.len()-1};
                        output.push(Output::Distinct(slot,*kind));
                    }else{
                        output.push(Output::Ordinary(ordinary.len()));ordinary.push(Ordinary{kind:*kind,column:c});
                    }
                }
                _=>return Err(error("DISTINCT aggregate currently requires named-column aggregate arguments and group keys")),
            }
        }
        let order=bind_order(&s.order,&headings,|n|{
            let c=bind(n)?.column;
            let k=groups.iter().position(|&x|x==c).ok_or_else(||error("ORDER BY column must appear in GROUP BY"))?;
            if let Some(i)=output.iter().position(|x|matches!(x,Output::Group(j) if *j==k)){return Ok(i);}
            let i=output.len();output.push(Output::Group(k));Ok(i)
        })?;
        if output.len()>256||group_lanes.len()>256{return Err(error("DISTINCT aggregate width limit"));}
        let entry=self.catalog.get_mut(&s.relations[0].table).expect("bound table");
        let dict=&entry.dictionary;let table=&mut entry.table;
        let program=filter.map(|p|FilterProgram::compile(table.column_count(),p)).transpose().map_err(QueryError::from)?;
        let cap=self.limits.max_groups;
        let mut states=BTreeMap::new();let mut cells=0;
        if groups.is_empty(){
            group(&mut states,Vec::new(),Vec::new,&ordinary,&distinct,types,cap,&mut cells)?;
        }
        table.visit_indexed(program.as_ref(),|_,block,selection|{
            let read_keys=|row|groups.iter().map(|&c|
                wide_select::read_value_at(block,types[c],dict,wide::start(types,c),row)).collect();
            let key_at=|row|group_lanes.iter().map(|&c|block.column(c).expect("bound group lane").get(row)).collect();
            // Ungrouped or a certified constant group: observe the
            // DISTINCT support once per source column and block.
            if group_lanes.iter().all(|&c|constant(block.column(c).expect("bound group lane"))){
                let Some(row)=selection.rows().next()else{return Ok(());};
                let g=group(&mut states,key_at(row),||read_keys(row),&ordinary,&distinct,types,cap,&mut cells)?;
                for (s,&c) in g.supports.iter_mut().zip(&distinct){
                    s.observe(block,wide::start(types,c),selection,&mut cells)?;
                }
                if !ordinary.is_empty(){
                    for row in selection.rows(){
                        for (dst,&op) in g.ordinary.iter_mut().zip(&ordinary){update(dst,op,block,types,dict,row)?;}
                    }
                }
            }else{
                for row in selection.rows(){
                    let g=group(&mut states,key_at(row),||read_keys(row),&ordinary,&distinct,types,cap,&mut cells)?;
                    for (dst,&op) in g.ordinary.iter_mut().zip(&ordinary){update(dst,op,block,types,dict,row)?;}
                    for (s,&c) in g.supports.iter_mut().zip(&distinct){
                        let before=s.cells();s.row(block,wide::start(types,c),row);adjust(&mut cells,before,s.cells())?;
                    }
                }
            }
            Ok(())
        })?;
        let mut rows=Vec::new();
        for (_,g) in states{
            let mut row=Vec::with_capacity(output.len());
            for o in &output{
                row.push(match *o{
                    Output::Group(i)=>g.keys[i].clone(),
                    Output::Ordinary(i)=>g.ordinary[i].clone(),
                    Output::Distinct(i,Agg::Count)=>Value::Count(g.supports[i].count()),
                    Output::Distinct(i,Agg::Sum)=>g.supports[i].sum(types[distinct[i]])?,
                    Output::Distinct(i,Agg::Avg)=>{
                        let n=g.supports[i].count();
                        if n==0{Value::Null}else{
                            let Value::Integer(sum)=g.supports[i].sum(types[distinct[i]])?else{return Err(QueryError::InvalidBindings.into());};
                            Value::float(crate::numeric::scaled_mean(sum,u64::try_from(n).map_err(|_|QueryError::Overflow)?,0).ok_or(QueryError::Overflow)?)
                        }
                    },
                    _=>return Err(QueryError::InvalidBindings.into()),
                });
            }
            rows.push(row);
        }
        finish_rows(rows,headings,&order,s.offset,s.limit,self.limits.max_result_rows)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_interval_union_and_boundary_arithmetic(){
        let mut s=Intervals::default();
        for (a,b) in [(0,9),(5,15),(-4,-1),(20,21),(16,19)]{s.insert(a,b);}
        assert_eq!(s.0.len(),1);assert_eq!(s.count(),26);
        assert_eq!(s.sum(LogicalType::BigInt).unwrap(),Value::Integer(221));
        let mut s=Intervals::default();
        s.insert(i64::MAX-1,i64::MAX);s.insert(i64::MIN,i64::MIN+1);
        assert_eq!(s.count(),4);assert_eq!(s.sum(LogicalType::BigInt).unwrap(),Value::Integer(-2));
        let mut s=Intervals::default();s.insert(i64::MIN,i64::MIN+2);
        assert_eq!(s.sum(LogicalType::UBigInt).unwrap(),Value::Integer(3));
    }
}
