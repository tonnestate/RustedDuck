//! Exact DISTINCT on the projected native observation space.
//! DISTINCT ON retains only one representative per observed key.
use super::{bind_order,compare_values,error,finish_rows,wide_select,Database,DatabaseError,
    LogicalType,Name,ResultSet,Select,SortKey,Value};
use crate::optimizer::ColumnRef;
use crate::predicate::{Column,FilterProgram,Predicate,PredicateBlock};
use crate::query::{QueryError,Selection};
use crate::sql::Item;
use crate::wide;
use std::cmp::Ordering;
use std::collections::{BTreeMap,BTreeSet,HashSet};

const MAX_CELLS:usize=8_388_608;
type Key=Vec<Option<i64>>;

pub(super) fn finish_materialized(result:ResultSet,offset:usize,limit:Option<usize>,max:usize)
    ->Result<ResultSet,DatabaseError>
{
    let ResultSet::Rows{columns,mut rows}=result else{return Err(error("DISTINCT requires rows"));};
    if rows.len().checked_mul(columns.len()).map_or(true,|n|n>MAX_CELLS){
        return Err(error("DISTINCT materialized cell limit"));
    }
    let mut seen=HashSet::new();
    rows.retain(|r|seen.insert(super::set_ops::SetRowKey(r.clone())));
    drop(seen);
    // The existing SELECT has already ordered the complete result.
    finish_rows(rows,columns,&[],offset,limit,max)
}

fn constant(c:&Column)->bool{
    match c.range(){
        None=>true, // all NULL
        Some((lo,hi))=>lo==hi&&c.validity_words().is_none(),
    }
}
fn lanes(types:&[LogicalType],columns:&[usize])->Vec<usize>{
    let mut out=BTreeSet::new();
    for &c in columns{
        let start=wide::start(types,c);out.insert(start);
        if types[c].is_wide(){out.insert(start+1);}
    }
    out.into_iter().collect()
}
// All key coordinates must be constant. Lexicographic ordering then
// needs only the first nonconstant sort field. An all-valid injective
// affine numeric coordinate has an exact endpoint optimum even for a
// filtered, noncontiguous selection. Text codes and wide pairs must not
// be mistaken for a single numeric ordering coordinate.
fn representative(block:&PredicateBlock,selection:Selection<'_>,key_lanes:&[usize],
    order:&[SortKey],projection:&[usize],types:&[LogicalType])->Option<usize>
{
    if !key_lanes.iter().all(|&i|constant(block.column(i).expect("bound lane"))){return None;}
    for &(slot,desc,_) in order{
        let c=projection[slot];let ty=types[c];let lane=wide::start(types,c);
        let col=block.column(lane).expect("bound order lane");
        if constant(col)&&(!ty.is_wide()||constant(block.column(lane+1).expect("bound wide lane"))){continue;}
        if ty.is_wide()||ty==LogicalType::Varchar||col.validity_words().is_some(){return None;}
        let (_,step)=col.affine_parameters().filter(|&(_,step)|step!=0)?;
        return if (step>0)==desc{selection.last_row()}else{selection.rows().next()};
    }
    selection.rows().next()
}
fn admit(count:usize,width:usize,cap:usize)->Result<(),QueryError>{
    if count>cap||count.checked_mul(width).map_or(true,|n|n>MAX_CELLS){
        Err(QueryError::JoinOutputLimit)
    }else{Ok(())}
}
impl Database{
    pub(super) fn select_distinct(&mut self,s:&Select,on:&[Name],schema:&[String],types:&[LogicalType],
        bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,filter:Option<&Predicate>)
        ->Result<ResultSet,DatabaseError>
    {
        let mut headings=Vec::new();let mut projection=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{headings.extend(schema.iter().cloned());projection.extend(0..schema.len());}
                Item::Column(n)=>{
                    projection.push(bind(n)?.column);
                    headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                }
                _=>return Err(error("invalid native DISTINCT projection")),
            }
        }
        if projection.is_empty()||projection.len()>256{return Err(error("DISTINCT projection width limit"));}
        let key_columns=if on.is_empty(){projection.clone()}else{
            on.iter().map(|n|bind(n).map(|r|r.column)).collect::<Result<Vec<_>,_>>()?
        };
        let order:Vec<SortKey>=bind_order(&s.order,&headings,|n|{
            let c=bind(n)?.column;
            if let Some(i)=projection.iter().position(|&i|i==c){return Ok(i);}
            if on.is_empty(){return Err(error("native DISTINCT ORDER BY requires a projected column"));}
            let i=projection.len();projection.push(c);Ok(i)
        })?;
        let key_lanes=lanes(types,&key_columns);
        let mut canonical_columns=key_columns.clone();
        canonical_columns.sort_unstable();canonical_columns.dedup();
        let key_fields=wide_select::group_key_fields(types,&canonical_columns);
        let entry=self.catalog.get_mut(&s.relations[0].table).expect("bound table");
        // UNIQUE alone is insufficient: SQL UNIQUE admits duplicate
        // NULL tuples. Every component of a covering key must also
        // have a certified NOT NULL constraint.
        let unique=entry.keys.iter().any(|k|k.columns.iter().all(|&c|
            entry.not_null[c]&&key_columns.contains(&c)));
        let dictionary=&entry.dictionary;
        let table=&mut entry.table;
        let program=filter.map(|p|FilterProgram::compile(table.column_count(),p))
            .transpose().map_err(QueryError::from)?;
        if s.limit==Some(0){
            return Ok(ResultSet::Rows{columns:headings,rows:Vec::new()});
        }
        let cap=self.limits.max_table_rows;
        let max=self.limits.max_result_rows;
        let output_width=projection.len();
        let mut groups=BTreeMap::<Key,Vec<Value>>::new();
        let mut rows=Vec::new();
        // A certified unique key makes DISTINCT an identity. Avoid the
        // set entirely, including the comparison of physical tuples.
        if unique{
            let mut skip=if order.is_empty(){s.offset}else{0};
            let take=if order.is_empty(){s.limit.unwrap_or(usize::MAX)}else{usize::MAX};
            table.visit_indexed(program.as_ref(),|_,block,selection|{
                for row in selection.rows(){
                    if skip!=0{skip-=1;continue;}
                    if rows.len()>=take{break;}
                    admit(rows.len()+1,output_width,if order.is_empty(){max}else{cap})?;
                    rows.push(projection.iter().map(|&c|
                        wide_select::read_value_at(block,types[c],dictionary,wide::start(types,c),row)).collect());
                }
                Ok(())
            })?;
            let (offset,limit)=if order.is_empty(){(0,None)}else{(s.offset,s.limit)};
            return finish_rows(rows,headings,&order,offset,limit,max);
        }
        let width=key_lanes.len().checked_add(output_width).ok_or(QueryError::Overflow)?;
        table.visit_indexed(program.as_ref(),|_,block,selection|{
            // Certified constant groups with a constant or affine
            // leading order have one sufficient observation.
            let one=representative(block,selection,&key_lanes,&order,&projection,types);
            let count=if one.is_some(){0}else{usize::MAX};
            for row in one.into_iter().chain(selection.rows().take(count)){
                let k=wide_select::group_key(block,&key_fields,row);
                let read=|c:usize|wide_select::read_value_at(block,types[c],dictionary,wide::start(types,c),row);
                if let Some(previous)=groups.get_mut(&k){
                    if on.is_empty()||order.is_empty(){continue;}
                    // Observe only the ordering coordinates until a
                    // strictly better representative is certified.
                    let mut cmp=Ordering::Equal;
                    for &(i,desc,nulls_first) in &order{
                        cmp=compare_values(&read(projection[i]),&previous[i],desc,nulls_first);
                        if cmp!=Ordering::Equal{break;}
                    }
                    if cmp==Ordering::Less{*previous=projection.iter().map(|&c|read(c)).collect();}
                }else{
                    admit(groups.len()+1,width,cap)?;
                    groups.insert(k,projection.iter().map(|&c|read(c)).collect());
                }
            }
            Ok(())
        })?;
        rows.extend(groups.into_values());
        finish_rows(rows,headings,&order,s.offset,s.limit,max)
    }
}
