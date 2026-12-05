//! External equality JOIN partitioning. Equal normalized keys must
//! reach the same bucket; exact ON and WHERE evaluation is delegated
//! to the native relational executor, including hash collisions.
use super::*;
use hash_spill::{HashRows,Tagged,TaggedCursor};
use std::collections::hash_map::RandomState as HashRandomState;

pub(super) const LEFT:&str="rd_arrow_join_left";
pub(super) const RIGHT:&str="rd_arrow_join_right";
pub(super) fn candidate(q:&Select)->bool{
    q.relations.len()==2&&join_sources(q).is_some()&&!q.equalities.is_empty()&&
    q.range_comparisons.is_empty()&&q.join_expressions.is_empty()&&q.join_predicates.is_empty()
}
pub(super) struct BoundKeys{left:Vec<usize>,right:Vec<usize>,types:Vec<T>}
fn exact_domain(t:T)->bool{
    integer_type(t)||matches!(t,T::HugeInt|T::UHugeInt|T::Boolean|T::Varchar|T::Blob|
        T::Float|T::Double|T::Decimal(_)|T::Date|T::Time|T::Timestamp|T::TimestampS|T::TimestampMs|
        T::TimestampNs|T::TimestampTz|T::Uuid|T::Interval)
}
pub(super) fn bind(q:&Select,schemas:[&Schema;2])->Result<Option<BoundKeys>,DatabaseError>{
    if !candidate(q){return Ok(None);}
    if q.relations[0].alias==q.relations[1].alias{return Err(error("duplicate relation alias"));}
    let resolve=|n:&Name|->Result<(usize,usize),DatabaseError>{
        let mut found=None;
        for (i,schema) in schemas.iter().enumerate(){
            if n.qualifier.as_ref().is_some_and(|a|a!=&q.relations[i].alias){continue;}
            if let Some(c)=schema.fields().iter().position(|f|f.name().eq_ignore_ascii_case(&n.column)){
                if found.is_some(){return Err(error("ambiguous Arrow JOIN column"));}
                found=Some((i,c));
            }
        }
        found.ok_or_else(||error(format!("unknown Arrow JOIN column {}",n.column)))
    };
    let mut keys=BoundKeys{left:Vec::new(),right:Vec::new(),types:Vec::new()};
    for (a,b) in &q.equalities{
        let (a,b)=(resolve(a)?,resolve(b)?);
        if a.0==b.0{return Ok(None);}
        let (l,r)=if a.0==0{(a.1,b.1)}else{(b.1,a.1)};
        let lt=logical_type(schemas[0].field(l)).map_err(arrow_error)?;
        let rt=logical_type(schemas[1].field(r)).map_err(arrow_error)?;
        // Cross-type equality can involve recoding or rounding. Do
        // not partition it using a merely similar physical encoding.
        if lt!=rt||!exact_domain(lt){return Ok(None);}
        keys.left.push(l);keys.right.push(r);keys.types.push(lt);
    }
    Ok(Some(keys))
}
pub(super) fn side_query(q:&Select,index:usize,empty:bool)->Select{
    let mut base=q.clone();base.relations=vec![q.relations[index].clone()];
    base.relations[0].table=if index==0{LEFT.into()}else{RIGHT.into()};
    base.main_tables.clear();base.items=vec![Item::Star];base.aliases=vec![None];base.distinct_args=vec![false];
    base.equalities.clear();base.range_comparisons.clear();base.joins.clear();base.join_expressions.clear();base.join_predicates.clear();
    base.using_join=None;base.using_columns.clear();base.filter=None;base.distinct=None;base.order.clear();
    base.offset=0;base.limit=if empty{Some(0)}else{None};base
}
fn partition(mut scan:ArrowSqlScan,indices:&[usize],types:&[T],side:u8,hasher:HashRandomState)->Result<TaggedCursor,DatabaseError>{
    let mut output=HashRows::with_hasher(&scan.columns,&scan.types,scan.limits,hasher)?;
    while let Some((rows,_))=scan.next_rows_inner(false)?{
        for row in rows{
            let key=indices.iter().zip(types).map(|(&i,&t)|{
                let value=row.get(i).ok_or_else(||error("partition JOIN key index out of range"))?.clone();
                crate::database::set_ops::normalize(value,t).map_err(DatabaseError::from)
            }).collect::<Result<Vec<_>,_>>()?;
            output.push_key(row,key,side,true)?;
        }
    }
    output.finish()
}
struct Buckets{left:TaggedCursor,right:TaggedCursor,l:Option<Tagged>,r:Option<Tagged>}
impl Buckets{
    fn gather(cursor:&mut TaggedCursor,pending:&mut Option<Tagged>,hash:i64,limits:Limits,bytes:&mut usize)->Result<Vec<Vec<Value>>,DatabaseError>{
        let mut rows=Vec::new();
        while pending.as_ref().is_some_and(|r|r.hash==hash){
            let row=pending.take().expect("partition head").row;
            *bytes=bytes.saturating_add(row.iter().map(row_charge).fold(64usize,usize::saturating_add));
            if rows.len()>=limits.max_table_rows||*bytes>MAX_BATCH_BYTES/4{return Err(error("partition JOIN heavy-key bucket limit"));}
            rows.push(row);*pending=cursor.next()?;
        }
        Ok(rows)
    }
    fn next(&mut self,limits:Limits)->Result<Option<(Vec<Vec<Value>>,Vec<Vec<Value>>)>,DatabaseError>{
        let hash=match(&self.l,&self.r){
            (None,None)=>return Ok(None),
            (Some(l),None)=>l.hash,(None,Some(r))=>r.hash,(Some(l),Some(r))=>l.hash.min(r.hash),
        };
        let mut bytes=0;
        let left=Self::gather(&mut self.left,&mut self.l,hash,limits,&mut bytes)?;
        let right=Self::gather(&mut self.right,&mut self.r,hash,limits,&mut bytes)?;
        Ok(Some((left,right)))
    }
}
pub(super) struct PartitionJoinPlan{
    sources:Option<(ArrowSqlScan,ArrowSqlScan)>,keys:BoundKeys,buckets:Option<Buckets>,
    schemas:[SchemaRef;2],types:[Vec<T>;2],query:Select,
    columns:Vec<String>,output_types:Vec<T>,limits:Limits,
}
impl PartitionJoinPlan{
    pub(super) fn new(left:ArrowSqlScan,right:ArrowSqlScan,keys:BoundKeys,query:Select,columns:Vec<String>,output_types:Vec<T>,limits:Limits)->Self{
        let schemas=[left.output.clone(),right.output.clone()];
        let types=[left.types.clone(),right.types.clone()];
        Self{sources:Some((left,right)),keys,buckets:None,schemas,types,query,columns,output_types,limits}
    }
    fn prepare(&mut self)->Result<(),DatabaseError>{
        let (left,right)=self.sources.take().ok_or_else(||error("partition JOIN sources missing"))?;
        let hasher=HashRandomState::new();
        let mut left=partition(left,&self.keys.left,&self.keys.types,0,hasher.clone())?;
        let mut right=partition(right,&self.keys.right,&self.keys.types,1,hasher)?;
        let l=left.next()?;let r=right.next()?;
        self.buckets=Some(Buckets{left,right,l,r});Ok(())
    }
    pub(super) fn next(&mut self)->Result<Option<Vec<Vec<Value>>>,DatabaseError>{
        if self.sources.is_some(){self.prepare()?;}
        loop{
            let Some(buckets)=self.buckets.as_mut()else{return Ok(None);};
            let Some((left,right))=buckets.next(self.limits)?else{self.buckets=None;return Ok(None);};
            // Each exact-key bucket is complete on both sides. Outer,
            // semi and anti membership can therefore be resolved by
            // the existing kernel without global match bitmaps.
            let mut db=Database::new(self.limits);
            for (i,rows) in [left,right].iter().enumerate(){
                let schema=self.schemas[i].clone();
                let batches=rows.chunks(crate::query::BLOCK_ROWS).map(|r|batch_from_rows(schema.clone(),&self.types[i],r));
                import_scan_table(&mut db,if i==0{LEFT}else{RIGHT},RecordBatchIterator::new(batches,schema.clone()))?;
            }
            let (types,result)=db.select_typed(self.query.clone())?;
            let ResultSet::Rows{columns,rows}=result else{return Err(error("partition JOIN requires rows"));};
            if types!=self.output_types||columns!=self.columns{return Err(error("partition JOIN result schema changed"));}
            if !rows.is_empty(){return Ok(Some(rows));}
        }
    }
}
