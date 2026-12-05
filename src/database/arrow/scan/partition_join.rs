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
fn resolve(q:&Select,schemas:[&Schema;2],n:&Name)->Result<(usize,usize),DatabaseError>{
        let mut found=None;
        for (i,schema) in schemas.iter().enumerate(){
            if n.qualifier.as_ref().is_some_and(|a|a!=&q.relations[i].alias){continue;}
            if let Some(c)=schema.fields().iter().position(|f|f.name().eq_ignore_ascii_case(&n.column)){
                if found.is_some(){return Err(error("ambiguous Arrow JOIN column"));}
                found=Some((i,c));
            }
        }
        found.ok_or_else(||error(format!("unknown Arrow JOIN column {}",n.column)))
}
pub(super) fn bind(q:&Select,schemas:[&Schema;2])->Result<Option<BoundKeys>,DatabaseError>{
    if !candidate(q){return Ok(None);}
    if q.relations[0].alias==q.relations[1].alias{return Err(error("duplicate relation alias"));}
    let mut keys=BoundKeys{left:Vec::new(),right:Vec::new(),types:Vec::new()};
    for (a,b) in &q.equalities{
        let (a,b)=(resolve(q,schemas,a)?,resolve(q,schemas,b)?);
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
impl BoundKeys{
    pub(super) fn remap(&mut self,columns:&[Vec<usize>;2])->Result<(),DatabaseError>{
        for (i,keys) in [&mut self.left,&mut self.right].into_iter().enumerate(){
            for key in keys{
                *key=columns[i].binary_search(key).map_err(|_|error("partition JOIN key omitted from projection"))?;
            }
        }
        Ok(())
    }
}
fn scalar_names(e:&sql::Scalar,add:&mut impl FnMut(&Name)->Result<(),DatabaseError>)->Result<(),DatabaseError>{
    use sql::Scalar::*;
    match e{
        Column(n)=>add(n),
        Cast(a,..)|Not(a)=>scalar_names(a,add),
        Binary(_,a,b)|Logic(_,a,b)=>{scalar_names(a,add)?;scalar_names(b,add)},
        Literal(_)|WideLiteral(_)|RealLiteral(_)|TextLiteral(_)|Boolean(_)=>Ok(()),
        _=>Err(error("unsupported partition JOIN scalar dependency")),
    }
}
fn condition_names(c:&Condition,add:&mut impl FnMut(&Name)->Result<(),DatabaseError>)->Result<(),DatabaseError>{
    use Condition::*;
    match c{
        Compare(n,..)|RealCompare(n,..)|TextCompare(n,..)|IsNull(n)|Truth(n)=>add(n),
        Regex(r)=>add(&r.column),Pattern(r)=>add(&r.column),
        ColumnCompare(a,_,b)=>{add(a)?;add(b)},
        And(a,b)|Or(a,b)=>{condition_names(a,add)?;condition_names(b,add)},
        Not(a)=>condition_names(a,add),Constant(_)=>Ok(()),
        _=>Err(error("unsupported partition JOIN condition dependency")),
    }
}
pub(super) fn projection(q:&Select,schemas:[&Schema;2])->Result<[Vec<usize>;2],DatabaseError>{
    let mut needed=[BTreeSet::new(),BTreeSet::new()];
    if q.items.iter().any(|i|matches!(i,Item::Star)){
        for i in 0..if q.joins[0].existence(){1}else{2}{needed[i].extend(0..schemas[i].fields().len());}
    }
    let mut add=|name:&Name|{
        let (i,c)=resolve(q,schemas,name)?;needed[i].insert(c);Ok(())
    };
    for item in &q.items{
        match item{
            Item::Star=>{},Item::Column(n)=>add(n)?,Item::Expression(e)=>scalar_names(e,&mut add)?,
            Item::Regex(r)=>add(&r.column)?,Item::Pattern(r)=>add(&r.column)?,Item::TextTransform(r)=>add(&r.column)?,
            _=>return Err(error("unsupported partition JOIN projection dependency")),
        }
    }
    for (a,b) in &q.equalities{add(a)?;add(b)?;}
    if let Some(c)=q.filter.as_ref(){condition_names(c,&mut add)?;}
    if needed.iter().any(|p|p.is_empty()){return Err(error("partition JOIN source has no key columns"));}
    Ok(needed.map(|p|p.into_iter().collect()))
}
pub(super) fn side_filter(q:&Select,schemas:[&Schema;2],side:usize)->Result<Option<Condition>,DatabaseError>{
    // Only INNER WHERE conjuncts may be evaluated before joining.
    // Outer null-extension and existence joins retain full residuals.
    if q.joins[0]!=sql::JoinType::Inner{return Ok(None);}
    fn filter(q:&Select,schemas:[&Schema;2],c:&Condition,side:usize)->Result<Option<Condition>,DatabaseError>{
        if let Condition::And(a,b)=c{
            let a=filter(q,schemas,a,side)?;let b=filter(q,schemas,b,side)?;
            return Ok(match(a,b){(Some(a),Some(b))=>Some(Condition::And(Box::new(a),Box::new(b))),(Some(a),None)|(None,Some(a))=>Some(a),_=>None});
        }
        let mut local=true;
        condition_names(c,&mut |n|{let (i,_)=resolve(q,schemas,n)?;local&=i==side;Ok(())})?;
        Ok(local.then(||c.clone()))
    }
    q.filter.as_ref().map(|c|filter(q,schemas,c,side)).transpose().map(Option::flatten)
}
pub(super) fn side_query(q:&Select,index:usize,empty:bool,schema:&Schema,projection:&[usize],filter:Option<Condition>)->Select{
    let mut base=q.clone();base.relations=vec![q.relations[index].clone()];
    base.relations[0].table=if index==0{LEFT.into()}else{RIGHT.into()};
    base.main_tables.clear();base.items=projection.iter().map(|&i|Item::Column(Name{qualifier:Some(base.relations[0].alias.clone()),column:schema.field(i).name().to_ascii_lowercase()})).collect();
    base.aliases=vec![None;base.items.len()];base.distinct_args=vec![false;base.items.len()];
    base.equalities.clear();base.range_comparisons.clear();base.joins.clear();base.join_expressions.clear();base.join_predicates.clear();
    base.using_join=None;base.using_columns.clear();base.filter=filter;base.distinct=None;base.order.clear();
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
struct Bucket{left:Vec<Vec<Value>>,right:Vec<Vec<Value>>,bytes:usize}
impl Bucket{
    fn bound(&self)->usize{self.left.len().saturating_mul(self.right.len()).saturating_add(self.left.len()).saturating_add(self.right.len())}
}
struct Buckets{left:TaggedCursor,right:TaggedCursor,l:Option<Tagged>,r:Option<Tagged>,pending:Option<Bucket>}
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
    fn take_bucket(&mut self,limits:Limits)->Result<Option<Bucket>,DatabaseError>{
        if let Some(bucket)=self.pending.take(){return Ok(Some(bucket));}
        let hash=match(&self.l,&self.r){
            (None,None)=>return Ok(None),
            (Some(l),None)=>l.hash,(None,Some(r))=>r.hash,(Some(l),Some(r))=>l.hash.min(r.hash),
        };
        let mut bytes=0;
        let left=Self::gather(&mut self.left,&mut self.l,hash,limits,&mut bytes)?;
        let right=Self::gather(&mut self.right,&mut self.r,hash,limits,&mut bytes)?;
        Ok(Some(Bucket{left,right,bytes}))
    }
    fn next(&mut self,limits:Limits)->Result<Option<(Vec<Vec<Value>>,Vec<Vec<Value>>)>,DatabaseError>{
        let Some(mut out)=self.take_bucket(limits)?else{return Ok(None);};
        let mut bound=out.bound();
        // Thousands of singleton hash buckets must not open thousands
        // of native catalogs. Combine complete disjoint hash groups;
        // different hashes cannot have matching SQL equality keys.
        let row_cap=limits.max_table_rows.min(4096);
        while out.left.len().saturating_add(out.right.len())<row_cap&&out.bytes<8*1024*1024&&bound<limits.max_result_rows{
            let Some(mut next)=self.take_bucket(limits)?else{break;};
            let rows=out.left.len().saturating_add(out.right.len()).saturating_add(next.left.len()).saturating_add(next.right.len());
            let bytes=out.bytes.saturating_add(next.bytes);let new_bound=bound.saturating_add(next.bound());
            if rows>row_cap||bytes>8*1024*1024||new_bound>limits.max_result_rows{
                self.pending=Some(next);break;
            }
            out.left.append(&mut next.left);out.right.append(&mut next.right);out.bytes=bytes;bound=new_bound;
        }
        Ok(Some((out.left,out.right)))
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
        self.buckets=Some(Buckets{left,right,l,r,pending:None});Ok(())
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
