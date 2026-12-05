//! External equality JOIN partitioning. Equal normalized keys must
//! reach the same bucket; exact ON and WHERE evaluation is delegated
//! to the native relational executor, including hash collisions.
use super::*;
use hash_spill::{HashRows,Tagged,TaggedCursor};
use std::collections::hash_map::RandomState as HashRandomState;

pub(super) const LEFT:&str="rd_arrow_join_left";
pub(super) const RIGHT:&str="rd_arrow_join_right";
pub(super) fn candidate(q:&Select)->bool{
    q.relations.len()==2&&join_sources_for(q,true).is_some()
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
        // A necessary equality alone is sufficient for partitioning.
        // Narrow signed and unsigned integers embed losslessly in i128.
        // Unsupported equalities remain in native ON, never in the
        // hash key. With no safe key every row uses one replay bucket.
        let common=if lt==rt&&exact_domain(lt){Some(lt)}
            else if integer_type(lt)&&integer_type(rt){Some(T::HugeInt)}else{None};
        if let Some(t)=common{keys.left.push(l);keys.right.push(r);keys.types.push(t);}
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
        Cast(a,..)|Not(a)|TemporalPart(_,a,_)=>scalar_names(a,add),
        Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>{scalar_names(a,add)?;scalar_names(b,add)},
        BinaryCall(_,args)|ListCall(_,args)|TemporalCall(_,args)=>{for a in args{scalar_names(a,add)?;}Ok(())},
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
    let mut add=|name:&Name|->Result<(),DatabaseError>{
        let (i,c)=if q.joins[0].existence(){
            (0,bind_name(name,schemas[0],&q.relations[0].alias)?)
        }else{resolve(q,schemas,name)?};
        needed[i].insert(c);Ok(())
    };
    for item in &q.items{
        match item{
            Item::Star=>{},Item::Column(n)=>add(n)?,Item::Expression(e)=>scalar_names(e,&mut add)?,
            Item::Regex(r)=>add(&r.column)?,Item::Pattern(r)=>add(&r.column)?,Item::TextTransform(r)=>add(&r.column)?,
            _=>return Err(error("unsupported partition JOIN projection dependency")),
        }
    }
    if let Some(c)=q.filter.as_ref(){condition_names(c,&mut add)?;}
    let mut add=|name:&Name|->Result<(),DatabaseError>{
        let (i,c)=resolve(q,schemas,name)?;needed[i].insert(c);Ok(())
    };
    for (a,b) in &q.equalities{add(a)?;add(b)?;}
    for (a,_,b) in &q.range_comparisons{add(a)?;add(b)?;}
    for (_,a,_,b) in &q.join_expressions{scalar_names(a,&mut add)?;scalar_names(b,&mut add)?;}
    for (_,p) in &q.join_predicates{scalar_names(p,&mut add)?;}
    for (i,p) in needed.iter_mut().enumerate(){
        if p.is_empty(){
            if schemas[i].fields().is_empty(){return Err(error("empty partition JOIN source schema"));}
            p.insert(0);
        }
    }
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
type Rows=Vec<Vec<Value>>;
struct Bucket{left:Rows,right:Rows,bytes:usize}
impl Bucket{
    fn bound(&self)->usize{self.left.len().saturating_mul(self.right.len()).saturating_add(self.left.len()).saturating_add(self.right.len())}
}
enum Work{Small(Bucket),Heavy(HeavyBucket)}
struct Buckets{left:TaggedCursor,right:TaggedCursor,l:Option<Tagged>,r:Option<Tagged>,pending:Option<Work>}
fn tile_rows(limits:Limits)->usize{
    let cap=limits.max_result_rows.min(limits.max_factor_rows).max(1);
    let mut n=1usize;
    while n<4096&&(n+1).saturating_mul(n+1)<=cap{n+=1;}
    n.min(limits.max_table_rows.max(1))
}
impl Buckets{
    fn gather(cursor:&mut TaggedCursor,pending:&mut Option<Tagged>,hash:i64,store:&mut spill::TileStore)->Result<(),DatabaseError>{
        while pending.as_ref().is_some_and(|r|r.hash==hash){
            store.push(pending.take().expect("partition head").row)?;
            *pending=cursor.next()?;
        }
        Ok(())
    }
    fn take_bucket(&mut self,limits:Limits,schemas:&[SchemaRef;2],types:&[Vec<T>;2])->Result<Option<Work>,DatabaseError>{
        if let Some(bucket)=self.pending.take(){return Ok(Some(bucket));}
        let hash=match(&self.l,&self.r){
            (None,None)=>return Ok(None),
            (Some(l),None)=>l.hash,(None,Some(r))=>r.hash,(Some(l),Some(r))=>l.hash.min(r.hash),
        };
        let cap=tile_rows(limits);
        let mut left=spill::TileStore::new(schemas[0].clone(),types[0].clone(),cap);
        let mut right=spill::TileStore::new(schemas[1].clone(),types[1].clone(),cap);
        Self::gather(&mut self.left,&mut self.l,hash,&mut left)?;
        Self::gather(&mut self.right,&mut self.r,hash,&mut right)?;
        let bytes=left.memory_bytes().saturating_add(right.memory_bytes());
        let bound=left.rows().saturating_mul(right.rows()).saturating_add(left.rows()).saturating_add(right.rows());
        if left.tiles()<=1&&right.tiles()<=1&&bound<=limits.max_result_rows&&bytes<=8*1024*1024{
            let l=if left.tiles()==0{Vec::new()}else{left.read(0)?};
            let r=if right.tiles()==0{Vec::new()}else{right.read(0)?};
            Ok(Some(Work::Small(Bucket{left:l,right:r,bytes})))
        }else{Ok(Some(Work::Heavy(HeavyBucket::new(left,right))))}
    }
    fn next(&mut self,limits:Limits,schemas:&[SchemaRef;2],types:&[Vec<T>;2])->Result<Option<Work>,DatabaseError>{
        let Some(work)=self.take_bucket(limits,schemas,types)?else{return Ok(None);};
        let mut out=match work{Work::Small(b)=>b,other=>return Ok(Some(other))};
        let mut bound=out.bound();
        // Combine only complete disjoint hash groups. Heavy groups
        // remain independent and may be replayed over many tiles.
        let row_cap=limits.max_table_rows.min(limits.max_factor_rows).min(4096);
        while out.left.len().saturating_add(out.right.len())<row_cap&&out.bytes<8*1024*1024&&bound<limits.max_result_rows{
            let Some(work)=self.take_bucket(limits,schemas,types)?else{break;};
            let mut next=match work{Work::Small(b)=>b,other=>{self.pending=Some(other);break;}};
            let rows=out.left.len().saturating_add(out.right.len()).saturating_add(next.left.len()).saturating_add(next.right.len());
            let bytes=out.bytes.saturating_add(next.bytes);let new_bound=bound.saturating_add(next.bound());
            if rows>row_cap||bytes>8*1024*1024||new_bound>limits.max_result_rows{
                self.pending=Some(Work::Small(next));break;
            }
            out.left.append(&mut next.left);out.right.append(&mut next.right);out.bytes=bytes;bound=new_bound;
        }
        Ok(Some(Work::Small(out)))
    }
}
// The native kernel determines ON membership for every tile pair.
// WHERE is deliberately absent from the match query, so filtering a
// matched pair cannot accidentally produce an unmatched outer row.
struct HeavyBucket{
    left:spill::TileStore,right:spill::TileStore,
    li:usize,ri:usize,tail:usize,active:Option<Rows>,left_matched:Vec<bool>,
    right_matched:Vec<Vec<bool>>,
}
struct Kernel<'a>{schemas:&'a [SchemaRef;2],types:&'a [Vec<T>;2],query:&'a Select,
    columns:&'a [String],output_types:&'a [T],limits:Limits}
impl Kernel<'_>{
    fn run(&self,q:Select,left:&[Vec<Value>],right:&[Vec<Value>])->Result<Rows,DatabaseError>{
        let mut db=Database::new(self.limits);
        for (i,rows) in [left,right].iter().enumerate(){
            let schema=self.schemas[i].clone();
            let batches=rows.chunks(crate::query::BLOCK_ROWS).map(|r|batch_from_rows(schema.clone(),&self.types[i],r));
            import_scan_table(&mut db,if i==0{LEFT}else{RIGHT},RecordBatchIterator::new(batches,schema.clone()))?;
        }
        let (types,result)=db.select_typed(q)?;
        let ResultSet::Rows{columns,rows}=result else{return Err(error("partition JOIN requires rows"));};
        if types!=self.output_types||columns!=self.columns{return Err(error("partition JOIN result schema changed"));}
        Ok(rows)
    }
    fn mark(&self,left:&[Vec<Value>],right:&[Vec<Value>],lm:&mut [bool],rm:Option<&mut [bool]>)->Result<(),DatabaseError>{
        if left.is_empty()||right.is_empty(){return Ok(());}
        if wide::width(&self.types[0])>=256||wide::width(&self.types[1])>=256{
            return Err(error("partition JOIN match ordinal width limit"));
        }
        let both=rm.is_some();
        let mut q=self.query.clone();q.filter=None;q.distinct=None;
        q.joins[0]=if both{sql::JoinType::Inner}else{sql::JoinType::Semi};
        q.items.clear();q.aliases.clear();q.distinct_args.clear();
        let mut db=Database::new(self.limits);
        for (i,rows) in [left,right].iter().enumerate(){
            let mut names=self.schemas[i].fields().iter().map(|f|f.name().to_owned()).collect::<Vec<_>>();
            let mut name="__rd_join_tile_id".to_owned();
            while names.contains(&name){name.push('_');if name.len()>255{return Err(error("partition JOIN ordinal name limit"));}}
            names.push(name.clone());
            let mut types=self.types[i].clone();types.push(T::BigInt);
            let schema=arrow_schema(&names,&types,&vec![true;types.len()]).map_err(arrow_error)?;
            let tagged=rows.iter().enumerate().map(|(n,row)|{
                let mut row=row.clone();row.push(Value::Integer(n as i128));row
            }).collect::<Vec<_>>();
            let batches=tagged.chunks(crate::query::BLOCK_ROWS).map(|r|batch_from_rows(schema.clone(),&types,r));
            import_scan_table(&mut db,if i==0{LEFT}else{RIGHT},RecordBatchIterator::new(batches,schema.clone()))?;
            if i==0||both{
                q.items.push(Item::Column(Name{qualifier:Some(q.relations[i].alias.clone()),column:name}));
                q.aliases.push(None);q.distinct_args.push(false);
            }
        }
        let ResultSet::Rows{rows,..}=db.select(q)?else{return Err(error("partition JOIN match rows missing"));};
        let mut rm=rm;
        let ordinal=|v:&Value|if let Value::Integer(n)=v{usize::try_from(*n).map_err(|_|error("partition JOIN match ordinal overflow"))}else{Err(error("partition JOIN match ordinal type"))};
        for row in rows{
            if row.len()!=if both{2}else{1}{return Err(error("partition JOIN match width mismatch"));}
            *lm.get_mut(ordinal(&row[0])?).ok_or_else(||error("partition JOIN left match out of range"))?=true;
            if let Some(r)=rm.as_deref_mut(){*r.get_mut(ordinal(&row[1])?).ok_or_else(||error("partition JOIN right match out of range"))?=true;}
        }
        Ok(())
    }
}
impl HeavyBucket{
    fn new(left:spill::TileStore,right:spill::TileStore)->Self{
        Self{left,right,li:0,ri:0,tail:0,active:None,left_matched:Vec::new(),right_matched:Vec::new()}
    }
    fn next(&mut self,k:&Kernel<'_>)->Result<Option<Rows>,DatabaseError>{
        use sql::JoinType::*;
        let kind=k.query.joins[0];
        let keep_left=matches!(kind,Left|Full|Semi|Anti);
        let keep_right=matches!(kind,Right|Full);
        if keep_right&&self.right_matched.is_empty(){
            // Occurrence flags, not row keys. Bound even the match
            // metadata for a duplicate-heavy external input.
            if self.right.rows()>MAX_BATCH_BYTES/8{return Err(error("partition JOIN match bitmap limit"));}
            self.right_matched.resize_with(self.right.tiles(),Vec::new);
        }
        loop{
            if self.li<self.left.tiles(){
                if self.active.is_none(){
                    let rows=self.left.read(self.li)?;
                    self.left_matched=vec![false;rows.len()];self.active=Some(rows);self.ri=0;
                }
                let left=self.active.as_ref().expect("left join tile");
                if self.ri<self.right.tiles(){
                    let ri=self.ri;self.ri+=1;
                    let right=self.right.read(ri)?;
                    if keep_right{
                        let rm=&mut self.right_matched[ri];
                        if rm.is_empty(){rm.resize(right.len(),false);}
                        if rm.len()!=right.len(){return Err(error("partition JOIN right tile changed"));}
                        k.mark(left,&right,&mut self.left_matched,Some(rm))?;
                    }else if keep_left{
                        k.mark(left,&right,&mut self.left_matched,None)?;
                    }
                    if kind.existence(){
                        if self.left_matched.iter().all(|v|*v){self.ri=self.right.tiles();}
                        continue;
                    }
                    let mut q=k.query.clone();q.joins[0]=Inner;
                    let rows=k.run(q,left,&right)?;
                    if !rows.is_empty(){return Ok(Some(rows));}
                    continue;
                }
                let left=self.active.take().expect("completed left tile");self.li+=1;
                if keep_left{
                    let selected=left.into_iter().zip(&self.left_matched)
                        .filter_map(|(r,&matched)|(matched==(kind==Semi)).then_some(r)).collect::<Rows>();
                    if !selected.is_empty(){
                        let mut q=k.query.clone();
                        if kind.existence(){
                            // The native binder exposes only left
                            // columns outside ON for SEMI/ANTI. Now
                            // that ON is decided, apply WHERE and the
                            // projection to the retained occurrences.
                            q.relations.truncate(1);q.joins.clear();q.equalities.clear();
                            q.range_comparisons.clear();q.join_expressions.clear();q.join_predicates.clear();
                        }
                        let rows=k.run(q,&selected,&[])?;
                        if !rows.is_empty(){return Ok(Some(rows));}
                    }
                }
                continue;
            }
            if keep_right&&self.tail<self.right.tiles(){
                let i=self.tail;self.tail+=1;
                let rows=self.right.read(i)?;
                let matched=&self.right_matched[i];
                let selected=rows.into_iter().enumerate().filter_map(|(j,r)|(!matched.get(j).copied().unwrap_or(false)).then_some(r)).collect::<Rows>();
                if !selected.is_empty(){
                    let rows=k.run(k.query.clone(),&[],&selected)?;
                    if !rows.is_empty(){return Ok(Some(rows));}
                }
                continue;
            }
            return Ok(None);
        }
    }
}
pub(super) struct PartitionJoinPlan{
    sources:Option<(ArrowSqlScan,ArrowSqlScan)>,keys:BoundKeys,buckets:Option<Buckets>,heavy:Option<HeavyBucket>,
    schemas:[SchemaRef;2],types:[Vec<T>;2],query:Select,
    columns:Vec<String>,output_types:Vec<T>,limits:Limits,
}
impl PartitionJoinPlan{
    pub(super) fn new(left:ArrowSqlScan,right:ArrowSqlScan,keys:BoundKeys,query:Select,columns:Vec<String>,output_types:Vec<T>,limits:Limits)->Self{
        let schemas=[left.output.clone(),right.output.clone()];
        let types=[left.types.clone(),right.types.clone()];
        Self{sources:Some((left,right)),keys,buckets:None,heavy:None,schemas,types,query,columns,output_types,limits}
    }
    fn prepare(&mut self)->Result<(),DatabaseError>{
        let (left,right)=self.sources.take().ok_or_else(||error("partition JOIN sources missing"))?;
        let hasher=HashRandomState::new();
        let mut left=partition(left,&self.keys.left,&self.keys.types,0,hasher.clone())?;
        let mut right=partition(right,&self.keys.right,&self.keys.types,1,hasher)?;
        let l=left.next()?;let r=right.next()?;
        self.buckets=Some(Buckets{left,right,l,r,pending:None});Ok(())
    }
    pub(super) fn next(&mut self)->Result<Option<Rows>,DatabaseError>{
        if self.sources.is_some(){self.prepare()?;}
        loop{
            let kernel=Kernel{schemas:&self.schemas,types:&self.types,query:&self.query,
                columns:&self.columns,output_types:&self.output_types,limits:self.limits};
            if let Some(heavy)=self.heavy.as_mut(){
                if let Some(rows)=heavy.next(&kernel)?{return Ok(Some(rows));}
                self.heavy=None;
            }
            let Some(buckets)=self.buckets.as_mut()else{return Ok(None);};
            let Some(work)=buckets.next(self.limits,&self.schemas,&self.types)?else{self.buckets=None;return Ok(None);};
            match work{
                Work::Heavy(heavy)=>self.heavy=Some(heavy),
                Work::Small(b)=>{
                    let rows=kernel.run(self.query.clone(),&b.left,&b.right)?;
                    if !rows.is_empty(){return Ok(Some(rows));}
                }
            }
        }
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn replay_tiles_match_native_for_range_disjunction_null_safe_and_outer_joins(){
        let types=[vec![T::BigInt,T::BigInt],vec![T::BigInt,T::BigInt]];
        let schemas=[arrow_schema(&["k".into(),"x".into()],&types[0],&[true,true]).unwrap(),
            arrow_schema(&["k".into(),"y".into()],&types[1],&[true,true]).unwrap()];
        let row=|k:Option<i128>,v:i128|vec![k.map_or(Value::Null,Value::Integer),Value::Integer(v)];
        let left=vec![row(Some(1),10),row(Some(1),20),row(None,30),row(Some(3),40),row(Some(5),50)];
        let right=vec![row(Some(1),5),row(None,6),row(Some(1),7),row(Some(2),8),row(Some(7),9)];
        let limits=Limits::default();
        for (text,exists) in [
            ("SELECT a.x,b.y FROM rd_arrow_join_left a JOIN rd_arrow_join_right b ON a.k<b.k",false),
            ("SELECT a.x,b.y FROM rd_arrow_join_left a LEFT JOIN rd_arrow_join_right b ON a.k=b.k AND a.x>b.y",false),
            ("SELECT a.x,b.y FROM rd_arrow_join_left a RIGHT JOIN rd_arrow_join_right b ON a.k=b.k OR a.k<b.k",false),
            ("SELECT a.x,b.y FROM rd_arrow_join_left a FULL JOIN rd_arrow_join_right b ON a.k IS NOT DISTINCT FROM b.k WHERE a.x IS NULL OR b.y IS NULL",false),
            ("SELECT a.x FROM rd_arrow_join_left a SEMI JOIN rd_arrow_join_right b ON a.k<b.k",true),
            ("SELECT a.x FROM rd_arrow_join_left a ANTI JOIN rd_arrow_join_right b ON a.k=b.k OR a.k>b.k",true),
        ]{
            let sql::Statement::Select(q)=sql::parse_with_types(text,&std::collections::BTreeMap::new()).unwrap()else{panic!("select");};
            let columns=if exists{vec!["x".into()]}else{vec!["x".into(),"y".into()]};
            let output_types=vec![T::BigInt;columns.len()];
            let kernel=Kernel{schemas:&schemas,types:&types,query:&q,columns:&columns,output_types:&output_types,limits};
            let mut expected=kernel.run(q.clone(),&left,&right).unwrap();
            let mut l=spill::TileStore::new(schemas[0].clone(),types[0].clone(),2);
            let mut r=spill::TileStore::new(schemas[1].clone(),types[1].clone(),2);
            for row in &left{l.push(row.clone()).unwrap();}for row in &right{r.push(row.clone()).unwrap();}
            assert!(l.tiles()>1&&r.tiles()>1);
            let mut bucket=HeavyBucket::new(l,r);let mut got=Vec::new();
            while let Some(rows)=bucket.next(&kernel).unwrap(){got.extend(rows);}
            let keys=(0..columns.len()).map(|i|(i,false,true)).collect::<Vec<_>>();
            expected.sort_unstable_by(|a,b|crate::database::compare_rows(a,b,&keys));
            got.sort_unstable_by(|a,b|crate::database::compare_rows(a,b,&keys));
            assert_eq!(got,expected,"{text}");
        }
    }
}
