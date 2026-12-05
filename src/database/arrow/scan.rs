//! Streaming scans for repeatable Arrow providers. The provider can
//! prune columns and apply a conservative filter. Native SQL always
//! evaluates the full residual predicate on the returned rows.
use super::*;
use crate::predicate::Compare;
use crate::database::Limits;
use sql::{Condition,Item,Name,Select};
use crate::types::LogicalType as T;
#[path="scan/spill.rs"]
mod spill;
#[path="scan/partition_window.rs"]
mod partition_window;
#[path="scan/hash_spill.rs"]
mod hash_spill;
#[path="scan/partition_join.rs"]
mod partition_join;
#[path="scan/aggregate_spill.rs"]
mod aggregate_spill;
#[path="scan/join_chain.rs"]
pub(in crate::database) mod join_chain;

#[derive(Clone,Debug,PartialEq,Eq)]
pub enum ArrowScanPredicate{
    Integer{column:usize,op:Compare,value:Option<i128>},
    IsNull{column:usize},
    Text{column:usize,op:Compare,value:String},
    Boolean{column:usize},
    Constant(bool),
    And(Box<Self>,Box<Self>),
    Or(Box<Self>,Box<Self>),
    Not(Box<Self>),
}
#[derive(Clone,Debug)]
pub struct ArrowScanRequest{
    /// Original source column indices, unique and in ascending order.
    pub projection:Vec<usize>,
    /// Optional exact SQL three-valued predicate in original coordinates.
    /// Providers may ignore it. If used, they must preserve every TRUE
    /// row in original order; false positives are checked by the engine.
    pub predicate:Option<ArrowScanPredicate>,
}
/// A stable repeatable relation. Each call opens an independent scan
/// of the same logical snapshot. Return exactly the requested projected
/// schema and preserve row order and multiplicity. Producer callbacks
/// must not re-enter the consuming connection.
pub trait ArrowScanSource:Send+Sync{
    fn schema(&self)->SchemaRef;
    fn scan(&self,request:&ArrowScanRequest)->Result<Box<dyn RecordBatchReader+Send>,ArrowError>;
}

/// A native storage snapshot is also a repeatable projected source.
pub(in crate::database) struct NativeScanSource{entry:Entry,schema:SchemaRef}
impl NativeScanSource{
    pub(in crate::database) fn new(entry:&Entry)->Result<Self,DatabaseError>{
        let nullable=entry.not_null.iter().map(|n|!*n).collect::<Vec<_>>();
        let schema=arrow_schema(&entry.names,&entry.types,&nullable).map_err(arrow_error)?;
        Ok(Self{entry:crate::database::mvcc::copy_entry(entry)?,schema})
    }
}
impl ArrowScanSource for NativeScanSource{
    fn schema(&self)->SchemaRef{self.schema.clone()}
    fn scan(&self,request:&ArrowScanRequest)->Result<Box<dyn RecordBatchReader+Send>,ArrowError>{
        validate_projection(self.schema.as_ref(),&request.projection)?;
        let schema=project_schema(self.schema.as_ref(),&request.projection);
        let reader=NativeProjectionReader{entry:crate::database::mvcc::copy_entry(&self.entry).map_err(db_error)?,
            schema,projection:request.projection.clone(),block:0,failed:false};
        // Native blocks already support selection. The complete SQL
        // residual remains authoritative; this source never drops rows.
        Ok(Box::new(reader))
    }
}
struct NativeProjectionReader{entry:Entry,schema:SchemaRef,projection:Vec<usize>,block:usize,failed:bool}
impl Iterator for NativeProjectionReader{
    type Item=Result<RecordBatch,ArrowError>;
    fn next(&mut self)->Option<Self::Item>{
        if self.failed||self.block>=self.entry.table.block_count(){return None;}
        let result=(||{
            let block=self.entry.table.block_at(self.block).map_err(|e|db_error(e.into()))?;
            export_projected_block(self.schema.clone(),&self.entry,&block,&self.projection)
        })();
        self.block+=1;if result.is_err(){self.failed=true;}
        Some(result)
    }
}
impl RecordBatchReader for NativeProjectionReader{fn schema(&self)->SchemaRef{self.schema.clone()}}
fn validate_projection(schema:&Schema,projection:&[usize])->Result<(),ArrowError>{
    if projection.is_empty()||projection.iter().any(|&i|i>=schema.fields().len())||
        projection.windows(2).any(|p|p[0]>=p[1]){return Err(invalid("invalid Arrow scan projection"));}
    Ok(())
}
/// Owned IPC file or stream. Decoding uses Arrow's projected reader;
/// integer/NULL predicates are evaluated before native row conversion.
/// Each scan reopens the same immutable bytes.
pub struct IpcScanSource{
    bytes:Arc<[u8]>,schema:SchemaRef,file:bool,
}
impl IpcScanSource{
    pub fn try_new(bytes:Vec<u8>)->Result<Self,ArrowError>{
        if bytes.len()>MAX_BATCH_BYTES{return Err(invalid("Arrow IPC source byte limit"));}
        let file=bytes.starts_with(b"ARROW1");
        let bytes:Arc<[u8]>=bytes.into();
        let schema=Self::open(bytes.clone(),file,None)?.schema();
        registration_schema(schema.as_ref()).map_err(db_error)?;
        Ok(Self{bytes,schema,file})
    }
    fn open(bytes:Arc<[u8]>,file:bool,projection:Option<Vec<usize>>)->Result<Box<dyn RecordBatchReader+Send>,ArrowError>{
        let input=std::io::Cursor::new(bytes);
        if file{Ok(Box::new(arrow_ipc::reader::FileReader::try_new(input,projection)?))}
        else{Ok(Box::new(arrow_ipc::reader::StreamReader::try_new(input,projection)?))}
    }
}
impl ArrowScanSource for IpcScanSource{
    fn schema(&self)->SchemaRef{self.schema.clone()}
    fn scan(&self,request:&ArrowScanRequest)->Result<Box<dyn RecordBatchReader+Send>,ArrowError>{
        validate_projection(self.schema.as_ref(),&request.projection)?;
        let reader=Self::open(self.bytes.clone(),self.file,Some(request.projection.clone()))?;
        if let Some(predicate)=&request.predicate{
            let schema=reader.schema();
            let types=schema.fields().iter().map(|f|logical_type(f)).collect::<Result<Vec<_>,_>>()?;
            Ok(Box::new(PushdownReader{reader,schema,types,projection:request.projection.clone(),predicate:predicate.clone(),failed:false}))
        }else{Ok(reader)}
    }
}
struct PushdownReader{
    reader:Box<dyn RecordBatchReader+Send>,schema:SchemaRef,types:Vec<T>,
    projection:Vec<usize>,predicate:ArrowScanPredicate,failed:bool,
}
impl PushdownReader{
    fn cell(&self,batch:&RecordBatch,column:usize,row:usize)->Result<Value,ArrowError>{
        let i=self.projection.binary_search(&column).map_err(|_|invalid("predicate column not projected"))?;
        value(batch.column(i).as_ref(),self.types[i],row)
    }
    fn evaluate(&self,p:&ArrowScanPredicate,batch:&RecordBatch,row:usize)->Result<Option<bool>,ArrowError>{
        use ArrowScanPredicate as P;
        Ok(match p{
            P::Constant(v)=>Some(*v),
            P::Boolean{column}=>match self.cell(batch,*column,row)?{Value::Boolean(v)=>Some(v),Value::Null=>None,_=>return Err(invalid("boolean predicate type"))},
            P::Text{column,op,value:rhs}=>match self.cell(batch,*column,row)?{
                Value::Null=>None,
                Value::Text(lhs)=>{let cmp=lhs.as_ref().cmp(rhs.as_str());Some(match op{Compare::Eq=>cmp.is_eq(),Compare::Ne=>!cmp.is_eq(),Compare::Lt=>cmp.is_lt(),Compare::Le=>!cmp.is_gt(),Compare::Gt=>cmp.is_gt(),Compare::Ge=>!cmp.is_lt()})},
                _=>return Err(invalid("text predicate type")),
            },
            P::IsNull{column}=>Some(self.cell(batch,*column,row)?==Value::Null),
            P::Integer{column,op,value:rhs}=>{
                let lhs=match self.cell(batch,*column,row)?{
                    Value::Null=>None,
                    Value::Integer(n)=>Some(n),
                    Value::Unsigned(n)|Value::Count(n)=>Some(i128::try_from(n).map_err(|_|invalid("integer predicate range"))?),
                    _=>return Err(invalid("integer predicate type")),
                };
                match (lhs,*rhs){
                    (Some(a),Some(b))=>Some(match op{Compare::Eq=>a==b,Compare::Ne=>a!=b,Compare::Lt=>a<b,Compare::Le=>a<=b,Compare::Gt=>a>b,Compare::Ge=>a>=b}),
                    _=>None,
                }
            }
            P::And(a,b)=>{
                let a=self.evaluate(a,batch,row)?;let b=self.evaluate(b,batch,row)?;
                match (a,b){(Some(false),_)|(_,Some(false))=>Some(false),(Some(true),Some(true))=>Some(true),_=>None}
            }
            P::Or(a,b)=>{
                let a=self.evaluate(a,batch,row)?;let b=self.evaluate(b,batch,row)?;
                match (a,b){(Some(true),_)|(_,Some(true))=>Some(true),(Some(false),Some(false))=>Some(false),_=>None}
            }
            P::Not(a)=>self.evaluate(a,batch,row)?.map(|v|!v),
        })
    }
}
impl Iterator for PushdownReader{
    type Item=Result<RecordBatch,ArrowError>;
    fn next(&mut self)->Option<Self::Item>{
        if self.failed{return None;}
        let batch=self.reader.next()?;
        let result=batch.and_then(|batch|{
            if batch.schema().as_ref()!=self.schema.as_ref()||
                batch.num_rows().saturating_mul(batch.num_columns())>MAX_CELLS||batch.get_array_memory_size()>MAX_BATCH_BYTES{
                return Err(invalid("Arrow pushdown input schema/resource limit"));
            }
            let mask=(0..batch.num_rows()).map(|r|self.evaluate(&self.predicate,&batch,r).map(|v|v==Some(true))).collect::<Result<Vec<_>,_>>()?;
            if mask.iter().all(|&v|v){return Ok(batch);}
            // Avoid copying even for a nontrivial contiguous match.
            if let Some(first)=mask.iter().position(|&v|v){
                let end=mask.iter().rposition(|&v|v).expect("first true")+1;
                if mask[first..end].iter().all(|&v|v){return Ok(batch.slice(first,end-first));}
            }else{return Ok(batch.slice(0,0));}
            // A sparse codec without an Arrow filter kernel can still
            // use the authoritative native residual over every row.
            Ok(arrow_select::filter::filter_record_batch(&batch,&BooleanArray::from(mask)).unwrap_or(batch))
        });
        if result.is_err(){self.failed=true;}
        Some(result)
    }
}
impl RecordBatchReader for PushdownReader{fn schema(&self)->SchemaRef{self.schema.clone()}}

pub(in crate::database) fn all_columns(schema:&Schema)->ArrowScanRequest{
    ArrowScanRequest{projection:(0..schema.fields().len()).collect(),predicate:None}
}
pub(in crate::database) fn project_schema(schema:&Schema,indices:&[usize])->SchemaRef{
    Arc::new(Schema::new_with_metadata(indices.iter().map(|&i|schema.fields()[i].clone()).collect::<Vec<_>>(),schema.metadata().clone()))
}
// Preserve the pre-existing ordinary SQL executor's plan and resource
// semantics for newly admitted stateful operators. Explicit streaming
// is opt-in until differential runtime conformance has been verified.
pub(in crate::database) fn auto_scan(q:&Select)->bool{
    q.distinct.is_none()&&q.groups.is_empty()&&q.order.is_empty()&&
    q.items.iter().all(|i|matches!(i,Item::Star|Item::Column(_)))
}
pub(in crate::database) fn relation_name(q:&Select)->Option<&str>{
    if q.relations.len()!=1||!q.ctes.is_empty()||!q.set_ops.is_empty()||
        q.distinct.as_ref().is_some_and(|on|!on.is_empty())||q.grouping_sets.is_some()||q.having.is_some()||
        (q.qualify.is_some()&&!crate::database::window::has_window(q))||q.qualify.as_ref().is_some_and(has_subquery)||q.groups.iter().any(|n|n.column==sql::GROUP_ALL_EXPANSION)||!q.joins.is_empty()||
        !q.equalities.is_empty()||!q.range_comparisons.is_empty()||!q.join_expressions.is_empty()||
        !q.join_predicates.is_empty()||q.asof||q.positional||q.using_join.is_some()||
        !stream_projection(q){return None;}
    let r=&q.relations[0];
    if r.derived.is_some()||r.json_source.is_some()||r.series_source.is_some()||
        r.unnest_source.is_some()||r.ppr_source.is_some(){return None;}
    Some(sql::base_relation_name(&r.table))
}
// Admit row-local deterministic expressions. Session effects, windows,
// lambdas and scalar subqueries stay on the general native planner.
fn stream_scalar(e:&sql::Scalar)->bool{
    use sql::Scalar::*;
    match e{
        Column(_)|Literal(_)|WideLiteral(_)|RealLiteral(_)|TextLiteral(_)|Boolean(_)=>true,
        Cast(a,..)|Not(a)=>stream_scalar(a),
        Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>stream_scalar(a)&&stream_scalar(b),
        TemporalPart(_,a,_)=>stream_scalar(a),
        TemporalCall(_,args)=>args.iter().all(stream_scalar),
        ListCall(crate::list::Function::Comparison(_)|crate::list::Function::IsNull(_),args)=>args.iter().all(stream_scalar),
        BinaryCall(crate::blob::Function::DistinctFrom(_)|crate::blob::Function::Between(_)|crate::blob::Function::LikeMatch(..)|
            crate::blob::Function::Coalesce|crate::blob::Function::If|crate::blob::Function::IfNull|crate::blob::Function::NullIf|
            crate::blob::Function::Lower|crate::blob::Function::Upper|crate::blob::Function::Trim|
            crate::blob::Function::Math(_),args)=>args.iter().all(stream_scalar),
        _=>false,
    }
}
fn grouped(q:&Select)->bool{
    !q.groups.is_empty()||q.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..)))
}
fn stream_projection(q:&Select)->bool{
    if crate::database::window::has_window(q){return !grouped(q)&&q.distinct.is_none()&&(prefix_windows(q)||partition_window::domains(q).is_some());}
    if !grouped(q){return q.items.iter().all(stream_item);}
    q.distinct.is_none()&&q.items.iter().all(|i|match i{
        Item::Column(_)|Item::Aggregate(..)=>true,
        Item::AggregateExpression(_,e)=>stream_scalar(e),
        _=>false,
    })
}
fn prefix_windows(q:&Select)->bool{q.qualify.is_none()&&q.items.iter().all(|i|matches!(i,Item::Star|Item::Column(_))||stream_window(i).is_some())}
fn stream_item(i:&Item)->bool{
    match i{
        Item::Star|Item::Column(_)|Item::Regex(_)|Item::TextTransform(_)|Item::Pattern(_)=>true,
        Item::Expression(e)=>stream_scalar(e),
        _=>false,
    }
}
fn scalar_columns(e:&sql::Scalar,schema:&Schema,alias:&str,needed:&mut BTreeSet<usize>)->Result<(),DatabaseError>{
    use sql::Scalar::*;
    match e{
        Column(n)=>{needed.insert(bind_name(n,schema,alias)?);}
        Cast(a,..)|Not(a)|TemporalPart(_,a,_)=>scalar_columns(a,schema,alias,needed)?,
        Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>{scalar_columns(a,schema,alias,needed)?;scalar_columns(b,schema,alias,needed)?;}
        BinaryCall(_,args)|ListCall(_,args)|TemporalCall(_,args)=>{for a in args{scalar_columns(a,schema,alias,needed)?;}}
        Literal(_)|WideLiteral(_)|RealLiteral(_)|TextLiteral(_)|Boolean(_)=>{},
    }
    Ok(())
}
fn bind_name(n:&Name,schema:&Schema,alias:&str)->Result<usize,DatabaseError>{
    if n.qualifier.as_deref().is_some_and(|q|q!=alias){return Err(error("unknown Arrow scan qualifier"));}
    schema.fields().iter().position(|f|f.name().eq_ignore_ascii_case(&n.column))
        .ok_or_else(||error(format!("unknown Arrow scan column {}",n.column)))
}
fn integer_type(t:T)->bool{
    matches!(t,T::TinyInt|T::SmallInt|T::Integer|T::BigInt|T::UTinyInt|T::USmallInt|T::UInteger|T::UBigInt)
}
fn dependencies(c:&Condition,schema:&Schema,alias:&str,needed:&mut BTreeSet<usize>)
    ->Result<Option<ArrowScanPredicate>,DatabaseError>{
    use Condition::*;
    let mut add=|n:&Name|{
        let i=bind_name(n,schema,alias)?;
        needed.insert(i);Ok::<usize,DatabaseError>(i)
    };
    Ok(match c{
        Compare(n,op,v)=>{
            let i=add(n)?;
            let t=logical_type(schema.field(i)).map_err(arrow_error)?;
            if integer_type(t)&&v.map_or(true,|x|x.as_i128().is_some()){
                Some(ArrowScanPredicate::Integer{column:i,op:*op,value:v.and_then(|x|x.as_i128())})
            }else{None}
        }
        IsNull(n)=>{
            let i=add(n)?;
            // Dictionary and run-end NULLs can differ from the physical
            // parent bitmap; leave those residual-only.
            if matches!(schema.field(i).data_type(),DataType::Dictionary(..)|DataType::RunEndEncoded(..)|DataType::Union(..)){None}
            else{Some(ArrowScanPredicate::IsNull{column:i})}
        }
        Constant(v)=>Some(ArrowScanPredicate::Constant(*v)),
        TextCompare(n,op,v)=>{let i=add(n)?;if logical_type(schema.field(i)).map_err(arrow_error)?==T::Varchar{Some(ArrowScanPredicate::Text{column:i,op:*op,value:v.clone()})}else{None}}
        Truth(n)=>{let i=add(n)?;if logical_type(schema.field(i)).map_err(arrow_error)?==T::Boolean{Some(ArrowScanPredicate::Boolean{column:i})}else{None}}
        RealCompare(n,..)=>{add(n)?;None}
        Regex(r)=>{add(&r.column)?;None}
        Pattern(p)=>{add(&p.column)?;None}
        ColumnCompare(a,_,b)=>{add(a)?;add(b)?;None}
        And(a,b)|Or(a,b)=>{
            let a=dependencies(a,schema,alias,needed)?;
            let b=dependencies(b,schema,alias,needed)?;
            match (a,b){
                (Some(a),Some(b)) if matches!(c,And(..))=>Some(ArrowScanPredicate::And(Box::new(a),Box::new(b))),
                (Some(a),Some(b))=>Some(ArrowScanPredicate::Or(Box::new(a),Box::new(b))),
                _=>None,
            }
        }
        Not(a)=>dependencies(a,schema,alias,needed)?.map(|p|ArrowScanPredicate::Not(Box::new(p))),
        SubqueryExists(..)|SubqueryCompare(..)=>return Err(error("subquery requires general Arrow scan")),
    })
}
// Split only top-level conjunctions. Under OR or NOT every subtree
// must be exact; otherwise a partial predicate could discard TRUE rows.
fn pushdown(c:&Condition,schema:&Schema,alias:&str,needed:&mut BTreeSet<usize>)->Result<Option<ArrowScanPredicate>,DatabaseError>{
    if let Condition::And(a,b)=c{
        let a=pushdown(a,schema,alias,needed)?;let b=pushdown(b,schema,alias,needed)?;
        Ok(match(a,b){(Some(a),Some(b))=>Some(ArrowScanPredicate::And(Box::new(a),Box::new(b))),(Some(p),None)|(None,Some(p))=>Some(p),(None,None)=>None})
    }else{dependencies(c,schema,alias,needed)}
}
fn has_subquery(c:&Condition)->bool{
    match c{
        Condition::SubqueryExists(..)|Condition::SubqueryCompare(..)=>true,
        Condition::And(a,b)|Condition::Or(a,b)=>has_subquery(a)||has_subquery(b),
        Condition::Not(a)=>has_subquery(a),_=>false,
    }
}
fn import_scan_table<R:RecordBatchReader>(db:&mut Database,key:&str,reader:R)->Result<(),DatabaseError>{
    let (schema,table)=sql::object_parts(key).ok_or_else(||error("invalid Arrow scan table"))?;
    if schema!="main"{db.schemas.insert(schema.to_owned());}
    db.import_arrow(schema,table,reader,ImportMode::Create).map(|_|())
}
// Group keys and aggregate state use the same logical equality and
// accumulation contracts as the native typed aggregate executor.
use crate::database::{set_ops::SetRowKey,typed_arithmetic::{AggregateBound,AggregateState,AggregateDistinctKey}};
use std::collections::{HashMap,HashSet};
enum GroupOutput{Key(usize),Aggregate(usize)}
struct GroupOp{bound:AggregateBound,kind:sql::Agg,input:Option<usize>,distinct:bool,external_mark:Option<usize>}
struct GroupState{keys:Vec<Value>,values:Vec<AggregateState>,supports:Vec<Option<HashSet<AggregateDistinctKey>>>,charges:Vec<usize>,ordinal:i64}
struct GroupPlan{
    key_count:usize,ops:Vec<GroupOp>,outputs:Vec<GroupOutput>,
    index:HashMap<SetRowKey,usize>,groups:Vec<GroupState>,bytes:usize,
}
fn row_charge(v:&Value)->usize{std::mem::size_of::<Value>().saturating_add(payload_bytes(v))}
impl GroupPlan{
    fn rewrite(q:&Select,query:&mut Select,schema:&Schema,alias:&str)->Result<Self,DatabaseError>{
        let keys=q.groups.iter().map(|n|bind_name(n,schema,alias)).collect::<Result<Vec<_>,_>>()?;
        query.items=q.groups.iter().cloned().map(Item::Column).collect();
        let mut ops=Vec::new();let mut outputs=Vec::new();
        for (i,item) in q.items.iter().enumerate(){
            let (kind,input)=match item{
                Item::Column(n)=>{
                    let index=bind_name(n,schema,alias)?;
                    let key=keys.iter().position(|&k|k==index).ok_or_else(||error("column must appear in GROUP BY"))?;
                    outputs.push(GroupOutput::Key(key));continue;
                }
                Item::Aggregate(kind,Some(n))=>(*kind,Some(Item::Column(n.clone()))),
                Item::Aggregate(sql::Agg::Count,None)=>(sql::Agg::Count,None),
                Item::AggregateExpression(kind,e)=>(*kind,Some(Item::Expression(e.clone()))),
                _=>return Err(error("unsupported streaming aggregate")),
            };
            let distinct=q.distinct_args.get(i).copied().unwrap_or(false);
            if distinct&&matches!(item,Item::Aggregate(_,None)){return Err(error("DISTINCT requires an aggregate argument"));}
            let slot=input.map(|input|{let i=query.items.len();query.items.push(input);i});
            outputs.push(GroupOutput::Aggregate(ops.len()));
            ops.push(GroupOp{bound:AggregateBound::value_only(kind),kind,input:slot,distinct:distinct&&!matches!(kind,sql::Agg::Min|sql::Agg::Max),external_mark:None});
        }
        // COUNT(*) has no value argument. A count-only scan still
        // needs a row carrier; its value (including NULL) is ignored.
        if query.items.is_empty(){let f=schema.fields().first().ok_or_else(||error("empty scan schema"))?;
            query.items.push(Item::Column(Name{qualifier:Some(alias.to_owned()),column:f.name().to_ascii_lowercase()}));}
        query.groups.clear();query.aliases=vec![None;query.items.len()];query.distinct_args=vec![false;query.items.len()];
        Ok(Self{key_count:keys.len(),ops,outputs,index:HashMap::new(),groups:Vec::new(),bytes:0})
    }
    fn bind(&mut self,types:&[T],limits:Limits)->Result<(),DatabaseError>{
        for op in &self.ops{
            if let Some(i)=op.input{let ty=*types.get(i).ok_or_else(||error("missing streaming aggregate input"))?;
                crate::database::typed_arithmetic::aggregate_type(op.kind,ty)?;}
        }
        if self.key_count==0{self.group(Vec::new(),limits)?;}
        Ok(())
    }
    fn charge(&mut self,n:usize)->Result<(),DatabaseError>{
        self.bytes=self.bytes.checked_add(n).ok_or_else(||error("streamed group state overflow"))?;
        if self.bytes>MAX_BATCH_BYTES{return Err(error("streamed group state byte limit"));}
        Ok(())
    }
    fn group(&mut self,keys:Vec<Value>,limits:Limits)->Result<usize,DatabaseError>{
        let key=SetRowKey(keys.clone());
        if let Some(&i)=self.index.get(&key){return Ok(i);}
        if self.groups.len()>=limits.max_groups{return Err(error("streamed group count limit"));}
        self.charge(keys.iter().map(row_charge).fold(128usize.saturating_add(self.ops.len().saturating_mul(128)),usize::saturating_add).saturating_mul(2))?;
        let i=self.groups.len();self.index.insert(key,i);
        self.groups.push(GroupState{keys,values:self.ops.iter().map(|op|op.bound.initial()).collect(),
            supports:self.ops.iter().map(|op|(op.distinct&&op.external_mark.is_none()).then(HashSet::new)).collect(),charges:vec![0;self.ops.len()],ordinal:0});
        Ok(i)
    }
    fn fold(&mut self,row:Vec<Value>,limits:Limits)->Result<(),DatabaseError>{self.fold_at(row,limits,0)}
    fn fold_at(&mut self,row:Vec<Value>,limits:Limits,ordinal:i64)->Result<(),DatabaseError>{
        if row.len()<self.key_count{return Err(error("streamed group key width mismatch"));}
        let before=self.groups.len();let i=self.group(row[..self.key_count].to_vec(),limits)?;
        if i==before{self.groups[i].ordinal=ordinal;}
        let mut charge=0usize;
        {
            let g=&mut self.groups[i];
            for (j,op) in self.ops.iter().enumerate(){
                if let Some(mark)=op.external_mark{
                    match row.get(mark){Some(Value::Boolean(true))=>{},Some(Value::Boolean(false))=>continue,
                        _=>return Err(error("streamed aggregate distinct mark missing"))}
                }
                let mut v=op.input.map_or(Value::Integer(1),|i|row[i].clone());
                if v==Value::Null{continue;}
                if let Some(s)=g.supports[j].as_mut(){
                    let key=AggregateDistinctKey::from_value(&v);
                    if !s.insert(key){continue;}
                    charge=charge.saturating_add(row_charge(&v).saturating_add(64));
                }
                if matches!(op.kind,sql::Agg::Min|sql::Agg::Max){
                    let size=row_charge(&v);
                    charge=charge.saturating_add(size.saturating_sub(g.charges[j]));
                    g.charges[j]=g.charges[j].max(size);
                }
                if matches!(op.kind,sql::Agg::Sum|sql::Agg::Avg){
                    if let Value::Unsigned(n)=v{v=Value::Integer(i128::try_from(n).map_err(|_|error("streamed aggregate integer overflow"))?);}
                }
                op.bound.fold(&mut g.values[j],v).map_err(crate::query::QueryError::from)?;
            }
        }
        self.charge(charge)
    }
    fn drain(&mut self)->Result<Vec<(Vec<Value>,i64)>,DatabaseError>{
        let groups=std::mem::take(&mut self.groups);self.index.clear();self.bytes=0;
        let mut rows=Vec::with_capacity(groups.len());
        for g in groups{
            let values=self.ops.iter().zip(g.values).map(|(op,state)|op.bound.finish(state)).collect::<Result<Vec<_>,_>>()?;
            let row=self.outputs.iter().map(|o|match o{GroupOutput::Key(i)=>g.keys[*i].clone(),GroupOutput::Aggregate(i)=>values[*i].clone()}).collect();
            rows.push((row,g.ordinal));
        }
        Ok(rows)
    }
    fn finish(mut self)->Result<Vec<Vec<Value>>,DatabaseError>{
        Ok(self.drain()?.into_iter().map(|(r,_)|r).collect())
    }
}
// An unordered partition is visited in source order, exactly as the
// native window permutation breaks ties by source position. Admit
// prefix-only calls; ordered windows and LEAD still require a planner
// with sort/repartition or lookahead.
fn stream_window(item:&Item)->Option<(sql::WindowSpec,&[sql::Scalar])>{
    use sql::{Scalar,WindowKind,FrameExclude};
    let Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(spec),args))=item else{return None;};
    if !matches!(spec.kind,WindowKind::RowNumber|WindowKind::Rank|WindowKind::DenseRank|WindowKind::PercentRank|WindowKind::CumeDist|WindowKind::Lag(_))||
        spec.frame.is_some()||spec.exclude!=FrameExclude::None||spec.ignore_nulls||spec.filtered||spec.distinct||spec.offset_arg||spec.default_arg||
        args.len()!=usize::from(spec.partitions)+spec.kind.payload_count()||args.iter().any(|a|!matches!(a,Scalar::Column(_))){return None;}
    Some((*spec,args))
}
enum WindowOutput{Input(usize),Call(usize)}
struct WindowState{count:u64,lag:std::collections::VecDeque<Value>,bytes:usize}
struct WindowCall{kind:sql::WindowKind,keys:Vec<usize>,value:Option<usize>,states:HashMap<SetRowKey,WindowState>}
struct WindowPlan{outputs:Vec<WindowOutput>,calls:Vec<WindowCall>,bytes:usize,partitions:usize}
impl WindowPlan{
    fn rewrite(q:&Select,query:&mut Select,schema:&Schema,alias:&str)->Result<Self,DatabaseError>{
        let mut items=Vec::new();let mut outputs=Vec::new();let mut calls=Vec::new();
        for item in &q.items{
            if let Some((spec,args))=stream_window(item){
                let mut slots=Vec::new();
                for a in args{
                    let sql::Scalar::Column(n)=a else{unreachable!()};
                    slots.push(items.len());items.push(Item::Column(n.clone()));
                }
                let payload=spec.kind.payload_count();
                let value=if payload==1{Some(slots[0])}else{None};
                outputs.push(WindowOutput::Call(calls.len()));
                calls.push(WindowCall{kind:spec.kind,keys:slots[payload..].to_vec(),value,states:HashMap::new()});
            }else if matches!(item,Item::Star){
                for f in schema.fields(){
                    outputs.push(WindowOutput::Input(items.len()));
                    items.push(Item::Column(Name{qualifier:Some(alias.into()),column:f.name().to_ascii_lowercase()}));
                }
            }else if matches!(item,Item::Column(_)){
                outputs.push(WindowOutput::Input(items.len()));items.push(item.clone());
            }else{return Err(error("unsupported streaming window projection"));}
        }
        if calls.len()>64{return Err(error("streaming window function limit"));}
        if items.is_empty(){
            let f=schema.fields().first().ok_or_else(||error("empty window schema"))?;
            items.push(Item::Column(Name{qualifier:Some(alias.into()),column:f.name().to_ascii_lowercase()}));
        }
        query.items=items;query.aliases=vec![None;query.items.len()];query.distinct_args=vec![false;query.items.len()];
        Ok(Self{outputs,calls,bytes:0,partitions:0})
    }
    fn apply(&mut self,row:Vec<Value>,limits:Limits)->Result<Vec<Value>,DatabaseError>{
        use sql::WindowKind;
        let mut values=Vec::with_capacity(self.calls.len());
        for call in &mut self.calls{
            let value=match call.kind{
                WindowKind::Rank|WindowKind::DenseRank=>Value::Integer(1),
                WindowKind::PercentRank=>Value::float(0.0),
                WindowKind::CumeDist=>Value::float(1.0),
                WindowKind::Lag(0)=>row[call.value.expect("lag input")].clone(),
                WindowKind::RowNumber|WindowKind::Lag(_)=>{
                    let key=SetRowKey(call.keys.iter().map(|&i|row[i].clone()).collect());
                    if !call.states.contains_key(&key){
                        if self.partitions>=limits.max_groups{return Err(error("streamed window partition limit"));}
                        self.partitions+=1;
                        self.bytes=self.bytes.saturating_add(key.0.iter().map(row_charge).fold(128usize,usize::saturating_add));
                        if self.bytes>MAX_BATCH_BYTES{return Err(error("streamed window state byte limit"));}
                        call.states.insert(key.clone(),WindowState{count:0,lag:std::collections::VecDeque::new(),bytes:0});
                    }
                    let state=call.states.get_mut(&key).expect("window partition");
                    if call.kind==WindowKind::RowNumber{
                        state.count=state.count.checked_add(1).ok_or_else(||error("window row number overflow"))?;
                        Value::Integer(i128::from(state.count))
                    }else if let WindowKind::Lag(n)=call.kind{
                        if n>limits.max_factor_rows{return Err(error("streamed LAG offset limit"));}
                        let result=if state.lag.len()==n{
                            let v=state.lag.pop_front().expect("lag row");
                            let size=row_charge(&v);state.bytes=state.bytes.saturating_sub(size);self.bytes=self.bytes.saturating_sub(size);v
                        }else{Value::Null};
                        let v=row[call.value.expect("lag input")].clone();let size=row_charge(&v);
                        state.bytes=state.bytes.saturating_add(size);self.bytes=self.bytes.saturating_add(size);
                        if self.bytes>MAX_BATCH_BYTES{return Err(error("streamed window state byte limit"));}
                        state.lag.push_back(v);result
                    }else{unreachable!()}
                }
                _=>return Err(error("unsupported streamed window call")),
            };
            values.push(value);
        }
        Ok(self.outputs.iter().map(|o|match o{WindowOutput::Input(i)=>row[*i].clone(),WindowOutput::Call(i)=>values[*i].clone()}).collect())
    }
}
// The right multiplicity table is built only for INTERSECT/EXCEPT;
// UNION ALL has no growing set state. All keys use native logical
// equality, including NULL and normalized calendar intervals.
struct CompoundPlan{
    left:ArrowSqlScan,right:ArrowSqlScan,op:sql::SetOp,
    lmap:Vec<Option<usize>>,rmap:Vec<Option<usize>>,
    left_done:bool,prepared:bool,output:Option<hash_spill::OutputCursor>,
}
fn mapped_row(mut row:Vec<Value>,map:&[Option<usize>],types:&[T])->Result<Vec<Value>,DatabaseError>{
    map.iter().zip(types).map(|(&slot,&ty)|{
        let v=if let Some(i)=slot{std::mem::replace(row.get_mut(i).ok_or_else(||error("streamed set column mismatch"))?,Value::Null)}else{Value::Null};
        crate::database::set_ops::normalize(v,ty).map_err(DatabaseError::from)
    }).collect()
}
impl CompoundPlan{
    fn prepare(&mut self,columns:&[String],types:&[T],limits:Limits)->Result<(),DatabaseError>{
        use sql::SetKind;
        let mut input=hash_spill::HashRows::new(columns,types,limits)?;
        let width=types.len();
        let left_side=if self.op.kind==SetKind::Union{0}else{1};
        while let Some((rows,_))=self.left.next_rows_inner(false)?{
            for row in rows{input.push(mapped_row(row,&self.lmap,types)?,width,left_side)?;}
        }
        while let Some((rows,_))=self.right.next_rows_inner(false)?{
            for row in rows{input.push(mapped_row(row,&self.rmap,types)?,width,1-left_side)?;}
        }
        let mut input=input.finish()?;
        let mut output=hash_spill::OrderedRows::new(columns,types,Vec::new(),limits)?;
        let mut bucket=hash_spill::SetBucket::new(limits);
        while let Some(row)=input.next()?{
            if bucket.keep(self.op,&row)?{output.push(row.row,row.ordinal)?;}
        }
        drop(input);
        self.output=Some(hash_spill::OutputCursor::new(output.finish()?,width));self.prepared=true;
        Ok(())
    }
    fn next(&mut self,columns:&[String],types:&[T],limits:Limits)->Result<Option<Vec<Vec<Value>>>,DatabaseError>{
        use sql::SetKind;
        // UNION ALL retains its streaming concatenation and early LIMIT.
        // Every other operator partitions both bags before emission.
        if self.op.kind==SetKind::Union&&self.op.all{
            loop{
                let (rows,map)=if !self.left_done{
                    if let Some((rows,_))=self.left.next_rows_inner(false)?{(rows,&self.lmap)}
                    else{self.left_done=true;continue;}
                }else{
                    let Some((rows,_))=self.right.next_rows_inner(false)?else{return Ok(None);};(rows,&self.rmap)
                };
                let rows=rows.into_iter().map(|r|mapped_row(r,map,types)).collect::<Result<Vec<_>,_>>()?;
                if !rows.is_empty(){return Ok(Some(rows));}
            }
        }
        if !self.prepared{self.prepare(columns,types,limits)?;}
        let Some(output)=self.output.as_mut()else{return Ok(None);};
        let batch=output.next_batch()?;
        if batch.is_none(){self.output=None;}
        Ok(batch)
    }
}

/// An owned SQL scan; only one projected source batch and one native
/// block are live during iteration. Errors end the stream.
pub struct ArrowSqlScan{
    compound:Option<Box<CompoundPlan>>,join:Option<Box<JoinPlan>>,partitioned:Option<Box<partition_window::PartitionWindowPlan>>,partition_join:Option<Box<partition_join::PartitionJoinPlan>>,untyped:Vec<bool>,
    reader:Option<Box<dyn RecordBatchReader+Send>>,
    input:SchemaRef,output:SchemaRef,types:Vec<T>,columns:Vec<String>,
    query:Select,table:String,limits:Limits,output_indices:Vec<Option<usize>>,
    distinct:bool,
    aggregate:Option<GroupPlan>,window:Option<WindowPlan>,scan_types:Vec<T>,scan_columns:Vec<String>,
    sort:Vec<crate::database::SortKey>,sorted:Option<std::vec::IntoIter<Vec<Value>>>,sort_cap:usize,spill:Option<spill::SpillMerge>,spill_trim:bool,
    pending:Option<RecordBatch>,at:usize,skip:usize,remaining:Option<usize>,
    batches:usize,failed:bool,
}
pub(in crate::database) fn partition_join_candidate(q:&Select)->bool{partition_join::candidate(q)}
pub(in crate::database) fn join_sources(q:&Select)->Option<(&str,Vec<&str>)>{join_sources_for(q,false)}
fn join_sources_for(q:&Select,external:bool)->Option<(&str,Vec<&str>)>{
    use sql::JoinType;
    let n=q.relations.len();
    if !(2..=16).contains(&n)||q.joins.len()!=n-1||
        (n>2&&q.joins.iter().any(|j|!matches!(j,JoinType::Inner|JoinType::Left)))||
        !q.ctes.is_empty()||!q.set_ops.is_empty()||q.distinct.as_ref().is_some_and(|on|!on.is_empty())||
        grouped(q)||q.grouping_sets.is_some()||q.having.is_some()||q.qualify.is_some()||q.asof||q.positional||q.using_join.is_some()||
        q.join_expressions.iter().any(|(_,a,_,b)|!stream_scalar(a)||!stream_scalar(b))||
        q.join_predicates.iter().any(|(_,p)|!stream_scalar(p))||(!external&&!q.join_predicates.is_empty())||q.filter.as_ref().is_some_and(has_subquery)||
        (!external&&q.joins[0]==JoinType::Right&&!q.join_expressions.is_empty())||
        q.items.iter().any(|i|!stream_item(i)){return None;}
    if q.relations.iter().any(|r|r.derived.is_some()||r.json_source.is_some()||r.series_source.is_some()||r.unnest_source.is_some()||r.ppr_source.is_some()){return None;}
    let swap=q.joins[0]==JoinType::Right;
    let probe=usize::from(swap);
    Some((sql::base_relation_name(&q.relations[probe].table),q.relations.iter().enumerate().filter(|(i,_)|*i!=probe).map(|(_,r)|sql::base_relation_name(&r.table)).collect()))
}
const JOIN_PROBE:&str="rd_arrow_probe";
const JOIN_BUILD:&str="\0.arrow.build";
const JOIN_ORDINAL:&str="\0.arrow.ordinal";
struct FullJoin{matched:Vec<bool>,matches:Select,tail:Select,block:usize,at:usize}
struct JoinPlan{build:Entry,extra:Vec<Entry>,chunk:usize,full:Option<FullJoin>}
fn join_build_key(i:usize)->String{if i==0{JOIN_BUILD.into()}else{format!("\0.arrow.build.{i}")}}
fn install_builds(db:&mut Database,build:&Entry,extra:&[Entry])->Result<(),DatabaseError>{
    db.catalog.insert(JOIN_BUILD.into(),crate::database::mvcc::copy_entry(build)?);
    for (i,e) in extra.iter().enumerate(){db.catalog.insert(join_build_key(i+1),crate::database::mvcc::copy_entry(e)?);}
    Ok(())
}
fn build_ordinals(mut entry:Entry)->Result<Entry,DatabaseError>{
    use crate::predicate::{Column,PredicateBlock};
    if entry.table.column_count()>=256{return Err(error("FULL JOIN build ordinal width limit"));}
    let mut blocks=Vec::new();let mut offset=0usize;
    for i in 0..entry.table.block_count(){
        let b=entry.table.block_at(i)?;
        let mut cols=(0..b.column_count()).map(|i|b.column(i).expect("bound build lane").clone()).collect::<Vec<_>>();
        let start=i64::try_from(offset).map_err(|_|error("FULL JOIN ordinal overflow"))?;
        cols.push(Column::affine(start,1,b.row_count()).map_err(crate::query::QueryError::from)?);
        blocks.push(PredicateBlock::from_columns(b.row_count(),cols,crate::database::cache_limit()).map_err(crate::query::QueryError::from)?);
        offset=offset.checked_add(b.row_count()).ok_or_else(||error("FULL JOIN ordinal overflow"))?;
    }
    if offset!=entry.rows{return Err(error("FULL JOIN build row count mismatch"));}
    entry.table=crate::query::Table::new(entry.table.column_count()+1,blocks)?;
    entry.names.push(JOIN_ORDINAL.into());entry.types.push(T::BigInt);entry.not_null.push(true);entry.defaults.push(None);
    Ok(entry)
}
impl JoinPlan{
    fn mark(&mut self,db:&mut Database)->Result<(),DatabaseError>{
        let Some(full)=self.full.as_mut()else{return Ok(());};
        let ResultSet::Rows{rows,..}=db.select(full.matches.clone())?else{return Err(error("FULL JOIN match rows missing"));};
        for row in rows{
            let [Value::Integer(n)]=row.as_slice()else{return Err(error("FULL JOIN invalid match ordinal"));};
            let i=usize::try_from(*n).map_err(|_|error("FULL JOIN invalid match ordinal"))?;
            *full.matched.get_mut(i).ok_or_else(||error("FULL JOIN ordinal out of range"))?=true;
        }
        Ok(())
    }
    fn tail(&mut self,input:SchemaRef,limits:Limits)->Result<Option<(Vec<T>,Vec<String>,Vec<Vec<Value>>)>,DatabaseError>{
        let Some(full)=self.full.as_mut()else{return Ok(None);};
        while full.block<self.build.table.block_count(){
            let b=self.build.table.block_at(full.block)?;
            let ordinal=b.column(b.column_count()-1).expect("build ordinal");
            let mut selected=Vec::new();
            while full.at<b.row_count()&&selected.len()<limits.max_result_rows.max(1){
                let row=full.at;full.at+=1;
                let id=ordinal.get(row).and_then(|n|usize::try_from(n).ok()).ok_or_else(||error("FULL JOIN missing ordinal"))?;
                if !*full.matched.get(id).ok_or_else(||error("FULL JOIN ordinal out of range"))?{selected.push(row);}
            }
            if full.at==b.row_count(){full.block+=1;full.at=0;}
            if selected.is_empty(){continue;}
            let cols=(0..b.column_count()).map(|i|b.column(i).expect("bound build lane").take(&selected)).collect::<Result<Vec<_>,_>>().map_err(crate::query::QueryError::from)?;
            let block=crate::predicate::PredicateBlock::from_columns(selected.len(),cols,crate::database::cache_limit()).map_err(crate::query::QueryError::from)?;
            let mut build=crate::database::mvcc::copy_entry(&self.build)?;
            build.rows=selected.len();build.table=crate::query::Table::new(b.column_count(),vec![block])?;
            let mut db=Database::new(limits);
            import_scan_table(&mut db,JOIN_PROBE,RecordBatchIterator::new(std::iter::empty::<Result<RecordBatch,ArrowError>>(),input.clone()))?;
            db.catalog.insert(JOIN_BUILD.into(),build);
            let (types,result)=db.select_typed(full.tail.clone())?;
            let ResultSet::Rows{columns,rows}=result else{return Err(error("FULL JOIN tail requires rows"));};
            return Ok(Some((types,columns,rows)));
        }
        Ok(None)
    }
}
pub(in crate::database) fn scalar_unit(q:&Select)->bool{
    q.set_ops.is_empty()&&q.ctes.is_empty()&&q.relations.len()==1&&q.relations[0].alias=="\0.scalar_unit"&&
    q.filter.is_none()&&!grouped(q)&&q.items.iter().all(|i|matches!(i,Item::Expression(e) if stream_scalar(e)))
}
pub(in crate::database) fn set_node_count(q:&Select)->usize{
    q.set_ops.iter().fold(q.set_ops.len(),|n,(_,rhs)|n.saturating_add(set_node_count(rhs)))
}
pub(in crate::database) fn named_projection_valid(q:&Select)->bool{
    q.items.iter().zip(&q.aliases).all(|(item,a)|matches!(item,Item::Star|Item::Column(_))||a.is_some())&&
    q.set_ops.iter().all(|(_,rhs)|named_projection_valid(rhs))
}
impl ArrowSqlScan{
    pub(in crate::database) fn scalar(view:&Database,q:Select)->Result<Self,DatabaseError>{
        if !scalar_unit(&q){return Err(error("unsupported scalar streaming source"));}
        let mut db=Database::new(view.limits);db.type_aliases=view.type_aliases.clone();
        let (types,result)=db.select_typed(q.clone())?;
        let ResultSet::Rows{columns,rows}=result else{return Err(error("scalar stream requires rows"));};
        let output=arrow_schema(&columns,&types,&vec![true;types.len()]).map_err(arrow_error)?;
        let untyped=q.items.iter().map(|i|matches!(i,Item::Expression(sql::Scalar::Literal(None)))).collect();
        Ok(Self{compound:None,join:None,partitioned:None,partition_join:None,untyped,reader:None,input:output.clone(),output,types:types.clone(),columns:columns.clone(),
            query:q,table:String::new(),limits:view.limits,output_indices:Vec::new(),distinct:false,
            aggregate:None,window:None,scan_types:types,scan_columns:columns,sort:Vec::new(),sorted:Some(rows.into_iter()),sort_cap:0,spill:None,spill_trim:false,
            pending:None,at:0,skip:0,remaining:None,batches:0,failed:false})
    }
    pub(in crate::database) fn open_partition_join(left:&dyn ArrowScanSource,right:&dyn ArrowScanSource,q:&Select,limits:Limits)->Result<Option<Self>,DatabaseError>{
        let ls=left.schema();let rs=right.schema();
        registration_schema(ls.as_ref())?;registration_schema(rs.as_ref())?;
        let schemas=[ls.as_ref(),rs.as_ref()];
        let Some(mut keys)=partition_join::bind(q,schemas)?else{return Ok(None);};
        let projection=partition_join::projection(q,schemas)?;keys.remap(&projection)?;
        let mut query=q.clone();query.relations[0].table=partition_join::LEFT.into();query.relations[1].table=partition_join::RIGHT.into();
        query.main_tables.clear();query.order.clear();query.offset=0;query.limit=None;query.distinct=None;
        let mut db=Database::new(limits);
        for (name,schema) in [(partition_join::LEFT,ls.clone()),(partition_join::RIGHT,rs.clone())]{
            import_scan_table(&mut db,name,RecordBatchIterator::new(std::iter::empty::<Result<RecordBatch,ArrowError>>(),schema),)?;
        }
        let (types,result)=db.select_typed(query.clone())?;
        let ResultSet::Rows{columns,..}=result else{return Err(error("partition JOIN requires rows"));};
        let output=arrow_schema(&columns,&types,&vec![true;types.len()]).map_err(arrow_error)?;
        let sort=crate::database::bind_order(&q.order,&columns,|_|Err(error("hidden Arrow JOIN sort key")))?;
        let sort_cap=if let Some(n)=q.limit{q.offset.checked_add(n).ok_or_else(||error("Arrow sort bound overflow"))?}else{limits.max_factor_rows};
        if !sort.is_empty()&&sort_cap>limits.max_factor_rows{return Err(error("Arrow sort row limit"));}
        let empty=q.limit==Some(0);
        let lq=partition_join::side_query(q,0,empty,ls.as_ref(),&projection[0],partition_join::side_filter(q,schemas,0)?);
        let rq=partition_join::side_query(q,1,empty,rs.as_ref(),&projection[1],partition_join::side_filter(q,schemas,1)?);
        let Some(left)=Self::open(left,ls.clone(),partition_join::LEFT,&lq,limits)?else{return Ok(None);};
        let Some(right)=Self::open(right,rs.clone(),partition_join::RIGHT,&rq,limits)?else{return Ok(None);};
        let visible=ls.fields().len()+if q.joins[0].existence(){0}else{rs.fields().len()};
        let mut untyped=Vec::new();
        for item in &q.items{if matches!(item,Item::Star){untyped.extend(std::iter::repeat(false).take(visible));}
            else{untyped.push(matches!(item,Item::Expression(sql::Scalar::Literal(None))));}}
        if untyped.len()!=types.len(){return Err(error("partition JOIN output width mismatch"));}
        let plan=partition_join::PartitionJoinPlan::new(left,right,keys,query.clone(),columns.clone(),types.clone(),limits);
        Ok(Some(Self{compound:None,join:None,partitioned:None,partition_join:Some(Box::new(plan)),untyped,reader:None,input:output.clone(),output,
            types:types.clone(),columns:columns.clone(),query,table:String::new(),limits,output_indices:Vec::new(),distinct:q.distinct.is_some(),
            aggregate:None,window:None,scan_types:types,scan_columns:columns,sort,sorted:None,sort_cap,spill:None,spill_trim:false,
            pending:None,at:0,skip:q.offset,remaining:q.limit,batches:0,failed:false}))
    }
    /// Stream probe blocks through the native multi-relation join kernel.
    /// The build side is an immutable bounded snapshot, never replayed
    /// from a mutable catalog. Right joins are lowered to left joins
    /// after expanding STAR in original relation order.
    pub(in crate::database) fn open_join(source:&dyn ArrowScanSource,builds:Vec<Entry>,q:&Select,limits:Limits)->Result<Self,DatabaseError>{
        use sql::JoinType;
        if join_sources(q).is_none()||builds.len()+1!=q.relations.len(){return Err(error("unsupported streaming JOIN shape"));}
        let mut builds=builds.into_iter();
        let mut build=builds.next().ok_or_else(||error("missing streaming JOIN build"))?;
        let extra=builds.collect::<Vec<_>>();
        let schema=source.schema();
        registration_schema(schema.as_ref())?;
        let swap=q.joins[0]==JoinType::Right;
        let mut query=q.clone();
        let mut items=Vec::new();let mut aliases=Vec::new();
        let visible=if q.joins[0].existence(){1}else{q.relations.len()};
        for (item,alias) in q.items.iter().zip(&q.aliases){
            if matches!(item,Item::Star){
                for i in 0..visible{
                    let names=if i==usize::from(swap){schema.fields().iter().map(|f|f.name().to_ascii_lowercase()).collect::<Vec<_>>()}
                        else if swap||i==1{build.names.clone()}else{extra[i-2].names.clone()};
                    for column in names{
                        items.push(Item::Column(Name{qualifier:Some(q.relations[i].alias.clone()),column}));
                        aliases.push(None);
                    }
                }
            }else{items.push(item.clone());aliases.push(alias.clone());}
        }
        query.items=items;query.aliases=aliases;query.distinct_args=vec![false;query.items.len()];
        if swap{
            query.relations.swap(0,1);query.joins[0]=JoinType::Left;
            for (a,b) in &mut query.equalities{std::mem::swap(a,b);}
            for (a,op,b) in &mut query.range_comparisons{
                std::mem::swap(a,b);
                *op=match *op{Compare::Lt=>Compare::Gt,Compare::Le=>Compare::Ge,Compare::Gt=>Compare::Lt,Compare::Ge=>Compare::Le,v=>v};
            }
        }
        query.relations[0].table=JOIN_PROBE.into();
        for (i,r) in query.relations.iter_mut().skip(1).enumerate(){r.table=join_build_key(i);}
        query.main_tables.clear();query.order.clear();query.limit=None;query.offset=0;query.distinct=None;
        let full=if q.joins[0]==JoinType::Full{
            // Match membership depends on ON, never on a later WHERE.
            // Every build occurrence has its own ordinal, including
            // duplicate keys and duplicate complete rows.
            if build.rows>limits.max_table_rows{return Err(error("FULL JOIN build row limit"));}
            let mut matches=query.clone();matches.joins[0]=JoinType::Inner;matches.filter=None;
            matches.items=vec![Item::Column(Name{qualifier:Some(query.relations[1].alias.clone()),column:JOIN_ORDINAL.into()})];
            matches.aliases=vec![None];matches.distinct_args=vec![false];
            let mut tail=query.clone();tail.joins[0]=JoinType::Right;
            query.joins[0]=JoinType::Left;
            build=build_ordinals(build)?;
            Some(FullJoin{matched:vec![false;build.rows],matches,tail,block:0,at:0})
        }else{None};
        let mut db=Database::new(limits);
        import_scan_table(&mut db,JOIN_PROBE,RecordBatchIterator::new(std::iter::empty::<Result<RecordBatch,ArrowError>>(),schema.clone()))?;
        install_builds(&mut db,&build,&extra)?;
        let (types,result)=db.select_typed(query.clone())?;
        let ResultSet::Rows{columns,..}=result else{return Err(error("Arrow JOIN requires rows"));};
        let output=arrow_schema(&columns,&types,&vec![true;types.len()]).map_err(arrow_error)?;
        let sort=crate::database::bind_order(&q.order,&columns,|_|Err(error("hidden Arrow JOIN sort key")))?;
        let sort_cap=if let Some(n)=q.limit{q.offset.checked_add(n).ok_or_else(||error("Arrow sort bound overflow"))?}else{limits.max_factor_rows};
        if !sort.is_empty()&&sort_cap>limits.max_factor_rows{return Err(error("Arrow sort row limit"));}
        // Worst-case Cartesian fanout controls the probe block size.
        // A single probe row exceeding native result limits fails
        // explicitly rather than truncating matching rows.
        let fanout=if query.joins[0].existence(){1}else{extra.iter().fold(build.rows.max(1),|n,e|n.saturating_mul(e.rows.max(1)))};
        let chunk=crate::query::BLOCK_ROWS.min(limits.max_table_rows.max(1)).min((limits.max_result_rows/fanout).max(1));
        let reader=if q.limit==Some(0){None}else{
            let reader=source.scan(&all_columns(schema.as_ref())).map_err(arrow_error)?;
            if reader.schema().as_ref()!=schema.as_ref(){return Err(error("Arrow JOIN input schema mismatch"));}
            Some(reader)
        };
        let untyped=query.items.iter().map(|i|matches!(i,Item::Expression(sql::Scalar::Literal(None)))).collect();
        Ok(Self{compound:None,join:Some(Box::new(JoinPlan{build,extra,chunk,full})),partitioned:None,partition_join:None,untyped,reader,input:schema,output,types:types.clone(),columns:columns.clone(),
            query,table:JOIN_PROBE.into(),limits,output_indices:Vec::new(),distinct:q.distinct.is_some(),
            aggregate:None,window:None,scan_types:types,scan_columns:columns,sort,sorted:None,sort_cap,spill:None,spill_trim:false,pending:None,at:0,skip:q.offset,remaining:q.limit,batches:0,failed:false})
    }
    pub(in crate::database) fn combine(left:Self,right:Self,op:sql::SetOp,limits:Limits)->Result<Self,DatabaseError>{
        let (columns,types,untyped,lmap,rmap)=crate::database::set_ops::streaming_alignment(op,
            (&left.columns,&left.types,&left.untyped),(&right.columns,&right.types,&right.untyped))?;
        let output=arrow_schema(&columns,&types,&vec![true;types.len()]).map_err(arrow_error)?;
        let query=left.query.clone();
        let compound=CompoundPlan{left,right,op,lmap,rmap,left_done:false,
            prepared:false,output:None};
        Ok(Self{compound:Some(Box::new(compound)),join:None,partitioned:None,partition_join:None,untyped,reader:None,input:output.clone(),output,types:types.clone(),columns:columns.clone(),
            query,table:String::new(),limits,output_indices:Vec::new(),distinct:false,
            aggregate:None,window:None,scan_types:types,scan_columns:columns,sort:Vec::new(),sorted:None,sort_cap:0,spill:None,spill_trim:false,
            pending:None,at:0,skip:0,remaining:None,batches:0,failed:false})
    }
    pub(in crate::database) fn compound_tail(mut self,q:&Select)->Result<Self,DatabaseError>{
        self.sort=crate::database::bind_order(&q.order,&self.columns,|_|Err(error("set ORDER BY requires output column")))?;
        self.skip=q.offset;self.remaining=q.limit;
        self.sort_cap=if let Some(n)=q.limit{
            q.offset.checked_add(n).ok_or_else(||error("Arrow sort bound overflow"))?
        }else{self.limits.max_factor_rows};
        if !self.sort.is_empty()&&self.sort_cap>self.limits.max_factor_rows{return Err(error("Arrow sort row limit"));}
        Ok(self)
    }
    fn open_partitioned(source:&dyn ArrowScanSource,schema:SchemaRef,table:&str,q:&Select,limits:Limits)->Result<Option<Self>,DatabaseError>{
        let Some(domains)=partition_window::domains(q)else{return Ok(None);};
        let mut query=q.clone();query.order.clear();query.limit=None;query.offset=0;
        let mut db=Database::new(limits);
        import_scan_table(&mut db,table,RecordBatchIterator::new(std::iter::empty::<Result<RecordBatch,ArrowError>>(),schema.clone()))?;
        let (types,result)=db.select_typed(query.clone())?;
        let ResultSet::Rows{columns,..}=result else{return Err(error("Arrow window requires rows"));};
        let sort=crate::database::bind_order(&q.order,&columns,|_|Err(error("hidden Arrow window sort key")))?;
        let output=arrow_schema(&columns,&types,&vec![true;types.len()]).map_err(arrow_error)?;
        // Scan only the native input once; the window stage sees already
        // filtered partitions, and never applies LIMIT inside them.
        let projection=partition_window::projection(q,schema.as_ref())?;
        let mut base=query.clone();base.qualify=None;
        base.items=projection.iter().map(|&i|Item::Column(Name{qualifier:Some(q.relations[0].alias.clone()),column:schema.field(i).name().to_ascii_lowercase()})).collect();
        base.aliases=vec![None;base.items.len()];base.distinct_args=vec![false;base.items.len()];base.limit=if q.limit==Some(0){Some(0)}else{None};
        let Some(base)=Self::open(source,schema,table,&base,limits)?else{return Ok(None);};
        query.filter=None;
        let plan=partition_window::PartitionWindowPlan::new(base,query.clone(),table,domains,columns.clone(),types.clone(),sort,limits)?;
        let untyped=vec![false;types.len()];
        Ok(Some(Self{compound:None,join:None,partitioned:Some(Box::new(plan)),partition_join:None,untyped,reader:None,input:output.clone(),output,types:types.clone(),columns:columns.clone(),
            query,table:table.into(),limits,output_indices:Vec::new(),distinct:false,aggregate:None,window:None,
            scan_types:types,scan_columns:columns,sort:Vec::new(),sorted:None,sort_cap:0,spill:None,spill_trim:false,
            pending:None,at:0,skip:q.offset,remaining:q.limit,batches:0,failed:false}))
    }
    pub(in crate::database) fn open(source:&dyn ArrowScanSource,schema:SchemaRef,table:&str,q:&Select,limits:Limits)
        ->Result<Option<Self>,DatabaseError>{
        if relation_name(q)!=Some(table)||q.filter.as_ref().is_some_and(has_subquery){return Ok(None);}
        if crate::database::window::has_window(q)&&!prefix_windows(q){return Self::open_partitioned(source,schema,table,q,limits);}
        let alias=&q.relations[0].alias;
        let mut needed=BTreeSet::new();let mut outputs=Vec::new();
        let mut query=q.clone();query.limit=None;query.offset=0;query.distinct=None;query.order.clear();
        let mut aggregate=if grouped(q){Some(GroupPlan::rewrite(q,&mut query,schema.as_ref(),alias)?)}else{None};
        let window=if crate::database::window::has_window(q){Some(WindowPlan::rewrite(q,&mut query,schema.as_ref(),alias)?)}else{None};
        for item in &query.items{
            match item{
                Item::Star=>{needed.extend(0..schema.fields().len());outputs.extend((0..schema.fields().len()).map(Some));}
                Item::Column(n)=>{let i=bind_name(n,schema.as_ref(),alias)?;needed.insert(i);outputs.push(Some(i));}
                Item::Expression(e)=>{scalar_columns(e,schema.as_ref(),alias,&mut needed)?;outputs.push(None);}
                Item::Regex(r)=>{needed.insert(bind_name(&r.column,schema.as_ref(),alias)?);outputs.push(None);}
                Item::TextTransform(r)=>{needed.insert(bind_name(&r.column,schema.as_ref(),alias)?);outputs.push(None);}
                Item::Pattern(r)=>{needed.insert(bind_name(&r.column,schema.as_ref(),alias)?);outputs.push(None);}
                _=>return Ok(None),
            }
        }
        let predicate=if let Some(c)=&q.filter{pushdown(c,schema.as_ref(),alias,&mut needed)?}else{None};
        if needed.is_empty(){if schema.fields().is_empty(){return Ok(None);}needed.insert(0);}
        let request=ArrowScanRequest{projection:needed.into_iter().collect(),predicate};
        let input=project_schema(schema.as_ref(),&request.projection);
        let output_indices=outputs.into_iter().map(|i|i.map(|i|request.projection.binary_search(&i).expect("projected output"))).collect::<Vec<_>>();
        // Bind before opening the source, including empty and LIMIT 0
        // queries. The native binder controls all result names and types.
        let mut db=Database::new(limits);
        import_scan_table(&mut db,table,RecordBatchIterator::new(std::iter::empty::<Result<RecordBatch,ArrowError>>(),input.clone()))?;
        let (scan_types,result)=db.select_typed(query.clone())?;
        let ResultSet::Rows{columns:scan_columns,..}=result else{return Err(error("Arrow scan requires rows"));};
        let (types,columns)=if let Some(plan)=aggregate.as_mut(){
            let mut original=q.clone();original.limit=None;original.offset=0;original.order.clear();
            let (types,result)=db.select_typed(original)?;
            let ResultSet::Rows{columns,..}=result else{return Err(error("Arrow aggregate requires rows"));};
            plan.bind(&scan_types,limits)?;
            (types,columns)
        }else if window.is_some(){
            let mut original=q.clone();original.limit=None;original.offset=0;original.order.clear();
            let (types,result)=db.select_typed(original)?;
            let ResultSet::Rows{columns,..}=result else{return Err(error("Arrow window requires rows"));};
            (types,columns)
        }else{(scan_types.clone(),scan_columns.clone())};
        let output=arrow_schema(&columns,&types,&vec![true;types.len()]).map_err(arrow_error)?;
        if aggregate.is_none()&&window.is_none()&&output_indices.len()!=types.len(){return Ok(None);}
        // ORDER BY on output positions/names only. Hidden source keys
        // still use the general planner. Retain the global top K, never
        // apply LIMIT/OFFSET independently to input batches.
        let sort=match crate::database::bind_order(&q.order,&columns,|_|Err(error("hidden Arrow sort key"))){Ok(keys)=>keys,Err(_)=>return Ok(None)};
        let sort_cap=if sort.is_empty(){0}else if let Some(n)=q.limit{
            let Some(k)=q.offset.checked_add(n)else{return Err(error("Arrow sort bound overflow"));};
            if k>limits.max_factor_rows{return Ok(None);}k
        }else{limits.max_factor_rows};
        let reader=if q.limit==Some(0){None}else{
            if source.schema().as_ref()!=schema.as_ref(){return Err(error("Arrow scan source schema changed"));}
            let reader=source.scan(&request).map_err(arrow_error)?;
            if reader.schema().as_ref()!=input.as_ref(){return Err(error("Arrow scan projection schema mismatch"));}
            Some(reader)
        };
        let mut untyped=Vec::new();
        for item in &q.items{if matches!(item,Item::Star){untyped.extend(std::iter::repeat(false).take(schema.fields().len()));}
            else{untyped.push(matches!(item,Item::Expression(sql::Scalar::Literal(None))));}}
        if untyped.len()!=types.len(){return Ok(None);}
        Ok(Some(Self{compound:None,join:None,partitioned:None,partition_join:None,untyped,reader,input,output,types,columns,query,table:table.into(),limits,output_indices,pending:None,at:0,
            skip:q.offset,remaining:q.limit,batches:0,failed:false,
            distinct:q.distinct.is_some(),aggregate,window,scan_types,scan_columns,sort,sorted:None,sort_cap,spill:None,spill_trim:false}))
    }
    fn next_rows_inner(&mut self,export:bool)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        if self.failed{return Ok(None);}
        if self.remaining==Some(0){self.reader=None;self.pending=None;self.compound=None;self.join=None;self.partitioned=None;self.partition_join=None;self.aggregate=None;self.window=None;self.sorted=None;self.spill=None;return Ok(None);}
        if self.spill.is_some(){return self.next_spill();}
        if self.partitioned.is_some(){return self.next_partitioned();}
        if self.aggregate.is_some(){return self.next_aggregate();}
        if self.distinct{return self.next_distinct();}
        if self.reader.is_none()&&self.sorted.is_some(){return self.next_group_output();}
        if !self.sort.is_empty(){return self.next_sorted();}
        self.next_input(export,true)
    }
    fn next_input(&mut self,export:bool,slice:bool)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        if self.compound.is_none()&&self.partition_join.is_none(){return self.next_unsorted(export,slice);}
        if slice&&self.remaining==Some(0){self.compound=None;self.partition_join=None;return Ok(None);}
        loop{
            let next=if let Some(plan)=self.compound.as_mut(){plan.next(&self.columns,&self.types,self.limits)?}
                else if let Some(plan)=self.partition_join.as_mut(){plan.next()?}else{return Ok(None);};
            let Some(mut rows)=next else{self.compound=None;self.partition_join=None;return Ok(None);};
            if slice{let skip=self.skip.min(rows.len());self.skip-=skip;rows.drain(..skip);if let Some(left)=self.remaining.as_mut(){rows.truncate(*left);*left-=rows.len();}}
            if !rows.is_empty(){return Ok(Some((rows,None)));}
        }
    }
    fn next_source_block(&mut self)->Result<Option<RecordBatch>,DatabaseError>{
        loop{
            if self.pending.as_ref().map_or(true,|b|self.at==b.num_rows()){
                self.pending=None;self.at=0;
                let Some(reader)=self.reader.as_mut()else{return Ok(None);};
                let Some(batch)=reader.next()else{self.reader=None;return Ok(None);};
                self.batches=self.batches.checked_add(1).ok_or_else(||error("Arrow scan batch count overflow"))?;
                if self.batches>MAX_BATCHES{return Err(error("Arrow scan batch count limit"));}
                let batch=batch.map_err(arrow_error)?;
                if batch.schema().as_ref()!=self.input.as_ref(){return Err(error("Arrow scan schema changed"));}
                if batch.num_rows().saturating_mul(batch.num_columns())>MAX_CELLS||batch.get_array_memory_size()>MAX_BATCH_BYTES{
                    return Err(error("Arrow scan batch resource limit"));
                }
                if batch.num_rows()==0{continue;}
                self.pending=Some(batch);
            }
            let batch=self.pending.as_ref().expect("pending batch");
            let chunk=crate::query::BLOCK_ROWS.min(self.limits.max_table_rows.max(1)).min(self.limits.max_result_rows.max(1));
            let chunk=self.join.as_ref().map_or(chunk,|j|chunk.min(j.chunk));
            let len=chunk.min(batch.num_rows()-self.at);
            let block=batch.slice(self.at,len);self.at+=len;
            return Ok(Some(block));
        }
    }
    fn modify_batch(&mut self,mut rows:Vec<Vec<Value>>,slice:bool)->Result<(Vec<Vec<Value>>,usize,bool),DatabaseError>{
        if let Some(window)=self.window.as_mut(){rows=rows.into_iter().map(|r|window.apply(r,self.limits)).collect::<Result<Vec<_>,_>>()?;}
        let skip=if slice{self.skip.min(rows.len())}else{0};
        if slice{self.skip-=skip;if skip!=0{rows.drain(..skip);}if let Some(left)=self.remaining.as_mut(){rows.truncate(*left);*left-=rows.len();}}
        Ok((rows,skip,true))
    }
    fn next_unsorted(&mut self,export:bool,slice:bool)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        loop{
            if slice&&self.remaining==Some(0){self.reader=None;self.pending=None;self.join=None;return Ok(None);}
            let Some(block)=self.next_source_block()?else{
                let Some(join)=self.join.as_mut()else{return Ok(None);};
                let Some((types,columns,rows))=join.tail(self.input.clone(),self.limits)?else{self.join=None;return Ok(None);};
                if types!=self.scan_types||columns!=self.scan_columns{return Err(error("Arrow JOIN tail schema changed"));}
                let (rows,_,_)=self.modify_batch(rows,slice)?;
                if rows.is_empty(){continue;}
                return Ok(Some((rows,None)));
            };
            let mut db=Database::new(self.limits);
            import_scan_table(&mut db,&self.table,RecordBatchIterator::new(vec![Ok(block.clone())],self.input.clone()))?;
            if let Some(join)=self.join.as_mut(){
                install_builds(&mut db,&join.build,&join.extra)?;
                join.mark(&mut db)?;
            }
            let (types,result)=db.select_typed(self.query.clone())?;
            let ResultSet::Rows{columns,rows}=result else{return Err(error("Arrow scan requires rows"));};
            if types!=self.scan_types||columns!=self.scan_columns{return Err(error("Arrow scan result schema changed"));}
            let all_rows=rows.len()==block.num_rows();
            let (rows,skip,all)=self.modify_batch(rows,slice)?;
            if rows.is_empty(){continue;}
            let shared=if export&&all&&all_rows&&self.join.is_none()&&self.window.is_none(){Some(self.shared_output(&block,skip,&rows)?)}else{None};
            return Ok(Some((rows,shared)));
        }
    }
    fn next_aggregate(&mut self)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        if self.remaining==Some(0){self.reader=None;self.pending=None;self.aggregate=None;return Ok(None);}
        let mut plan=self.aggregate.take().expect("group plan");
        if plan.ops.iter().any(|op|op.distinct){let result=aggregate_spill::execute(self,plan)?;return self.adopt_tagged(result);}
        if plan.key_count!=0{return self.next_group_spill(plan);}
        while let Some((rows,_))=self.next_unsorted(false,false)?{
            for row in rows{plan.fold(row,self.limits)?;}
        }
        let mut rows=plan.finish()?;
        if !self.sort.is_empty(){rows.sort_unstable_by(|a,b|crate::database::compare_rows(a,b,&self.sort));}
        let rows=rows.into_iter().skip(self.skip).take(self.remaining.unwrap_or(usize::MAX)).collect::<Vec<_>>();
        self.skip=0;self.sorted=Some(rows.into_iter());
        // Aggregate results have their own bounded batch cursor,
        // even when GROUP BY produces more than one output batch.
        self.reader=None;self.pending=None;
        self.next_group_output()
    }
    fn next_group_spill(&mut self,mut plan:GroupPlan)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        let mut input=hash_spill::HashRows::new(&self.scan_columns,&self.scan_types,self.limits)?;
        while let Some((rows,_))=self.next_unsorted(false,false)?{
            for row in rows{input.push(row,plan.key_count,0)?;}
        }
        let mut input=input.finish()?;
        let mut output=hash_spill::OrderedRows::new(&self.columns,&self.types,self.sort.clone(),self.limits)?;
        let mut hash=None;
        while let Some(row)=input.next()?{
            if hash!=Some(row.hash){
                for (values,ordinal) in plan.drain()?{output.push(values,ordinal)?;}
                hash=Some(row.hash);
            }
            // Every group sees its original row order, including
            // non-associative floating and checked decimal sums.
            plan.fold_at(row.row,self.limits,row.ordinal)?;
        }
        for (values,ordinal) in plan.drain()?{output.push(values,ordinal)?;}
        drop(input);
        self.adopt_tagged(output.finish()?)
    }
    fn next_group_output(&mut self)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        let rows=self.sorted.as_mut().expect("group output").by_ref().take(crate::query::BLOCK_ROWS).collect::<Vec<_>>();
        if rows.is_empty(){return Ok(None);}
        Ok(Some((rows,None)))
    }
    fn next_distinct(&mut self)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        // Blocking exact DISTINCT with bounded hash buckets. Two
        // sorted streams preserve first appearance and global ORDER BY.
        self.distinct=false;
        let mut input=hash_spill::HashRows::new(&self.columns,&self.types,self.limits)?;
        let width=self.types.len();
        while let Some((rows,_))=self.next_input(false,false)?{
            for row in rows{input.push(row,width,0)?;}
        }
        let mut input=input.finish()?;
        let mut output=hash_spill::OrderedRows::new(&self.columns,&self.types,self.sort.clone(),self.limits)?;
        let mut bucket=hash_spill::SetBucket::new(self.limits);
        let op=sql::SetOp{kind:sql::SetKind::Union,all:false,by_name:false};
        while let Some(row)=input.next()?{
            if bucket.keep(op,&row)?{output.push(row.row,row.ordinal)?;}
        }
        drop(input);
        self.adopt_tagged(output.finish()?)
    }
    fn next_partitioned(&mut self)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        let plan=self.partitioned.take().expect("partitioned window plan");
        self.adopt_tagged(plan.execute()?)
    }
    fn adopt_tagged(&mut self,result:spill::SortResult)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        self.sort.clear();self.reader=None;self.pending=None;self.join=None;self.compound=None;self.partition_join=None;
        match result{
            spill::SortResult::Memory(rows)=>{
                let mut rows=rows.into_iter().skip(self.skip).take(self.remaining.unwrap_or(usize::MAX)).collect::<Vec<_>>();
                for row in &mut rows{
                    if row.len()!=self.types.len()+1{return Err(error("streamed tagged sort width mismatch"));}
                    row.pop();
                }
                self.skip=0;self.sorted=Some(rows.into_iter());self.next_group_output()
            }
            spill::SortResult::Disk(merge)=>{self.spill=Some(merge);self.spill_trim=true;self.next_spill()}
        }
    }
    fn next_spill(&mut self)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        let mut rows=self.spill.as_mut().expect("sort merge").next_batch(&mut self.skip,&mut self.remaining)?;
        if self.spill_trim{
            if let Some(rows)=rows.as_mut(){
                for row in rows{
                    if row.len()!=self.types.len()+1{return Err(error("streamed tagged spill width mismatch"));}
                    row.pop();
                }
            }
        }
        if rows.is_none(){self.remaining=Some(0);}
        if rows.is_none()||self.remaining==Some(0){self.spill=None;}
        Ok(rows.map(|r|(r,None)))
    }
    fn next_sorted(&mut self)->Result<Option<(Vec<Vec<Value>>,Option<RecordBatch>)>,DatabaseError>{
        if self.remaining==Some(0){self.reader=None;self.pending=None;self.compound=None;self.join=None;self.partition_join=None;self.spill=None;return Ok(None);}
        if self.sorted.is_none(){
            let keys=self.sort.clone();
            let run_rows=self.limits.max_factor_rows.min(65_536);
            // Unbounded ORDER BY uses sorted runs. A small LIMIT keeps
            // the native top-K heap until memory pressure justifies a
            // spill. Discarded heap rows cannot re-enter the global
            // top K, because the worst retained key only improves.
            let mut external=if self.remaining.is_none()||self.sort_cap>65_536{Some(spill::SpillBuilder::new(self.output.clone(),self.types.clone(),keys.clone(),run_rows))}else{None};
            let mut heap=std::collections::BinaryHeap::<crate::database::RankedRow<'_>>::new();
            let mut bytes=0usize;
            let charge=|row:&[Value]|row.iter().map(row_charge).fold(64usize,usize::saturating_add);
            while let Some((rows,_))=self.next_input(false,false)?{
                for row in rows{
                    if let Some(ext)=external.as_mut(){ext.push(row)?;continue;}
                    if heap.len()==self.sort_cap{
                        if heap.peek().is_some_and(|top|crate::database::compare_rows(&row,&top.values,&keys)!=std::cmp::Ordering::Less){continue;}
                        if let Some(old)=heap.pop(){bytes=bytes.saturating_sub(charge(&old.values));}
                    }
                    bytes=bytes.saturating_add(charge(&row));
                    if bytes>8*1024*1024{
                        let mut ext=spill::SpillBuilder::new(self.output.clone(),self.types.clone(),keys.clone(),self.limits.max_factor_rows.min(65_536));
                        for old in heap.drain(){ext.push(old.values)?;}
                        ext.push(row)?;external=Some(ext);
                    }else{heap.push(crate::database::RankedRow{values:row,keys:&keys});}
                }
            }
            let rows=if let Some(ext)=external{
                match ext.finish()?{
                    spill::SortResult::Memory(rows)=>rows,
                    spill::SortResult::Disk(merge)=>{self.spill=Some(merge);return self.next_spill();}
                }
            }else{heap.into_sorted_vec().into_iter().map(|r|r.values).collect()};
            self.sorted=Some(rows.into_iter().skip(self.skip).take(self.remaining.unwrap_or(usize::MAX)).collect::<Vec<_>>().into_iter());
            self.skip=0;
        }
        let rows=self.sorted.as_mut().expect("sorted result").by_ref().take(crate::query::BLOCK_ROWS).collect::<Vec<_>>();
        if rows.is_empty(){return Ok(None);}
        Ok(Some((rows,None)))
    }
    fn shared_output(&self,block:&RecordBatch,start:usize,rows:&[Vec<Value>])->Result<RecordBatch,DatabaseError>{
        let len=rows.len();
        if len.saturating_mul(self.types.len())>MAX_CELLS{return Err(error("Arrow result cell limit"));}
        let mut arrays=Vec::with_capacity(self.types.len());let mut bytes=0usize;let mut payload=0usize;
        for (i,&j) in self.output_indices.iter().enumerate(){
            let Some(j)=j else{
                let values=rows.iter().map(|r|r[i].clone()).collect::<Vec<_>>();
                payload=values.iter().map(payload_bytes).fold(payload,usize::saturating_add);
                if payload>MAX_BATCH_BYTES{return Err(error("Arrow batch payload limit"));}
                let output=array(self.types[i],&values).map_err(arrow_error)?;
                bytes=bytes.saturating_add(output.get_array_memory_size());
                if bytes>MAX_BATCH_BYTES{return Err(error("Arrow batch byte limit"));}
                arrays.push(output);continue;
            };
            let a=block.column(j);
            // Share only exact public scalar representations after
            // validation and proof that all block rows survived.
            // Every other output is independently converted, not a
            // reason to copy the entire mixed record batch.
            let exact=a.data_type()==self.output.field(i).data_type()&&matches!(self.types[i],
                T::TinyInt|T::SmallInt|T::Integer|T::BigInt|T::UTinyInt|T::USmallInt|T::UInteger|T::UBigInt|
                T::Boolean|T::Date|T::Time|T::Timestamp|T::TimestampS|T::TimestampMs|T::TimestampNs|T::TimestampTz|
                T::Varchar|T::Blob|T::Decimal(_)|T::HugeInt|T::UHugeInt|T::Uuid|T::Interval);
            let float_exact=a.data_type()==self.output.field(i).data_type()&&match self.types[i]{
                T::Float=>a.as_any().downcast_ref::<Float32Array>().is_some_and(|f|(start..start+len).all(|r|f.is_null(r)||
                    f.value(r).to_bits()==crate::numeric::float_from_key(crate::numeric::float_key(f.value(r))).to_bits())),
                T::Double=>a.as_any().downcast_ref::<Float64Array>().is_some_and(|f|(start..start+len).all(|r|f.is_null(r)||
                    f.value(r).to_bits()==crate::numeric::double_from_key(crate::numeric::double_key(f.value(r))).to_bits())),
                _=>false,
            };
            let output=if exact||float_exact{a.slice(start,len)}else{
                let values=rows.iter().map(|r|r[i].clone()).collect::<Vec<_>>();
                payload=values.iter().map(payload_bytes).fold(payload,usize::saturating_add);
                if payload>MAX_BATCH_BYTES{return Err(error("Arrow batch payload limit"));}
                array(self.types[i],&values).map_err(arrow_error)?
            };
            bytes=bytes.saturating_add(output.get_array_memory_size());
            if bytes>MAX_BATCH_BYTES{return Err(error("Arrow batch byte limit"));}
            arrays.push(output);
        }
        RecordBatch::try_new(self.output.clone(),arrays).map_err(arrow_error)
    }
    /// Typed metadata and owned logical batches for native clients.
    /// No Arrow encoding/decoding roundtrip is required. Do not mix
    /// logical and RecordBatch iteration on one result cursor.
    pub fn logical_schema(&self)->(&[String],&[T]){(&self.columns,&self.types)}
    pub fn next_logical_batch(&mut self)->Result<Option<Vec<Vec<Value>>>,DatabaseError>{
        if self.failed{return Ok(None);}
        let result=self.next_rows_inner(false).map(|r|r.map(|(rows,_)|rows));
        if result.is_err(){self.failed=true;self.reader=None;self.pending=None;self.compound=None;self.join=None;
            self.partitioned=None;self.partition_join=None;self.aggregate=None;self.window=None;self.sorted=None;self.spill=None;}
        result
    }
    pub(in crate::database) fn collect_sql(mut self)->Result<(Vec<T>,ResultSet),DatabaseError>{
        let mut rows=Vec::new();
        while let Some((batch,_))=self.next_rows_inner(false)?{
            if rows.len().saturating_add(batch.len())>self.limits.max_result_rows{return Err(error("result row limit"));}
            rows.extend(batch);
        }
        Ok((self.types,ResultSet::Rows{columns:self.columns,rows}))
    }
}
impl Iterator for ArrowSqlScan{
    type Item=Result<RecordBatch,ArrowError>;
    fn next(&mut self)->Option<Self::Item>{
        if self.failed{return None;}
        let result=match self.next_rows_inner(true){
            Ok(Some((_,Some(batch))))=>Ok(batch),
            Ok(Some((rows,None)))=>batch_from_rows(self.output.clone(),&self.types,&rows),
            Ok(None)=>return None,Err(e)=>Err(db_error(e)),
        };
        if result.is_err(){self.failed=true;self.reader=None;self.pending=None;self.compound=None;self.join=None;self.partitioned=None;self.partition_join=None;self.aggregate=None;self.window=None;self.sorted=None;self.spill=None;}
        Some(result)
    }
}
impl RecordBatchReader for ArrowSqlScan{fn schema(&self)->SchemaRef{self.output.clone()}}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::database::{MvccDatabase,Value};
    use std::sync::{Mutex,atomic::{AtomicUsize,Ordering}};
    use std::collections::BTreeMap;
    struct Source{
        schema:SchemaRef,batches:Vec<RecordBatch>,
        requests:Arc<Mutex<Vec<ArrowScanRequest>>>,reads:Arc<AtomicUsize>,
    }
    impl ArrowScanSource for Source{
        fn schema(&self)->SchemaRef{self.schema.clone()}
        fn scan(&self,request:&ArrowScanRequest)->Result<Box<dyn RecordBatchReader+Send>,ArrowError>{
            self.requests.lock().unwrap().push(request.clone());
            let schema=project_schema(self.schema.as_ref(),&request.projection);
            let batches=self.batches.iter().map(|b|b.project(&request.projection)).collect::<Vec<_>>();
            let reads=self.reads.clone();
            // Deliberately ignore the predicate: correctness depends on
            // the native residual, not the external provider.
            Ok(Box::new(RecordBatchIterator::new(batches.into_iter().map(move|b|{reads.fetch_add(1,Ordering::SeqCst);b}),schema)))
        }
    }
    fn fixture()->(SchemaRef,Vec<RecordBatch>){
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,true),Field::new("label",DataType::Utf8,true),Field::new("unused",DataType::Int32,true)]));
        let batch=|keys:Vec<Option<i64>>,labels:Vec<&str>|{
            RecordBatch::try_new(schema.clone(),vec![Arc::new(Int64Array::from(keys)),Arc::new(StringArray::from(labels)),Arc::new(Int32Array::from(vec![99,98,97]))]).unwrap()
        };
        let a=batch(vec![Some(1),None,Some(3)],vec!["a","b","c"]);
        let b=batch(vec![Some(4),Some(5),Some(6)],vec!["d","e","f"]);
        (schema,vec![a,b])
    }
    #[test]
    fn projection_predicate_residual_limit_offset_and_independent_lifetime(){
        let (schema,batches)=fixture();
        let requests=Arc::new(Mutex::new(Vec::new()));let reads=Arc::new(AtomicUsize::new(0));
        let db=MvccDatabase::default();let mut c=db.connect();
        c.register_arrow_source("input",Arc::new(Source{schema,batches,requests:requests.clone(),reads:reads.clone()})).unwrap();
        assert_eq!(reads.load(Ordering::SeqCst),0);
        let mut reader=c.query_arrow_stream("SELECT label AS name FROM input WHERE x>=3 LIMIT 2 OFFSET 1").unwrap();
        assert_eq!(reads.load(Ordering::SeqCst),0);
        assert_eq!(reader.schema().field(0).name(),"name");
        let req=&requests.lock().unwrap()[0];
        assert_eq!(req.projection,vec![0,1]);
        assert_eq!(req.predicate,Some(ArrowScanPredicate::Integer{column:0,op:Compare::Ge,value:Some(3)}));
        drop(c);drop(db);
        let out=reader.next().unwrap().unwrap();
        let a=out.column(0).as_any().downcast_ref::<StringArray>().unwrap();
        assert_eq!(a.value(0),"d");assert_eq!(a.value(1),"e");
        assert!(reader.next().is_none());assert_eq!(reads.load(Ordering::SeqCst),2);
    }
    #[test]
    fn ipc_source_applies_three_valued_filter_before_native_residual(){
        let (schema,batches)=fixture();
        let mut ipc=Vec::new();
        write_arrow_stream(&mut ipc,RecordBatchIterator::new(batches.into_iter().map(Ok),schema)).unwrap();
        let source=Arc::new(IpcScanSource::try_new(ipc).unwrap());
        let request=ArrowScanRequest{projection:vec![0,1],predicate:Some(ArrowScanPredicate::Not(Box::new(
            ArrowScanPredicate::Integer{column:0,op:Compare::Lt,value:Some(4)})))};
        let batches=source.scan(&request).unwrap().collect::<Result<Vec<_>,_>>().unwrap();
        assert_eq!(batches.iter().map(RecordBatch::num_rows).sum::<usize>(),3);
        assert!(batches.iter().all(|b|b.num_columns()==2));
        let db=MvccDatabase::default();let mut c=db.connect();
        c.register_arrow_source("input",source).unwrap();
        let ResultSet::Rows{rows,..}=c.execute("SELECT label FROM input WHERE NOT (x<4) LIMIT 2").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("d".into())],vec![Value::Text("e".into())]]);
        // Complex aggregates still use the full independent snapshot.
        let ResultSet::Rows{rows,..}=c.execute("SELECT COUNT(*) FROM input").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(6)]]);
    }
    #[test]
    fn streamed_set_operations_match_native_bag_and_name_alignment(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE a(x BIGINT,y VARCHAR); CREATE TABLE b(x INTEGER,z VARCHAR); INSERT INTO a VALUES (1,'a'),(1,'a'),(NULL,'n'),(3,'c'); INSERT INTO b VALUES (1,'a'),(NULL,'n'),(2,'b')").unwrap();
        for q in [
            "SELECT x FROM a UNION ALL SELECT x FROM b ORDER BY x NULLS LAST",
            "SELECT x FROM a UNION SELECT x FROM b ORDER BY x NULLS LAST",
            "SELECT x FROM a INTERSECT ALL SELECT x FROM b ORDER BY x NULLS LAST",
            "SELECT x FROM a INTERSECT SELECT x FROM b ORDER BY x NULLS LAST",
            "SELECT x FROM a EXCEPT ALL SELECT x FROM b ORDER BY x NULLS LAST",
            "SELECT x FROM a EXCEPT SELECT x FROM b ORDER BY x NULLS LAST",
            "SELECT x,y FROM a UNION ALL BY NAME SELECT x,z FROM b ORDER BY x,y,z NULLS LAST",
            "SELECT x FROM a UNION ALL SELECT x FROM b ORDER BY x DESC NULLS LAST LIMIT 3 OFFSET 1",
            "SELECT NULL AS x UNION ALL SELECT 'a' AS x ORDER BY x NULLS LAST",
            "VALUES (1),(2),(3)",
        ]{
            let expected=c.execute_typed(q).unwrap();
            let got=c.query_arrow_stream(q).unwrap().collect_sql().unwrap();
            assert_eq!(got,expected,"{q}");
        }
    }
    #[test]
    fn streamed_join_matches_native_with_duplicate_null_and_unmatched_rows(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE a(k BIGINT,x BIGINT); CREATE TABLE b(k BIGINT,y BIGINT); INSERT INTO a VALUES (1,10),(NULL,20); INSERT INTO a VALUES (1,30),(3,40); INSERT INTO b VALUES (1,5),(1,6),(2,7),(NULL,8)").unwrap();
        for q in [
            "SELECT a.x,b.y FROM a JOIN b ON a.k=b.k ORDER BY 1,2",
            "SELECT a.x,b.y FROM a LEFT JOIN b ON a.k=b.k ORDER BY 1,2",
            "SELECT a.x,b.y FROM a RIGHT JOIN b ON a.k=b.k ORDER BY 1,2",
            "SELECT a.x,b.y FROM a FULL JOIN b ON a.k=b.k ORDER BY 1,2",
            "SELECT a.x,b.y FROM a FULL JOIN b ON a.k=b.k WHERE a.x IS NULL ORDER BY 1,2",
            "SELECT a.x FROM a SEMI JOIN b ON a.k=b.k ORDER BY 1",
            "SELECT a.x FROM a ANTI JOIN b ON a.k=b.k ORDER BY 1",
            "SELECT a.x,b.y FROM a JOIN b ON a.k<b.k ORDER BY 1,2",
            "SELECT l.x,r.x FROM a l JOIN a r ON l.k=r.k ORDER BY 1,2",
        ]{
            let expected=c.execute_typed(q).unwrap();
            let got=c.query_arrow_stream(q).unwrap().collect_sql().unwrap();
            assert_eq!(got,expected,"{q}");
        }
    }
    #[test]
    fn unordered_window_partitions_continue_across_source_batches(){
        let schema=Arc::new(Schema::new(vec![Field::new("g",DataType::Int64,true),Field::new("x",DataType::Int64,true)]));
        let batch=|g:Vec<Option<i64>>,x:Vec<i64>|RecordBatch::try_new(schema.clone(),vec![Arc::new(Int64Array::from(g)),Arc::new(Int64Array::from(x))]).unwrap();
        let batches=vec![batch(vec![Some(1),None,Some(1)],vec![10,20,30]),batch(vec![None,Some(1),Some(2)],vec![40,50,60])];
        let db=MvccDatabase::default();let mut c=db.connect();
        c.register_arrow_source("input",Arc::new(Source{schema,batches,requests:Arc::new(Mutex::new(Vec::new())),reads:Arc::new(AtomicUsize::new(0))})).unwrap();
        let q="SELECT x,ROW_NUMBER() OVER (PARTITION BY g) AS n,LAG(x) OVER (PARTITION BY g) AS p,RANK() OVER (PARTITION BY g) AS r FROM input ORDER BY x";
        let expected=c.execute_typed(q).unwrap();
        let got=c.query_arrow_stream(q).unwrap().collect_sql().unwrap();
        assert_eq!(got,expected);
    }
    #[test]
    fn independent_window_domains_and_external_distinct_arguments_match_native(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(g BIGINT,h BIGINT,x BIGINT); INSERT INTO t VALUES (1,1,10),(1,2,20),(NULL,1,NULL),(2,1,10); INSERT INTO t VALUES (2,1,30),(1,2,10),(NULL,2,30)").unwrap();
        for q in [
            "SELECT x,ROW_NUMBER() OVER (PARTITION BY g ORDER BY x) AS a,RANK() OVER (PARTITION BY h ORDER BY x DESC) AS b FROM t QUALIFY a<=2 AND b<=2 ORDER BY 1,2,3",
            "SELECT g,h,x,LEAD(x) OVER (PARTITION BY g ORDER BY h,x) AS a,SUM(x) OVER (PARTITION BY h ORDER BY x ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) AS b FROM t ORDER BY 1,2,3,4,5",
            "SELECT COUNT(DISTINCT g),COUNT(DISTINCT x),SUM(DISTINCT x),AVG(DISTINCT x),COUNT(*) FROM t",
            "SELECT h,COUNT(DISTINCT g),SUM(DISTINCT x),COUNT(*) FROM t GROUP BY h ORDER BY h",
            "SELECT COUNT(DISTINCT x),SUM(DISTINCT x) FROM t WHERE x>99",
        ]{
            let expected=c.execute_typed(q).unwrap();
            let got=c.query_arrow_stream(q).unwrap().collect_sql().unwrap();
            assert_eq!(got,expected,"{q}");
        }
    }
    #[test]
    fn multiway_streamed_join_chains_match_native_results(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE a(k BIGINT,x BIGINT); CREATE TABLE b(k BIGINT,y BIGINT); CREATE TABLE d(k BIGINT,z BIGINT); INSERT INTO a VALUES (1,10),(2,20),(NULL,30); INSERT INTO a VALUES (1,40); INSERT INTO b VALUES (1,5),(1,6),(3,7); INSERT INTO d VALUES (5,50),(6,60),(NULL,70)").unwrap();
        for q in [
            "SELECT a.x,b.y,d.z FROM a JOIN b ON a.k=b.k JOIN d ON b.y=d.k ORDER BY 1,2,3",
            "SELECT a.x,b.y,d.z FROM a LEFT JOIN b ON a.k=b.k LEFT JOIN d ON b.y=d.k ORDER BY 1,2,3",
            "SELECT a.x,b.y,d.z FROM a JOIN b ON a.k=b.k JOIN d ON b.y<d.k ORDER BY 1,2,3",
            "SELECT a.x,b.y,d.z FROM a LEFT JOIN b ON a.k=b.k JOIN d ON b.y=d.k ORDER BY 1,2,3",
            "SELECT a.x,b.y,d.z FROM a FULL JOIN b ON a.k=b.k RIGHT JOIN d ON b.y=d.k ORDER BY 1,2,3",
            "SELECT a.x,d.z FROM a SEMI JOIN b ON a.k=b.k LEFT JOIN d ON a.k<d.k ORDER BY 1,2",
            "SELECT a.x,b.y,d.z FROM a LEFT JOIN b ON a.k=b.k OR a.k<b.k FULL JOIN d ON b.y=d.k AND a.x>d.z ORDER BY 1,2,3",
        ]{
            let expected=c.execute_typed(q).unwrap();
            let got=c.query_arrow_stream(q).unwrap().collect_sql().unwrap();
            assert_eq!(got,expected,"{q}");
        }
    }
    #[test]
    fn partitioned_arrow_equijoins_preserve_outer_rows_and_push_only_required_columns(){
        let db=MvccDatabase::default();let mut c=db.connect();
        let make=|payload:&str,unused:&str,keys:Vec<Vec<Option<i64>>>,values:Vec<Vec<i64>>,requests:Arc<Mutex<Vec<ArrowScanRequest>>>|{
            let schema=Arc::new(Schema::new(vec![Field::new("k",DataType::Int64,true),Field::new(payload,DataType::Int64,true),Field::new(unused,DataType::Int32,true)]));
            let batches=keys.into_iter().zip(values).map(|(k,v)|{
                let n=k.len();RecordBatch::try_new(schema.clone(),vec![Arc::new(Int64Array::from(k)),Arc::new(Int64Array::from(v)),Arc::new(Int32Array::from(vec![99;n]))]).unwrap()
            }).collect();
            Arc::new(Source{schema,batches,requests,reads:Arc::new(AtomicUsize::new(0))})
        };
        let lr=Arc::new(Mutex::new(Vec::new()));let rr=Arc::new(Mutex::new(Vec::new()));
        c.register_arrow_source("a",make("x","unused_l",vec![vec![Some(1),None],vec![Some(1),Some(3)]],vec![vec![10,20],vec![30,40]],lr.clone())).unwrap();
        c.register_arrow_source("b",make("y","unused_r",vec![vec![Some(1),None],vec![Some(1),Some(2)]],vec![vec![5,8],vec![6,7]],rr.clone())).unwrap();
        for q in [
            "SELECT a.x,b.y FROM a JOIN b ON a.k=b.k WHERE a.x>10 AND b.y>=5 ORDER BY 1,2",
            "SELECT a.x,b.y FROM a LEFT JOIN b ON a.k=b.k ORDER BY 1,2",
            "SELECT a.x,b.y FROM a RIGHT JOIN b ON a.k=b.k ORDER BY 1,2",
            "SELECT a.x,b.y FROM a FULL JOIN b ON a.k=b.k WHERE a.x IS NULL OR b.y IS NULL ORDER BY 1,2",
            "SELECT a.x FROM a SEMI JOIN b ON a.k=b.k ORDER BY 1",
            "SELECT a.x FROM a ANTI JOIN b ON a.k=b.k ORDER BY 1",
        ]{
            let expected=c.execute_typed(q).unwrap();
            lr.lock().unwrap().clear();rr.lock().unwrap().clear();
            let stream=c.query_arrow_stream(q).unwrap();assert!(stream.partition_join.is_some(),"{q}");
            let got=stream.collect_sql().unwrap();assert_eq!(got,expected,"{q}");
            assert_eq!(lr.lock().unwrap()[0].projection,vec![0,1]);
            assert_eq!(rr.lock().unwrap()[0].projection,if q.contains("SEMI JOIN")||q.contains("ANTI JOIN"){vec![0]}else{vec![0,1]});
            if q.contains("WHERE a.x>10"){
                assert_eq!(lr.lock().unwrap()[0].predicate,Some(ArrowScanPredicate::Integer{column:1,op:Compare::Gt,value:Some(10)}));
                assert_eq!(rr.lock().unwrap()[0].predicate,Some(ArrowScanPredicate::Integer{column:1,op:Compare::Ge,value:Some(5)}));
            }
        }
    }
    #[test]
    fn ordered_framed_and_qualify_windows_match_native_across_spilled_partitions(){
        let schema=Arc::new(Schema::new(vec![Field::new("g",DataType::Int64,true),Field::new("x",DataType::Int64,true),Field::new("unused",DataType::Int32,true)]));
        let batch=|g:Vec<Option<i64>>,x:Vec<i64>|RecordBatch::try_new(schema.clone(),vec![Arc::new(Int64Array::from(g)),Arc::new(Int64Array::from(x)),Arc::new(Int32Array::from(vec![9,8,7]))]).unwrap();
        let batches=vec![batch(vec![Some(1),None,Some(1)],vec![30,20,10]),batch(vec![None,Some(1),Some(2)],vec![40,50,60])];
        let requests=Arc::new(Mutex::new(Vec::new()));
        let db=MvccDatabase::new(Limits{max_factor_rows:2,..Limits::default()});let mut c=db.connect();
        c.register_arrow_source("input",Arc::new(Source{schema,batches,requests:requests.clone(),reads:Arc::new(AtomicUsize::new(0))})).unwrap();
        for q in [
            "SELECT x,ROW_NUMBER() OVER (PARTITION BY g ORDER BY x DESC) AS n FROM input ORDER BY x",
            "SELECT x,LEAD(x) OVER (PARTITION BY g ORDER BY x) AS p,SUM(x) OVER (PARTITION BY g ORDER BY x ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) AS s FROM input ORDER BY x",
            "SELECT x,RANK() OVER (PARTITION BY g ORDER BY x DESC) AS n FROM input QUALIFY n<=2 ORDER BY x",
        ]{
            let expected=c.execute_typed(q).unwrap();
            requests.lock().unwrap().clear();
            let stream=c.query_arrow_stream(q).unwrap();assert!(stream.partitioned.is_some(),"{q}");
            let got=stream.collect_sql().unwrap();assert_eq!(got,expected,"{q}");
            assert_eq!(requests.lock().unwrap()[0].projection,vec![0,1]);
        }
    }
    #[test]
    fn spilled_distinct_group_and_set_state_preserves_global_rows(){
        let db=MvccDatabase::new(Limits{max_factor_rows:2,..Limits::default()});let mut c=db.connect();
        c.execute("CREATE TABLE a(g BIGINT,x BIGINT); INSERT INTO a VALUES (1,10),(1,10),(2,20),(3,30),(NULL,40),(NULL,40); CREATE TABLE b(g BIGINT); INSERT INTO b VALUES (1),(NULL),(4)").unwrap();
        for q in [
            "SELECT DISTINCT g FROM a ORDER BY g NULLS LAST",
            "SELECT g,COUNT(*),COUNT(DISTINCT x),SUM(x) FROM a GROUP BY g ORDER BY g NULLS LAST",
            "SELECT g FROM a INTERSECT ALL SELECT g FROM b ORDER BY g NULLS LAST",
            "SELECT g FROM a EXCEPT ALL SELECT g FROM b ORDER BY g NULLS LAST",
            "SELECT g FROM a UNION SELECT g FROM b ORDER BY g NULLS LAST",
        ]{
            let expected=c.execute_typed(q).unwrap();
            let got=c.query_arrow_stream(q).unwrap().collect_sql().unwrap();
            assert_eq!(got,expected,"{q}");
        }
    }
    #[test]
    fn native_and_streamed_stateful_queries_agree_on_typed_rows(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(g BIGINT,x DECIMAL(20,2)); INSERT INTO t VALUES (1,1.25),(1,2.50),(NULL,NULL); INSERT INTO t VALUES (1,1.25),(2,-3.00),(NULL,4.00)").unwrap();
        for q in [
            "SELECT COUNT(*),COUNT(x),SUM(x),AVG(x),MIN(x),MAX(x) FROM t",
            "SELECT g,COUNT(*),COUNT(DISTINCT x),SUM(x),AVG(x) FROM t GROUP BY g ORDER BY g NULLS LAST",
            "SELECT DISTINCT g FROM t ORDER BY g DESC NULLS LAST LIMIT 2 OFFSET 1",
            "SELECT g,x FROM t ORDER BY x ASC NULLS FIRST LIMIT 3 OFFSET 1",
            "SELECT COUNT(*),SUM(x) FROM t WHERE g=99",
            "SELECT COUNT(*) FROM t WHERE x IS NULL",
        ]{
            let expected=c.execute_typed(q).unwrap();
            let got=c.query_arrow_stream(q).unwrap().collect_sql().unwrap();
            assert_eq!(got,expected,"{q}");
        }
    }
    #[test]
    fn grouped_stream_reduces_distinct_and_avg_across_batches(){
        let schema=Arc::new(Schema::new(vec![Field::new("g",DataType::Int64,true),Field::new("x",DataType::Int64,true)]));
        let batch=|g:Vec<Option<i64>>,x:Vec<Option<i64>>|RecordBatch::try_new(schema.clone(),vec![Arc::new(Int64Array::from(g)),Arc::new(Int64Array::from(x))]).unwrap();
        let batches=vec![batch(vec![Some(1),None,Some(2)],vec![Some(2),Some(8),None]),batch(vec![Some(1),Some(1),None],vec![Some(2),Some(4),Some(10)])];
        let db=MvccDatabase::default();let mut c=db.connect();
        c.register_arrow_source("input",Arc::new(Source{schema,batches,requests:Arc::new(Mutex::new(Vec::new())),reads:Arc::new(AtomicUsize::new(0))})).unwrap();
        let q="SELECT g,COUNT(*),COUNT(DISTINCT x),SUM(x),AVG(x) FROM input GROUP BY g ORDER BY g NULLS LAST";
        let stream=c.query_arrow_stream(q).unwrap();
        let (_,ResultSet::Rows{rows,..})=stream.collect_sql().unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![
            vec![Value::Integer(1),Value::Count(3),Value::Count(2),Value::Integer(8),Value::float(8.0/3.0)],
            vec![Value::Integer(2),Value::Count(1),Value::Count(0),Value::Null,Value::Null],
            vec![Value::Null,Value::Count(2),Value::Count(2),Value::Integer(18),Value::float(9.0)]]);
    }
    #[test]
    fn partial_pushdown_never_negates_inexact_conjunction(){
        let (schema,_)=fixture();
        let sql::Statement::Select(q)=sql::parse_with_types("SELECT x FROM input WHERE x>1 AND label LIKE 'a%'", &BTreeMap::new()).unwrap()else{panic!("select");};
        let mut cols=BTreeSet::new();
        assert_eq!(pushdown(q.filter.as_ref().unwrap(),schema.as_ref(),"input",&mut cols).unwrap(),Some(ArrowScanPredicate::Integer{column:0,op:Compare::Gt,value:Some(1)}));
        assert_eq!(cols.into_iter().collect::<Vec<_>>(),vec![0,1]);
        let sql::Statement::Select(q)=sql::parse_with_types("SELECT x FROM input WHERE NOT (x>1 AND label LIKE 'a%')", &BTreeMap::new()).unwrap()else{panic!("select");};
        assert!(pushdown(q.filter.as_ref().unwrap(),schema.as_ref(),"input",&mut BTreeSet::new()).unwrap().is_none());
    }
    #[test]
    fn global_aggregate_reduces_all_input_batches_and_empty_group(){
        let (schema,batches)=fixture();
        let db=MvccDatabase::default();let mut c=db.connect();
        c.register_arrow_source("input",Arc::new(Source{schema,batches,requests:Arc::new(Mutex::new(Vec::new())),reads:Arc::new(AtomicUsize::new(0))})).unwrap();
        let stream=c.query_arrow_stream("SELECT COUNT(*),COUNT(x),SUM(x),MIN(x),MAX(x) FROM input").unwrap();
        let (_,ResultSet::Rows{rows,..})=stream.collect_sql().unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(6),Value::Count(5),Value::Integer(19),Value::Integer(1),Value::Integer(6)]]);
        let stream=c.query_arrow_stream("SELECT COUNT(*),SUM(x),MIN(x) FROM input WHERE x>99").unwrap();
        let (_,ResultSet::Rows{rows,..})=stream.collect_sql().unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(0),Value::Null,Value::Null]]);
    }
    #[test]
    fn deterministic_projection_global_distinct_and_sort_across_batches(){
        let (schema,batches)=fixture();
        let requests=Arc::new(Mutex::new(Vec::new()));
        let db=MvccDatabase::default();let mut c=db.connect();
        c.register_arrow_source("input",Arc::new(Source{schema,batches,requests:requests.clone(),reads:Arc::new(AtomicUsize::new(0))})).unwrap();
        let stream=c.query_arrow_stream("SELECT DISTINCT x+1 AS y FROM input ORDER BY y DESC NULLS LAST LIMIT 2 OFFSET 1").unwrap();
        let (_,ResultSet::Rows{rows,..})=stream.collect_sql().unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(6)],vec![Value::Integer(5)]]);
        assert_eq!(requests.lock().unwrap()[0].projection,vec![0]);
    }
    #[test]
    fn mixed_stream_converts_only_noncanonical_columns(){
        let x=Int64Array::from(vec![1,2,3]);let ptr=x.values().as_ptr();
        let f=Float64Array::from(vec![-0.0,1.0,2.0]);
        let schema=Arc::new(Schema::new(vec![Field::new("x",DataType::Int64,true),Field::new("f",DataType::Float64,true)]));
        let batch=RecordBatch::try_new(schema.clone(),vec![Arc::new(x),Arc::new(f)]).unwrap();
        let source=Arc::new(Source{schema,batches:vec![batch],requests:Arc::new(Mutex::new(Vec::new())),reads:Arc::new(AtomicUsize::new(0))});
        let db=MvccDatabase::default();let mut c=db.connect();
        c.register_arrow_source("input",source).unwrap();
        let batch=c.query_arrow_stream("SELECT x,f FROM input").unwrap().next().unwrap().unwrap();
        assert_eq!(batch.column(0).as_any().downcast_ref::<Int64Array>().unwrap().values().as_ptr(),ptr);
        let f=batch.column(1).as_any().downcast_ref::<Float64Array>().unwrap();
        assert_eq!(f.value(0).to_bits(),0.0f64.to_bits());
    }
    #[test]
    fn streaming_scalar_output_retains_contiguous_producer_values(){
        let (schema,batches)=fixture();
        let ptr=batches[0].column(0).as_any().downcast_ref::<Int64Array>().unwrap().values().as_ptr();
        let source=Arc::new(Source{schema,batches,requests:Arc::new(Mutex::new(Vec::new())),reads:Arc::new(AtomicUsize::new(0))});
        let db=MvccDatabase::default();let mut c=db.connect();
        c.register_arrow_source("input",source).unwrap();
        let batch=c.query_arrow_stream("SELECT x FROM input LIMIT 1").unwrap().next().unwrap().unwrap();
        assert_eq!(batch.column(0).as_any().downcast_ref::<Int64Array>().unwrap().values().as_ptr(),ptr);
    }
}
