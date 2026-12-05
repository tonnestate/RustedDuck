//! Native SQL session with explicit columnar snapshot checkpoints. One catalog, one execution engine.
//! Deliberately limited SQL subset; unsupported syntax is rejected.
use crate::optimizer::{ColumnRef,PreparedCountPlan,RelationSpec};
use crate::predicate::{Atom,CacheLimit,Column,Predicate,PredicateBlock};
use crate::query::{Aggregate,AggregateValue,QueryError,Table,BLOCK_ROWS};
use crate::sql::{self,Agg,Condition,Item,Name,Order,OrderKey,Select,Statement};
use std::cmp::Ordering;
pub use crate::types::LogicalType;
use std::collections::{BTreeMap,BTreeSet,BinaryHeap};
use std::cell::RefCell;

pub(crate) mod storage;
mod journal;
#[cfg(feature="arrow")]
pub mod arrow;
mod mutation;
mod foreign;
mod conflict;
mod merge;
mod returning;
mod distinct;
mod distinct_aggregate;
mod set_ops;
mod cte;
mod scalar;
mod expression_index;
mod typed_arithmetic;
mod wide_select;
mod relational;
mod factorized_join;
mod statistical_aggregate;
mod window;
mod graph;
pub(crate) mod knowledge_view;
pub use knowledge_view::PairedResultStats;
use crate::wide;
use crate::text::Dictionary;
pub use journal::DurableDatabase;
mod mvcc;
pub use mvcc::{MvccDatabase,SqlConnection};
pub use crate::sql::{PreparedSql,ParameterValue,StructuredParameter,MAX_PREPARED_PARAMETERS};

/// Shared schema-only binding for prepared metadata. These wrappers
/// call the same native type rules as execution, without materializing
/// rows or invoking registered bind/execute callbacks.
pub(crate) fn metadata_set_schema(op:sql::SetOp,left:&[(String,LogicalType)],right:&[(String,LogicalType)])
    ->Option<Vec<(String,LogicalType)>>{
    set_ops::metadata_alignment(op,left,right).ok()
}
/// Return the anchor and recursive term only for the same structural
/// admission conditions as native recursion. None in the outer Option
/// means invalid or unsupported; Some(None) means an ordinary CTE.
pub(crate) fn metadata_recursive_parts(cte:&sql::Cte,aliases:&BTreeMap<String,LogicalType>)
    ->Option<Option<(Select,sql::SetOp,Select)>>{
    let recurring=sql::recurring_name(&cte.name);
    let count=|q:&Select,name:&str|cte::references_with_types(aliases,q,name,0).ok();
    if !cte.recursive||(cte.key.is_none()&&count(&cte.source,&cte.name)?==0&&count(&cte.source,&recurring)?==0){
        return Some(None);
    }
    let mut anchor=cte.source.clone();
    if !anchor.order.is_empty()||anchor.limit.is_some()||anchor.offset!=0{return None;}
    let (op,term)=anchor.set_ops.pop()?;
    let frontier=count(&term,&cte.name)?;
    if op.kind!=sql::SetKind::Union||op.by_name||count(&anchor,&cte.name)?!=0||count(&anchor,&recurring)?!=0||
        frontier==0||frontier.saturating_add(count(&term,&recurring)?)>8||
        !term.set_ops.is_empty()||!term.ctes.is_empty()||cte::has_ppr_sources(&term){return None;}
    Some(Some((anchor,op,term)))
}
pub(crate) fn metadata_recursive_schema(cte:&sql::Cte,anchor:&[(String,LogicalType)])
    ->Option<Vec<(String,LogicalType)>>{
    let (names,types):(Vec<_>,Vec<_>)=anchor.iter().cloned().unzip();
    let (_,result,_)=cte::recursive_payload_schema(&names,&types,cte.key.clone(),cte.payload.clone()).ok()?;
    Some(names.into_iter().zip(result).collect())
}
pub(crate) fn metadata_recursive_compatible(anchor:&[(String,LogicalType)],term:&[(String,LogicalType)])->bool{
    let a=anchor.iter().map(|(_,ty)|*ty).collect::<Vec<_>>();
    let b=term.iter().map(|(_,ty)|*ty).collect::<Vec<_>>();
    cte::check_recursive_domains(&a,&b).is_ok()
}
pub(crate) fn metadata_aggregate_type(a:Agg,ty:LogicalType)->Option<LogicalType>{
    typed_arithmetic::aggregate_type(a,ty).ok()
}
pub(crate) fn metadata_expression_type(e:&sql::Scalar,relations:&[(String,Vec<(String,LogicalType)>)])
    ->Option<LogicalType>{
    use sql::Scalar;
    // Do not bind arbitrary call trees: the ordinary binder can invoke
    // external callbacks or constant-fold expressions. Only admit the
    // side-effect-free native scalar subset, with no unknown literals.
    fn admitted(e:&Scalar)->bool{
        match e{
            Scalar::Column(_)|Scalar::Literal(Some(_))|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::Boolean(_)=>true,
            Scalar::TextLiteral(s)=>!s.contains('\0'),
            Scalar::Cast(a,t,_)=>!crate::bindings::foreign_scalar::has_cast_target(*t)&&admitted(a),
            Scalar::Not(a)=>admitted(a),
            Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)=>admitted(a)&&admitted(b),
            _=>false,
        }
    }
    if !admitted(e)||relations.is_empty(){return None;}
    let types=relations.iter().flat_map(|(_,c)|c.iter().map(|(_,ty)|*ty)).collect::<Vec<_>>();
    if wide::width(&types)>256{return None;}
    let resolve=|n:&Name|->Result<ColumnRef,DatabaseError>{
        let mut found=None;let mut offset=0;
        for (alias,columns) in relations{
            if n.qualifier.as_ref().map_or(true,|q|q==alias){
                for (i,(name,_)) in columns.iter().enumerate(){
                    if name==&n.column{
                        if found.is_some(){return Err(error("ambiguous metadata column"));}
                        found=Some(ColumnRef{relation:0,column:offset+i});
                    }
                }
            }
            offset+=columns.len();
        }
        found.ok_or_else(||error("unknown metadata column"))
    };
    // A private empty registration scope also prevents implicit casts
    // inside native operator binding from reaching foreign code.
    let registry=crate::bindings::foreign_scalar::ScalarRegistry::default();
    let _scope=registry.enter(0).ok()?;
    if relations.len()>1{
        typed_arithmetic::JoinExpression::bind(e,&types,&resolve).ok().map(|b|b.ty())
    }else if typed_arithmetic::expression_typed(e,&types){
        typed_arithmetic::output_type(e,&types,&resolve).ok()
    }else{
        scalar::bind_scalar(e,&types,&resolve).ok().map(|(_,ty)|ty)
    }
}

#[derive(Debug)]
pub enum DatabaseError {Sql(String),Query(QueryError),Io(std::io::Error)}
impl From<std::io::Error> for DatabaseError{fn from(e:std::io::Error)->Self{Self::Io(e)}}
impl From<QueryError> for DatabaseError{fn from(e:QueryError)->Self{Self::Query(e)}}
fn error(s:impl Into<String>)->DatabaseError{DatabaseError::Sql(s.into())}
#[derive(Clone,Debug,PartialEq,Eq,Hash)]
pub enum Value {Null,Integer(i128),Count(u128),Boolean(bool),Unsigned(u128),Float(i64),Decimal(crate::numeric::Decimal),Date(i32),Time(i64),Timestamp(i64),TimestampS(i64),TimestampMs(i64),TimestampNs(i64),TimestampTz(i64),TimeTz(i64),Uuid(u128),Blob(std::sync::Arc<[u8]>),BitString(std::sync::Arc<[u8]>),Map(u16,u16,std::sync::Arc<[u8]>),Nested(&'static [u8],std::sync::Arc<[u8]>),BigIntList(std::sync::Arc<[Option<i64>]>),UBigIntList(std::sync::Arc<[Option<u64>]>),BoolList(std::sync::Arc<[Option<bool>]>),FloatList(std::sync::Arc<[Option<i64>]>),DecimalList(std::sync::Arc<[Option<crate::numeric::Decimal>]>),Interval(crate::temporal::Interval),Text(std::sync::Arc<str>),TextList(std::sync::Arc<[Option<std::sync::Arc<str>>]>)}
impl Value{
    /// Canonical floating equality/order key, never an integer value.
    pub fn float(v:f64)->Self{Self::Float(crate::numeric::double_key(v))}
    pub fn as_float(&self)->Option<f64>{match self{Self::Float(k)=>Some(crate::numeric::double_from_key(*k)),_=>None}}
}
impl From<Option<i64>> for Value{
    fn from(v:Option<i64>)->Self{v.map_or(Self::Null,|x|Self::Integer(x as i128))}
}
impl From<AggregateValue> for Value{
    fn from(v:AggregateValue)->Self{match v{
        AggregateValue::Count(n)=>Self::Count(n),
        AggregateValue::Integer(n)=>n.map_or(Self::Null,Self::Integer),
    }}
}
#[derive(Debug,PartialEq,Eq)]
pub enum ResultSet {Affected(usize),Rows{columns:Vec<String>,rows:Vec<Vec<Value>>}}
#[derive(Clone,Copy)]
pub struct Limits {
    pub max_result_rows:usize,pub max_groups:usize,pub max_factor_rows:usize,
    pub max_table_rows:usize,pub max_tables:usize,
}
impl Default for Limits{
    fn default()->Self{Self{max_result_rows:100_000,max_groups:100_000,
        max_factor_rows:1_000_000,max_table_rows:1_000_000,max_tables:256}}
}
// Result modifiers operate on logical values, not the physical codec.
// Direction affects only non-NULL ordering; NULL placement is independent.
fn compare_values(a:&Value,b:&Value,descending:bool,nulls_first:bool)->Ordering{
    match (a,b){
        (Value::Null,Value::Null)=>Ordering::Equal,
        (Value::Null,_)=>if nulls_first{Ordering::Less}else{Ordering::Greater},
        (_,Value::Null)=>if nulls_first{Ordering::Greater}else{Ordering::Less},
        _=>{
            let cmp=match (a,b){
                (Value::Integer(a),Value::Integer(b))=>a.cmp(b),
                (Value::Count(a)|Value::Unsigned(a),Value::Count(b)|Value::Unsigned(b))=>a.cmp(b),
                (Value::Boolean(a),Value::Boolean(b))=>a.cmp(b),
                (Value::Float(a),Value::Float(b))=>a.cmp(b),
                (Value::Decimal(a),Value::Decimal(b))=>crate::numeric::compare_decimal(*a,*b),
                (Value::Date(a),Value::Date(b))=>a.cmp(b),
                (Value::Uuid(a),Value::Uuid(b))=>a.cmp(b),
                (Value::Blob(a),Value::Blob(b))=>a.cmp(b),
                (Value::Map(ak,av,a),Value::Map(bk,bv,b))=>(ak,av,a).cmp(&(bk,bv,b)),
                (Value::Nested(at,a),Value::Nested(bt,b))=>(at,a).cmp(&(bt,b)),
                (Value::BitString(a),Value::BitString(b))=>crate::bitstring::compare_encoded(a,b).unwrap_or_else(||a.cmp(b)),
                (Value::BigIntList(a),Value::BigIntList(b))=>crate::list::compare(a,b),
                (Value::UBigIntList(a),Value::UBigIntList(b))=>crate::list::unsigned_compare(a,b),
                (Value::BoolList(a),Value::BoolList(b))=>crate::list::bool_compare(a,b),
                (Value::FloatList(a),Value::FloatList(b))=>crate::list::compare(a,b),
                (Value::DecimalList(a),Value::DecimalList(b))=>crate::list::decimal_compare(a,b),
                (Value::Time(a),Value::Time(b))|(Value::Timestamp(a),Value::Timestamp(b))|(Value::TimestampS(a),Value::TimestampS(b))|(Value::TimestampMs(a),Value::TimestampMs(b))|(Value::TimestampNs(a),Value::TimestampNs(b))|(Value::TimestampTz(a),Value::TimestampTz(b))|(Value::TimeTz(a),Value::TimeTz(b))=>a.cmp(b),
                (Value::Interval(a),Value::Interval(b))=>{
                    set_ops::interval_key(a).cmp(&set_ops::interval_key(b))
                },
                (Value::Text(a),Value::Text(b))=>a.cmp(b),
                (Value::TextList(a),Value::TextList(b))=>{
                    let mut cmp=Ordering::Equal;
                    for (a,b) in a.iter().zip(b.iter()){
                        cmp=match(a,b){
                            (None,None)=>Ordering::Equal,(None,Some(_))=>Ordering::Greater,
                            (Some(_),None)=>Ordering::Less,(Some(a),Some(b))=>a.cmp(b),
                        };
                        if cmp!=Ordering::Equal{break;}
                    }
                    if cmp==Ordering::Equal{a.len().cmp(&b.len())}else{cmp}
                },
                (Value::Integer(a),Value::Count(b)|Value::Unsigned(b))=>if *a<0{Ordering::Less}else{(*a as u128).cmp(b)},
                (Value::Count(a)|Value::Unsigned(a),Value::Integer(b))=>if *b<0{Ordering::Greater}else{a.cmp(&(*b as u128))},
                _=>unreachable!("non-null values"),
            };
            if descending{cmp.reverse()}else{cmp}
        }
    }
}
type SortKey=(usize,bool,bool);

fn compare_rows(a:&[Value],b:&[Value],keys:&[SortKey])->Ordering{
    for &(i,desc,nulls_first) in keys{
        let cmp=compare_values(&a[i],&b[i],desc,nulls_first);
        if cmp!=Ordering::Equal{return cmp;}
    }
    Ordering::Equal
}

struct RankedRow<'a>{values:Vec<Value>,keys:&'a [SortKey]}
impl PartialEq for RankedRow<'_>{
    fn eq(&self,rhs:&Self)->bool{self.cmp(rhs)==Ordering::Equal}
}
impl Eq for RankedRow<'_>{}
impl PartialOrd for RankedRow<'_>{
    fn partial_cmp(&self,rhs:&Self)->Option<Ordering>{Some(self.cmp(rhs))}
}
impl Ord for RankedRow<'_>{
    fn cmp(&self,rhs:&Self)->Ordering{compare_rows(&self.values,&rhs.values,self.keys)}
}

// An optimistic bound on a page's first sort key, even if its best
// value is not selected by WHERE. Strictly worse pages cannot enter
// the current top K; equality needs the remaining sort keys.
fn page_can_improve(summary:&[crate::predicate::ColumnSummary],projection:&[usize],
    keys:&[SortKey],worst:&[Value])->bool
{
    let (slot,desc,nulls_first)=keys[0];
    let Some(s)=summary.get(projection[slot]) else{return true;};
    let best=if nulls_first && s.has_null{Value::Null}
        else if let Some((lo,hi))=s.range{Value::Integer(if desc{hi}else{lo} as i128)}
        else{Value::Null};
    compare_values(&best,&worst[slot],desc,nulls_first)!=Ordering::Greater
}

fn top_k(table:&mut Table,predicate:Option<&Predicate>,projection:&[usize],
    keys:&[SortKey],k:usize)->Result<Vec<Vec<Value>>,QueryError>
{
    debug_assert!(k>0 && !keys.is_empty());
    let filter=predicate.map(|p|crate::predicate::FilterProgram::compile(table.column_count(),p)).transpose()?;
    // The metadata callback and the row callback run sequentially;
    // RefCell shares the query-local threshold without copying the heap.
    let heap=RefCell::new(BinaryHeap::<RankedRow<'_>>::new());
    table.visit_indexed_pruned(filter.as_ref(),|summary|{
        let heap=heap.borrow();
        heap.len()<k || page_can_improve(summary,projection,keys,&heap.peek().expect("full heap").values)
    },|_,block,selection|{
        let mut heap=heap.borrow_mut();
        for r in selection.rows(){
            // Reject noncompetitive rows on their sort coordinates
            // before materializing any remaining projection columns.
            if let Some(worst)=heap.peek().filter(|_|heap.len()==k){
                let mut cmp=Ordering::Equal;
                for &(slot,desc,nulls_first) in keys{
                    let value=Value::from(block.column(projection[slot]).expect("bound column").get(r));
                    cmp=compare_values(&value,&worst.values[slot],desc,nulls_first);
                    if cmp!=Ordering::Equal{break;}
                }
                if cmp!=Ordering::Less{continue;}
            }
            let values=projection.iter().map(|&i|
                Value::from(block.column(i).expect("bound column").get(r))).collect();
            let candidate=RankedRow{values,keys};
            if heap.len()==k{heap.pop();}
            heap.push(candidate);
        }
        Ok(())
    })?;
    Ok(heap.into_inner().into_vec().into_iter().map(|r|r.values).collect())
}

fn bind_order(order:&[Order],headings:&[String],
    mut source:impl FnMut(&Name)->Result<usize,DatabaseError>)
    ->Result<Vec<SortKey>,DatabaseError>
{
    let mut keys=Vec::new();
    for o in order{
        let slot=match &o.key{
            OrderKey::All=>{
                keys.extend((0..headings.len()).map(|i|(i,o.descending,o.nulls_first)));
                continue;
            }
            OrderKey::Position(i)=>{
                if *i>=headings.len(){return Err(error("ORDER BY position out of range"));}
                *i
            }
            OrderKey::Column(n)=>{
                // An unqualified output alias takes precedence over an
                // input name. Qualified references bind only to inputs.
                let mut found=headings.iter().enumerate().filter(|(_,h)|
                    n.qualifier.is_none() && *h==&n.column).map(|(i,_)|i);
                if let Some(i)=found.next(){
                    if found.next().is_some(){return Err(error("ambiguous ORDER BY output name"));}
                    i
                }else{source(n)?}
            }
        };
        keys.push((slot,o.descending,o.nulls_first));
    }
    Ok(keys)
}

fn finish_rows(mut rows:Vec<Vec<Value>>,headings:Vec<String>,keys:&[SortKey],
    offset:usize,limit:Option<usize>,max:usize)->Result<ResultSet,DatabaseError>
{
    if !keys.is_empty(){
        rows.sort_unstable_by(|a,b|compare_rows(a,b,keys));
    }
    let count=rows.len().saturating_sub(offset).min(limit.unwrap_or(usize::MAX));
    if count>max{return Err(QueryError::JoinOutputLimit.into());}
    let rows=rows.into_iter().skip(offset).take(count).map(|mut row|{
        row.truncate(headings.len());row
    }).collect();
    Ok(ResultSet::Rows{columns:headings,rows})
}

// Boolean conversion occurs only after numeric sorting and aggregation.
fn typed_result(mut result:ResultSet,types:&[LogicalType])->ResultSet{
    if let ResultSet::Rows{rows,..}=&mut result{
        for row in rows{
            for (v,&t) in row.iter_mut().zip(types){
                if let Value::Integer(n)=v{
                    if t==LogicalType::Boolean{*v=Value::Boolean(*n!=0);}
                    else if t==LogicalType::UBigInt{*n+=crate::types::UNSIGNED_BIAS;}
                }
            }
        }
    }
    result
}
// Add the logical bias per valid value, not per physical row. SUM
// of an empty/all-NULL selection stays NULL.
fn correct_unsigned_sums(values:&mut [AggregateValue],pairs:&[(usize,usize)])
    ->Result<(),DatabaseError>
{
    for &(sum,count) in pairs{
        if let AggregateValue::Integer(Some(physical))=values[sum]{
            let AggregateValue::Count(n)=values[count] else{return Err(error("invalid aggregate count"));};
            let bias=i128::try_from(n).ok().and_then(|n|n.checked_mul(crate::types::UNSIGNED_BIAS))
                .ok_or(QueryError::Overflow)?;
            values[sum]=AggregateValue::Integer(Some(physical.checked_add(bias).ok_or(QueryError::Overflow)?));
        }
    }
    Ok(())
}
struct Entry{names:Vec<String>,types:Vec<LogicalType>,table:Table,rows:usize,dictionary:Dictionary,
    defaults:Vec<Option<i64>>,not_null:Vec<bool>,checks:Vec<String>,keys:Vec<KeyConstraint>,foreign:Vec<sql::ForeignSpec>}
// Exact validity certificate: a missing mask denotes all valid;
// otherwise inspect only its words, not the encoded value payload.
fn all_valid(c:&Column)->bool{
    let Some(words)=c.validity_words()else{return true;};
    let n=c.len();let full=n/64;let tail=n%64;
    words.len()==full+usize::from(tail!=0)&&words[..full].iter().all(|&w|w==u64::MAX)
        &&(tail==0||words[full]&((1u64<<tail)-1)==(1u64<<tail)-1)
}
fn required_lanes(types:&[LogicalType],not_null:&[bool])->Vec<usize>{
    let mut lanes=Vec::new();let mut start=0;
    for (&ty,&required) in types.iter().zip(not_null){
        let width=if ty.is_wide(){2}else{1};
        if required{lanes.extend(start..start+width);}
        start+=width;
    }
    lanes
}
fn validate_not_null_table(table:&Table,types:&[LogicalType],flags:&[bool],
    use_summary:bool)->Result<(),DatabaseError>
{
    if flags.len()!=types.len(){return Err(error("invalid NOT NULL schema"));}
    let lanes=required_lanes(types,flags);
    if lanes.is_empty(){return Ok(());}
    for id in 0..table.block_count(){
        if use_summary{
            if let Some(summary)=table.disk_blocks().and_then(|d|d.summary(id)){
                if lanes.iter().all(|&c|summary.get(c).is_some_and(|s|!s.has_null)){continue;}
            }
        }
        let block=table.block_at(id)?;
        if lanes.iter().any(|&i|!block.column(i).is_some_and(all_valid)){
            return Err(error("NOT NULL constraint violation"));
        }
    }
    Ok(())
}
// CHECK forbids FALSE, not UNKNOWN. Reuse the same three-valued
// predicate DAG as WHERE, compiled with a negated root.
fn compile_checks(sources:&[String],names:&[String],types:&[LogicalType],dictionary:&Dictionary,
    changed:Option<&BTreeSet<String>>)->Result<Vec<crate::predicate::FilterProgram>,DatabaseError>
{
    let mut programs=Vec::new();
    if sources.len()>sql::MAX_CHECKS{return Err(error("CHECK count limit"));}
    for source in sources{
        let condition=sql::parse_check(source).map_err(DatabaseError::Sql)?;
        let mut deps=BTreeSet::new();
        sql::check_columns(&condition,&mut deps).map_err(DatabaseError::Sql)?;
        if changed.is_some_and(|c|c.is_disjoint(&deps)){continue;}
        let predicate=mutation::predicate(&condition,"",names,types,dictionary)?;
        programs.push(crate::predicate::FilterProgram::compile(wide::width(types),
            &Predicate::Not(Box::new(predicate))).map_err(QueryError::from)?);
    }
    Ok(programs)
}
fn check_references(sources:&[String],name:&str)->Result<bool,DatabaseError>{
    for source in sources{
        let c=sql::parse_check(source).map_err(DatabaseError::Sql)?;
        let mut deps=BTreeSet::new();sql::check_columns(&c,&mut deps).map_err(DatabaseError::Sql)?;
        if deps.contains(name){return Ok(true);}
    }
    Ok(false)
}
// True means every row has been certified. Summaries are an
// overapproximation: only a negative may_match is a proof.
fn validate_check_block(programs:&[crate::predicate::FilterProgram],block:&mut PredicateBlock)
    ->Result<(),DatabaseError>
{
    if programs.is_empty(){return Ok(());}
    let summary:Vec<_>=(0..block.column_count()).map(|i|
        crate::predicate::ColumnSummary::from_column(block.column(i).expect("bound column"))).collect();
    let mut scratch=Vec::new();
    for program in programs{
        if !program.may_match(&summary,block.row_count(),&mut scratch){continue;}
        if program.evaluate(block).map_err(QueryError::from)?.true_count()!=0{
            return Err(error("CHECK constraint violation"));
        }
    }
    Ok(())
}
#[derive(Clone,Debug)]
struct KeyConstraint{columns:Vec<usize>,primary:bool,deferred:bool,index_name:Option<String>,unique:bool,expressions:Option<Vec<String>>}
fn bind_key(spec:sql::KeySpec,names:&[String])->Result<KeyConstraint,DatabaseError>{
    let columns=spec.columns.iter().map(|name|names.iter().position(|n|n==name)
        .ok_or_else(||error(format!("unknown key column {name}")))).collect::<Result<Vec<_>,_>>()?;
    Ok(KeyConstraint{columns,primary:spec.primary,deferred:spec.deferred,index_name:None,unique:true,expressions:None})
}
fn validate_key_schema(keys:&[KeyConstraint],width:usize,flags:&[bool])->Result<(),DatabaseError>{
    if keys.len()>sql::MAX_KEYS||flags.len()!=width{return Err(error("key schema limit"));}
    let mut primary=false;let mut seen=BTreeSet::new();let mut indexes=BTreeSet::new();
    for key in keys{
        let max_columns=if key.expressions.is_some(){256}else{sql::MAX_KEY_COLUMNS};
        if key.columns.is_empty()||key.columns.len()>max_columns||
            key.columns.iter().any(|&i|i>=width){return Err(error("invalid key columns"));}
        if let Some(expressions)=&key.expressions{
            if key.index_name.is_none()||key.primary||key.deferred||expressions.is_empty()||
                expressions.len()>sql::MAX_KEY_COLUMNS||
                expressions.iter().any(|source|source.is_empty()||source.len()>sql::MAX_CHECK_BYTES){
                return Err(error("invalid expression index schema"));
            }
        }
        let mut sorted=key.columns.clone();sorted.sort_unstable();sorted.dedup();
        if sorted.len()!=key.columns.len(){return Err(error("duplicate key column"));}
        if let Some(name)=&key.index_name{
            if key.primary||key.deferred||!sql::object_parts(name).is_some_and(|(schema,_)|schema=="main")||
                !indexes.insert(name){return Err(error("invalid named index schema"));}
        }else if !key.unique||!seen.insert(sorted){return Err(error("invalid or duplicate key constraint"));}
        if key.primary{
            if primary||key.columns.iter().any(|&i|!flags[i]){return Err(error("invalid PRIMARY KEY schema"));}
            primary=true;
        }
    }
    Ok(())
}
fn key_lanes(types:&[LogicalType],key:&KeyConstraint)->Vec<usize>{
    let mut out=Vec::new();
    for &i in &key.columns{
        let start=wide::start(types,i);
        out.extend(start..start+if types[i].is_wide(){2}else{1});
    }
    out
}
// A certificate of strict monotonicity on ANY physical key lane
// implies injectivity of the whole tuple, even if other lanes vary.
fn block_key_injective(block:&PredicateBlock,lanes:&[usize])->bool{
    block.row_count()<=1||lanes.iter().any(|&i|{
        let c=block.column(i).expect("bound key lane");
        c.validity_words().is_none()&&(
            c.affine_parameters().is_some_and(|(_,s)|s!=0)||
            c.quadratic_parameters().is_some_and(|(_,first,second)|{
                let end=first as i128+(block.row_count().saturating_sub(2) as i128)*second as i128;
                (first>0&&end>0)||(first<0&&end<0)
            }))
    })
}
fn key_block<'a>(table:&'a Table,append:&'a [PredicateBlock],id:usize)
    ->Result<crate::query::BlockRef<'a>,DatabaseError>
{
    if id<table.block_count(){Ok(table.block_at(id)?)}
    else{Ok(crate::query::BlockRef::Borrowed(append.get(id-table.block_count())
        .ok_or(QueryError::InvalidBindings)?))}
}
type KeyInterval=(i64,i64,usize,bool,bool,usize);
// Sweep sorted ranges into connected overlap components. Score only
// components requiring exact work, using rows as a conservative proxy.
fn key_groups(intervals:&[KeyInterval])->(usize,Vec<std::ops::Range<usize>>){
    let mut groups=Vec::new();let mut cost=0usize;let mut start=0;
    while start<intervals.len(){
        let mut end=start+1;let mut high=intervals[start].1;
        while end<intervals.len()&&intervals[end].0<=high{
            high=high.max(intervals[end].1);end+=1;
        }
        let group=&intervals[start..end];
        if group.iter().any(|p|p.3)&&!(group.len()==1&&group[0].4){
            cost=group.iter().fold(cost,|n,p|n.saturating_add(p.5));
            groups.push(start..end);
        }
        start=end;
    }
    (cost,groups)
}
// Immutable admitted blocks need no intra-block recheck. Partition by
// one physical key lane: equality of tuples implies equality there.
// Try at most four lanes (including the low lane of a wide key and
// the last coordinate of a composite key), using one synopsis pass.
// Choose the partition with least estimated exact work. NULL tuples
// do not participate. No extra permanent row-wise index is needed.
// Immediate keys keep the ordinary statement guarantee. Deferred
// uniqueness is checked on the complete candidate at COMMIT, never
// on a dirty-block subset (older private blocks can contain duplicates).
fn validate_statement_keys(table:&Table,append:&[PredicateBlock],types:&[LogicalType],
    keys:&[KeyConstraint],dirty:Option<&BTreeSet<usize>>,defer:bool)->Result<(),DatabaseError>{
    if !defer{return validate_keys(table,append,types,keys,dirty);}
    for key in keys.iter().filter(|key|!key.deferred){
        validate_keys(table,append,types,std::slice::from_ref(key),dirty)?;
    }
    Ok(())
}
fn validate_deferred_keys(entry:&Entry)->Result<(),DatabaseError>{
    for key in entry.keys.iter().filter(|key|key.deferred){
        validate_keys(&entry.table,&[],&entry.types,std::slice::from_ref(key),None)?;
    }
    Ok(())
}
fn validate_keys(table:&Table,append:&[PredicateBlock],types:&[LogicalType],keys:&[KeyConstraint],
    dirty:Option<&BTreeSet<usize>>)->Result<(),DatabaseError>
{
    const MAX_EXACT_KEYS:usize=1_048_576;
    const MAX_EXACT_CELLS:usize=8_388_608;
    let count=table.block_count().checked_add(append.len()).ok_or(QueryError::Overflow)?;
    for key in keys{
        if key.expressions.is_some(){
            expression_index::validate(table,append,types,key,dirty)?;
            continue;
        }
        if !key.unique{continue;}
        let lanes=key_lanes(types,key);
        let mut axes=vec![lanes[0],*lanes.last().expect("nonempty key")];
        if lanes.len()>2{axes.push(lanes[1]);axes.push(lanes[lanes.len()-2]);}
        axes.sort_unstable();axes.dedup();
        let mut partitions=vec![Vec::<KeyInterval>::new();axes.len()];
        for id in 0..count{
            let changed=dirty.map_or(true,|d|d.contains(&id));
            // An admitted disk synopsis suffices for unchanged ranges.
            // New/recovery blocks are always inspected directly.
            if !changed{
                if let Some((summary,rows))=table.disk_blocks().and_then(|d|d.summary(id).zip(d.page_rows(id))){
                    if lanes.iter().any(|&i|summary[i].range.is_none()){continue;}
                    for (&axis,intervals) in axes.iter().zip(&mut partitions){
                        let (lo,hi)=summary[axis].range.expect("nonempty range");
                        intervals.push((lo,hi,id,false,true,rows));
                    }
                    continue;
                }
            }
            let block=key_block(table,append,id)?;
            if lanes.iter().any(|&i|block.column(i).expect("bound key lane").range().is_none()){continue;}
            let injective=!changed||block_key_injective(&block,&lanes);
            for (&axis,intervals) in axes.iter().zip(&mut partitions){
                let (lo,hi)=block.column(axis).expect("bound key lane").range().expect("nonempty range");
                intervals.push((lo,hi,id,changed,injective,block.row_count()));
            }
        }
        let mut best=None;
        for (axis,mut intervals) in axes.into_iter().zip(partitions){
            intervals.sort_unstable();
            let (cost,groups)=key_groups(&intervals);
            if best.as_ref().map_or(true,|(old,_,_,_)|cost<*old){
                best=Some((cost,axis,intervals,groups));
            }
            if cost==0{break;}
        }
        let Some((_,axis,intervals,groups))=best else{continue;};
        let position=lanes.iter().position(|&i|i==axis).expect("bound partition axis");
        for range in groups{
            let group=&intervals[range];
            // Old-old uniqueness is invariant under unchanged blocks.
            // Retain only new/changed tuples, checking internal
            // duplicates first. Full admission marks every block dirty.
            let mut seen=BTreeSet::<Vec<i64>>::new();
            let mut lo=i64::MAX;let mut hi=i64::MIN;
            for &(_,_,id,changed,_,_) in group{
                if !changed{continue;}
                let block=key_block(table,append,id)?;
                let columns=lanes.iter().map(|&i|block.column(i).expect("bound key lane")).collect::<Vec<_>>();
                for row in 0..block.row_count(){
                    let Some(tuple)=columns.iter().map(|c|c.get(row)).collect::<Option<Vec<_>>>()else{continue;};
                    if seen.contains(&tuple){return Err(error("UNIQUE or PRIMARY KEY constraint violation"));}
                    if seen.len()>=MAX_EXACT_KEYS||(seen.len()+1).saturating_mul(lanes.len())>MAX_EXACT_CELLS{
                        return Err(error("exact key verification limit"));
                    }
                    lo=lo.min(tuple[position]);hi=hi.max(tuple[position]);
                    seen.insert(tuple);
                }
            }
            if seen.is_empty(){continue;}
            let mut tuple=Vec::with_capacity(lanes.len());
            for &(a,b,id,changed,_,rows) in group{
                if changed||b<lo||a>hi{continue;}
                // On an admitted one-lane affine disk synopsis, range
                // and congruence describe the exact key set, without
                // reading the old page. Budget at most one probe per
                // old row; otherwise use the ordinary scan.
                if lanes.len()==1&&seen.len()<=rows{
                    if let Some(summary)=table.disk_blocks().and_then(|d|d.summary(id)){
                        let syn=summary[axis];
                        if let Some(step)=syn.stride.filter(|&s|s!=0&&!syn.has_null){
                            if seen.iter().any(|k|k[0]>=a&&k[0]<=b&&
                                (k[0] as i128-a as i128).rem_euclid(step as i128)==0){
                                return Err(error("UNIQUE or PRIMARY KEY constraint violation"));
                            }
                            continue;
                        }
                    }
                }
                let block=key_block(table,append,id)?;
                let columns=lanes.iter().map(|&i|block.column(i).expect("bound key lane")).collect::<Vec<_>>();
                // Invert the chosen affine coordinate and confirm
                // the complete tuple at its only possible row.
                let col=columns[position];
                if seen.len()<=block.row_count()&&col.validity_words().is_none(){
                    if let Some((base,step))=col.affine_parameters().filter(|&(_,s)|s!=0){
                        for key in &seen{
                            let delta=key[position] as i128-base as i128;
                            let step=step as i128;
                            if delta%step!=0{continue;}
                            let Ok(row)=usize::try_from(delta/step)else{continue;};
                            if row<block.row_count()&&columns.iter().zip(key).all(|(c,&v)|c.get(row)==Some(v)){
                                return Err(error("UNIQUE or PRIMARY KEY constraint violation"));
                            }
                        }
                        continue;
                    }
                }
                for row in 0..block.row_count(){
                    let Some(value)=col.get(row)else{continue;};
                    if value<lo||value>hi{continue;}
                    tuple.clear();
                    for c in &columns{
                        let Some(value)=c.get(row)else{break;};
                        tuple.push(value);
                    }
                    if tuple.len()==lanes.len()&&seen.contains(tuple.as_slice()){
                        return Err(error("UNIQUE or PRIMARY KEY constraint violation"));
                    }
                }
            }
        }
    }
    Ok(())
}
fn bind_insert_targets(entry:&Entry,columns:Option<&[String]>)->Result<Vec<usize>,DatabaseError>{
    let Some(columns)=columns else{return Ok((0..entry.names.len()).collect());};
    let mut seen=BTreeSet::new();
    columns.iter().map(|name|{
        let column=entry.names.iter().position(|c|c==name)
            .ok_or_else(||error(format!("unknown INSERT column {name}")))?;
        if !seen.insert(column){return Err(error("duplicate INSERT column"));}
        Ok(column)
    }).collect()
}
fn insert_input_from_value(value:Value)->Result<sql::InsertCell,DatabaseError>{
    use sql::Input;
    use wide::Integer;
    Ok(sql::InsertCell::Value(match value{
        Value::Null=>None,
        Value::Integer(n)=>Some(Input::Number(Integer::Signed(n))),
        Value::Count(n)|Value::Unsigned(n)=>Some(Input::Number(Integer::Unsigned(n))),
        Value::Boolean(v)=>Some(Input::Number(Integer::Signed(i128::from(u8::from(v))))),
        Value::Float(k)=>{
            let v=crate::numeric::double_from_key(k);
            if v.is_finite(){Some(Input::Real(format!("{v:e}")))}
            else{Some(Input::Text(v.to_string()))}
        }
        Value::Decimal(d)=>Some(Input::Real(d.to_string())),
        Value::Date(d)=>Some(Input::Text(crate::temporal::format_date(d))),
        Value::Time(t)=>Some(Input::Text(crate::temporal::format_time(t))),
        Value::Timestamp(t)=>Some(Input::Text(crate::temporal::format_timestamp(t))),
        Value::TimestampNs(t)=>Some(Input::Text(crate::temporal::format_precise_timestamp(LogicalType::TimestampNs,t))),
        Value::TimestampTz(t)=>Some(Input::Text(crate::temporal::format_timestamp_tz(t))),
        Value::TimeTz(t)=>Some(Input::Text(crate::temporal::format_time_tz(t))),
        Value::Uuid(v)=>Some(Input::Text(crate::uuid::format(v))),
        Value::Blob(v)=>Some(Input::Text(crate::blob::format(&v))),
        Value::Nested(schema,v)=>{
            use crate::nested::{NestedType as T,NestedValue as V};
            let ty=T::decode_schema(schema).map_err(|_|error("invalid nested INSERT schema"))?;
            if matches!(&ty,T::Json){
                let V::Json(text)=ty.decode_value(&v).map_err(|_|error("invalid JSON INSERT value"))? else{return Err(error("invalid JSON INSERT value"));};
                Some(Input::Text(text))
            }else if matches!(&ty,T::Enum(_)){
                let V::Enum(index)=ty.decode_value(&v).map_err(|_|error("invalid ENUM INSERT value"))? else{return Err(error("invalid ENUM INSERT value"));};
                Some(Input::Text(crate::nested::enum_label(&ty,index).map_err(|_|error("invalid ENUM label"))?.to_owned()))
            }else{Some(Input::Text(crate::blob::format(&v)))}
        }
        Value::Map(_,_,v)=>Some(Input::Text(crate::blob::format(&v))),
        Value::BitString(v)=>Some(Input::Text(crate::bitstring::format_encoded(&v).map_err(DatabaseError::Sql)?)),
        Value::BigIntList(v)=>Some(Input::Text(crate::list::format(&v))),
        Value::UBigIntList(v)=>Some(Input::Text(crate::list::unsigned_format(&v))),
        Value::TimestampMs(t)=>Some(Input::Text(crate::temporal::format_precise_timestamp(LogicalType::TimestampMs,t))),
        Value::TimestampS(t)=>Some(Input::Text(crate::temporal::format_precise_timestamp(LogicalType::TimestampS,t))),
        Value::Interval(v)=>Some(Input::Text(v.format())),
        Value::Text(s)=>Some(Input::Text(s.to_string())),
        Value::TextList(v)=>Some(Input::Text(crate::list::text_format(&v))),
        Value::BoolList(v)=>Some(Input::Text(crate::list::bool_format(&v))),
        Value::FloatList(v)=>Some(Input::Text(crate::list::float_format(&v))),
        Value::DecimalList(v)=>Some(Input::Text(crate::list::decimal_format(&v))),
    }))
}
pub struct Database{catalog:BTreeMap<String,Entry>,type_aliases:BTreeMap<String,LogicalType>,schemas:BTreeSet<String>,limits:Limits,transaction:Option<(BTreeMap<String,Entry>,BTreeMap<String,LogicalType>,i64,BTreeSet<String>)>,random_state:RandomState,main_scope_active:bool}
fn cache_limit()->CacheLimit{CacheLimit{entries:8,bitmap_bytes:4096}}
impl Default for Database{fn default()->Self{Self::new(Limits::default())}}
impl Database{
    pub fn new(limits:Limits)->Self{Self{catalog:BTreeMap::new(),type_aliases:BTreeMap::new(),schemas:BTreeSet::new(),limits,transaction:None,random_state:RandomState::default(),main_scope_active:false}}
    pub fn in_transaction(&self)->bool{self.transaction.is_some()}
    pub fn column_types(&self,name:&str)->Option<&[LogicalType]>{self.catalog.get(name).map(|e|e.types.as_slice())}
    // Index descriptors are part of the owning table's immutable
    // catalog entry. Their local name follows schema-local ownership.
    fn index_owner(&self,index:&str)->Option<&str>{
        let (schema,name)=sql::object_parts(index)?;
        self.catalog.iter().find_map(|(table,entry)|{
            let (owner_schema,_)=sql::object_parts(table)?;
            (owner_schema==schema&&entry.keys.iter().any(|k|k.index_name.as_deref()==Some(name)))
                .then_some(table.as_str())
        })
    }
    pub fn index_exists(&self,index:&str)->bool{self.index_owner(index).is_some()}
    pub fn index_names(&self)->Vec<String>{
        self.catalog.iter().flat_map(|(table,entry)|{
            let schema=sql::object_parts(table).map_or("main",|(schema,_)|schema);
            entry.keys.iter().filter_map(move |key|key.index_name.as_ref().map(|name|sql::object_key(schema,name)))
        }).collect()
    }
    fn create_index(&mut self,index:String,table:String,columns:Vec<sql::Scalar>,unique:bool)->Result<ResultSet,DatabaseError>{
        self.require_object_schema(&index)?;
        if self.index_exists(&index){return Err(error("index already exists"));}
        let (schema,name)=sql::object_parts(&index).ok_or_else(||error("invalid index name"))?;
        if sql::object_parts(&table).map(|p|p.0)!=Some(schema){return Err(error("index schema mismatch"));}
        let entry=self.catalog.get_mut(&table).ok_or_else(||error("unknown index table"))?;
        let direct=columns.iter().map(|expression|match expression{
            sql::Scalar::Column(column) if column.qualifier.is_none()=>Some(column.column.clone()),
            _=>None,
        }).collect::<Option<Vec<_>>>();
        let mut key=if let Some(columns)=direct{
            bind_key(sql::KeySpec{columns,primary:false,deferred:false},&entry.names)?
        }else{
            let (columns,expressions)=expression_index::normalize(&columns,&entry.names)?;
            KeyConstraint{columns,primary:false,deferred:false,index_name:None,unique,expressions:Some(expressions)}
        };
        key.index_name=Some(name.to_owned());key.unique=unique;
        if unique&&key.columns.iter().any(|&i|entry.types[i]==LogicalType::Interval){
            return Err(error("INTERVAL key normalization not yet supported"));
        }
        let mut keys=entry.keys.clone();keys.push(key);
        validate_key_schema(&keys,entry.types.len(),&entry.not_null)?;
        validate_keys(&entry.table,&[],&entry.types,&keys[keys.len()-1..],None)?;
        entry.keys=keys;Ok(ResultSet::Affected(0))
    }
    fn drop_index(&mut self,index:&str)->Result<ResultSet,DatabaseError>{
        let owner=self.index_owner(index).ok_or_else(||error("unknown index"))?.to_owned();
        let (_,name)=sql::object_parts(index).ok_or_else(||error("invalid index name"))?;
        let entry=self.catalog.get_mut(&owner).expect("bound index owner");
        entry.keys.retain(|key|key.index_name.as_deref()!=Some(name));
        Ok(ResultSet::Affected(0))
    }
    pub fn schema_exists(&self,name:&str)->bool{name=="main"||self.schemas.contains(name)}
    pub fn schema_names(&self)->impl Iterator<Item=&str>{std::iter::once("main").chain(self.schemas.iter().map(String::as_str))}
    pub fn schema_column_types(&self,schema:&str,name:&str)->Option<&[LogicalType]>{
        self.column_types(&sql::object_key(schema,name))
    }
    fn require_object_schema(&self,key:&str)->Result<(),DatabaseError>{
        let (schema,_)=sql::object_parts(key).ok_or_else(||error("invalid persistent object name"))?;
        if !self.schema_exists(schema){return Err(error(format!("unknown schema {schema}")));}
        Ok(())
    }
    fn create_schema(&mut self,name:String)->Result<ResultSet,DatabaseError>{
        if self.schema_exists(&name){return Err(error("schema already exists"));}
        if !sql::schema_name_valid(&name)||self.schemas.len()>=1024{return Err(error("invalid schema name or schema limit"));}
        self.schemas.insert(name);Ok(ResultSet::Affected(0))
    }
    fn drop_schema(&mut self,name:&str,cascade:bool)->Result<ResultSet,DatabaseError>{
        if name=="main"{return Err(error("cannot drop default schema"));}
        if !self.schemas.contains(name){return Err(error("unknown schema"));}
        let belongs=|key:&str|sql::object_parts(key).is_some_and(|(schema,_)|schema==name);
        let occupied=self.catalog.keys().any(|key|belongs(key))||self.type_aliases.keys().any(|key|belongs(key));
        if occupied&&!cascade{return Err(error("schema is not empty"));}
        // Preflight external dependencies before changing the registry.
        if self.catalog.iter().any(|(key,e)|!belongs(key)&&e.foreign.iter().any(|f|belongs(&f.parent))){
            return Err(error("schema has external foreign key dependencies"));
        }
        let removed_types=self.type_aliases.iter().filter(|(key,_)|belongs(key))
            .map(|(_,ty)|crate::nested::catalog_schema(*ty).map_err(|_|error("invalid named type")))
            .collect::<Result<Vec<_>,_>>()?;
        if self.catalog.iter().filter(|(key,_)|!belongs(key)).flat_map(|(_,e)|e.types.iter().copied())
            .chain(self.type_aliases.iter().filter(|(key,_)|!belongs(key)).map(|(_,ty)|*ty))
            .any(|ty|crate::nested::catalog_schema(ty).is_ok_and(|s|removed_types.iter().any(|r|crate::nested::schema_contains(&s,r)))){
            return Err(error("schema has external structural type dependencies"));
        }
        self.catalog.retain(|key,_|!belongs(key));
        self.type_aliases.retain(|key,_|!belongs(key));
        self.schemas.remove(name);Ok(ResultSet::Affected(0))
    }

    // A snapshot of catalog metadata, disk directories and shared
    // immutable column buffers. Predicate caches are not copied.
    fn begin(&mut self)->Result<(),DatabaseError>{
        if self.in_transaction(){return Err(error("transaction already active"));}
        let timestamp=wall_clock_micros().map_err(DatabaseError::Sql)?;
        let mut backup=BTreeMap::new();
        for (name,entry) in &self.catalog {
            backup.insert(name.clone(),Entry{
                names:entry.names.clone(),types:entry.types.clone(),rows:entry.rows,dictionary:entry.dictionary.clone(),
                defaults:entry.defaults.clone(),not_null:entry.not_null.clone(),checks:entry.checks.clone(),keys:entry.keys.clone(),foreign:entry.foreign.clone(),
                table:entry.table.query_view(cache_limit())?,
            });
        }
        self.transaction=Some((backup,self.type_aliases.clone(),timestamp,self.schemas.clone()));
        Ok(())
    }
    fn validate_commit(&self)->Result<(),DatabaseError>{
        if !self.in_transaction(){return Err(error("no active transaction"));}
        for entry in self.catalog.values(){validate_deferred_keys(entry)?;}
        Ok(())
    }
    fn commit(&mut self)->Result<(),DatabaseError>{
        self.validate_commit()?;
        self.transaction.take().ok_or_else(||error("no active transaction"))?;
        Ok(())
    }
    fn rollback(&mut self)->Result<(),DatabaseError>{
        let (catalog,aliases,_,schemas)=self.transaction.take().ok_or_else(||error("no active transaction"))?;
        self.catalog=catalog;self.type_aliases=aliases;self.schemas=schemas;
        Ok(())
    }
    pub fn execute(&mut self,statement:&str)->Result<ResultSet,DatabaseError>{
        let stmt=sql::parse_with_types(statement,&self.type_aliases).map_err(DatabaseError::Sql)?;
        self.execute_statement(stmt)
    }
    // Materialize the source against the current statement snapshot
    // before acquiring a mutable destination. The same lowered VALUES
    // mutation is used for in-memory execution and durable replay.
    fn prepare_insert_select(&mut self,name:String,columns:Option<Vec<String>>,by_name:bool,source:Select,conflict:sql::ConflictAction)
        ->Result<Statement,DatabaseError>
    {
        let entry=self.catalog.get(&name).ok_or_else(||error("unknown table"))?;
        if !by_name{bind_insert_targets(entry,columns.as_deref())?;}
        conflict::targets(entry,&conflict)?;
        let ResultSet::Rows{columns:headings,rows}=self.select(source)?else{
            return Err(error("INSERT SELECT requires rows"));
        };
        let columns=if by_name{Some(headings.clone())}else{columns};
        let entry=&self.catalog[&name];
        let targets=bind_insert_targets(entry,columns.as_deref())?;
        if headings.len()!=targets.len()||rows.iter().any(|r|r.len()!=targets.len()){
            return Err(error("INSERT SELECT column count mismatch"));
        }
        if rows.is_empty()&&conflict.updates(){
            conflict::validate_assignments(entry,&name,&conflict)?;
        }
        let count=entry.rows.checked_add(rows.len()).ok_or_else(||error("row count overflow"))?;
        if !conflict.handles_conflict()&&count>self.limits.max_table_rows{return Err(error("table row limit"));}
        let rows=rows.into_iter().map(|r|r.into_iter().map(insert_input_from_value)
            .collect::<Result<Vec<_>,_>>()).collect::<Result<Vec<_>,_>>()?;
        Ok(Statement::Insert(name,columns,rows,conflict))
    }
    // Derive types from bound source columns/expressions, not sampled
    // values. Empty and all-NULL sources retain their logical domains.
    fn ctas_types(&self,s:&Select)->Result<Vec<LogicalType>,DatabaseError>{
        if set_ops::has_named(s){return self.named_set_types(s);}
        if s.set_ops.is_empty(){return self.ctas_core_types(s);}
        Ok(self.positional_set_domains(s)?.0)
    }
    fn ctas_core_types(&self,s:&Select)->Result<Vec<LogicalType>,DatabaseError>{
        let mut entries=Vec::new();let mut aliases=BTreeSet::new();
        for r in &s.relations{
            if !aliases.insert(&r.alias){return Err(error("duplicate relation alias"));}
            entries.push(self.catalog.get(&r.table).ok_or_else(||error(format!("unknown table {}",r.table)))?);
        }
        let visible=if s.joins.first().is_some_and(|j|j.existence()){1}else{entries.len()};
        let bind=|n:&Name|->Result<ColumnRef,DatabaseError>{
            if n.qualifier.is_none()&&s.using_columns.contains(&n.column){
                let relation=usize::from(s.joins.first()==Some(&sql::JoinType::Right));
                let column=entries[relation].names.iter().position(|c|c==&n.column).ok_or_else(||error("missing merged USING column"))?;
                return Ok(ColumnRef{relation,column});
            }
            let mut found=None;
            for (i,e) in entries.iter().take(visible).enumerate(){
                if n.qualifier.as_ref().is_some_and(|q|q!=&s.relations[i].alias){continue;}
                if let Some(column)=e.names.iter().position(|c|c==&n.column){
                    if found.is_some(){return Err(error("ambiguous CTAS source column"));}
                    found=Some(ColumnRef{relation:i,column});
                }
            }
            found.ok_or_else(||error(format!("unknown column {}",n.column)))
        };
        let ty=|n:&Name|->Result<LogicalType,DatabaseError>{
            let c=bind(n)?;Ok(entries[c.relation].types[c.column])
        };
        let joined_types=entries.iter().take(visible).flat_map(|e|e.types.iter().copied()).collect::<Vec<_>>();
        let joined_bind=|n:&Name|->Result<ColumnRef,DatabaseError>{
            let c=bind(n)?;
            let base=entries.iter().take(c.relation).map(|e|e.types.len()).sum::<usize>();
            Ok(ColumnRef{relation:0,column:base+c.column})
        };
        let joined_expression=|e:&sql::Scalar|typed_arithmetic::JoinExpression::bind(e,&joined_types,&joined_bind).map(|b|b.ty());
        let mut types=Vec::new();
        for item in &s.items{
            let t=match item{
                Item::Star=>{
                    for e in entries.iter().take(visible){types.extend(e.types.iter().copied());}
                    continue;
                }
                Item::Column(n)=>ty(n)?,
                Item::Regex(_)|Item::Pattern(_)=>LogicalType::Boolean,
                Item::TextTransform(spec)=>match &spec.op{
                    sql::TextOp::Extract(_)|sql::TextOp::Replace(_)=>LogicalType::Varchar,
                    _=>return Err(error("CTAS LIST columns are not supported")),
                },
                Item::Aggregate(Agg::Avg,Some(n))=>typed_arithmetic::aggregate_type(Agg::Avg,ty(n)?)?,
                Item::Aggregate(Agg::Avg,None)=>return Err(error("AVG requires an argument")),
                Item::AggregateExpression(Agg::Avg,e) if entries.len()==1=>
                    typed_arithmetic::aggregate_expression_type(Agg::Avg,e,&entries[0].types,&bind)?,
                // The factorized executor validates expression types
                // and range certificates before producing CTAS rows.
                Item::AggregateExpression(Agg::Avg,_) if (2..=16).contains(&entries.len())=>LogicalType::Double,
                Item::Aggregate(Agg::Count,_)|Item::AggregateExpression(Agg::Count,_)=>LogicalType::BigInt,
                Item::Aggregate(Agg::Sum,Some(n)) if ty(n)?.is_float()=>LogicalType::Double,
                Item::Aggregate(Agg::Sum,Some(n)) if ty(n)?.is_decimal()=>{
                    let LogicalType::Decimal(d)=ty(n)? else{unreachable!()};
                    LogicalType::Decimal(crate::numeric::DecimalType::new(38,d.scale()).expect("valid scale"))
                },
                Item::AggregateExpression(a,e) if (2..=16).contains(&entries.len())&&joined_expression(e).is_ok()=>
                    typed_arithmetic::aggregate_type(*a,joined_expression(e)?)?,
                Item::AggregateExpression(a,e) if entries.len()==1&&
                    typed_arithmetic::expression_typed(e,&entries[0].types)=>
                    typed_arithmetic::aggregate_type(*a,typed_arithmetic::output_type(e,&entries[0].types,&bind)?)?,
                Item::Aggregate(Agg::Sum,_)|Item::AggregateExpression(Agg::Sum,_)=>LogicalType::HugeInt,
                Item::Aggregate(_,Some(n))=>ty(n)?,
                Item::Expression(sql::Scalar::ListCall(crate::list::Function::Statistical(stat),args))=>{
                    if args.len()!=stat.arity(){return Err(error("invalid statistical arity"));}
                    for arg in args{
                        let sql::Scalar::Column(n)=arg else{return Err(error("statistics requires named columns"));};
                        if !statistical_aggregate::measure(ty(n)?){return Err(error("statistics requires signed integer columns"));}
                    }
                    if *stat==crate::statistics::Statistic::Count{LogicalType::BigInt}else{LogicalType::Double}
                }
                Item::Expression(sql::Scalar::BinaryCall(crate::blob::Function::Window(spec),args))=>{
                    let inputs=args.iter().take(spec.kind.payload_count()).map(|e|{
                        let sql::Scalar::Column(n)=e else{return Err(error("window value must be a named column"));};
                        ty(n)
                    }).collect::<Result<Vec<_>,_>>()?;
                    window::result_type(spec.kind,&inputs)?
                }
                Item::Expression(e) if (2..=16).contains(&entries.len())=>joined_expression(e)?,
                Item::Expression(e) if entries.len()==1&&
                    typed_arithmetic::expression_typed(e,&entries[0].types)=>
                    typed_arithmetic::output_type(e,&entries[0].types,&bind)?,
                Item::Expression(e)|Item::AggregateExpression(_,e) if entries.len()==1=>
                    scalar::bind_scalar(e,&entries[0].types,&bind)?.1,
                _=>return Err(error("CTAS source output type is not supported")),
            };
            types.push(t);
        }
        if types.is_empty()||wide::width(&types)>256{return Err(error("CTAS physical schema width limit"));}
        Ok(types)
    }
    fn prepare_ctas(&mut self,name:String,source:Select)->Result<(Statement,Statement),DatabaseError>{
        self.require_object_schema(&name)?;
        if self.catalog.contains_key(&name){return Err(error("table already exists"));}
        if self.catalog.len()>=self.limits.max_tables{return Err(error("catalog limit"));}
        let (types,result)=self.select_typed(source)?;
        let ResultSet::Rows{columns,rows}=result else{return Err(error("CTAS requires rows"));};
        if columns.len()!=types.len()||rows.iter().any(|r|r.len()!=types.len()){
            return Err(error("CTAS source schema mismatch"));
        }
        // Apply the same identifier contract as the persistent catalog.
        let mut seen=BTreeSet::new();
        for c in &columns{
            if !sql::catalog_identifier(c){
                return Err(error("CTAS output requires a supported identifier; use AS alias"));
            }
            if !seen.insert(c){return Err(error("duplicate CTAS output column; use AS alias"));}
        }
        if rows.len()>self.limits.max_table_rows{return Err(error("table row limit"));}
        let rows=rows.into_iter().map(|r|r.into_iter().map(insert_input_from_value)
            .collect::<Result<Vec<_>,_>>()).collect::<Result<Vec<_>,_>>()?;
        Ok((Statement::Create(name.clone(),columns.into_iter().zip(types).map(|(n,t)|(n,t,None,false)).collect(),Vec::new(),Vec::new(),Vec::new()),
            Statement::Insert(name,None,rows,sql::ConflictAction::Error)))
    }
    // Stage both schema and native compressed blocks in a private
    // catalog. Publish only after all conversions and blocks succeed.
    fn install_ctas(&mut self,create:Statement,insert:Statement)->Result<ResultSet,DatabaseError>{
        let Statement::Create(name,_,_,_,_) =&create else{return Err(error("invalid CTAS schema"));};
        let name=name.clone();
        if self.catalog.contains_key(&name)||self.catalog.len()>=self.limits.max_tables{
            return Err(error("CTAS destination unavailable"));
        }
        let mut staged=Database::new(self.limits);
        staged.schemas=self.schemas.clone();
        staged.execute_statement(create)?;
        let result=staged.execute_statement(insert)?;
        let entry=staged.catalog.remove(&name).ok_or_else(||error("invalid CTAS staging"))?;
        self.catalog.insert(name,entry);
        Ok(result)
    }
    // A type change is a checked transport of logical values, not a
    // reinterpretation of storage tags. Reuse the existing narrow cast
    // kernel (range certificate / offset view), and decode wide pairs
    // jointly whenever the physical coordinate system changes.
    fn alter_column_type(entry:&mut Entry,name:&str,target:LogicalType)->Result<ResultSet,DatabaseError>{
        let index=entry.names.iter().position(|c|c==name).ok_or_else(||error("unknown column"))?;
        let source=entry.types[index];
        if source==target{return Ok(ResultSet::Affected(0));}
        if source.is_sequence()||target.is_sequence(){return Err(error("ALTER TYPE involving LIST not yet supported"));}
        if matches!(source,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_))||matches!(target,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)){return Err(error("ALTER TYPE involving BLOB or BITSTRING not yet supported"));}
        if source==LogicalType::Uuid||target==LogicalType::Uuid{return Err(error("ALTER TYPE involving UUID not yet supported"));}
        if source.is_temporal()||target.is_temporal(){return Err(error("ALTER TYPE involving temporal types not yet supported"));}
        if source.is_float()||target.is_float()||source.is_decimal()||target.is_decimal(){return Err(error("ALTER TYPE involving FLOAT, DOUBLE or DECIMAL not yet supported"));}
        if entry.keys.iter().any(|k|k.columns.contains(&index)){return Err(error("ALTER TYPE of key column not supported"));}
        if check_references(&entry.checks,name)?{return Err(error("ALTER TYPE of CHECK-dependent column not supported"));}
        if source==LogicalType::Varchar{return Err(error("ALTER TYPE from VARCHAR requires text cast support"));}
        let start=wide::start(&entry.types,index);
        let old_width=if source.is_wide(){2}else{1};
        let new_width=if target.is_wide(){2}else{1};
        let mut types=entry.types.clone();types[index]=target;
        let width=wide::width(&types);
        if width>256{return Err(error("physical schema width limit"));}
        if entry.rows.checked_mul(width).map_or(true,|n|n>16*1024*1024){
            return Err(error("ALTER TABLE rewrite cell limit"));
        }
        let mut dictionary=entry.dictionary.clone();
        // Recode a declared constant default by the same logical
        // domain rules as existing rows before touching the catalog.
        let old_default=&entry.defaults[start..start+old_width];
        let value=if let Some(h)=old_default[0]{
            let value=if source.is_wide(){
                wide::combine(source,h,old_default[1].ok_or(QueryError::InvalidBindings)?)
                    .ok_or(QueryError::InvalidBindings)?
            }else{wide::Integer::Signed(source.decode(h))};
            if target==LogicalType::Varchar{
                let text=if source==LogicalType::Boolean{
                    if h==0{"false".to_owned()}else{"true".to_owned()}
                }else{value.to_string()};
                Some(sql::Input::Text(text))
            }else{Some(sql::Input::Number(value))}
        }else{None};
        let replacement=dictionary.encode(target,value).map_err(DatabaseError::Sql)?;
        let mut defaults=entry.defaults.clone();
        defaults.splice(start..start+old_width,replacement);
        let mut blocks=Vec::with_capacity(entry.table.block_count());
        for i in 0..entry.table.block_count(){
            let block=entry.table.block_at(i)?;
            let n=block.row_count();
            let high=block.column(start).ok_or(QueryError::InvalidBindings)?;
            let low=if source.is_wide(){Some(block.column(start+1).ok_or(QueryError::InvalidBindings)?)}else{None};
            let converted=if high.range().is_none(){
                (0..new_width).map(|_|Column::constant(None,n)).collect::<Vec<_>>()
            }else if !source.is_wide()&&!target.is_wide()&&target!=LogicalType::Varchar{
                vec![target.cast_from(high,source,false).map_err(QueryError::from)?]
            }else if source==LogicalType::UBigInt&&target.is_wide()&&high.validity_words().is_none(){
                // In the non-null u64 domain the low lane is ALREADY
                // the biased wide low coordinate. Only the high lane
                // is new; preserve the immutable original codec.
                let upper=if target==LogicalType::HugeInt{0}else{i64::MIN};
                vec![Column::constant(Some(upper),n),high.clone()]
            }else{
                let mut lanes:Vec<Vec<Option<i64>>>=(0..new_width).map(|_|Vec::with_capacity(n)).collect();
                // For VARCHAR output, equal source physical tuples have
                // identical exact renderings. Compute once per distinct
                // tuple in this bounded block, keeping NULL independent.
                let mut text_ids=BTreeMap::<(i64,Option<i64>),i64>::new();
                for row in 0..n{
                    let Some(h)=high.get(row)else{
                        for lane in &mut lanes{lane.push(None);}
                        continue;
                    };
                    let l=low.map(|c|c.get(row).ok_or(QueryError::InvalidBindings)).transpose()?;
                    let value=if let Some(l)=l{
                        wide::combine(source,h,l).ok_or(QueryError::InvalidBindings)?
                    }else{wide::Integer::Signed(source.decode(h))};
                    if target==LogicalType::Varchar{
                        let key=(h,l);
                        let id=if let Some(id)=text_ids.get(&key){*id}else{
                            let text=if source==LogicalType::Boolean{
                                if h==0{"false".to_owned()}else{"true".to_owned()}
                            }else{value.to_string()};
                            let id=dictionary.intern(&text).map_err(DatabaseError::Sql)?;
                            text_ids.insert(key,id);id
                        };
                        lanes[0].push(Some(id));
                    }else{
                        let encoded=wide::encode_value(target,Some(value))
                            .ok_or(QueryError::Overflow)?;
                        for (lane,v) in lanes.iter_mut().zip(encoded){lane.push(v);}
                    }
                }
                lanes.into_iter().map(crate::representation::choose).collect()
            };
            let mut columns=Vec::with_capacity(width);
            for j in 0..start{columns.push(block.column(j).expect("bound column").clone());}
            columns.extend(converted);
            for j in start+old_width..block.column_count(){
                columns.push(block.column(j).expect("bound column").clone());
            }
            if !wide::validate_pairs(&types,&columns){return Err(QueryError::InvalidBindings.into());}
            blocks.push(PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?);
        }
        let table=Table::new(width,blocks)?;
        if table.logical_rows()!=entry.rows{return Err(error("ALTER TYPE row count mismatch"));}
        // Old disk directories carry the former type tags. Do not retain
        // their page references even when every retained codec is equal.
        validate_not_null_table(&table,&types,&entry.not_null,false)?;
        entry.table=table;entry.types=types;entry.dictionary=dictionary;entry.defaults=defaults;
        Ok(ResultSet::Affected(0))
    }

    // Width-changing schema edits stage complete block wrappers and
    // retain immutable compressed column buffers wherever possible.
    // Old on-disk pages have the old schema width, so they cannot be
    // referenced directly by the new catalog manifest.
    fn alter_table(&mut self,name:&str,action:sql::AlterAction)->Result<ResultSet,DatabaseError>{
        use sql::AlterAction;
        let action=match action{
            AlterAction::RenameTable(to)=>{
                self.require_object_schema(&to)?;
                if !self.catalog.contains_key(name){return Err(error("unknown table"));}
                if self.catalog.contains_key(&to){return Err(error("table already exists"));}
                let entry=self.catalog.get(name).expect("validated table");
                let (schema,_)=sql::object_parts(&to).ok_or_else(||error("invalid table name"))?;
                for index in entry.keys.iter().filter_map(|key|key.index_name.as_ref()){
                    if self.index_owner(&sql::object_key(schema,index)).is_some_and(|owner|owner!=name){
                        return Err(error("index name conflict in target schema"));
                    }
                }
                let entry=self.catalog.remove(name).expect("validated table");
                self.catalog.insert(to,entry);
                return Ok(ResultSet::Affected(0));
            }
            other=>other,
        };
        let entry=self.catalog.get_mut(name).ok_or_else(||error("unknown table"))?;
        let mut dictionary=entry.dictionary.clone();
        let mut not_null=entry.not_null.clone();let mut keys=entry.keys.clone();
        let (names,types,drop_lanes,add_defaults)=match action{
            AlterAction::RenameColumn(from,to)=>{
                let column=entry.names.iter().position(|c|c==&from)
                    .ok_or_else(||error("unknown column"))?;
                if entry.names.contains(&to){return Err(error("duplicate column"));}
                if check_references(&entry.checks,&from)?{return Err(error("rename of CHECK-dependent column not supported"));}
                // Metadata only: keep disk pages and native column data.
                entry.names[column]=to;
                return Ok(ResultSet::Affected(0));
            }
            AlterAction::AddKey(spec)=>{
                let key=bind_key(spec,&entry.names)?;
                if key.columns.iter().any(|&i|entry.types[i]==LogicalType::Interval){return Err(error("INTERVAL key normalization not yet supported"));}
                if key.primary{for &i in &key.columns{not_null[i]=true;}}
                keys.push(key);
                validate_key_schema(&keys,entry.types.len(),&not_null)?;
                if keys.last().expect("new key").primary{
                    validate_not_null_table(&entry.table,&entry.types,&not_null,true)?;
                }
                validate_keys(&entry.table,&[],&entry.types,&keys[keys.len()-1..],None)?;
                entry.keys=keys;entry.not_null=not_null;
                return Ok(ResultSet::Affected(0));
            }
            AlterAction::SetNotNull(column,required)=>{
                let index=entry.names.iter().position(|c|c==&column).ok_or_else(||error("unknown column"))?;
                if !required&&entry.keys.iter().any(|k|k.primary&&k.columns.contains(&index)){
                    return Err(error("cannot drop PRIMARY KEY nullability"));
                }
                if required&&!entry.not_null[index]{
                    let mut check=vec![false;entry.types.len()];check[index]=true;
                    validate_not_null_table(&entry.table,&entry.types,&check,true)?;
                }
                entry.not_null[index]=required;
                return Ok(ResultSet::Affected(0));
            }
            AlterAction::SetDefault(column,value)=>{
                let index=entry.names.iter().position(|c|c==&column).ok_or_else(||error("unknown column"))?;
                let start=wide::start(&entry.types,index);
                let lanes=dictionary.encode(entry.types[index],value).map_err(DatabaseError::Sql)?;
                entry.defaults[start..start+lanes.len()].copy_from_slice(&lanes);
                entry.dictionary=dictionary;
                return Ok(ResultSet::Affected(0));
            }
            AlterAction::Add(column,ty,value)=>{
                if entry.names.contains(&column){return Err(error("duplicate column"));}
                let mut names=entry.names.clone();let mut types=entry.types.clone();
                names.push(column);types.push(ty);not_null.push(false);
                if wide::width(&types)>256{return Err(error("physical schema width limit"));}
                let default=dictionary.encode(ty,value).map_err(DatabaseError::Sql)?;
                (names,types,None,default)
            }
            AlterAction::Drop(column)=>{
                let index=entry.names.iter().position(|c|c==&column)
                    .ok_or_else(||error("unknown column"))?;
                if entry.names.len()==1{return Err(error("cannot drop last column"));}
                if keys.iter().any(|k|k.columns.contains(&index)){return Err(error("cannot drop key column"));}
                for key in &mut keys{for i in &mut key.columns{if *i>index{*i-=1;}}}
                if check_references(&entry.checks,&column)?{return Err(error("drop of CHECK-dependent column not supported"));}
                let start=wide::start(&entry.types,index);
                let lanes=if entry.types[index].is_wide(){2}else{1};
                let mut names=entry.names.clone();let mut types=entry.types.clone();
                names.remove(index);types.remove(index);not_null.remove(index);
                (names,types,Some(start..start+lanes),Vec::new())
            }
            AlterAction::Type(column,target)=>return Self::alter_column_type(entry,&column,target),
            AlterAction::RenameTable(_)=>unreachable!("handled table rename"),
        };
        let width=wide::width(&types);
        // Bound the resident rewrite by the existing snapshot cell
        // scale. This is a conservative logical admission limit, not
        // a byte-accurate global memory budget.
        const MAX_ALTER_CELLS:usize=16*1024*1024;
        if entry.rows.checked_mul(width).map_or(true,|n|n>MAX_ALTER_CELLS){
            return Err(error("ALTER TABLE rewrite cell limit"));
        }
        let mut blocks=Vec::with_capacity(entry.table.block_count());
        for i in 0..entry.table.block_count(){
            let block=entry.table.block_at(i)?;
            let n=block.row_count();
            let mut columns=Vec::with_capacity(width);
            for j in 0..block.column_count(){
                if drop_lanes.as_ref().is_some_and(|r|r.contains(&j)){continue;}
                columns.push(block.column(j).expect("bound column").clone());
            }
            for &value in &add_defaults{columns.push(Column::constant(value,n));}
            blocks.push(PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?);
        }
        let table=Table::new(width,blocks)?;
        if table.logical_rows()!=entry.rows{return Err(error("ALTER TABLE row count mismatch"));}
        // No surviving text column can reference the old dictionary
        // once the final VARCHAR has been dropped.
        let mut defaults=entry.defaults.clone();
        if let Some(range)=drop_lanes{defaults.drain(range);}
        defaults.extend(add_defaults);
        if !types.iter().any(|t|matches!(t,LogicalType::Varchar|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_))){dictionary=Dictionary::default();}
        entry.names=names;entry.types=types;entry.table=table;entry.defaults=defaults;entry.dictionary=dictionary;entry.not_null=not_null;entry.keys=keys;
        Ok(ResultSet::Affected(0))
    }
    // Resolve catalog guards against the current transaction's catalog.
    // A skipped DDL statement never reaches mutation or CTAS materialization.
    fn resolve_conditional_ddl(&self,statement:Statement)->Result<Option<Statement>,DatabaseError>{
        match statement{
            Statement::ConditionalDdl(inner)=>{
                let skip=match inner.as_ref(){
                    Statement::Create(name,..)|Statement::CreateAs(name,_)=>self.catalog.contains_key(name),
                    Statement::Drop(name)=>!self.catalog.contains_key(name),
                    Statement::DropType(name)=>!self.type_aliases.contains_key(name),
                    Statement::CreateSchema(name)=>self.schema_exists(name),
                    Statement::CreateIndex(name,..)=>self.index_exists(name),
                    Statement::DropIndex(name)=>!self.index_exists(name),
                    Statement::DropSchema(name,_)=>!self.schema_exists(name),
                    _=>return Err(error("invalid conditional DDL")),
                };
                Ok(if skip{None}else{Some(*inner)})
            }
            other=>Ok(Some(other)),
        }
    }
    fn execute_statement(&mut self,statement:Statement)->Result<ResultSet,DatabaseError>{
        let Some(statement)=self.resolve_conditional_ddl(statement)? else{return Ok(ResultSet::Affected(0));};
        match statement{
            Statement::Returning(stmt,items)=>self.execute_with_returning(*stmt,Some(items)),
            stmt=>self.execute_with_returning(stmt,None),
        }
    }
    fn execute_with_returning(&mut self,statement:Statement,returning:Option<Vec<sql::ReturnItem>>)->Result<ResultSet,DatabaseError>{
        // Only FK-sensitive mutations need a statement-local savepoint.
        // Clone metadata and shared immutable codecs, not row payloads.
        // WAL admission/replay uses this very same entry point.
        let impact=foreign::impact(&self.catalog,&statement)?;
        if let Some((name,append_only,outgoing,incoming))=impact{
            let entry=self.catalog.get(&name).ok_or_else(||error("unknown table"))?;
            let old_blocks=entry.table.block_count();
            let backup=Entry{
                names:entry.names.clone(),types:entry.types.clone(),rows:entry.rows,
                dictionary:entry.dictionary.clone(),defaults:entry.defaults.clone(),
                not_null:entry.not_null.clone(),checks:entry.checks.clone(),keys:entry.keys.clone(),
                foreign:entry.foreign.clone(),table:entry.table.query_view(cache_limit())?,
            };
            let result=self.execute_statement_inner(statement,returning).and_then(|result|{
                if matches!(&result,ResultSet::Affected(0))||matches!(&result,ResultSet::Rows{rows,..} if rows.is_empty()){return Ok(result);}
                foreign::validate_impact(&self.catalog,&name,
                    if append_only{old_blocks}else{0},&outgoing,&incoming)?;
                Ok(result)
            });
            if result.is_err(){self.catalog.insert(name,backup);}
            return result;
        }
        self.execute_statement_inner(statement,returning)
    }
    fn execute_statement_inner(&mut self,statement:Statement,returning:Option<Vec<sql::ReturnItem>>)->Result<ResultSet,DatabaseError>{
        self.execute_statement_inner_traced(statement,returning,None)
    }
    fn execute_statement_inner_traced(&mut self,statement:Statement,returning:Option<Vec<sql::ReturnItem>>,
        insert_trace:Option<&mut mutation::MutationTrace>)->Result<ResultSet,DatabaseError>{
        let defer=self.in_transaction();
        match statement {
            Statement::Returning(..)=>Err(error("nested RETURNING")),
            Statement::ConditionalDdl(..)=>Err(error("unresolved conditional DDL")),
            Statement::Begin=>{self.begin()?;Ok(ResultSet::Affected(0))}
            Statement::Commit=>{self.commit()?;Ok(ResultSet::Affected(0))}
            Statement::Rollback=>{self.rollback()?;Ok(ResultSet::Affected(0))}
            Statement::CreateSchema(name)=>self.create_schema(name),
            Statement::CreateIndex(index,table,columns,unique)=>self.create_index(index,table,columns,unique),
            Statement::DropIndex(name)=>self.drop_index(&name),
            Statement::DropSchema(name,cascade)=>self.drop_schema(&name,cascade),
            Statement::CreateType(name,ty)=>{
                self.require_object_schema(&name)?;
                if !valid_type_alias_name(&name){return Err(error("reserved or invalid type name"));}
                if self.type_aliases.contains_key(&name){return Err(error("type already exists"));}
                if self.type_aliases.len()>=1024{return Err(error("type catalog limit"));}
                let schema=crate::nested::catalog_schema(ty).map_err(|_|error("unsupported named type schema"))?;
                let bytes=schema.encode_schema().map_err(|_|error("invalid named type schema"))?;
                if bytes.len()>crate::nested::MAX_CATALOG_SCHEMA_BYTES{return Err(error("named type schema limit"));}
                self.type_aliases.insert(name,ty);
                Ok(ResultSet::Affected(0))
            }
            Statement::DropType(name)=>{
                let ty=*self.type_aliases.get(&name).ok_or_else(||error("unknown type"))?;
                let schema=crate::nested::catalog_schema(ty).map_err(|_|error("invalid named type"))?;
                // Structural dependency protection: the catalog interns
                // descriptors, not nominal identities. This deliberately
                // rejects even an independently declared identical shape.
                let used=self.catalog.values().flat_map(|e|e.types.iter().copied())
                    .chain(self.type_aliases.iter().filter(|(n,_)|*n!=&name).map(|(_,t)|*t))
                    .any(|t|crate::nested::catalog_schema(t).is_ok_and(|s|crate::nested::schema_contains(&s,&schema)));
                if used{return Err(error("cannot drop structurally referenced type"));}
                self.type_aliases.remove(&name);
                Ok(ResultSet::Affected(0))
            }
            Statement::Create(name,columns,checks,specs,foreign)=>{
                self.require_object_schema(&name)?;
                if self.catalog.contains_key(&name){return Err(error("table already exists"));}
                if self.catalog.len()>=self.limits.max_tables || columns.len()>256{
                    return Err(error("catalog or schema limit"));}
                if columns.iter().map(|(n,_,_,_)|n).collect::<BTreeSet<_>>().len()!=columns.len(){
                    return Err(error("duplicate column"));}
                let mut names=Vec::new();let mut types=Vec::new();let mut defaults=Vec::new();let mut not_null=Vec::new();
                let mut dictionary=Dictionary::default();
                for (column,ty,value,required) in columns{
                    defaults.extend(dictionary.encode(ty,value).map_err(DatabaseError::Sql)?);
                    names.push(column);types.push(ty);not_null.push(required);
                }
                let width=wide::width(&types);
                if width>256{return Err(error("physical schema width limit"));}
                let table=Table::new(width,Vec::new())?;
                compile_checks(&checks,&names,&types,&dictionary,None)?;
                let keys=specs.into_iter().map(|s|bind_key(s,&names)).collect::<Result<Vec<_>,_>>()?;
                if keys.iter().any(|k|k.columns.iter().any(|&i|types[i]==LogicalType::Interval)){return Err(error("INTERVAL key normalization not yet supported"));}
                for key in &keys{if key.primary{for &i in &key.columns{not_null[i]=true;}}}
                validate_key_schema(&keys,types.len(),&not_null)?;
                let entry=Entry{names,types,table,rows:0,dictionary,defaults,not_null,checks,keys,foreign};
                foreign::validate_schema(&name,&entry,&self.catalog)?;
                self.catalog.insert(name,entry);
                Ok(ResultSet::Affected(0))
            }
            Statement::Alter(name,action)=>self.alter_table(&name,action),
            Statement::Drop(name)=>{
                self.catalog.remove(&name).ok_or_else(||error("unknown table"))?;
                Ok(ResultSet::Affected(0))
            }
            Statement::CreateAs(name,source)=>{
                let (create,insert)=self.prepare_ctas(name,source)?;
                self.install_ctas(create,insert)
            }
            Statement::InsertSelect(name,columns,by_name,source,conflict)=>{
                let stmt=self.prepare_insert_select(name,columns,by_name,source,conflict)?;
                self.execute_with_returning(stmt,returning)
            }
            Statement::Insert(name,columns,rows,conflict)=>{
                let entry=self.catalog.get_mut(&name).ok_or_else(||error("unknown table"))?;
                let mut output=returning::Output::bind(entry,&name,returning,self.limits.max_result_rows)?;
                let arbiters=conflict::targets(entry,&conflict)?;
                let count=entry.rows.checked_add(rows.len()).ok_or_else(||error("row count overflow"))?;
                if (!conflict.handles_conflict()&&count>self.limits.max_table_rows)||rows.len()>self.limits.max_table_rows{
                    return Err(error("table row limit"));
                }
                // Bind target names once per statement in the supplied
                // order, independently of physical storage coordinates.
                let targets=bind_insert_targets(entry,columns.as_deref())?;
                if rows.iter().any(|r|r.len()!=targets.len()){return Err(error("INSERT column count mismatch"));}
                if rows.is_empty()&&!conflict.updates(){return Ok(output.finish(0));}
                let required=required_lanes(&entry.types,&entry.not_null);
                let target_lanes:Vec<_>=targets.iter().map(|&c|(wide::start(&entry.types,c),entry.types[c])).collect();
                // Convert the full input before any catalog mutation.
                // Seed the row with already checked native defaults.
                // Explicit NULL overrides a non-NULL default; DEFAULT
                // leaves the seeded physical coordinates intact.
                let mut dictionary=entry.dictionary.clone();
                let mut rows=rows.into_iter().map(|row|{
                    let mut lanes=entry.defaults.clone();
                    for (cell,&(start,t)) in row.into_iter().zip(&target_lanes){
                        if let sql::InsertCell::Value(v)=cell{
                            let encoded=dictionary.encode(t,v).map_err(DatabaseError::Sql)?;
                            lanes[start..start+encoded.len()].copy_from_slice(&encoded);
                        }
                    }
                    if !conflict.updates()&&required.iter().any(|&i|lanes[i].is_none()){
                        return Err(error("NOT NULL constraint violation"));
                    }
                    Ok::<_,DatabaseError>(lanes)
                }).collect::<Result<Vec<_>,DatabaseError>>()?;
                if conflict.updates(){
                    return conflict::upsert(entry,&name,&arbiters,rows,dictionary,conflict,self.limits.max_table_rows,output,insert_trace,defer);
                }
                // Bind text predicates after staging dictionary additions.
                let checks=compile_checks(&entry.checks,&entry.names,&entry.types,&dictionary,None)?;
                // CHECK and NOT NULL are not conflict arbiters. Validate
                // CHECK before suppressing duplicate candidates, so
                // IGNORE cannot become a generic constraint-error catch.
                if !arbiters.is_empty()&&!checks.is_empty(){
                    for chunk in rows.chunks(BLOCK_ROWS){
                        let mut block=conflict::block(chunk,entry.table.column_count())?;
                        validate_check_block(&checks,&mut block)?;
                    }
                }
                if !arbiters.is_empty(){
                    rows=conflict::retain_new(entry,&arbiters,rows)?;
                }
                let count=entry.rows.checked_add(rows.len()).ok_or_else(||error("row count overflow"))?;
                if count>self.limits.max_table_rows{return Err(error("table row limit"));}
                if rows.is_empty(){return Ok(output.finish(0));}
                if output.active(){
                    output.reserve_rows(rows.len())?;
                    for row in &rows{output.push(&dictionary,|i|row[i])?;}
                }
                // Stage complete native blocks before changing the catalog.
                let mut blocks=Vec::new();
                for chunk in rows.chunks(BLOCK_ROWS){
                    let columns=(0..entry.table.column_count()).map(|i|{
                        let values:Vec<Option<i64>>=chunk.iter().map(|r|r[i]).collect();
                        crate::representation::choose(values)
                    }).collect();
                    let mut block=PredicateBlock::from_columns(chunk.len(),columns,cache_limit())
                        .map_err(QueryError::from)?;
                    if arbiters.is_empty(){validate_check_block(&checks,&mut block)?;}
                    blocks.push(block);
                }
                if !entry.keys.is_empty(){
                    let start=entry.table.block_count();
                    let dirty=(start..start+blocks.len()).collect::<BTreeSet<_>>();
                    validate_statement_keys(&entry.table,&blocks,&entry.types,&entry.keys,Some(&dirty),defer)?;
                }
                entry.table.blocks.extend(blocks);entry.rows=count;entry.dictionary=dictionary;
                Ok(output.finish(rows.len()))
            }
            Statement::Merge(name,spec)=>self.execute_merge(name,spec,returning).map(|(result,_,_)|result),
            Statement::Update(name,assignments,filter)=>self.mutate(&name,Some(assignments),filter.as_ref(),returning),
            Statement::Delete(name,filter)=>self.mutate(&name,None,filter.as_ref(),returning),
            Statement::Select(s)=>self.select(s),
        }
    }
    // Qualified reads bind to the persistent base catalog as it stood
    // at statement entry, even when a nested CTE shadows the same name.
    // Only syntactically requested names receive shared-buffer views.
    // Stage all views before publishing any temporary key.
    fn with_main_scope<T>(&mut self,s:Select,run:impl FnOnce(&mut Self,Select)->Result<T,DatabaseError>)->Result<T,DatabaseError>{
        if self.main_scope_active{return run(self,s);}
        let mut staged=Vec::new();
        for name in &s.main_tables{
            if let Some(e)=self.catalog.get(name){
                staged.push((sql::main_relation_name(name),Entry{
                    names:e.names.clone(),types:e.types.clone(),rows:e.rows,
                    dictionary:e.dictionary.clone(),defaults:e.defaults.clone(),
                    not_null:e.not_null.clone(),checks:e.checks.clone(),keys:e.keys.clone(),
                    foreign:e.foreign.clone(),table:e.table.query_view(cache_limit())?,
                }));
            }
        }
        let keys=staged.iter().map(|(key,_)|key.clone()).collect::<Vec<_>>();
        self.catalog.extend(staged);
        self.main_scope_active=true;
        let result=run(self,s);
        self.main_scope_active=false;
        for key in keys{self.catalog.remove(&key);}
        result
    }
    fn select(&mut self,s:Select)->Result<ResultSet,DatabaseError>{
        self.with_main_scope(s,Self::select_scoped)
    }
    fn select_scoped(&mut self,mut s:Select)->Result<ResultSet,DatabaseError>{
        let _clock_scope=ClockScope::enter(self.transaction.as_ref().map(|(_,_,t,_)|*t)).map_err(DatabaseError::Sql)?;
        let _random_scope=RandomScope::enter(self.random_state.clone());
        if !window::has_window(&s)&&s.grouping_sets.is_none()&&s.having.is_none(){
            if let Some(result)=self.try_closed_series_aggregate(&s)?{return Ok(result);}
        }
        if statistical_aggregate::has_statistics(&s)&&s.distinct.is_some(){return Err(error("DISTINCT statistical projection is not yet supported"));}
        if !s.ctes.is_empty()||cte::has_derived_sources(&s)||cte::has_json_sources(&s)||cte::has_unnest_sources(&s)||cte::has_series_sources(&s)||cte::has_ppr_sources(&s)||s.positional||cte::has_using_joins(&s)||cte::has_outer_chains(&s)||cte::has_group_all_expansion(&s)||!s.join_expressions.is_empty()||cte::has_scalar_projection_subqueries(&s)||cte::has_mark_filter(&s){return self.with_ctes(s,|db,source|db.select(source));}
        self.resolve_subqueries(&mut s)?;
        if !s.ctes.is_empty(){return self.with_ctes(s,|db,source|db.select(source));}
        if !s.set_ops.is_empty(){return self.select_set(s);}
        if (s.asof||!s.range_comparisons.is_empty()||!s.join_predicates.is_empty())&&(window::has_window(&s)||s.grouping_sets.is_some()||s.having.is_some()){
            return Err(error("comparison or Boolean JOIN with windows or grouping extensions not yet supported"));
        }
        if window::has_window(&s){return self.select_window(s);}
        if s.qualify.is_some(){return Err(error("QUALIFY requires window execution"));}
        if s.grouping_sets.is_some()||s.having.is_some(){return self.select_grouping_extensions(s);}
        let distinct=s.distinct.take();
        // Non-column projections and joins retain the existing binder
        // and execution paths. In this bounded fallback, keep the first
        // occurrence in the existing ORDER BY order, before slicing.
        if let Some(on)=distinct.as_ref(){
            let native=s.relations.len()==1&&s.groups.is_empty()&&
                s.items.iter().all(|i|matches!(i,Item::Star|Item::Column(_)));
            if !native{
                if !on.is_empty(){return Err(error("DISTINCT ON currently requires a single-table column projection"));}
                let offset=s.offset;let limit=s.limit;s.offset=0;s.limit=None;
                let result=self.select(s)?;
                return distinct::finish_materialized(result,offset,limit,self.limits.max_result_rows);
            }
        }
        let mut aliases=BTreeSet::new();
        let mut schemas=Vec::new();let mut domains=Vec::new();let mut dictionaries=Vec::new();
        for r in &s.relations{
            if !aliases.insert(r.alias.as_str()){return Err(error("duplicate relation alias"));}
            schemas.push(self.catalog.get(&r.table).ok_or_else(||error(format!("unknown table {}",r.table)))?.names.clone());
            domains.push(self.catalog[&r.table].types.clone());
            dictionaries.push(self.catalog[&r.table].dictionary.clone());
        }
        let intervals=domains.iter().any(|d|d.contains(&LogicalType::Interval));
        // INTERVAL joins use logical partitions instead of raw
        // calendar lane equality, including bounded INNER chains.
        let blob_domain=|t:&LogicalType|matches!(t,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_));
        let blobs=domains.iter().any(|d|d.iter().any(blob_domain));
        let blob_payload_join=s.relations.len()==2&&s.groups.is_empty()&&distinct.is_none()&&
            !s.distinct_args.iter().any(|&v|v)&&s.items.iter().all(|i|matches!(i,Item::Star|Item::Column(_)));
        if blobs&&(s.relations.len()!=1||s.distinct_args.iter().any(|&v|v))&&!blob_payload_join{
            return Err(error("BLOB aggregate joins and DISTINCT aggregates not yet supported"));
        }
        let uuid=domains.iter().any(|d|d.contains(&LogicalType::Uuid));
        let calendar=domains.iter().any(|d|d.iter().any(|t|t.is_temporal()));
        // TIMETZ already has an injective ordered mixed-radix
        // physical coordinate, including its original offset. Same
        // domain equality and ordering need no further recoding.
        let floating=domains.iter().any(|d|d.iter().any(|t|t.is_float()||t.is_decimal()));
        // Canonical numeric coordinates can be compared for equality,
        // but must never be treated as numeric measures by the integer
        // aggregate kernel. Admit projection and COUNT(*) separately.
        let numeric_join=s.relations.len()>=2&&s.relations.len()<=16&&s.groups.is_empty()&&distinct.is_none()&&
            !s.distinct_args.iter().any(|&v|v)&&
            (s.items.iter().all(|i|matches!(i,Item::Star|Item::Column(_)|Item::Expression(_)))||
                (s.items.len()==1&&matches!(s.items.first(),Some(Item::Aggregate(Agg::Count,None)))));
        let named_join_aggregate=distinct.is_none()&&s.items.iter().all(|i|matches!(i,Item::Column(_)|Item::Aggregate(..)|Item::AggregateExpression(..)))&&
            (!s.groups.is_empty()||s.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..))));
        if (floating||uuid||calendar)&&s.relations.len()!=1&&!numeric_join&&!named_join_aggregate{
            return Err(error("typed JOIN requires named projections or named aggregates"));
        }
        let bind=|n:&Name|->Result<ColumnRef,DatabaseError>{
            if n.qualifier.is_none()&&s.using_columns.contains(&n.column){
                let relation=usize::from(s.joins.first()==Some(&sql::JoinType::Right));
                let column=schemas[relation].iter().position(|c|c==&n.column).ok_or_else(||error("missing merged USING column"))?;
                return Ok(ColumnRef{relation,column});
            }
            let mut found=None;
            for (i,r) in s.relations.iter().enumerate(){
                if n.qualifier.as_ref().is_some_and(|q|q!=&r.alias){continue;}
                if let Some(column)=schemas[i].iter().position(|c|c==&n.column){
                    if found.is_some(){return Err(error(format!("ambiguous column {}",n.column)));}
                    found=Some(ColumnRef{relation:i,column});
                }
            }
            found.ok_or_else(||error(format!("unknown column {}",n.column)))
        };
        fn local(c:&Condition,bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,domains:&[Vec<LogicalType>],dictionaries:&[Dictionary])
            ->Result<(usize,Predicate),DatabaseError>{
            Ok(match c{
                Condition::SubqueryExists(_)|Condition::SubqueryCompare(..)|Condition::ColumnCompare(..)=>return Err(error("unresolved or unsupported column/subquery filter")),
                Condition::Constant(v)=>{
                    if domains.first().is_none_or(|d|d.is_empty()){return Err(error("constant predicate needs a relation"));}
                    let null=wide::is_null(&domains[0],0);
                    let nonnull=Predicate::Not(Box::new(null.clone()));
                    (0,if *v{Predicate::Or(Box::new(null),Box::new(nonnull))}
                        else{Predicate::And(Box::new(null),Box::new(nonnull))})
                }
                Condition::RealCompare(n,op,value)=>{let r=bind(n)?;
                    let ty=domains[r.relation][r.column];
                    (r.relation,crate::numeric::predicate(ty,wide::start(&domains[r.relation],r.column),*op,value).map_err(DatabaseError::Sql)?)}
                Condition::TextCompare(n,op,value)=>{let r=bind(n)?;
                    let ty=domains[r.relation][r.column];
                    if ty.is_nested(){
                        if let Ok(schema @ crate::nested::NestedType::Enum(_))=crate::nested::catalog_schema(ty){
                            return Ok((r.relation,dictionaries[r.relation].compare_enum_text(wide::start(&domains[r.relation],r.column),*op,&schema,value).map_err(DatabaseError::Sql)?));
                        }
                    }
                    if domains[r.relation][r.column].decimal_element().is_some(){let bytes=crate::list::decimal_encode_for(domains[r.relation][r.column],value).map_err(DatabaseError::Sql)?;return Ok((r.relation,dictionaries[r.relation].compare_blob(wide::start(&domains[r.relation],r.column),*op,&bytes)));}
                    if domains[r.relation][r.column].float_element().is_some(){let bytes=crate::list::float_encode_for(domains[r.relation][r.column],value).map_err(DatabaseError::Sql)?;return Ok((r.relation,dictionaries[r.relation].compare_blob(wide::start(&domains[r.relation],r.column),*op,&bytes)));}
                    if domains[r.relation][r.column].is_bool_sequence(){let bytes=crate::list::bool_encode_for(domains[r.relation][r.column],value).map_err(DatabaseError::Sql)?;return Ok((r.relation,dictionaries[r.relation].compare_blob(wide::start(&domains[r.relation],r.column),*op,&bytes)));}
                    if domains[r.relation][r.column].is_text_sequence(){let bytes=crate::list::text_encode_for(domains[r.relation][r.column],value).map_err(DatabaseError::Sql)?;return Ok((r.relation,dictionaries[r.relation].compare_blob(wide::start(&domains[r.relation],r.column),*op,&bytes)));}
                    if domains[r.relation][r.column].is_bigint_sequence(){let bytes=crate::list::encode(&crate::list::parse(value).map_err(DatabaseError::Sql)?);return Ok((r.relation,dictionaries[r.relation].compare_blob(wide::start(&domains[r.relation],r.column),*op,&bytes)));}
                    if domains[r.relation][r.column]==LogicalType::BitString{let bits=crate::bitstring::BitString::parse(value).map_err(DatabaseError::Sql)?;return Ok((r.relation,dictionaries[r.relation].compare_bitstring(wide::start(&domains[r.relation],r.column),*op,bits.as_bytes())));}
                    if domains[r.relation][r.column]==LogicalType::Blob{let bytes=crate::blob::parse(value).map_err(DatabaseError::Sql)?;return Ok((r.relation,dictionaries[r.relation].compare_blob(wide::start(&domains[r.relation],r.column),*op,&bytes)));}
                    if domains[r.relation][r.column]==LogicalType::Uuid{return Ok((r.relation,crate::uuid::predicate(&domains[r.relation],r.column,*op,value).map_err(DatabaseError::Sql)?));}
                    if domains[r.relation][r.column]==LogicalType::Interval{return Err(error("INTERVAL comparison normalization not yet supported"));}
                    if domains[r.relation][r.column].is_temporal(){
                        return Ok((r.relation,crate::temporal::temporal_predicate(domains[r.relation][r.column],wide::start(&domains[r.relation],r.column),*op,value).map_err(DatabaseError::Sql)?));
                    }
                    if domains[r.relation][r.column].is_float()||domains[r.relation][r.column].is_decimal(){
                        return Ok((r.relation,crate::numeric::predicate(domains[r.relation][r.column],wide::start(&domains[r.relation],r.column),*op,value).map_err(DatabaseError::Sql)?));
                    }
                    if domains[r.relation][r.column]!=LogicalType::Varchar{return Err(error("string comparison requires VARCHAR"));}
                    (r.relation,dictionaries[r.relation].compare(wide::start(&domains[r.relation],r.column),*op,value))}
                Condition::Pattern(spec)=>{let r=bind(&spec.column)?;
                    if domains[r.relation][r.column]!=LogicalType::Varchar{return Err(error("pattern requires VARCHAR"));}
                    (r.relation,dictionaries[r.relation].pattern_predicate(wide::start(&domains[r.relation],r.column),spec).map_err(DatabaseError::Sql)?)}
                Condition::Regex(spec)=>{let r=bind(&spec.column)?;
                    if domains[r.relation][r.column]!=LogicalType::Varchar{return Err(error("regex requires VARCHAR"));}
                    (r.relation,dictionaries[r.relation].regex_predicate(wide::start(&domains[r.relation],r.column),spec).map_err(DatabaseError::Sql)?)}
                Condition::Compare(n,op,value)=>{let r=bind(n)?;
                    let ty=domains[r.relation][r.column];
                    if let Some(v)=value{
                        if ty.is_decimal(){
                            return Ok((r.relation,crate::numeric::predicate(ty,wide::start(&domains[r.relation],r.column),*op,&v.to_string()).map_err(DatabaseError::Sql)?));
                        }
                    }
                    if matches!(domains[r.relation][r.column],LogicalType::Varchar|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::Interval|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz|LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)) && value.is_some(){return Err(error("numeric comparison with VARCHAR not supported"));}
                    (r.relation,wide::comparison(&domains[r.relation],r.column,*op,*value))}
                Condition::Truth(n)=>{let r=bind(n)?;
                    if matches!(domains[r.relation][r.column],LogicalType::Varchar|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::Interval|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz|LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)){return Err(error("VARCHAR or DATE cannot be used as BOOLEAN"));}
                    (r.relation,wide::comparison(&domains[r.relation],r.column,crate::predicate::Compare::Ne,Some(wide::Integer::Signed(0))))}
                Condition::IsNull(n)=>{let r=bind(n)?;
                    (r.relation,wide::is_null(&domains[r.relation],r.column))}
                Condition::Not(a)=>{let(i,p)=local(a,bind,domains,dictionaries)?;(i,Predicate::Not(Box::new(p)))}
                Condition::And(a,b)|Condition::Or(a,b)=>{
                    let(i,p)=local(a,bind,domains,dictionaries)?;let(j,q)=local(b,bind,domains,dictionaries)?;
                    if i!=j{return Err(error("cross-relation Boolean subtree is unsupported"));}
                    (i,if matches!(c,Condition::And(..)){Predicate::And(Box::new(p),Box::new(q))}
                        else{Predicate::Or(Box::new(p),Box::new(q))})
                }
            })
        }
        let kind=s.joins.first().copied().unwrap_or(sql::JoinType::Inner);
        // SEMI/ANTI expose only the left schema outside ON.
        let output_bind=|n:&Name|->Result<ColumnRef,DatabaseError>{
            if kind.existence(){
                if n.qualifier.as_ref().is_some_and(|q|q!=&s.relations[0].alias){
                    return Err(error("SEMI/ANTI expose only the left input"));
                }
                let column=schemas[0].iter().position(|c|c==&n.column)
                    .ok_or_else(||error(format!("unknown left column {}",n.column)))?;
                Ok(ColumnRef{relation:0,column})
            }else{bind(n)}
        };
        let mut filters:Vec<Option<Predicate>>=vec![None;s.relations.len()];
        // Split only top-level conjunctions; OR and NOT remain intact.
        let mut pending:Vec<&Condition>=s.filter.iter().collect();
        while let Some(c)=pending.pop(){
            if let Condition::And(a,b)=c{pending.push(b);pending.push(a);continue;}
            let(i,p)=local(c,&output_bind,&domains,&dictionaries)?;
            filters[i]=Some(match filters[i].take(){
                Some(old)=>Predicate::And(Box::new(old),Box::new(p)),None=>p,
            });
        }
        // Configure the physical access path from this query's own
        // catalog snapshot. Dropped/uncommitted index definitions in
        // another session cannot change this table wrapper's lanes.
        for relation in &s.relations{
            let entry=self.catalog.get_mut(&relation.table).expect("bound relation");
            let keys=entry.keys.iter().filter(|key|key.expressions.is_none()).map(|key|key_lanes(&entry.types,key)).collect();
            entry.table.configure_index_keys(keys);
        }
        let mut mixed_temporal=false;
        for (a,b) in &s.equalities{
            let (a,b)=(bind(a)?,bind(b)?);
            let (a,b)=(domains[a.relation][a.column],domains[b.relation][b.column]);
            mixed_temporal|=a!=b&&relational::naive_temporal_pair(a,b);
        }
        if (intervals||mixed_temporal)&&s.relations.len()>1&&statistical_aggregate::has_statistics(&s){
            return Err(error("normalized temporal statistical JOIN not yet supported"));
        }
        if s.asof||!s.range_comparisons.is_empty()||!s.join_predicates.is_empty()||
            ((intervals||mixed_temporal)&&s.relations.len()>1){
            return self.select_comparison_join(&s,&schemas,&domains,&dictionaries,&bind,&output_bind,&filters);
        }
        let statistics=statistical_aggregate::has_statistics(&s);
        if statistics{
            if s.distinct_args.iter().any(|&v|v){return Err(error("DISTINCT statistical arguments are not yet supported"));}
            if s.relations.len()==1{return self.select_statistics(&s,&domains[0],&dictionaries[0],&bind,filters[0].as_ref());}
            if !(2..=8).contains(&s.relations.len()){return Err(error("statistical joins currently require two to eight inputs"));}
        }
        if let Some(on)=distinct.as_ref(){
            return self.select_distinct(&s,on,&schemas[0],&domains[0],&bind,filters[0].as_ref());
        }
        if s.relations.len()==1&&s.distinct_args.iter().any(|&v|v){
            // Keep the existing compressed interval support for simple
            // integer columns; computed and decimal/float arguments
            // need the typed logical accumulator.
            let typed=floating||uuid||calendar||s.items.iter().zip(&s.distinct_args).any(|(i,d)|
                matches!(i,Item::AggregateExpression(..))||(!*d&&matches!(i,Item::Aggregate(Agg::Avg,_))));
            if typed{return self.select_typed_aggregates(&s,&domains[0],&bind,filters[0].as_ref());}
            return self.select_distinct_aggregates(&s,&domains[0],&bind,filters[0].as_ref());
        }
        if s.relations.len()>1{
            let count_only=s.groups.is_empty() && s.items.len()==1 &&
                matches!(s.items.first(),Some(Item::Aggregate(Agg::Count,None)));
            let equalities=s.equalities.iter().map(|(a,b)|Ok((bind(a)?,bind(b)?)))
                .collect::<Result<Vec<_>,DatabaseError>>()?;
            // Build a canonical overlay only if an equality actually
            // crosses a numeric codec boundary. Compatible queries keep
            // their original allocation-free key binding.
            let (mut normalized_views,normalized_lanes)=self.normalized_numeric_join_views(&s,&domains,&dictionaries,&equalities)?;
            let widths=if let Some(views)=&normalized_views{
                views.iter().map(Table::column_count).collect::<Vec<_>>()
            }else{domains.iter().map(|t|wide::width(t)).collect()};
            let mut physical_equalities=Vec::new();
            let mut text_keys=BTreeSet::new();let mut cross_text=false;
            for (a,b) in equalities{
                let ta=domains[a.relation][a.column];let tb=domains[b.relation][b.column];
                if blob_domain(&ta)||blob_domain(&tb){return Err(error("dictionary binary JOIN keys not yet supported"));}
                if (relational::fixed_logical_join_type(ta)||relational::fixed_logical_join_type(tb))&&ta!=tb{
                    return Err(error("temporal/UUID JOIN requires identical logical types or explicit casts"));
                }
                if let (Some(&ca),Some(&cb))=(normalized_lanes.get(&a),normalized_lanes.get(&b)){
                    // Only use the overlay for an admitted numeric pair.
                    // Non-numeric mixed comparisons retain their guards.
                    if relational::numeric_key_family(ta,tb).is_some(){
                        physical_equalities.push((ColumnRef{relation:a.relation,column:ca},ColumnRef{relation:b.relation,column:cb}));
                        continue;
                    }
                }
                let numeric_key=ta.is_float()||tb.is_float()||ta.is_decimal()||tb.is_decimal();
                if numeric_key{
                    // FLOAT and DOUBLE have distinct physical codecs.
                    // DECIMAL widths may differ only if coefficient scale
                    // and lane layout are identical. In either case
                    // physical tuple equality is exactly logical equality.
                    let compatible=match (ta,tb){
                        (LogicalType::Float,LogicalType::Float)|(LogicalType::Double,LogicalType::Double)=>true,
                        (LogicalType::Decimal(a),LogicalType::Decimal(b))=>
                            a.scale()==b.scale()&&a.physical_lanes()==b.physical_lanes(),
                        _=>false,
                    };
                    if !compatible{return Err(error("numeric JOIN keys require matching FLOAT/DOUBLE precision or DECIMAL scale and lane layout")); }
                }else if ta==LogicalType::Varchar||tb==LogicalType::Varchar{
                    if ta!=tb{return Err(error("mixed text/numeric join requires an explicit common logical type"));}
                    cross_text|=s.relations[a.relation].table!=s.relations[b.relation].table;
                    text_keys.insert(ColumnRef{relation:a.relation,column:wide::start(&domains[a.relation],a.column)});
                    text_keys.insert(ColumnRef{relation:b.relation,column:wide::start(&domains[b.relation],b.column)});
                }else if ta.is_wide()||tb.is_wide(){
                    if ta!=tb{return Err(error("mixed wide join keys require a common logical type"));}
                }else if (ta==LogicalType::UBigInt)!=(tb==LogicalType::UBigInt){
                    return Err(error("mixed UBIGINT join keys require explicit common representation"));
                }
                let ca=wide::start(&domains[a.relation],a.column);
                let cb=wide::start(&domains[b.relation],b.column);
                physical_equalities.push((ColumnRef{relation:a.relation,column:ca},ColumnRef{relation:b.relation,column:cb}));
                if ta.is_wide(){
                    physical_equalities.push((ColumnRef{relation:a.relation,column:ca+1},ColumnRef{relation:b.relation,column:cb+1}));
                }
            }
            let specs:Vec<_>=widths.iter().zip(&filters).map(|(&width,p)|
                RelationSpec{width,predicate:p.as_ref()}).collect();
            // A query-wide code assignment covers every connected text
            // equality, including same-table edges linked transitively to
            // another table. Pure self joins retain the original fast path.
            let mut recodes=crate::optimizer::KeyRecodes::new();
            if cross_text{
                let mut canonical=crate::text::JoinDictionary::new();
                let mut by_table=BTreeMap::<&str,std::sync::Arc<[i64]>>::new();
                for c in text_keys{
                    let table=s.relations[c.relation].table.as_str();
                    let map=if let Some(map)=by_table.get(table){map.clone()}else{
                        let map=canonical.map(&dictionaries[c.relation]).map_err(DatabaseError::Sql)?;
                        by_table.insert(table,map.clone());map
                    };
                    recodes.insert(c,map);
                }
            }
            let aggregate=statistics||!s.groups.is_empty()||s.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..)));
            // COUNT is a multiplicity operation, not a sum of encoded
            // numeric measures. Reuse the physical weighted count path
            // for two inputs, including post-outer WHERE predicates.
            if (floating||normalized_views.is_some())&&count_only&&s.relations.len()==2&&!physical_equalities.is_empty(){
                return self.select_join_rows_with_views(&s,&schemas,&domains,&dictionaries,&output_bind,&filters,&physical_equalities,&recodes,normalized_views.take());
            }
            if aggregate && (!count_only || (kind.outer()&&filters.iter().any(Option::is_some))){
                // Keep factorized integer algebra where admitted.
                // Typed payloads, distinct supports and canonical numeric
                // overlays use the common bounded logical group visitor.
                let wide_measure=s.items.iter().any(|i|match i{
                    Item::Aggregate(a,Some(n))=>output_bind(n).is_ok_and(|c|{
                        let t=domains[c.relation][c.column];
                        (matches!(a,Agg::Sum|Agg::Avg)&&t.is_wide())||
                        (*a==Agg::Avg&&matches!(t,LogicalType::Boolean|LogicalType::Varchar))
                    }),
                    _=>false,
                });
                let typed=normalized_views.is_some()||floating||uuid||calendar||s.distinct_args.iter().any(|&v|v)||wide_measure||
                    physical_equalities.is_empty()||(kind.outer()&&filters.iter().any(Option::is_some));
                if typed{
                    if !named_join_aggregate{return Err(error("typed JOIN aggregate requires grouping columns or supported aggregates"));}
                    return self.select_join_rows_with_views(&s,&schemas,&domains,&dictionaries,&output_bind,&filters,&physical_equalities,&recodes,normalized_views.take());
                }
                return self.select_factorized_join(&s,&domains,&dictionaries,&output_bind,&filters,&physical_equalities,&recodes);
            }
            if !count_only||kind!=sql::JoinType::Inner{
                return self.select_join_rows_with_views(&s,&schemas,&domains,&dictionaries,&output_bind,&filters,&physical_equalities,&recodes,normalized_views.take());
            }
            if physical_equalities.is_empty(){
                return self.select_independent_count(&s,&filters);
            }
            let plan=PreparedCountPlan::compile_recoded(&specs,&physical_equalities,self.limits.max_factor_rows,&recodes)?;
            // Each logical relation occurrence owns its own block wrappers
            // and predicate caches; immutable column buffers can be shared.
            // This also permits self joins without aliasing mutable tables.
            let mut tables=if let Some(views)=normalized_views.take(){views}else{
                let mut tables=Vec::new();
                for r in &s.relations{
                    let source=&self.catalog[&r.table].table;
                    tables.push(source.query_view(cache_limit())?);
                }
                tables
            };
            let mut refs:Vec<_>=tables.iter_mut().collect();
            let headings=vec![s.aliases[0].clone().unwrap_or_else(||"count(*)".into())];
            let keys=bind_order(&s.order,&headings,|_|Err(error("ORDER BY must reference the aggregate output")))?;
            let count=plan.execute(&mut refs)?;
            return finish_rows(vec![vec![Value::Count(count)]],headings,&keys,s.offset,s.limit,self.limits.max_result_rows);
        }
        let types=self.catalog[&s.relations[0].table].types.clone();
        if typed_arithmetic::query_typed(&s,&types){
            return self.select_typed_arithmetic(&s,&schemas[0],&types,&bind,filters[0].as_ref());
        }
        if types.iter().any(|t|t.is_wide()||t.is_float()||t.is_decimal()||matches!(t,LogicalType::Varchar|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::Interval|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz|LogicalType::TimeTz|LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)))||s.items.iter().any(|i|matches!(i,Item::Regex(_)|Item::TextTransform(_)|Item::Pattern(_))){
            return self.select_wide(&s,&schemas[0],&types,&bind,filters[0].as_ref());
        }
        if s.items.iter().any(|i|matches!(i,Item::Expression(_)|Item::AggregateExpression(..))){
            return self.select_scalar(&s,&schemas[0],&types,&bind,filters[0].as_ref());
        }
        let group:Vec<usize>=s.groups.iter().map(|n|bind(n).map(|c|c.column)).collect::<Result<_,_>>()?;
        let aggregate=s.items.iter().any(|i|matches!(i,Item::Aggregate(..))) || !group.is_empty();
        let mut headings=Vec::new();let mut projection=Vec::new();let mut output_types=Vec::new();let mut unsigned_sums=Vec::new();
        let mut operations=Vec::new();let mut output=Vec::new();
        // output: (is grouping key, slot) for aggregate queries.
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{
                    if aggregate{return Err(error("star in aggregate projection"));}
                    projection.extend(0..schemas[0].len());headings.extend(schemas[0].iter().cloned());
                    output_types.extend(types.iter().copied());
                }
                Item::Column(n)=>{
                    let c=bind(n)?.column;headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                    output_types.push(types[c]);
                    if aggregate{
                        let slot=group.iter().position(|&x|x==c).ok_or_else(||error("column must appear in GROUP BY"))?;
                        output.push((true,slot));
                    }else{projection.push(c);}
                }
                Item::Regex(_)|Item::TextTransform(_)|Item::Pattern(_)|Item::Expression(_)|Item::AggregateExpression(..)=>unreachable!("scalar path selected above"),
                Item::Aggregate(a,n)=>{
                    let c=n.as_ref().map(|n|bind(n).map(|c|c.column)).transpose()?;
                    output_types.push(if matches!(a,Agg::Min|Agg::Max){c.map_or(LogicalType::BigInt,|c|types[c])}else{LogicalType::BigInt});
                    let op=match(*a,c){
                        (Agg::Count,None)=>Aggregate::CountRows,(Agg::Count,Some(c))=>Aggregate::Count(c),
                        (Agg::Sum,Some(c))=>Aggregate::Sum(c),(Agg::Min,Some(c))=>Aggregate::Min(c),
                        (Agg::Max,Some(c))=>Aggregate::Max(c),_=>return Err(error("missing aggregate column")),
                    };
                    let label=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
                    headings.push(alias.clone().unwrap_or_else(||format!("{label}({})",n.as_ref().map_or("*",|n|n.column.as_str()))));
                    let slot=operations.len();output.push((false,slot));operations.push(op);
                    if *a==Agg::Sum && c.is_some_and(|c|types[c]==LogicalType::UBigInt){
                        unsigned_sums.push((slot,operations.len()));operations.push(Aggregate::Count(c.expect("sum source")));
                    }
                }
            }
        }
        // Hidden sort columns are included in the internal projection
        // or grouped output, then removed from the final result.
        let keys=bind_order(&s.order,&headings,|n|{
            let c=bind(n)?.column;
            if aggregate{
                let slot=group.iter().position(|&x|x==c)
                    .ok_or_else(||error("ORDER BY column must appear in GROUP BY"))?;
                if let Some(i)=output.iter().position(|&(key,index)|key&&index==slot){return Ok(i);}
                let i=output.len();output.push((true,slot));Ok(i)
            }else{
                if let Some(i)=projection.iter().position(|&x|x==c){return Ok(i);}
                let i=projection.len();projection.push(c);Ok(i)
            }
        })?;
        let table=&mut self.catalog.get_mut(&s.relations[0].table).expect("bound table").table;
        let mut rows=Vec::new();
        if aggregate{
            for mut g in table.group_by(filters[0].as_ref(),&group,&operations,self.limits.max_groups)?{
                correct_unsigned_sums(&mut g.values,&unsigned_sums)?;
                rows.push(output.iter().map(|&(key,i)|if key{Value::from(g.keys[i])}
                    else{Value::from(g.values[i])}).collect());
            }
        }else if keys.is_empty(){
            // Unordered LIMIT/OFFSET need not buffer skipped or excess
            // rows. Still validate the scan and retain the output limit.
            let mut skip=s.offset;
            let cap=s.limit.unwrap_or(usize::MAX);
            let max=self.limits.max_result_rows;
            table.scan(filters[0].as_ref(),&projection,|batch|{
                for r in batch.selection().rows(){
                    if skip>0{skip-=1;continue;}
                    if rows.len()>=cap{break;}
                    if rows.len()>=max{return Err(QueryError::JoinOutputLimit);}
                    rows.push((0..batch.column_count()).map(|i|
                        Value::from(batch.column(i).expect("bound column").get(r))).collect());
                }
                Ok(())
            })?;
            return Ok(typed_result(ResultSet::Rows{columns:headings,rows},&output_types));
        }else if s.limit==Some(0){
            return Ok(typed_result(ResultSet::Rows{columns:headings,rows},&output_types));
        }else if let Some(k)=s.limit.and_then(|n|n.checked_add(s.offset))
            .filter(|&k|k>0 && k<table.logical_rows() && k<=self.limits.max_table_rows)
        {
            rows=top_k(table,filters[0].as_ref(),&projection,&keys,k)?;
        }else{
            // Full ordered results retain the bounded in-memory sort.
            let bound=self.limits.max_table_rows;
            table.scan(filters[0].as_ref(),&projection,|batch|{
                if batch.selection().selected_count()>bound.saturating_sub(rows.len()){
                    return Err(QueryError::JoinOutputLimit);
                }
                for r in batch.selection().rows(){
                    rows.push((0..batch.column_count()).map(|i|
                        Value::from(batch.column(i).expect("bound column").get(r))).collect());
                }Ok(())
            })?;
        }
        finish_rows(rows,headings,&keys,s.offset,s.limit,self.limits.max_result_rows).map(|r|typed_result(r,&output_types))
    }
}


#[cfg(test)]
mod check_certificate_tests{
    use super::*;
    #[test]
    fn affine_correlated_summary_certifies_entire_check_block(){
        let names=vec!["x".to_owned(),"y".to_owned()];
        let types=vec![LogicalType::BigInt;2];
        let sources=vec!["x < 8 OR y >= 8".to_owned()];
        let plans=compile_checks(&sources,&names,&types,&Dictionary::default(),None).unwrap();
        let col=Column::affine(0,1,16).unwrap();
        let mut block=PredicateBlock::from_columns(16,vec![col.clone(),col],cache_limit()).unwrap();
        let summary:Vec<_>=(0..2).map(|i|
            crate::predicate::ColumnSummary::from_column(block.column(i).unwrap())).collect();
        assert!(!plans[0].may_match(&summary,16,&mut Vec::new()));
        validate_check_block(&plans,&mut block).unwrap();
    }
    #[test]
    fn inconclusive_summary_uses_exact_masks_and_dependency_selection(){
        let names=vec!["x".to_owned(),"y".to_owned(),"z".to_owned()];
        let types=vec![LogicalType::BigInt;3];
        let sources=vec!["x < 8 OR y >= 8".to_owned()];
        let changed=BTreeSet::from(["z".to_owned()]);
        assert!(compile_checks(&sources,&names,&types,&Dictionary::default(),Some(&changed)).unwrap().is_empty());
        let plans=compile_checks(&sources,&names,&types,&Dictionary::default(),None).unwrap();
        let mut block=PredicateBlock::from_columns(3,vec![
            Column::from_nullable(vec![Some(0),Some(9),None]),
            Column::from_nullable(vec![Some(0),Some(0),None]),
            Column::constant(None,3)],cache_limit()).unwrap();
        assert!(validate_check_block(&plans,&mut block).is_err());
    }
}


#[cfg(test)]
mod algebraic_key_tests{
    use super::*;
    #[test]
    fn adaptive_key_coordinate_avoids_constant_prefix_overlap(){
        let first_axis=vec![(0,0,0,false,true,16),(0,0,1,true,true,16)];
        let last_axis=vec![(0,15,0,false,true,16),(16,31,1,true,true,16)];
        assert_eq!(key_groups(&first_axis).0,32);
        assert_eq!(key_groups(&last_axis).0,0);
        let block=|base|PredicateBlock::from_columns(16,vec![
            Column::constant(Some(0),16),Column::affine(base,1,16).unwrap()],cache_limit()).unwrap();
        let table=Table::new(2,vec![block(0)]).unwrap();
        let keys=vec![KeyConstraint{columns:vec![0,1],primary:true,deferred:false,index_name:None,unique:true,expressions:None}];
        let types=[LogicalType::BigInt;2];let dirty=BTreeSet::from([1usize]);
        validate_keys(&table,&[block(16)],&types,&keys,Some(&dirty)).unwrap();
        assert!(validate_keys(&table,&[block(8)],&types,&keys,Some(&dirty)).is_err());
    }
    #[test]
    fn affine_inverse_probe_handles_descending_and_composite_keys(){
        let old=PredicateBlock::from_columns(16,vec![
            Column::affine(30,-2,16).unwrap(),Column::constant(Some(7),16)],cache_limit()).unwrap();
        let table=Table::new(2,vec![old]).unwrap();
        let types=[LogicalType::BigInt;2];
        let keys=[KeyConstraint{columns:vec![0,1],primary:false,deferred:false,index_name:None,unique:true,expressions:None}];
        let dirty=BTreeSet::from([1usize]);
        let block=|a,b|PredicateBlock::from_columns(1,vec![
            Column::constant(Some(a),1),Column::constant(Some(b),1)],cache_limit()).unwrap();
        validate_keys(&table,&[block(15,7)],&types,&keys,Some(&dirty)).unwrap();
        validate_keys(&table,&[block(16,8)],&types,&keys,Some(&dirty)).unwrap();
        assert!(validate_keys(&table,&[block(16,7)],&types,&keys,Some(&dirty)).is_err());
    }
    #[test]
    fn affine_and_quadratic_key_certificates_and_overlaps(){
        let affine=Column::affine(0,1,16).unwrap();
        let quad=Column::quadratic(16,1,2,16).unwrap();
        let block=|c|PredicateBlock::from_columns(16,vec![c],cache_limit()).unwrap();
        let first=block(affine);
        let second=block(quad);
        assert!(block_key_injective(&first,&[0]));
        assert!(block_key_injective(&second,&[0]));
        let table=Table::new(1,vec![first,second]).unwrap();
        let keys=vec![KeyConstraint{columns:vec![0],primary:true,deferred:false,index_name:None,unique:true,expressions:None}];
        validate_keys(&table,&[],&[LogicalType::BigInt],&keys,None).unwrap();
        let duplicate=block(Column::affine(8,1,16).unwrap());
        assert!(validate_keys(&table,&[duplicate],&[LogicalType::BigInt],&keys,
            Some(&BTreeSet::from([2usize]))).is_err());
    }
}

#[cfg(test)]
mod date_sql_tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{let ResultSet::Rows{rows,..}=r else{panic!("rows")};rows}
    #[test]
    fn date_dml_predicates_grouping_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, d DATE DEFAULT '1970-01-01' CHECK(d >= '1900-01-01'))").unwrap();
        db.execute("INSERT INTO t(id) VALUES (1)").unwrap();
        db.execute("INSERT INTO t VALUES (2,'2000-02-29'),(3,NULL),(4,'2000-02-29')").unwrap();
        assert_eq!(rows(db.execute("SELECT d,COUNT(*) FROM t GROUP BY d ORDER BY d").unwrap()),vec![
            vec![Value::Date(0),Value::Count(1)],vec![Value::Date(11016),Value::Count(2)],vec![Value::Null,Value::Count(1)]]);
        assert_eq!(rows(db.execute("SELECT MIN(d),MAX(d) FROM t").unwrap()),vec![vec![Value::Date(0),Value::Date(11016)]]);
        assert!(db.execute("INSERT INTO t VALUES (5,'1900-02-29')").is_err());
        assert!(db.execute("SELECT SUM(d) FROM t").is_err());
        assert!(db.execute("SELECT d FROM t WHERE d=0").is_err());
        assert_eq!(rows(db.execute("UPDATE t SET d='1969-12-31' WHERE id=1 RETURNING d").unwrap()),vec![vec![Value::Date(-1)]]);
        db.execute("CREATE TABLE out AS SELECT d FROM t WHERE d >= '1970-01-01'").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Date][..]));
        assert_eq!(rows(db.execute("SELECT DISTINCT d FROM out").unwrap()),vec![vec![Value::Date(11016)]]);
    }
    #[test]
    fn date_dictionary_cast_and_set_ops(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'2000-02-29'),(2,'bad'),(3,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT TRY_CAST(s AS DATE) FROM t ORDER BY id").unwrap()),vec![
            vec![Value::Date(11016)],vec![Value::Null],vec![Value::Null]]);
        db.execute("CREATE TABLE d AS SELECT CAST(s AS DATE) AS v FROM t WHERE id=1").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(v AS VARCHAR) FROM d").unwrap()),vec![vec![Value::Text("2000-02-29".into())]]);
        assert_eq!(rows(db.execute("SELECT v FROM d UNION SELECT v FROM d").unwrap()),vec![vec![Value::Date(11016)]]);
    }
}

#[cfg(test)]
mod time_timestamp_sql_tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{let ResultSet::Rows{rows,..}=r else{panic!("rows")};rows}
    #[test]
    fn temporal_catalog_filter_cast_and_group(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, a TIME, b TIMESTAMP)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'23:59:59.999999','1969-12-31 23:59:59.999999'),(2,'00:00:00','1970-01-01'),(3,NULL,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT a,b FROM t WHERE b < '1970-01-01'").unwrap()),vec![vec![Value::Time(86_399_999_999),Value::Timestamp(-1)]]);
        assert_eq!(rows(db.execute("SELECT CAST(b AS DATE),CAST(b AS TIME) FROM t ORDER BY id").unwrap()),vec![
            vec![Value::Date(-1),Value::Time(86_399_999_999)],vec![Value::Date(0),Value::Time(0)],vec![Value::Null,Value::Null]]);
        assert_eq!(rows(db.execute("SELECT MIN(a),MAX(b),COUNT(b) FROM t").unwrap()),vec![vec![Value::Time(0),Value::Timestamp(0),Value::Count(2)]]);
        assert!(db.execute("INSERT INTO t VALUES (4,'25:00:00','1970-01-01')").is_err());
        assert!(db.execute("SELECT SUM(a) FROM t").is_err());
        db.execute("CREATE TABLE out AS SELECT a,b FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Time,LogicalType::Timestamp][..]));
    }
    #[test]
    fn temporal_text_and_set_operations(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'12:00:00.001'),(2,'bad'),(3,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT TRY_CAST(s AS TIME) FROM t ORDER BY id").unwrap()),vec![vec![Value::Time(43_200_001_000)],vec![Value::Null],vec![Value::Null]]);
        db.execute("CREATE TABLE d AS SELECT CAST(s AS TIME) AS v FROM t WHERE id=1").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(v AS VARCHAR) FROM d").unwrap()),vec![vec![Value::Text("12:00:00.001".into())]]);
        assert_eq!(rows(db.execute("SELECT v FROM d UNION SELECT v FROM d").unwrap()),vec![vec![Value::Time(43_200_001_000)]]);
    }
}

#[cfg(test)]
mod interval_sql_tests{
    use super::*;
    #[test]
    fn interval_storage_arithmetic_cast_and_null(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT, a INTERVAL, b INTERVAL)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'1 month -2 days 3 microseconds','2 months 3 days 4 microseconds'),(2,NULL,'1 day')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a+b,a-b,CAST(a AS VARCHAR) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        use crate::temporal::Interval;
        assert_eq!(rows,vec![vec![Value::Interval(Interval{months:3,days:1,micros:7}),Value::Interval(Interval{months:-1,days:-5,micros:-1}),Value::Text("1 months -2 days 3 microseconds".into())],vec![Value::Null;3]]);
        db.execute("CREATE TABLE out AS SELECT a+b AS v FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Interval][..]));
        assert!(db.execute("SELECT DISTINCT a FROM t").is_ok());
        assert!(db.execute("CREATE TABLE bad(v INTERVAL PRIMARY KEY)").is_err());
    }
}

#[cfg(test)]
mod uuid_sql_tests{
    use super::*;
    #[test]
    fn uuid_storage_order_constraints_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id UUID PRIMARY KEY, s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES ('ffffffff-ffff-ffff-ffff-ffffffffffff','max'),('00000000-0000-0000-0000-000000000001','min')").unwrap();
        assert!(db.execute("INSERT INTO t VALUES ('00000000000000000000000000000001','duplicate')").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,CAST(id AS VARCHAR) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Uuid(1),Value::Text(crate::uuid::format(1).into())],vec![Value::Uuid(u128::MAX),Value::Text(crate::uuid::format(u128::MAX).into())]]);
        db.execute("CREATE TABLE out AS SELECT id FROM t WHERE id > '00000000-0000-0000-0000-000000000001'").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Uuid][..]));
        assert!(db.execute("SELECT SUM(id) FROM t").is_err());
    }
}

#[cfg(test)]
mod blob_sql_tests{
    use super::*;
    #[test]
    fn blob_binary_identity_cast_order_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER, b BLOB, s VARCHAR)").unwrap();
        db.execute(r"INSERT INTO t VALUES (1,'\xFF','\x00'),(2,'\x00','\xFF'),(3,'','bad\xZZ'),(4,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,b,CAST(b AS VARCHAR),TRY_CAST(s AS BLOB) FROM t ORDER BY b").unwrap()else{panic!("rows")};
        let blob=|v:Vec<u8>|Value::Blob(v.into());
        assert_eq!(rows,vec![vec![Value::Integer(3),blob(vec![]),Value::Text("".into()),Value::Null],
            vec![Value::Integer(2),blob(vec![0]),Value::Text(r"\x00".into()),blob(vec![255])],
            vec![Value::Integer(1),blob(vec![255]),Value::Text(r"\xFF".into()),blob(vec![0])],vec![Value::Integer(4),Value::Null,Value::Null,Value::Null]]);
        db.execute(r"CREATE TABLE out AS SELECT b FROM t WHERE b='\xFF'").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Blob][..]));
        assert!(db.execute("SELECT SUM(b) FROM t").is_err());
    }
}

#[cfg(test)]
mod bigint_list_sql_tests{
    use super::*;
    #[test]
    fn list_literals_order_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[NULL]),(2,[]),(3,[1,NULL]),(4,NULL),(5,[-1])").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,l FROM t ORDER BY l NULLS LAST").unwrap()else{panic!("rows")};
        let list=|v:Vec<Option<i64>>|Value::BigIntList(v.into());
        assert_eq!(rows,vec![vec![Value::Integer(2),list(vec![])],vec![Value::Integer(5),list(vec![Some(-1)])],vec![Value::Integer(3),list(vec![Some(1),None])],vec![Value::Integer(1),list(vec![None])],vec![Value::Integer(4),Value::Null]]);
        db.execute("CREATE TABLE out AS SELECT l FROM t WHERE l=[1,NULL]").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigIntList][..]));
        assert!(db.execute("INSERT INTO t VALUES (6,[9223372036854775808])").is_err());
        assert!(db.execute("SELECT SUM(l) FROM t").is_err());
    }
}

#[cfg(test)]
mod array_sql_tests{
    use super::*;
    #[test]
    fn fixed_dimension_insert_cast_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,a BIGINT[3])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[1,NULL,3]),(2,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (3,[1,2])").is_err());
        assert!(db.execute("UPDATE t SET a=[1] WHERE id=1").is_err());
        assert!(db.execute("CREATE TABLE invalid(a BIGINT[0])").is_err());
        assert!(db.execute("CREATE TABLE invalid(a BIGINT[65537])").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT a[3],list_sum(a),TRY_CAST(a AS BIGINT[2]),CAST(a AS BIGINT[]) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(4),Value::Null,Value::BigIntList(vec![Some(1),None,Some(3)].into())],vec![Value::Null;4]]);
        db.execute("CREATE TABLE out AS SELECT a,CAST(a AS BIGINT[]) AS l FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigIntArray(3),LogicalType::BigIntList][..]));
    }
}

#[cfg(test)]
mod text_sequence_sql_tests{
    use super::*;
    #[test]
    fn varchar_arrays_and_lists(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l VARCHAR[],a VARCHAR[2])").unwrap();
        db.execute("INSERT INTO t VALUES (1,['a',NULL,''],['ü','O''Brien']),(2,[],[NULL,NULL]),(3,NULL,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (4,[],['a'])").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT length(l),l[1],a[-1] FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Text("a".into()),Value::Text("O'Brien".into())],vec![Value::Integer(0),Value::Null,Value::Null],vec![Value::Null;3]]);
        db.execute("CREATE TABLE out AS SELECT l,a FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::TextList,LogicalType::TextArray(2)][..]));
    }
}

#[cfg(test)]
mod bool_sequence_sql_tests{
    use super::*;
    #[test]
    fn boolean_lists_and_fixed_arrays(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BOOLEAN[],a BOOLEAN[3])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[true,false,NULL],[true,NULL,false]),(2,[],[NULL,NULL,NULL]),(3,NULL,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (4,[],[true])").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT length(l),a[-1],list_contains(l,false),list_min(l),list_max(l),list_sort(l),list_distinct(l) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let list=|v:Vec<Option<bool>>|Value::BoolList(v.into());
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Boolean(false),Value::Boolean(true),Value::Boolean(false),Value::Boolean(true),list(vec![Some(false),Some(true),None]),list(vec![Some(false),Some(true)])],vec![Value::Integer(0),Value::Null,Value::Boolean(false),Value::Null,Value::Null,list(vec![]),list(vec![])],vec![Value::Null;7]]);
        db.execute("CREATE TABLE out AS SELECT l,a FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BoolList,LogicalType::BoolArray(3)][..]));
    }
}

#[cfg(test)]
mod floating_sequence_sql_tests{
    use super::*;
    #[test]
    fn floating_sequences_and_precision_cast(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l DOUBLE[],a FLOAT[2])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[2.5,NULL,-1.25],[0.5,2.0]),(2,[],[NULL,NULL]),(3,NULL,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (4,[],[1.0])").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT length(l),l[-1],list_min(l),list_max(a),CAST(a AS DOUBLE[]) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(3),Value::float(-1.25),Value::float(-1.25),Value::float(2.0),Value::FloatList(vec![Some(crate::numeric::double_key(0.5)),Some(crate::numeric::double_key(2.0))].into())]);
        assert_eq!(rows[2],vec![Value::Null;5]);
        db.execute("CREATE TABLE out AS SELECT l,a FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::DoubleList,LogicalType::FloatArray(2)][..]));
    }
}

#[cfg(test)]
mod decimal_sequence_sql_tests{
    use super::*;
    #[test]
    fn decimal_precision_dimension_and_projection(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l DECIMAL(38,2)[],a DECIMAL(8,2)[2])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[999999999999999999999999999999999999.99,NULL,-1.25],[0.5,2.0]),(2,[],[NULL,NULL]),(3,NULL,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (4,[],[1.0])").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT length(l),l[-1],list_min(l),list_max(a),CAST(a AS DECIMAL(38,2)[]) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let d=crate::numeric::DecimalType::new(38,2).unwrap();
        let small=crate::numeric::DecimalType::new(8,2).unwrap();
        let val=|t,n|crate::numeric::Decimal::from_scaled(t,n).unwrap();
        assert_eq!(rows[0],vec![Value::Integer(3),Value::Decimal(val(d,-125)),Value::Decimal(val(d,-125)),Value::Decimal(val(small,200)),Value::DecimalList(vec![Some(val(d,50)),Some(val(d,200))].into())]);
        assert_eq!(rows[2],vec![Value::Null;5]);
        db.execute("CREATE TABLE out AS SELECT l,a FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::DecimalList(d),LogicalType::DecimalArray(small,2)][..]));
    }
}


#[cfg(test)]
mod native_bitstring_sql_tests{
    use super::*;
    #[test]
    fn typed_projection_and_aggregation(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],b BIT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,[-2,NULL,0,3],'010','101'),(2,[],'1','bad'),(3,[NULL],NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT b,CAST(b AS VARCHAR),TRY_CAST(s AS BITSTRING),list_bitstring_agg(l),list_aggregate(l,'bitstring_agg',-3,4) FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let bit=|s:&str|Value::BitString(crate::bitstring::BitString::parse(s).unwrap().into_bytes().into());
        assert_eq!(rows[0],vec![bit("010"),Value::Text("010".into()),bit("101"),bit("101001"),bit("01010010")]);
        assert_eq!(rows[1],vec![bit("1"),Value::Text("1".into()),Value::Null,Value::Null,Value::Null]);
        assert_eq!(rows[2],vec![Value::Null;5]);
        db.execute("CREATE TABLE out AS SELECT list_bitstring_agg(l) AS bits FROM t").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BitString][..]));
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM t WHERE b<'1' ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)]]);
        assert!(db.execute("SELECT list_bitstring_agg(l,-1,3) FROM t").is_err());
    }
    #[test]
    fn checkpoint_roundtrip_bitstring(){
        let mut db=Database::default();
        db.execute("CREATE TABLE bits(b BIT DEFAULT '101')").unwrap();
        db.execute("INSERT INTO bits VALUES ('001'),(NULL),('1')").unwrap();
        let path=std::env::temp_dir().join(format!("rustedduck-bitstring-{}-{:?}.db",std::process::id(),std::thread::current().id()));
        db.checkpoint(&path).unwrap();
        let mut restored=Database::open(&path,crate::database::Limits::default()).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(restored.column_types("bits"),Some(&[LogicalType::BitString][..]));
        assert_eq!(restored.execute("SELECT CAST(b AS VARCHAR) FROM bits ORDER BY b").unwrap(),db.execute("SELECT CAST(b AS VARCHAR) FROM bits ORDER BY b").unwrap());
    }
}


#[cfg(test)]
mod native_map_sql_tests{
    use super::*;
    #[test]
    fn histogram_projection_and_checkpoint(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id INTEGER,l BIGINT[],s VARCHAR[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[3,1,3,NULL],['z','a','z']),(2,[],[]),(3,[NULL],[NULL]),(4,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT list_histogram(l),cardinality(list_histogram(l)),list_aggregate(s,'histogram') FROM t ORDER BY id").unwrap()else{panic!("rows")};
        let ty=LogicalType::map_type(LogicalType::BigInt,LogicalType::UBigInt).unwrap();
        let LogicalType::Map(k,v)=ty else{panic!("map type")};
        let Value::Map(a,b,bytes)=&rows[0][0]else{panic!("map value")};
        assert_eq!((*a,*b),(k,v));
        assert_eq!(crate::nested::format_catalog_map(*a,*b,bytes).unwrap(),"{1=1, 3=2}");
        assert_eq!(rows[0][1],Value::Integer(2));
        for row in &rows[1..]{assert_eq!(*row,vec![Value::Null;3]);}
        db.execute("CREATE TABLE h AS SELECT list_histogram(l) AS h FROM t").unwrap();
        assert_eq!(db.column_types("h"),Some(&[ty][..]));
        let path=std::env::temp_dir().join(format!("rustedduck-map-{}-{:?}.db",std::process::id(),std::thread::current().id()));
        db.checkpoint(&path).unwrap();
        let mut restored=Database::open(&path,Limits::default()).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(restored.column_types("h"),Some(&[ty][..]));
        let ResultSet::Rows{rows:after,..}=restored.execute("SELECT h FROM h").unwrap()else{panic!("rows")};
        let ResultSet::Rows{rows:before,..}=db.execute("SELECT h FROM h").unwrap()else{panic!("rows")};
        assert_eq!(after,before);
    }
    #[test]
    fn map_constructor_preserves_order_and_checks_keys(){
        let mut db=Database::default();
        db.execute("CREATE TABLE m(id INTEGER,k BIGINT[],v VARCHAR[])").unwrap();
        db.execute("INSERT INTO m VALUES (1,[3,1],['z',NULL]),(2,[],[]),(3,NULL,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT map(k,v) FROM m ORDER BY id").unwrap()else{panic!("rows")};
        let Value::Map(k,v,b)=&rows[0][0]else{panic!("map")};
        assert_eq!(crate::nested::format_catalog_map(*k,*v,b).unwrap(),"{3=z, 1=NULL}");
        let Value::Map(k,v,b)=&rows[1][0]else{panic!("map")};
        assert_eq!(crate::nested::format_catalog_map(*k,*v,b).unwrap(),"{}");
        assert_eq!(rows[2][0],Value::Null);
        db.execute("CREATE TABLE out(h MAP(BIGINT,VARCHAR))").unwrap();
        db.execute("INSERT INTO out SELECT map(k,v) FROM m").unwrap();
        assert!(db.execute("SELECT map([1,1],['a','b']) FROM m").is_err());
        assert!(db.execute("SELECT map([NULL],['a']) FROM m").is_err());
        assert!(db.execute("SELECT map([1,2],['a']) FROM m").is_err());
    }
}


fn valid_type_alias_name(key:&str)->bool{
    let Some((_,name))=sql::object_parts(key)else{return false;};
    name.len()<=255&&sql::catalog_identifier(name)&&
        LogicalType::parse(name).is_none()&&!matches!(name,"tuple"|"struct"|"union"|"enum"|"map"|"decimal"|"numeric"|"time"|"timestamp"|"double"|"json")
}

#[cfg(test)]
mod named_type_catalog_tests{
    use super::*;
    #[test]
    fn named_types_transaction_and_dependencies(){
        let mut db=Database::default();
        db.execute("CREATE TYPE mood AS ENUM('z','a')").unwrap();
        db.execute("CREATE TYPE payload AS STRUCT(state mood,values BIGINT[])").unwrap();
        db.execute("CREATE TABLE t(id BIGINT,m mood,p payload)").unwrap();
        db.execute("INSERT INTO t(id,m) VALUES (1,'a')").unwrap();
        assert!(db.execute("DROP TYPE mood").is_err());
        assert!(db.execute("DROP TYPE payload").is_err());
        db.execute("BEGIN").unwrap();
        db.execute("CREATE TYPE temporary_type AS ENUM('x')").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert!(db.execute("CREATE TABLE x(v temporary_type)").is_err());
        db.execute("DROP TABLE t").unwrap();
        db.execute("DROP TYPE payload").unwrap();
        db.execute("DROP TYPE mood").unwrap();
        db.execute("DROP TYPE IF EXISTS mood").unwrap();
        assert!(db.execute("CREATE TABLE x(v mood)").is_err());
    }
}


#[cfg(test)]
mod digest_binary_compatibility_tests{
    use super::*;
    #[test]
    fn duckdb_digest_functions_on_text_blob_null_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE digests(id INTEGER,s VARCHAR,b BLOB)").unwrap();
        db.execute(r"INSERT INTO digests VALUES (1,'abc','abc'),(2,'',''),(3,NULL,NULL),(4,'abc','abc'),(5,'🦆','\xF0\x9F\xA6\x86')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,md5(s),md5(b),sha1(s),sha256(b),strlen(s),unicode(s) FROM digests ORDER BY id").unwrap()else{panic!("rows")};
        let text=|s:&str|Value::Text(s.into());
        let v=vec![text("900150983cd24fb0d6963f7d28e17f72"),text("900150983cd24fb0d6963f7d28e17f72"),
            text("a9993e364706816aba3e25717850c26c9cd0d89d"),
            text("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),Value::Integer(3),Value::Integer(97)];
        assert_eq!(&rows[0][1..],v.as_slice());
        assert_eq!(&rows[3][1..],v.as_slice());
        assert_eq!(&rows[2][1..],vec![Value::Null;6].as_slice());
        assert_eq!(rows[1][6],Value::Integer(-1));
        assert_eq!(rows[4][5],Value::Integer(4));
        assert_eq!(rows[4][6],Value::Integer(129414));
        assert_eq!(rows[4][4],text("d7a5c5e0d1d94c32218539e7e47d4ba9c3c7b77d61332fb60d633dde89e473fb"));
        db.execute("CREATE TABLE digest_out AS SELECT md5(b) AS m,sha1(s) AS h,sha256(b) AS q,strlen(s) AS n,ord(s) AS cp FROM digests").unwrap();
        assert_eq!(db.column_types("digest_out"),Some(&[LogicalType::Varchar,LogicalType::Varchar,LogicalType::Varchar,LogicalType::BigInt,LogicalType::Integer][..]));
        assert!(db.execute("SELECT md5(id) FROM digests").is_err());
    }
    #[test]
    fn binary_text_roundtrip_aliases_and_nulls(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT bin('Aa'),to_binary('Aa'),unbin('101'),from_binary('00000000'),ascii('Ω'),ord('â'),strlen(NULL),sha256(NULL)").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Text("0100000101100001".into()),Value::Text("0100000101100001".into()),
            Value::Blob(vec![5].into()),Value::Blob(vec![0].into()),Value::Integer(937),Value::Integer(226),Value::Null,Value::Null]]);
        assert!(db.execute("SELECT unbin('102')").is_err());
    }
}


#[cfg(test)]
mod trim_concat_compatibility_tests{
    use super::*;
    #[test]
    fn text_concat_and_trim_sql_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE tr(id INTEGER,s VARCHAR,t VARCHAR)").unwrap();
        db.execute("INSERT INTO tr VALUES (1,'ääabcöö','äö'),(2,'  Rusted  ','Duck'),(3,NULL,'x'),(4,'a',NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,trim(s,t),ltrim(s,t),rtrim(s,t),s || t FROM tr ORDER BY id").unwrap()else{panic!("rows")};
        let text=|s:&str|Value::Text(s.into());
        assert_eq!(rows[0],vec![Value::Integer(1),text("abc"),text("abcöö"),text("ääabc"),text("ääabcööäö")]);
        assert_eq!(rows[1],vec![Value::Integer(2),text("  Rusted  "),text("  Rusted  "),text("  Rusted  "),text("  Rusted  Duck")]);
        assert_eq!(&rows[2][1..],vec![Value::Null;4].as_slice());
        assert_eq!(&rows[3][1..],vec![Value::Null;4].as_slice());
        let ResultSet::Rows{rows,..}=db.execute("SELECT trim('  abc  '),ltrim('  abc  '),rtrim('  abc  '),'Rusted' || 'Duck','a' || NULL,NULL || 'a'").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![text("abc"),text("abc  "),text("  abc"),text("RustedDuck"),Value::Null,Value::Null]]);
        db.execute("CREATE TABLE tr_out AS SELECT trim(s) AS a,s || t AS b FROM tr").unwrap();
        assert_eq!(db.column_types("tr_out"),Some(&[LogicalType::Varchar,LogicalType::Varchar][..]));
        assert!(db.execute("SELECT trim('a','b','c')").is_err());
    }
}


#[cfg(test)]
mod native_string_processing_sql_tests{
    use super::*;
    fn text(s:&str)->Value{Value::Text(s.into())}
    #[test]
    fn native_string_functions_in_scalar_queries(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT upper('äbc'),lcase('ÄBC'),replace('aba','a','xy'),translate('abcd','abc','XY'),substring('a🦆bc',2,2),substr('a🦆bc',-2),left('a🦆bc',2),right('a🦆bc',2),lpad('x',4,'äb'),rpad('abc',2,'x'),repeat('ä',3),reverse('a🦆b'),instr('ä🦆x','x'),strpos('abc','z'),chr(129414)").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![text("ÄBC"),text("äbc"),text("xybxy"),text("XYd"),text("🦆b"),text("bc"),text("a🦆"),text("bc"),text("äbäx"),text("ab"),text("äää"),text("b🦆a"),Value::Integer(3),Value::Integer(0),text("🦆")]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT concat('a',NULL,'b'),concat_ws(',', 'a',NULL,'','b'),concat_ws(NULL,'a'),upper(NULL),substring('abc',NULL),repeat('a',NULL),split_part('a;b;c',';',2),split_part('a;b',';',3)").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![text("ab"),text("a,,b"),Value::Null,Value::Null,Value::Null,Value::Null,text("b"),text("")]]);
        assert!(db.execute("SELECT repeat('x',9223372036854775807)").is_err());
        assert!(db.execute("SELECT replace('a','b')").is_err());
    }
    #[test]
    fn column_inputs_list_projection_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE st(id INTEGER,s VARCHAR,sep VARCHAR,n INTEGER)").unwrap();
        db.execute("INSERT INTO st VALUES (1,'a;;b;',';',2),(2,'ä🦆','',1),(3,NULL,';',1),(4,'a;;b;',';',2)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,string_split(s,sep),split_part(s,sep,n),substring(s,n),concat_ws(sep,s,'z') FROM st ORDER BY id").unwrap()else{panic!("rows")};
        let list=|v:&[&str]|Value::TextList(v.iter().map(|&s|Some(std::sync::Arc::<str>::from(s))).collect::<Vec<_>>().into());
        assert_eq!(rows[0],vec![Value::Integer(1),list(&["a","","b",""]),text(""),text(";;b;"),text("a;;b;;z")]);
        assert_eq!(rows[1],vec![Value::Integer(2),list(&["ä","🦆"]),text("ä"),text("ä🦆"),text("ä🦆z")]);
        assert_eq!(rows[2],vec![Value::Integer(3),Value::Null,Value::Null,Value::Null,text("z")]);
        assert_eq!(&rows[0][1..],&rows[3][1..]);
        db.execute("CREATE TABLE st_out AS SELECT split(s,sep) AS parts,upper(s) AS u,strpos(s,sep) AS p FROM st").unwrap();
        assert_eq!(db.column_types("st_out"),Some(&[LogicalType::TextList,LogicalType::Varchar,LogicalType::BigInt][..]));
        let ResultSet::Rows{rows,..}=db.execute("SELECT parts FROM st_out").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![list(&["a","","b",""])]);
    }
}


#[cfg(test)]
mod native_similarity_url_sql_tests{
    use super::*;
    #[test]
    fn duckdb_documented_distances_scores_and_cutoffs(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT levenshtein('duck','db'),editdist3('kitten','sitting'),damerau_levenshtein('duckdb','udckbd'),hamming('duck','luck'),mismatches('abc','axc'),jaccard('duck','luck'),jaro_similarity('duck','duckdb'),jaro_winkler_similarity('duck','duckdb'),jaro_similarity('duck','duckdb',0.9),jaro_winkler_similarity('duck','duckdb',1),levenshtein(NULL,'x'),jaro_similarity('a','a',NULL)").unwrap()else{panic!("rows")};
        let row=&rows[0];
        assert_eq!(&row[..5],&[Value::Integer(3),Value::Integer(3),Value::Integer(2),Value::Integer(1),Value::Integer(1)]);
        for (i,v) in [(5,0.6),(6,8.0/9.0),(7,14.0/15.0),(8,0.0),(9,0.0)]{
            assert!((row[i].as_float().unwrap()-v).abs()<1e-12);
        }
        assert_eq!(&row[10..],&[Value::Null,Value::Null]);
        assert!(db.execute("SELECT hamming('a','ab')").is_err());
    }
    #[test]
    fn url_roundtrip_columns_and_typed_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE urls(id INTEGER,s VARCHAR,t VARCHAR,c DOUBLE)").unwrap();
        db.execute("INSERT INTO urls VALUES (1,'duck','luck',0.5),(2,'https://duckdb.org/ä','duck',0.9),(3,NULL,NULL,NULL),(4,'duck','luck',0.5)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,url_decode(url_encode(s)),jaro_similarity(s,t,c),jaccard(s,t) FROM urls ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0][1],Value::Text("duck".into()));
        assert_eq!(rows[1][1],Value::Text("https://duckdb.org/ä".into()));
        assert_eq!(&rows[2][1..],&[Value::Null,Value::Null,Value::Null]);
        assert_eq!(&rows[0][1..],&rows[3][1..]);
        db.execute("CREATE TABLE urls_out AS SELECT levenshtein(s,t) AS d,jaccard(s,t) AS j,url_encode(s) AS u FROM urls").unwrap();
        assert_eq!(db.column_types("urls_out"),Some(&[LogicalType::BigInt,LogicalType::Double,LogicalType::Varchar][..]));
        assert!(db.execute("SELECT url_decode('%FF')").is_err());
    }
}


#[cfg(test)]
mod native_unicode_sql_tests{
    use super::*;
    fn text(s:&str)->Value{Value::Text(s.into())}
    #[test]
    fn canonical_unicode_and_grapheme_sql(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT nfc_normalize('a\u{308}'),strip_accents('mühleisen'),strip_accents('großmøller'),length_grapheme('🦆🤦🏼‍♂️🤦🏽‍♀️🦆'),substring_grapheme('🦆🤦🏼‍♂️🤦🏽‍♀️🦆',3,2),left_grapheme('a\u{308}b',1),right_grapheme('🇩🇪🇫🇷',1),regexp_escape('https://duckdb.org')").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![text("ä"),text("muhleisen"),text("großmøller"),Value::Integer(4),text("🤦🏽‍♀️🦆"),text("a\u{308}"),text("🇫🇷"),text(r"https\:\/\/duckdb\.org")]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT nfc_normalize(NULL),strip_accents(NULL),length_grapheme(NULL),substring_grapheme('abc',NULL),left_grapheme('abc',NULL),right_grapheme(NULL,2),regexp_escape(NULL)").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Null;7]]);
    }
    #[test]
    fn unicode_column_inputs_and_typed_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE unicode_t(id INTEGER,s VARCHAR,n INTEGER)").unwrap();
        db.execute("INSERT INTO unicode_t VALUES (1,'a\u{308}b',1),(2,'äb',2),(3,NULL,1),(4,'a\u{308}b',1)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,nfc_normalize(s),strip_accents(s),length_grapheme(s),substring_grapheme(s,n),left_grapheme(s,n) FROM unicode_t ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(1),text("äb"),text("ab"),Value::Integer(2),text("a\u{308}b"),text("a\u{308}")]);
        assert_eq!(rows[1],vec![Value::Integer(2),text("äb"),text("ab"),Value::Integer(2),text("b"),text("äb")]);
        assert_eq!(&rows[2][1..],vec![Value::Null;5].as_slice());
        assert_eq!(&rows[0][1..],&rows[3][1..]);
        db.execute("CREATE TABLE unicode_out AS SELECT nfc_normalize(s) AS canonical, length_grapheme(s) AS graphemes, substring_grapheme(s,n) AS part FROM unicode_t").unwrap();
        assert_eq!(db.column_types("unicode_out"),Some(&[LogicalType::Varchar,LogicalType::BigInt,LogicalType::Varchar][..]));
        assert!(db.execute("SELECT substring_grapheme('abc')").is_err());
    }
}


#[cfg(test)]
mod native_numeric_scalar_sql_tests{
    use super::*;
    #[test]
    fn exact_integer_functions_and_errors(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT abs(-42),sign(-349),gcd(-84,30),lcm(-21,6),mod(-7,3),factorial(0),factorial(10),round(125,-1),round_even(125,-1),round_even(-125,-1),gcd(NULL,3),mod(1,0)").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(42),Value::Integer(-1),Value::Integer(6),
            Value::Integer(42),Value::Integer(-1),Value::Integer(1),Value::Integer(3628800),
            Value::Integer(130),Value::Integer(120),Value::Integer(-120),Value::Null,Value::Null]]);
        assert!(db.execute("SELECT factorial(34)").is_err());
        assert!(db.execute("SELECT factorial(-1)").is_err());
        assert!(db.execute("SELECT abs(CAST('-9223372036854775808' AS BIGINT))").is_err());
    }
    #[test]
    fn floating_functions_and_typed_results(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT sqrt(9),pow(2,10),cbrt(27),exp(0),ln(1),log2(8),log10(100),sin(0),cos(0),atan2(0,1),round(CAST('-2.5' AS DOUBLE)),round_even(CAST('2.5' AS DOUBLE),0),isnan(CAST('NaN' AS DOUBLE)),isinf(CAST('Infinity' AS DOUBLE)),isfinite(CAST('Infinity' AS DOUBLE))").unwrap()else{panic!("rows")};
        for (i,v) in [3.0,1024.0,3.0,1.0,0.0,3.0,2.0,0.0,1.0,0.0,-3.0,2.0].iter().enumerate(){
            assert!((rows[0][i].as_float().unwrap()-v).abs()<1e-12);
        }
        assert_eq!(&rows[0][12..],&[Value::Boolean(true),Value::Boolean(true),Value::Boolean(false)]);
        assert!(db.execute("SELECT sqrt(-1)").is_err());
        assert!(db.execute("SELECT ln(0)").is_err());
        db.execute("CREATE TABLE nums(id INTEGER,x DOUBLE,y BIGINT,d DECIMAL(20,3))").unwrap();
        db.execute("INSERT INTO nums VALUES (1,9,-12,-12.345),(2,9,-12,-12.345),(3,NULL,NULL,NULL)").unwrap();
        db.execute("CREATE TABLE nums_out AS SELECT sqrt(x) AS root,abs(y) AS magnitude,sign(y) AS direction,abs(d) AS exact_value,round(d,2) AS rounded FROM nums").unwrap();
        let t=db.column_types("nums_out").unwrap();
        assert_eq!(&t[..4],&[LogicalType::Double,LogicalType::BigInt,LogicalType::TinyInt,LogicalType::Decimal(crate::numeric::DecimalType::new(20,3).unwrap())]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT root,magnitude,direction,exact_value,rounded FROM nums_out").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],rows[1]);
        assert_eq!(rows[0][0],Value::float(3.0));
        assert_eq!(rows[0][1],Value::Integer(12));
        assert_eq!(rows[0][2],Value::Integer(-1));
        assert!(matches!(rows[0][3],Value::Decimal(v) if v.coefficient()==12345));
        assert!(matches!(rows[0][4],Value::Decimal(v) if v.coefficient()== -1235));
        assert_eq!(rows[2],vec![Value::Null;5]);
    }
    #[test]
    fn exact_decimal_halfway_and_negative_scale(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT round(2.5),round_even(2.5,0),round(-2.5),round_even(-2.5,0),floor(-1.23),ceil(-1.23),trunc(-1.23),round(125.0,-1)").unwrap()else{panic!("rows")};
        for (i,c) in [3,2,-3,-2,-2,-1,-1,130].iter().enumerate(){
            assert!(matches!(rows[0][i],Value::Decimal(v) if v.coefficient()==*c));
        }
    }
}


#[cfg(test)]
mod extended_numeric_operator_sql_tests{
    use super::*;
    #[test]
    fn arithmetic_operator_precedence_and_exact_division(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT 5 / 2, 5 // 2, divide(-7,3), -7 % 3, 10 + 3 * 2 ^ 2, 2 ** 3, (2 ^ 3) ^ 2, 16 // 2 * 3, 1 // 0, 1 % 0").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::float(2.5),Value::Integer(2),Value::Integer(-2),Value::Integer(-1),
            Value::float(22.0),Value::float(8.0),Value::float(64.0),Value::Integer(24),Value::Null,Value::Null]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST('170141183460469231731687303715884105727' AS HUGEINT) // CAST(2 AS HUGEINT), CAST('340282366920938463463374607431768211455' AS UHUGEINT) % CAST(10 AS UHUGEINT)").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(i128::MAX/2),Value::Unsigned(5)]);
        assert!(db.execute("SELECT CAST('-9223372036854775808' AS BIGINT) // CAST(-1 AS BIGINT)").is_err());
    }
    #[test]
    fn floating_division_gamma_and_nextafter(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT pi(),gamma(5.5),lgamma(2),fdiv(-7,3),fmod(-7,3),nextafter(CAST(1 AS FLOAT),CAST(2 AS FLOAT)),nextafter(CAST(1 AS DOUBLE),CAST(2 AS DOUBLE)),isinf(1 / 0),isnan(0 / 0)").unwrap()else{panic!("rows")};
        for (i,want) in [std::f64::consts::PI,52.34277778455352,0.0,-2.0,-1.0,
            f64::from(f32::from_bits(1.0f32.to_bits()+1)),f64::from_bits(1.0f64.to_bits()+1)].into_iter().enumerate(){
            let actual=rows[0][i].as_float().unwrap();
            if i==1{assert!((actual-want).abs()<1e-12);}else{assert_eq!(actual.to_bits(),want.to_bits());}
        }
        assert_eq!(&rows[0][7..],&[Value::Boolean(true),Value::Boolean(true)]);
        db.execute("CREATE TABLE nexts AS SELECT nextafter(CAST(1 AS FLOAT),CAST(2 AS FLOAT)) AS f,nextafter(CAST(1 AS DOUBLE),CAST(2 AS DOUBLE)) AS d,pi() AS p").unwrap();
        assert_eq!(db.column_types("nexts"),Some(&[LogicalType::Float,LogicalType::Double,LogicalType::Double][..]));
    }
    #[test]
    fn typed_extrema_ignore_null_and_preserve_wide_values(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT greatest(3,NULL,4,2),least(3,NULL,4,2),greatest(NULL,NULL),least(CAST('NaN' AS DOUBLE),CAST(2 AS DOUBLE)),greatest(CAST('170141183460469231731687303715884105726' AS HUGEINT),CAST('170141183460469231731687303715884105727' AS HUGEINT))").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(4),Value::Integer(2),Value::Null,Value::float(2.0),Value::Integer(i128::MAX)]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT greatest(CAST('9.99' AS DECIMAL(20,2)),CAST('9.98' AS DECIMAL(20,2))), CAST('7.25' AS DECIMAL(20,2)) % CAST('2.00' AS DECIMAL(20,2))").unwrap()else{panic!("rows")};
        assert!(matches!(rows[0][0],Value::Decimal(v) if v.coefficient()==999));
        assert!(matches!(rows[0][1],Value::Decimal(v) if v.coefficient()==125));
    }
}


#[cfg(test)]
mod conditional_expression_sql_tests{
    use super::*;
    #[test]
    fn lazy_branch_selection_and_null_semantics(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT CASE WHEN TRUE THEN 7 WHEN sqrt(-1)=0.0 THEN 8 ELSE 9 END, IF(FALSE,sqrt(-1),sqrt(4)), COALESCE(CAST(3 AS DOUBLE),sqrt(-1)), IFNULL(NULL,'Duck'), NULLIF(7,7), NULLIF(7,NULL), CASE WHEN NULL THEN 1 ELSE 2 END, CASE WHEN FALSE THEN 1 END").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Integer(7),Value::float(2.0),Value::float(3.0),
            Value::Text("Duck".into()),Value::Null,Value::Integer(7),Value::Integer(2),Value::Null]);
        assert!(db.execute("SELECT IF(TRUE,sqrt(-1),sqrt(4))").is_err());
        assert!(db.execute("SELECT COALESCE(CAST(NULL AS DOUBLE),sqrt(-1))").is_err());
    }
    #[test]
    fn simple_case_order_and_null_keys(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT CASE 2 WHEN 1 THEN 'a' WHEN 2 THEN 'b' WHEN 2 THEN 'c' END, CASE NULL WHEN NULL THEN 1 ELSE 2 END, CASE 'x' WHEN 'y' THEN 1 END, CASE 1 WHEN 1 THEN sqrt(4) WHEN sqrt(-1) THEN sqrt(-1) END").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Text("b".into()),Value::Integer(2),Value::Null,Value::float(2.0)]);
    }
    #[test]
    fn filtered_rows_nested_cases_and_wide_outputs(){
        let mut db=Database::default();
        db.execute("CREATE TABLE cond(id INTEGER,flag BOOLEAN,x DOUBLE,d DECIMAL(20,2))").unwrap();
        db.execute("INSERT INTO cond VALUES (1,TRUE,4,12.34),(2,FALSE,-1,NULL),(3,NULL,-1,56.78),(4,TRUE,9,90.12)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,CASE WHEN flag THEN sqrt(x) ELSE CAST(0 AS DOUBLE) END,IFNULL(d,CAST('1.23' AS DECIMAL(20,2))),CASE id WHEN 2 THEN 'b' WHEN 4 THEN 'd' ELSE 'c' END FROM cond WHERE id>1 ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows.len(),3);
        assert_eq!(rows[0][0],Value::Integer(2));
        assert_eq!(rows[0][1],Value::float(0.0));
        assert!(matches!(rows[0][2],Value::Decimal(v) if v.coefficient()==123));
        assert_eq!(rows[1][1],Value::float(0.0));
        assert!(matches!(rows[1][2],Value::Decimal(v) if v.coefficient()==5678));
        assert_eq!(rows[2][1],Value::float(3.0));
        assert_eq!(rows[2][3],Value::Text("d".into()));
        db.execute("CREATE TABLE cond_out AS SELECT IF(flag,d,CAST('0.00' AS DECIMAL(20,2))) AS amount,COALESCE(flag,FALSE) AS valid FROM cond").unwrap();
        assert_eq!(db.column_types("cond_out"),Some(&[LogicalType::Decimal(crate::numeric::DecimalType::new(20,2).unwrap()),LogicalType::Boolean][..]));
    }
    #[test]
    fn typeof_is_bound_without_value_execution(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT typeof(42),typeof('Duck'),typeof(sqrt(-1)),typeof(CAST('1.23' AS DECIMAL(20,2))),typeof(CAST(NULL AS BIGINT)),typeof(string_split('a,b',',')),typeof(NULL)").unwrap()else{panic!("rows")};
        assert_eq!(rows[0],["INTEGER","VARCHAR","DOUBLE","DECIMAL(20,2)","BIGINT","VARCHAR[]","\"NULL\""].iter().map(|&s|Value::Text(s.into())).collect::<Vec<_>>());
    }
}


// Statement/transaction clock is not durable catalog state. SELECT
// materialization freezes its output before CTAS/INSERT SELECT WAL
// admission. Nested SELECT inherits the same captured instant.
fn wall_clock_micros()->Result<i64,String>{
    use std::time::{SystemTime,UNIX_EPOCH};
    let micros=match SystemTime::now().duration_since(UNIX_EPOCH){
        Ok(d)=>i128::try_from(d.as_micros()).map_err(|_|"system clock overflow")?,
        Err(e)=>-i128::try_from(e.duration().as_micros()).map_err(|_|"system clock overflow")?,
    };
    let value=i64::try_from(micros).map_err(|_|"system clock overflow")?;
    if value==i64::MIN||value==i64::MAX{return Err("system clock overflow".into());}
    Ok(value)
}
thread_local!{
    static ACTIVE_CLOCK:std::cell::Cell<Option<i64>>=const{std::cell::Cell::new(None)};
}
struct ClockScope(Option<i64>);
impl ClockScope{
    fn enter(transaction:Option<i64>)->Result<Self,String>{
        ACTIVE_CLOCK.with(|slot|{
            let previous=slot.get();
            let timestamp=match previous.or(transaction){Some(t)=>t,None=>wall_clock_micros()?};
            slot.set(Some(timestamp));
            Ok(Self(previous))
        })
    }
}
impl Drop for ClockScope{
    fn drop(&mut self){ACTIVE_CLOCK.with(|slot|slot.set(self.0));}
}
fn session_timestamp()->Result<i64,QueryError>{
    ACTIVE_CLOCK.with(|slot|slot.get()).ok_or(QueryError::InvalidBindings)
}

// Session-local state, deliberately absent from snapshots and WAL.
// Scope only SELECT, including source materialization for CTAS/INSERT
// SELECT. Other scalar execution contexts cannot draw random values.
// Nested SELECT restores the enclosing scope on return or unwind.
type RandomState=std::sync::Arc<std::sync::Mutex<Option<u64>>>;
thread_local!{
    static ACTIVE_RANDOM:std::cell::RefCell<Option<RandomState>>=const{std::cell::RefCell::new(None)};
}
struct RandomScope(Option<RandomState>);
impl RandomScope{
    fn enter(state:RandomState)->Self{
        Self(ACTIVE_RANDOM.with(|slot|slot.replace(Some(state))))
    }
}
impl Drop for RandomScope{
    fn drop(&mut self){ACTIVE_RANDOM.with(|slot|{slot.replace(self.0.take());});}
}
fn session_random_state()->Result<RandomState,QueryError>{
    ACTIVE_RANDOM.with(|slot|slot.borrow().clone()).ok_or(QueryError::InvalidBindings)
}
fn session_setseed(seed:f64)->Result<(),QueryError>{
    if !seed.is_finite()||!(-1.0..=1.0).contains(&seed){
        return Err(QueryError::ScalarData("SETSEED requires a finite value between -1 and 1".into()));
    }
    let state=session_random_state()?;
    let mut state=state.lock().map_err(|_|QueryError::Storage("random session lock poisoned".into()))?;
    // Canonicalize signed zero. This is a stable RustedDuck mapping;
    // DuckDB does not promise a portable identical PRNG sequence.
    *state=Some(if seed==0.0{0}else{seed.to_bits()});
    Ok(())
}
fn session_random()->Result<f64,QueryError>{
    let state=session_random_state()?;
    let mut state=state.lock().map_err(|_|QueryError::Storage("random session lock poisoned".into()))?;
    let x=match *state{
        Some(x)=>x,
        None=>{
            let mut bytes=[0u8;8];
            getrandom::getrandom(&mut bytes).map_err(|_|QueryError::Storage("OS entropy unavailable".into()))?;
            u64::from_le_bytes(bytes)
        }
    };
    // SplitMix64: uniform 53-bit binary64 fraction in [0,1).
    // For simulation only, not a cryptographic random generator.
    let next=x.wrapping_add(0x9e3779b97f4a7c15);
    *state=Some(next);
    let mut z=next;
    z=(z^(z>>30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z=(z^(z>>27)).wrapping_mul(0x94d049bb133111eb);
    z^=z>>31;
    Ok((z>>11) as f64*(1.0/9007199254740992.0))
}
fn session_uuid()->Result<u128,QueryError>{
    let _scope=session_random_state()?;
    let mut bytes=[0u8;16];
    getrandom::getrandom(&mut bytes).map_err(|_|QueryError::Storage("OS entropy unavailable".into()))?;
    bytes[6]=(bytes[6]&0x0f)|0x40;
    bytes[8]=(bytes[8]&0x3f)|0x80;
    Ok(u128::from_be_bytes(bytes))
}


#[cfg(test)]
mod volatile_expression_sql_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    #[test]
    fn seeded_sequences_are_reproducible_and_session_local(){
        let mut a=Database::default();
        let mut b=Database::default();
        rows(&mut a,"SELECT setseed(0.5)");
        rows(&mut b,"SELECT setseed(0.5)");
        let first=rows(&mut a,"SELECT random(),random(),random()");
        let second=rows(&mut a,"SELECT random(),random(),random()");
        assert_eq!(first,rows(&mut b,"SELECT random(),random(),random()"));
        assert_eq!(second,rows(&mut b,"SELECT random(),random(),random()"));
        for v in first[0].iter().chain(&second[0]){
            assert!((0.0..1.0).contains(&v.as_float().unwrap()));
        }
        assert_ne!(first[0][0],first[0][1]);
        rows(&mut a,"SELECT setseed(0.5)");
        assert_eq!(first,rows(&mut a,"SELECT random(),random(),random()"));
        assert!(a.execute("SELECT setseed(2)").is_err());
    }
    #[test]
    fn volatile_values_are_not_reused_for_equal_input_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE rng(id INTEGER,x INTEGER)").unwrap();
        db.execute("INSERT INTO rng VALUES (1,1),(2,1),(3,1),(4,1)").unwrap();
        rows(&mut db,"SELECT setseed(0.25)");
        let a=rows(&mut db,"SELECT id,random() FROM rng ORDER BY id");
        let unique=a.iter().map(|r|r[1].clone()).collect::<std::collections::HashSet<_>>();
        assert_eq!(unique.len(),4);
        rows(&mut db,"SELECT setseed(0.25)");
        let b=rows(&mut db,"SELECT id,random() FROM rng ORDER BY id");
        assert_eq!(a,b);
        rows(&mut db,"SELECT setseed(0.25)");
        let _=rows(&mut db,"SELECT IF(FALSE,random(),CAST(0 AS DOUBLE)) FROM rng");
        assert_eq!(rows(&mut db,"SELECT random()")[0][0],a[0][1]);
    }
    #[test]
    fn uuid_v4_native_lanes_and_materialized_type(){
        let mut db=Database::default();
        let values=rows(&mut db,"SELECT uuid(),gen_random_uuid(),uuidv4()");
        for v in &values[0]{
            let Value::Uuid(bits)=v else{panic!("UUID");};
            assert_eq!((*bits>>76)&15,4);
            assert_eq!((*bits>>62)&3,2);
        }
        db.execute("CREATE TABLE uuid_generated AS SELECT uuid() AS id").unwrap();
        assert_eq!(db.column_types("uuid_generated"),Some(&[LogicalType::Uuid][..]));
        assert!(matches!(rows(&mut db,"SELECT id FROM uuid_generated")[0][0],Value::Uuid(_)));
    }
    #[test]
    fn try_catches_only_row_local_data_errors(){
        let mut db=Database::default();
        let a=rows(&mut db,"SELECT TRY(sqrt(-1)),TRY(sqrt(4)),TRY(error('bad value')),TRY(factorial(34))");
        assert_eq!(a[0],vec![Value::Null,Value::float(2.0),Value::Null,Value::Null]);
        assert!(matches!(db.execute("SELECT error('explicit failure')"),
            Err(DatabaseError::Query(QueryError::ScalarData(s))) if s=="explicit failure"));
        assert!(db.execute("SELECT TRY(random())").is_err());
        assert!(db.execute("SELECT TRY(IF(FALSE,random(),0.0))").is_err());
        assert!(db.execute("SELECT TRY(unknown_column)").is_err());
        db.execute("CREATE TABLE bad_values(id INTEGER,x DOUBLE,s VARCHAR)").unwrap();
        db.execute("INSERT INTO bad_values VALUES (1,4,'123'),(2,-1,'bad'),(3,NULL,NULL),(4,9,'456')").unwrap();
        let a=rows(&mut db,"SELECT id,TRY(sqrt(x)),TRY(CAST(s AS BIGINT)) FROM bad_values WHERE id>1 ORDER BY id");
        assert_eq!(a,vec![vec![Value::Integer(2),Value::Null,Value::Null],
            vec![Value::Integer(3),Value::Null,Value::Null],vec![Value::Integer(4),Value::float(3.0),Value::Integer(456)]]);
    }
}


#[cfg(test)]
mod advanced_predicate_sql_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    #[test]
    fn null_safe_equality_and_three_valued_ranges(){
        let mut db=Database::default();
        use Value::{Boolean as B,Null};
        assert_eq!(rows(&mut db,"SELECT NULL IS DISTINCT FROM NULL, NULL IS DISTINCT FROM 1, 1 IS NOT DISTINCT FROM NULL, 1 IS NOT DISTINCT FROM 1, 1 IS DISTINCT FROM 2"),
            vec![vec![B(false),B(true),B(false),B(true),B(true)]]);
        assert_eq!(rows(&mut db,"SELECT 2 BETWEEN 1 AND 3, 2 NOT BETWEEN 1 AND 3, 2 BETWEEN NULL AND 1, 2 BETWEEN 1 AND NULL, 2 NOT BETWEEN NULL AND 1, NULL BETWEEN 1 AND 3, 2 BETWEEN 3 AND 1"),
            vec![vec![B(true),B(false),B(false),Null,B(true),Null,B(false)]]);
        assert_eq!(rows(&mut db,"SELECT 2 IN (1,2,NULL), 3 IN (1,2,NULL), 3 NOT IN (1,2,NULL), 3 NOT IN (1,2), NULL IN (1,2), 3 IN (1,2)"),
            vec![vec![B(true),Null,Null,B(true),Null,B(false)]]);
    }
    #[test]
    fn native_wide_and_dictionary_comparison(){
        let mut db=Database::default();
        use Value::Boolean as B;
        assert_eq!(rows(&mut db,"SELECT CAST('170141183460469231731687303715884105727' AS HUGEINT) IS DISTINCT FROM CAST('170141183460469231731687303715884105726' AS HUGEINT), CAST('9.99' AS DECIMAL(20,2)) BETWEEN CAST('9.98' AS DECIMAL(20,2)) AND CAST('10.00' AS DECIMAL(20,2)), 'b' BETWEEN 'a' AND 'c', 'a' IN ('z','a','b')"),
            vec![vec![B(true),B(true),B(true),B(true)]]);
    }
    #[test]
    fn dynamic_patterns_nulls_and_case_expressions(){
        let mut db=Database::default();
        use Value::{Boolean as B,Null,Integer as I,Text};
        db.execute("CREATE TABLE pred(id INTEGER,s VARCHAR,p VARCHAR,lo INTEGER,hi INTEGER,x INTEGER)").unwrap();
        db.execute("INSERT INTO pred VALUES (1,'Duck','d%',1,4,3),(2,'a_b','a!_b',2,5,1),(3,NULL,'%',1,3,NULL),(4,'abc',NULL,0,9,5)").unwrap();
        let r=rows(&mut db,"SELECT id,s ILIKE p,s LIKE p ESCAPE '!',x BETWEEN lo AND hi,x IN (lo,hi,NULL),CASE WHEN x BETWEEN lo AND hi THEN 'yes' ELSE 'no' END FROM pred ORDER BY id");
        assert_eq!(r,vec![
            vec![I(1),B(true),B(false),B(true),Null,Text("yes".into())],
            vec![I(2),B(false),B(true),B(false),Null,Text("no".into())],
            vec![I(3),Null,Null,Null,Null,Text("no".into())],
            vec![I(4),Null,Null,B(true),Null,Text("yes".into())],
        ]);
        assert_eq!(rows(&mut db,"SELECT '🦆' LIKE '_', 'a_b' LIKE 'a!_b' ESCAPE '!', 'Duck' NOT ILIKE 'd%', 'x' LIKE '%' ESCAPE NULL"),
            vec![vec![B(true),B(true),B(false),Null]]);
    }
    #[test]
    fn literal_where_distinct_uses_two_valued_masks(){
        let mut db=Database::default();
        use Value::Integer as I;
        db.execute("CREATE TABLE pred_filter(id INTEGER,x INTEGER,s VARCHAR)").unwrap();
        db.execute("INSERT INTO pred_filter VALUES (1,NULL,NULL),(2,2,'a'),(3,3,'b')").unwrap();
        assert_eq!(rows(&mut db,"SELECT id FROM pred_filter WHERE x IS DISTINCT FROM 2 ORDER BY id"),vec![vec![I(1)],vec![I(3)]]);
        assert_eq!(rows(&mut db,"SELECT id FROM pred_filter WHERE x IS NOT DISTINCT FROM NULL"),vec![vec![I(1)]]);
        assert_eq!(rows(&mut db,"SELECT id FROM pred_filter WHERE NOT (s IS DISTINCT FROM 'a')"),vec![vec![I(2)]]);
        assert_eq!(rows(&mut db,"SELECT id FROM pred_filter WHERE x IS DISTINCT FROM NULL ORDER BY id"),vec![vec![I(2)],vec![I(3)]]);
        db.execute("CREATE TABLE pred_bool AS SELECT x IS DISTINCT FROM 2 AS d,x BETWEEN 1 AND 3 AS b,x IN (2,3) AS m FROM pred_filter").unwrap();
        assert_eq!(db.column_types("pred_bool"),Some(&[LogicalType::Boolean;3][..]));
    }
}


#[cfg(test)]
mod uncorrelated_subquery_sql_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    #[test]
    fn scalar_cardinality_empty_types_and_nested_queries(){
        let mut db=Database::default();
        db.execute("CREATE TABLE sq(id INTEGER,s VARCHAR)").unwrap();
        db.execute("INSERT INTO sq VALUES (1,'a'),(2,'b'),(3,NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT (SELECT id FROM sq WHERE id=2), (SELECT s FROM sq WHERE id=2), (SELECT id FROM sq WHERE id=99)"),
            vec![vec![Value::Integer(2),Value::Text("b".into()),Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT (SELECT (SELECT CAST(42 AS INTEGER)))"),vec![vec![Value::Integer(42)]]);
        assert!(db.execute("SELECT (SELECT id FROM sq)").is_err());
        assert!(db.execute("SELECT (SELECT id,s FROM sq LIMIT 1)").is_err());
        db.execute("CREATE TABLE sq_out AS SELECT (SELECT id FROM sq WHERE id=99) AS x,(SELECT s FROM sq WHERE id=2) AS y").unwrap();
        assert_eq!(db.column_types("sq_out"),Some(&[LogicalType::Integer,LogicalType::Varchar][..]));
    }
    #[test]
    fn exists_and_empty_quantifiers(){
        let mut db=Database::default();
        db.execute("CREATE TABLE sq(id INTEGER)").unwrap();
        db.execute("INSERT INTO sq VALUES (1),(2),(NULL)").unwrap();
        use Value::{Boolean as B,Null};
        assert_eq!(rows(&mut db,"SELECT EXISTS(SELECT id FROM sq), NOT EXISTS(SELECT id FROM sq WHERE id=99), EXISTS(SELECT id FROM sq LIMIT 0), NULL = ANY(SELECT id FROM sq WHERE id=99), NULL = ALL(SELECT id FROM sq WHERE id=99)"),
            vec![vec![B(true),B(true),B(false),B(false),B(true)]]);
        assert_eq!(rows(&mut db,"SELECT 2 IN (SELECT id FROM sq),3 IN (SELECT id FROM sq),3 NOT IN (SELECT id FROM sq),2 NOT IN (SELECT id FROM sq),3 > ALL(SELECT id FROM sq),0 > ALL(SELECT id FROM sq),2 = SOME(SELECT id FROM sq)"),
            vec![vec![B(true),Null,Null,B(false),Null,B(false),B(true)]]);
    }
    #[test]
    fn quantified_extrema_and_equality_match_tuple_reference(){
        let mut db=Database::default();
        db.execute("CREATE TABLE rhs(x BIGINT)").unwrap();
        db.execute("INSERT INTO rhs VALUES (1),(3),(3),(NULL)").unwrap();
        db.execute("CREATE TABLE lhs(id INTEGER,x BIGINT)").unwrap();
        db.execute("INSERT INTO lhs VALUES (1,0),(2,1),(3,2),(4,3),(5,4),(6,NULL)").unwrap();
        let a=rows(&mut db,"SELECT id,x IN (SELECT x FROM rhs), x NOT IN (SELECT x FROM rhs),x < ANY(SELECT x FROM rhs),x >= ALL(SELECT x FROM rhs), x <> ANY(SELECT x FROM rhs), x = ALL(SELECT x FROM rhs) FROM lhs ORDER BY id");
        let b=rows(&mut db,"SELECT id,x IN (1,3,NULL),x NOT IN (1,3,NULL),x<1 OR x<3 OR x<NULL,x>=1 AND x>=3 AND x>=NULL,x<>1 OR x<>3 OR x<>NULL,x=1 AND x=3 AND x=NULL FROM lhs ORDER BY id");
        assert_eq!(a,b);
        let empty=rows(&mut db,"SELECT id,x IN (SELECT x FROM rhs WHERE x=99),x NOT IN (SELECT x FROM rhs WHERE x=99) FROM lhs ORDER BY id");
        assert!(empty.iter().all(|r|r[1]==Value::Boolean(false)&&r[2]==Value::Boolean(true)));
    }
    #[test]
    fn cte_visibility_and_no_catalog_leaks(){
        let mut db=Database::default();
        let before=db.catalog.len();
        let a=rows(&mut db,"WITH vals AS (SELECT CAST(7 AS INTEGER) AS x) SELECT (SELECT x FROM vals),7 = ANY(SELECT x FROM vals)");
        assert_eq!(a,vec![vec![Value::Integer(7),Value::Boolean(true)]]);
        assert_eq!(db.catalog.len(),before);
        assert!(db.execute("SELECT (SELECT no_such_column)").is_err());
        assert_eq!(db.catalog.len(),before);
        assert!(db.execute("SELECT IF(FALSE,(SELECT sqrt(-1)),0)").is_err());
    }
}


#[cfg(test)]
mod relational_subquery_sql_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    fn setup()->Database{
        let mut db=Database::default();
        db.execute("CREATE TABLE outer_t(id INTEGER,x BIGINT)").unwrap();
        db.execute("INSERT INTO outer_t VALUES (1,1),(2,2),(3,3),(4,NULL),(5,2)").unwrap();
        db.execute("CREATE TABLE inner_t(x BIGINT)").unwrap();
        db.execute("INSERT INTO inner_t VALUES (2),(2),(3),(NULL)").unwrap();
        db
    }
    #[test]
    fn derived_aliases_schema_and_cleanup(){
        let mut db=setup();
        let before=db.catalog.len();
        assert_eq!(rows(&mut db,"SELECT d.id,d.x FROM (SELECT * FROM outer_t) AS d WHERE d.id>3 ORDER BY d.id"),
            vec![vec![Value::Integer(4),Value::Null],vec![Value::Integer(5),Value::Integer(2)]]);
        assert_eq!(rows(&mut db,"SELECT t.n FROM (SELECT x FROM inner_t WHERE x=3) t(n)"),
            vec![vec![Value::Integer(3)]]);
        assert_eq!(rows(&mut db,"SELECT d.x FROM (SELECT x FROM inner_t WHERE x=99) AS d"),Vec::<Vec<Value>>::new());
        assert_eq!(rows(&mut db,"WITH a AS (SELECT x FROM inner_t) SELECT d.x FROM (SELECT x FROM a WHERE x=2) AS d"),
            vec![vec![Value::Integer(2)],vec![Value::Integer(2)]]);
        assert_eq!(db.catalog.len(),before);
        assert!(db.execute("SELECT z FROM (SELECT x FROM inner_t) AS d").is_err());
        assert!(db.execute("SELECT * FROM (SELECT x FROM inner_t) AS d(a,b)").is_err());
        assert_eq!(db.catalog.len(),before);
        db.execute("CREATE TABLE derived_empty AS SELECT d.x FROM (SELECT x FROM inner_t WHERE x=99) AS d").unwrap();
        assert_eq!(db.column_types("derived_empty"),Some(&[LogicalType::BigInt][..]));
    }
    #[test]
    fn uncorrelated_where_quantifiers_preserve_unknown(){
        let mut db=setup();
        let ids=|v:&[i128]|v.iter().map(|&x|vec![Value::Integer(x)]).collect::<Vec<_>>();
        assert_eq!(rows(&mut db,"SELECT id FROM outer_t WHERE x IN (SELECT x FROM inner_t) ORDER BY id"),ids(&[2,3,5]));
        assert_eq!(rows(&mut db,"SELECT id FROM outer_t WHERE x NOT IN (SELECT x FROM inner_t) ORDER BY id"),ids(&[]));
        assert_eq!(rows(&mut db,"SELECT id FROM outer_t WHERE x NOT IN (SELECT x FROM inner_t WHERE x IS NOT NULL) ORDER BY id"),ids(&[1]));
        assert_eq!(rows(&mut db,"SELECT id FROM outer_t WHERE x > ANY(SELECT x FROM inner_t) ORDER BY id"),ids(&[3]));
        assert_eq!(rows(&mut db,"SELECT id FROM outer_t WHERE x < ALL(SELECT x FROM inner_t) ORDER BY id"),ids(&[]));
        assert_eq!(rows(&mut db,"SELECT id FROM outer_t WHERE x = ALL(SELECT x FROM inner_t WHERE x=99) ORDER BY id"),ids(&[1,2,3,4,5]));
        assert_eq!(rows(&mut db,"SELECT id FROM outer_t WHERE x = SOME(SELECT x FROM inner_t WHERE x=99)"),ids(&[]));
        assert_eq!(rows(&mut db,"SELECT id FROM outer_t WHERE NOT EXISTS(SELECT x FROM inner_t WHERE x=99) AND id>3 ORDER BY id"),ids(&[4,5]));
        assert_eq!(rows(&mut db,"SELECT id FROM outer_t WHERE EXISTS(SELECT x FROM inner_t WHERE x IS NULL) OR id=99 ORDER BY id"),ids(&[1,2,3,4,5]));
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM outer_t WHERE EXISTS(SELECT x FROM inner_t LIMIT 0)"),vec![vec![Value::Count(0)]]);
    }
    #[test]
    fn equality_exists_uses_native_semi_anti_join(){
        let mut db=setup();
        let semi=rows(&mut db,"SELECT o.id FROM outer_t AS o WHERE EXISTS(SELECT 1 FROM inner_t AS i WHERE i.x=o.x) ORDER BY o.id");
        let explicit=rows(&mut db,"SELECT o.id FROM outer_t AS o SEMI JOIN inner_t AS i ON o.x=i.x ORDER BY o.id");
        assert_eq!(semi,explicit);
        assert_eq!(semi,vec![vec![Value::Integer(2)],vec![Value::Integer(3)],vec![Value::Integer(5)]]);
        let anti=rows(&mut db,"SELECT o.id FROM outer_t AS o WHERE NOT EXISTS(SELECT 1 FROM inner_t AS i WHERE o.x=i.x) ORDER BY o.id");
        assert_eq!(anti,vec![vec![Value::Integer(1)],vec![Value::Integer(4)]]);
        assert_eq!(rows(&mut db,"SELECT o.id FROM outer_t AS o WHERE EXISTS(SELECT 1 FROM inner_t AS i WHERE i.x>o.x) ORDER BY o.id"),
            vec![vec![Value::Integer(1)],vec![Value::Integer(2)],vec![Value::Integer(5)]]);
        assert!(db.execute("SELECT o.id FROM outer_t AS o WHERE EXISTS(SELECT COUNT(*) FROM inner_t AS i WHERE i.x=o.x)").is_err());
    }
}


#[cfg(test)]
mod grouping_extensions_sql_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    fn setup()->Database{
        let mut db=Database::default();
        db.execute("CREATE TABLE sales(region INTEGER,product INTEGER,amount BIGINT)").unwrap();
        db.execute("INSERT INTO sales VALUES (1,10,5),(1,10,7),(1,20,3),(2,10,4),(NULL,10,2)").unwrap();
        db
    }
    #[test]
    fn group_by_all_and_projected_having_aliases(){
        let mut db=setup();
        let a=rows(&mut db,"SELECT region,product,SUM(amount) AS total FROM sales GROUP BY ALL ORDER BY region,product");
        let b=rows(&mut db,"SELECT region,product,SUM(amount) AS total FROM sales GROUP BY region,product ORDER BY region,product");
        assert_eq!(a,b);
        let a=rows(&mut db,"SELECT region,SUM(amount) AS total FROM sales GROUP BY ALL HAVING total>5 ORDER BY region");
        assert_eq!(a,vec![vec![Value::Integer(1),Value::Integer(15)]]);
        assert_eq!(rows(&mut db,"SELECT region FROM sales GROUP BY region HAVING COUNT(*)>1 ORDER BY region"),
            vec![vec![Value::Integer(1)]]);
        assert_eq!(rows(&mut db,"SELECT region,COUNT(*) AS n FROM sales GROUP BY region HAVING COUNT(*)>1 ORDER BY n LIMIT 1"),
            vec![vec![Value::Integer(1),Value::Count(3)]]);
    }
    #[test]
    fn rollup_cube_and_grouping_sets_are_bags(){
        let mut db=setup();
        let explicit=rows(&mut db,"SELECT region,product,COUNT(*) AS n FROM sales GROUP BY GROUPING SETS ((region,product),(region),()) ORDER BY ALL");
        let rollup=rows(&mut db,"SELECT region,product,COUNT(*) AS n FROM sales GROUP BY ROLLUP(region,product) ORDER BY ALL");
        assert_eq!(explicit,rollup);
        assert_eq!(rollup.len(),8);
        assert!(rollup.contains(&vec![Value::Null,Value::Null,Value::Count(1)]));
        assert!(rollup.contains(&vec![Value::Null,Value::Null,Value::Count(5)]));
        let cube=rows(&mut db,"SELECT region,product,COUNT(*) AS n FROM sales GROUP BY CUBE(region,product) ORDER BY ALL");
        assert_eq!(cube.len(),10);
        let duplicates=rows(&mut db,"SELECT COUNT(*) AS n FROM sales GROUP BY GROUPING SETS ((),())");
        assert_eq!(duplicates,vec![vec![Value::Count(5)],vec![Value::Count(5)]]);
    }
    #[test]
    fn empty_inputs_and_having_before_limit(){
        let mut db=setup();
        db.execute("CREATE TABLE empty_sales(region INTEGER,amount BIGINT)").unwrap();
        assert_eq!(rows(&mut db,"SELECT region,COUNT(*) AS n,SUM(amount) AS total FROM empty_sales GROUP BY ROLLUP(region)"),
            vec![vec![Value::Null,Value::Count(0),Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) AS n FROM empty_sales HAVING COUNT(*)=0"),
            vec![vec![Value::Count(0)]]);
        let before=db.catalog.len();
        assert_eq!(rows(&mut db,"SELECT region,SUM(amount) AS total FROM sales GROUP BY ROLLUP(region) HAVING total>10 ORDER BY total DESC LIMIT 1"),
            vec![vec![Value::Null,Value::Integer(21)]]);
        assert_eq!(db.catalog.len(),before);
        assert!(db.execute("SELECT region,COUNT(*) FROM sales GROUP BY region HAVING missing>0").is_err());
        assert_eq!(db.catalog.len(),before);
        db.execute("CREATE TABLE rollup_out AS SELECT region,COUNT(*) AS n FROM sales GROUP BY ROLLUP(region) HAVING COUNT(*)>0").unwrap();
        assert_eq!(db.column_types("rollup_out"),Some(&[LogicalType::Integer,LogicalType::BigInt][..]));
    }
}


#[cfg(test)]
mod typed_distinct_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn computed_distinct_per_group_and_mixed_ordinary_aggregates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(g BIGINT,x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,2),(1,2,1),(1,3,4),(1,NULL,4),(2,1,2),(2,1,2),(3,NULL,4)").unwrap();
        let i=Value::Integer;let n=Value::Null;
        assert_eq!(rows(&mut db,"SELECT g,COUNT(DISTINCT x+y),SUM(DISTINCT x+y),AVG(DISTINCT x+y),COUNT(*) FROM t GROUP BY g ORDER BY g"),
            vec![vec![i(1),Value::Count(2),i(10),Value::float(5.0),Value::Count(4)],
                 vec![i(2),Value::Count(1),i(3),Value::float(3.0),Value::Count(2)],
                 vec![i(3),Value::Count(0),n.clone(),n,Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT x+y),SUM(DISTINCT x+y),AVG(DISTINCT x+y) FROM t WHERE g=99"),
            vec![vec![Value::Count(0),Value::Null,Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT x),AVG(y) FROM t WHERE g=2"),
            vec![vec![Value::Count(1),Value::float(2.0)]]);
    }
    #[test]
    fn decimal_distinct_matches_explicit_unique_input(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x DECIMAL(20,2))").unwrap();
        db.execute("CREATE TABLE u(x DECIMAL(20,2))").unwrap();
        db.execute("INSERT INTO t VALUES (9007199254740992.00),(9007199254740993.00),(9007199254740993.00),(NULL)").unwrap();
        db.execute("INSERT INTO u VALUES (9007199254740992.00),(9007199254740993.00)").unwrap();
        let expected=rows(&mut db,"SELECT COUNT(x),SUM(x),AVG(x),MIN(x),MAX(x) FROM u");
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT x),SUM(DISTINCT x),AVG(DISTINCT x),MIN(DISTINCT x),MAX(DISTINCT x) FROM t"),expected);
        assert_eq!(expected[0][0],Value::Count(2));
    }
    #[test]
    fn double_distinct_and_ordinary_sum(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1.5),(1.5),(2.5),(NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT x),SUM(DISTINCT x),AVG(DISTINCT x),SUM(x) FROM t"),
            vec![vec![Value::Count(2),Value::float(4.0),Value::float(2.0),Value::float(5.5)]]);
    }
}


#[cfg(test)]
mod typed_join_aggregate_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn exact_numeric_hash_keys_and_typed_payloads(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,g BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k DECIMAL(20,2),v DECIMAL(10,2))").unwrap();
        db.execute("INSERT INTO a VALUES (9007199254740992,1),(9007199254740993,1),(9007199254740993,2)").unwrap();
        db.execute("INSERT INTO b VALUES (9007199254740993.00,1.50),(9007199254740993.00,2.50),(9007199254740993.01,99.00)").unwrap();
        let sql="SELECT a.g,COUNT(*),SUM(b.v),AVG(b.v) FROM a JOIN b ON a.k=b.k GROUP BY a.g ORDER BY a.g";
        let result=rows(&mut db,sql);
        let reference=rows(&mut db,"SELECT COUNT(*),SUM(v),AVG(v) FROM b WHERE k=9007199254740993.00");
        assert_eq!(result.len(),2);
        for (i,row) in result.iter().enumerate(){assert_eq!(row[0],Value::Integer(i as i128+1));assert_eq!(&row[1..],reference[0].as_slice());}
    }
    #[test]
    fn distinct_supports_on_equality_and_comparison_joins(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(2),(3)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(1,7),(1,NULL),(2,8)").unwrap();
        let i=Value::Integer;let c=Value::Count;let n=Value::Null;
        assert_eq!(rows(&mut db,"SELECT a.k,COUNT(*),COUNT(DISTINCT b.v),SUM(DISTINCT b.v) FROM a LEFT JOIN b ON a.k=b.k GROUP BY a.k ORDER BY a.k"),
            vec![vec![i(1),c(6),c(1),i(7)],vec![i(2),c(1),c(1),i(8)],vec![i(3),c(1),c(0),n]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT b.v),SUM(DISTINCT b.v) FROM a JOIN b ON a.k>=b.k"),vec![vec![c(2),i(15)]]);
    }
    #[test]
    fn multiway_distinct_with_multiplicity_and_empty_global_group(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("CREATE TABLE c(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1)").unwrap();
        db.execute("INSERT INTO b VALUES (1,3),(1,4),(1,4)").unwrap();
        db.execute("INSERT INTO c VALUES (1),(1)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*),SUM(DISTINCT b.v),AVG(DISTINCT b.v) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k"),
            vec![vec![Value::Count(12),Value::Integer(7),Value::float(3.5)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT b.v),SUM(DISTINCT b.v) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k WHERE a.k=9"),
            vec![vec![Value::Count(0),Value::Null]]);
    }
    #[test]
    fn typed_group_after_outer_where_and_offset(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v DOUBLE)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2),(3)").unwrap();
        db.execute("INSERT INTO b VALUES (1,1.5),(1,2.5),(2,4.0)").unwrap();
        assert_eq!(rows(&mut db,"SELECT a.k,SUM(b.v) AS s FROM a LEFT JOIN b ON a.k=b.k WHERE b.v IS NULL GROUP BY a.k"),
            vec![vec![Value::Integer(3),Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT a.k,SUM(b.v) AS s FROM a LEFT JOIN b ON a.k=b.k GROUP BY a.k ORDER BY a.k LIMIT 1 OFFSET 1"),
            vec![vec![Value::Integer(2),Value::float(4.0)]]);
    }
}


#[cfg(test)]
mod fixed_logical_join_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn date_hash_range_and_distinct_grouping(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,d DATE)").unwrap();
        db.execute("CREATE TABLE b(d DATE,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'2024-01-01'),(2,'2024-01-02'),(3,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES ('2024-01-01',5),('2024-01-01',7),('2024-01-03',9),(NULL,11)").unwrap();
        let i=Value::Integer;let c=Value::Count;
        assert_eq!(rows(&mut db,"SELECT a.id,SUM(b.v),COUNT(DISTINCT b.d) FROM a LEFT JOIN b ON a.d=b.d GROUP BY a.id ORDER BY a.id"),
            vec![vec![i(1),i(12),c(1)],vec![i(2),Value::Null,c(0)],vec![i(3),Value::Null,c(0)]]);
        assert_eq!(rows(&mut db,"SELECT a.id,COUNT(*) FROM a JOIN b ON a.d<b.d GROUP BY a.id ORDER BY a.id"),
            vec![vec![i(1),c(1)],vec![i(2),c(1)]]);
    }
    #[test]
    fn uuid_two_lane_key_and_null_extension(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k UUID)").unwrap();
        db.execute("CREATE TABLE b(k UUID,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'00000000-0000-0000-0000-000000000001'),(2,'00000000-0000-0000-0000-000000000002'),(3,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES ('00000000-0000-0000-0000-000000000002',7),('00000000-0000-0000-0000-000000000002',9),(NULL,11)").unwrap();
        let i=Value::Integer;let c=Value::Count;
        assert_eq!(rows(&mut db,"SELECT a.id,COUNT(b.v),SUM(b.v),COUNT(DISTINCT b.k) FROM a LEFT JOIN b ON a.k=b.k GROUP BY a.id ORDER BY a.id"),
            vec![vec![i(1),c(0),Value::Null,c(0)],vec![i(2),c(2),i(16),c(1)],vec![i(3),c(0),Value::Null,c(0)]]);
        assert!(db.execute("SELECT COUNT(*) FROM a JOIN b ON a.id=b.k").is_err());
    }
}


#[cfg(test)]
mod computed_join_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn arithmetic_keys_preserve_bags_nulls_and_star_schema(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2),(2),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(3),(3),(NULL)").unwrap();
        let i=Value::Integer;let c=Value::Count;
        assert_eq!(rows(&mut db,"SELECT a.x,COUNT(*) FROM a JOIN b ON a.x+1=b.y GROUP BY a.x ORDER BY a.x"),vec![vec![i(1),c(1)],vec![i(2),c(4)]]);
        let ResultSet::Rows{columns,rows:r}=db.execute("SELECT * FROM a LEFT JOIN b ON a.x+1=b.y ORDER BY a.x NULLS LAST,b.y").unwrap()else{panic!("rows");};
        assert_eq!(columns,vec!["x","y"]);assert_eq!(r.len(),6);
        assert_eq!(r[5],vec![Value::Null,Value::Null]);
        assert_eq!(rows(&mut db,"SELECT * FROM a ANTI JOIN b ON a.x+1=b.y"),vec![vec![Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn computed_ranges_and_exact_cast_coordinates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(y DECIMAL(20,2))").unwrap();
        db.execute("INSERT INTO a VALUES (9007199254740992),(9007199254740993),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (9007199254740993.00),(9007199254740993.01),(NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT a.x,COUNT(*) FROM a JOIN b ON CAST(a.x AS DECIMAL(20,2))<b.y GROUP BY a.x ORDER BY a.x"),
            vec![vec![Value::Integer(9007199254740992),Value::Count(2)],vec![Value::Integer(9007199254740993),Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON CAST(a.x AS DECIMAL(20,2))=b.y"),vec![vec![Value::Count(1)]]);
    }
    #[test]
    fn multistage_keys_and_ctas_hide_private_columns(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(y BIGINT)").unwrap();
        db.execute("CREATE TABLE c(z BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(3)").unwrap();
        db.execute("INSERT INTO c VALUES (4),(9)").unwrap();
        let sql="SELECT a.x,b.y,c.z FROM a JOIN b ON a.x+1=b.y JOIN c ON b.y*b.y=c.z ORDER BY a.x";
        let i=Value::Integer;
        assert_eq!(rows(&mut db,sql),vec![vec![i(1),i(2),i(4)],vec![i(2),i(3),i(9)]]);
        db.execute(&format!("CREATE TABLE out AS {sql}")).unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt;3][..]));
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.x+b.y=b.y"),vec![vec![Value::Count(0)]]);
        assert_eq!(db.catalog.len(),4);
    }
}


#[cfg(test)]
mod computed_join_output_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn computed_projections_over_outer_and_right_hash_joins(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,10),(2,20),(3,30)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2),(1,3),(4,7)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows(&mut db,"SELECT a.k,a.x+b.y AS s,a.x*b.y AS p FROM a LEFT JOIN b ON a.k=b.k ORDER BY a.k,s"),
            vec![vec![i(1),i(12),i(20)],vec![i(1),i(13),i(30)],vec![i(2),z.clone(),z.clone()],vec![i(3),z.clone(),z.clone()]]);
        assert_eq!(rows(&mut db,"SELECT b.k,a.x-b.y AS d FROM a RIGHT JOIN b ON a.k=b.k ORDER BY b.k,d"),
            vec![vec![i(1),i(7)],vec![i(1),i(8)],vec![i(4),z]]);
    }
    #[test]
    fn computed_typed_distinct_aggregates_after_matching(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x DECIMAL(8,2))").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y DECIMAL(8,2))").unwrap();
        db.execute("INSERT INTO a VALUES (1,1.50),(1,1.50),(2,9.00)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2.50),(1,3.50),(1,NULL)").unwrap();
        let result=rows(&mut db,"SELECT COUNT(*),COUNT(DISTINCT a.x+b.y),SUM(DISTINCT a.x+b.y),AVG(a.x+b.y) FROM a JOIN b ON a.k=b.k");
        db.execute("CREATE TABLE expected(x DECIMAL(9,2))").unwrap();
        db.execute("INSERT INTO expected VALUES (4.00),(5.00),(NULL),(4.00),(5.00),(NULL)").unwrap();
        let expected=rows(&mut db,"SELECT COUNT(*),COUNT(DISTINCT x),SUM(DISTINCT x),AVG(x) FROM expected");
        assert_eq!(result,expected);
    }
    #[test]
    fn computed_output_is_not_evaluated_on_filtered_outer_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,10),(2,9223372036854775807)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2)").unwrap();
        assert_eq!(rows(&mut db,"SELECT a.x+1 FROM a LEFT JOIN b ON a.k=b.k WHERE b.k IS NOT NULL"),vec![vec![Value::Integer(11)]]);
        db.execute("CREATE TABLE out AS SELECT a.x+b.y AS total FROM a JOIN b ON a.k=b.k").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt][..]));
    }
}


#[cfg(test)]
mod ordered_computed_ctas_port_tests{
    use super::*;
    #[test]
    fn pure_decimal_expression_aggregate_and_multiway_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x DECIMAL(8,2))").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y DECIMAL(8,2))").unwrap();
        db.execute("CREATE TABLE c(k BIGINT,z DECIMAL(8,2))").unwrap();
        db.execute("INSERT INTO a VALUES (1,1.50)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2.50)").unwrap();
        db.execute("INSERT INTO c VALUES (2,3.00)").unwrap();
        db.execute("CREATE TABLE out AS SELECT a.x+b.y+c.z AS total FROM a JOIN b ON a.k=b.k JOIN c ON b.k<c.k").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Decimal(crate::numeric::DecimalType::new(10,2).unwrap())][..]));
        let ResultSet::Rows{rows,..}=db.execute("SELECT SUM(a.x+b.y+c.z) AS total FROM a JOIN b ON a.k=b.k JOIN c ON b.k<c.k").unwrap()else{panic!("rows");};
        let ResultSet::Rows{rows:expected,..}=db.execute("SELECT SUM(total) FROM out").unwrap()else{panic!("rows");};
        assert_eq!(rows,expected);
    }
}


#[cfg(test)]
mod constant_join_port_tests{
    use super::*;
    fn count(db:&mut Database,sql:&str)->u128{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        let Value::Count(n)=rows[0][0]else{panic!("count");};n
    }
    #[test]
    fn true_false_and_unknown_on_all_join_kinds(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(3),(NULL)").unwrap();
        for (kind,yes,no) in [("INNER",6,0),("LEFT",6,2),("RIGHT",6,3),("FULL",6,5),("SEMI",2,0),("ANTI",0,2)]{
            assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a {kind} JOIN b ON TRUE")),yes);
            for predicate in ["FALSE","NULL"]{
                assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a {kind} JOIN b ON {predicate}")),no);
            }
        }
        db.execute("DELETE FROM b").unwrap();
        assert_eq!(count(&mut db,"SELECT COUNT(*) FROM a LEFT JOIN b ON TRUE"),2);
        assert_eq!(count(&mut db,"SELECT COUNT(*) FROM a ANTI JOIN b ON TRUE"),2);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn constant_comparison_preserves_unmatched_rows_and_join_stage(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(y BIGINT)").unwrap();
        db.execute("CREATE TABLE c(z BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (7),(8)").unwrap();
        db.execute("INSERT INTO c VALUES (7),(9)").unwrap();
        assert_eq!(count(&mut db,"SELECT COUNT(*) FROM a LEFT JOIN b ON a.x=1"),4);
        assert_eq!(count(&mut db,"SELECT COUNT(*) FROM a LEFT JOIN b ON TRUE AND b.y=7"),3);
        assert_eq!(count(&mut db,"SELECT COUNT(*) FROM a JOIN b ON FALSE JOIN c ON b.y=c.z"),0);
        assert_eq!(count(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.x=1 JOIN c ON b.y=c.z"),1);
        assert_eq!(count(&mut db,"SELECT COUNT(*) FROM a FULL JOIN b ON b.y<8"),4);
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod boolean_join_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn boolean_on_or_not_and_parentheses_preserve_unknown(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1),(2,2),(3,NULL),(4,9)").unwrap();
        db.execute("INSERT INTO b VALUES (1,1),(2,3),(3,NULL)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows(&mut db,"SELECT a.id,b.id FROM a LEFT JOIN b ON (a.x=b.y OR a.id=b.id) AND NOT (b.id=2) ORDER BY a.id,b.id"),
            vec![vec![i(1),i(1)],vec![i(2),z.clone()],vec![i(3),i(3)],vec![i(4),z]]);
        assert_eq!(rows(&mut db,"SELECT a.id FROM a ANTI JOIN b ON a.x=b.y OR a.id=b.id ORDER BY a.id"),vec![vec![i(4)]]);
    }
    #[test]
    fn nonseparable_arithmetic_with_equality_driver(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,2),(1,5),(2,7)").unwrap();
        db.execute("INSERT INTO b VALUES (1,3),(1,8),(2,1)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.k=b.k AND a.x+b.y>8"),vec![vec![Value::Count(2)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.x+b.y=8"),vec![vec![Value::Count(2)]]);
    }
    #[test]
    fn null_safe_named_mixed_numeric_and_text_keys(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,t VARCHAR)").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,k DECIMAL(20,2),t VARCHAR)").unwrap();
        db.execute("INSERT INTO a VALUES (1,9007199254740993,'x'),(2,NULL,NULL),(3,NULL,'y'),(4,9007199254740992,'x')").unwrap();
        db.execute("INSERT INTO b VALUES (5,9007199254740993.00,'x'),(6,NULL,NULL),(7,NULL,'z')").unwrap();
        let i=Value::Integer;
        let pred="a.k IS NOT DISTINCT FROM b.k AND a.t IS NOT DISTINCT FROM b.t";
        assert_eq!(rows(&mut db,&format!("SELECT a.id,b.id FROM a JOIN b ON {pred} ORDER BY a.id")),vec![vec![i(1),i(5)],vec![i(2),i(6)]]);
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred}")),vec![vec![Value::Count(5)]]);
        assert_eq!(rows(&mut db,&format!("SELECT a.id FROM a ANTI JOIN b ON {pred} ORDER BY a.id")),vec![vec![i(3)],vec![i(4)]]);
    }
}


#[cfg(test)]
mod contracted_null_safe_join_counts{
    use super::*;
    fn count(db:&mut Database,sql:&str)->u128{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        let Value::Count(n)=rows[0][0]else{panic!("count");};n
    }
    #[test]
    fn null_safe_equality_counts_without_pair_expansion(){
        let mut limits=Limits::default();limits.max_factor_rows=250;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,x BIGINT)").unwrap();
        db.execute(&format!("INSERT INTO a VALUES {}",(0..100).map(|x|format!("(NULL,{x})")).collect::<Vec<_>>().join(","))).unwrap();
        db.execute(&format!("INSERT INTO b VALUES {}",(0..100).map(|x|format!("(NULL,{x})")).collect::<Vec<_>>().join(","))).unwrap();
        for (kind,expected) in [("INNER",10000),("LEFT",10000),("RIGHT",10000),("FULL",10000),("SEMI",100),("ANTI",0)]{
            assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a {kind} JOIN b ON a.k IS NOT DISTINCT FROM b.k")),expected);
        }
        let pred="a.k IS NOT DISTINCT FROM b.k AND a.x<b.x";
        assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred}")),4952);
        assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred} WHERE b.x IS NULL")),1);
    }
    #[test]
    fn null_safe_coverage_is_not_where_coverage(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (NULL,1),(NULL,2),(1,3)").unwrap();
        db.execute("INSERT INTO b VALUES (NULL,7),(NULL,8),(2,9)").unwrap();
        let pred="a.k IS NOT DISTINCT FROM b.k";
        assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred}")),6);
        assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred} WHERE a.x IS NULL")),1);
        assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred} WHERE a.x>10")),0);
        assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a FULL JOIN b ON {pred} WHERE b.x=7")),2);
    }
}


#[cfg(test)]
mod logical_on_tree_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn text_on_tree_uses_logical_values_and_preserves_null(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,t VARCHAR)").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,t VARCHAR)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'alpha'),(2,'beta'),(3,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (4,'beta'),(5,'alpha'),(6,NULL)").unwrap();
        let i=Value::Integer;
        let pred="a.t=b.t OR (a.t IS NULL AND b.t IS NULL)";
        assert_eq!(rows(&mut db,&format!("SELECT a.id,b.id FROM a JOIN b ON {pred} ORDER BY a.id")),vec![vec![i(1),i(5)],vec![i(2),i(4)],vec![i(3),i(6)]]);
        assert_eq!(rows(&mut db,"SELECT a.id,b.id FROM a JOIN b ON NOT (a.t IS DISTINCT FROM b.t) AND (a.t<>'beta' OR a.t IS NULL) ORDER BY a.id"),
            vec![vec![i(1),i(5)],vec![i(3),i(6)]]);
    }
    #[test]
    fn date_and_boolean_conditions_with_computed_residual(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,d DATE,ok BOOLEAN)").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,d DATE,ok BOOLEAN)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'2024-01-01',TRUE),(2,'2024-01-02',FALSE),(3,NULL,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (4,'2024-01-02',TRUE),(5,'2024-01-01',FALSE),(6,NULL,NULL)").unwrap();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"SELECT a.id,b.id FROM a JOIN b ON (a.d<b.d AND a.ok AND b.ok) OR (a.d IS NULL AND b.d IS NULL AND a.id+b.id=9) ORDER BY a.id"),
            vec![vec![i(1),i(4)],vec![i(3),i(6)]]);
        assert_eq!(rows(&mut db,"SELECT a.id FROM a ANTI JOIN b ON a.d=b.d OR (a.d IS NULL AND b.d IS NULL)"),Vec::<Vec<Value>>::new());
    }
}


#[cfg(test)]
mod disjunctive_join_index_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn union_of_postings_preserves_bags_and_outer_null_extension(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,x BIGINT,y BIGINT)").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,2),(2,NULL,3),(3,9,9)").unwrap();
        db.execute("INSERT INTO b VALUES (4,1,2),(4,1,2),(5,8,2),(6,NULL,3),(7,NULL,4),(8,7,7)").unwrap();
        let pred="a.x IS NOT DISTINCT FROM b.x OR a.y=b.y";
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows(&mut db,&format!("SELECT a.id,b.id FROM a FULL JOIN b ON {pred} ORDER BY a.id NULLS LAST,b.id")),
            vec![vec![i(1),i(4)],vec![i(1),i(4)],vec![i(1),i(5)],vec![i(2),i(6)],vec![i(2),i(7)],vec![i(3),z.clone()],vec![z,i(8)]]);
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) FROM a JOIN b ON {pred} AND NOT (b.id=7)")),vec![vec![Value::Count(4)]]);
    }
    #[test]
    fn sparse_or_avoids_cartesian_candidate_work(){
        let mut limits=Limits::default();limits.max_factor_rows=1500;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a(x BIGINT,y BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT,y BIGINT)").unwrap();
        let a=(0..100).map(|x|format!("({x},{})",x+1000)).collect::<Vec<_>>().join(",");
        let b=(0..100).map(|x|format!("({x},{})",x+1001)).collect::<Vec<_>>().join(",");
        db.execute(&format!("INSERT INTO a VALUES {a}")).unwrap();
        db.execute(&format!("INSERT INTO b VALUES {b}")).unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.x=b.x OR a.y=b.y"),vec![vec![Value::Count(199)]]);
    }
}


#[cfg(test)]
mod disjunctive_count_contraction_tests{
    use super::*;
    fn count(db:&mut Database,sql:&str)->u128{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        let Value::Count(n)=rows[0][0]else{panic!("count");};n
    }
    #[test]
    fn dense_overlapping_disjuncts_contract_under_work_limit(){
        let mut limits=Limits::default();limits.max_factor_rows=1500;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a(x BIGINT,y BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT,y BIGINT)").unwrap();
        let data=vec!["(NULL,1)";100].join(",");
        db.execute(&format!("INSERT INTO a VALUES {data}")).unwrap();
        db.execute(&format!("INSERT INTO b VALUES {data}")).unwrap();
        let pred="a.x IS NOT DISTINCT FROM b.x OR a.y=b.y";
        for (kind,expected) in [("INNER",10000),("LEFT",10000),("RIGHT",10000),("FULL",10000),("SEMI",100),("ANTI",0)]{
            assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a {kind} JOIN b ON {pred}")),expected);
        }
    }
    #[test]
    fn disjunctive_count_matches_projection_with_nulls_and_filters(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,x BIGINT,y BIGINT)").unwrap();
        db.execute("CREATE TABLE b(id BIGINT,x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,1),(2,1,2),(3,NULL,NULL),(4,9,9)").unwrap();
        db.execute("INSERT INTO b VALUES (5,1,1),(6,2,2),(7,NULL,3),(8,7,7),(8,7,7)").unwrap();
        for pred in ["a.x=b.x OR a.y=b.y","a.x IS NOT DISTINCT FROM b.x OR a.y=b.y"]{
            for kind in ["INNER","LEFT","RIGHT","FULL","SEMI","ANTI"]{
                for suffix in [""," WHERE a.id>2"," WHERE a.id IS NULL"]{
                    let sql=format!("SELECT a.id FROM a {kind} JOIN b ON {pred}{suffix}");
                    let ResultSet::Rows{rows,..}=db.execute(&sql).unwrap()else{panic!("rows");};
                    assert_eq!(count(&mut db,&format!("SELECT COUNT(*) FROM a {kind} JOIN b ON {pred}{suffix}")),rows.len() as u128);
                }
            }
        }
    }
}


#[cfg(test)]
mod asof_join_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn asof_predecessor_successor_strictness_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,x BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,1),(2,1,2),(3,1,5),(4,1,9),(5,2,5),(6,1,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2,20),(1,4,40),(1,8,80),(2,3,300),(1,NULL,99)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        for (op,expected) in [
            (">=",vec![z.clone(),i(20),i(40),i(80),i(300),z.clone()]),
            (">",vec![z.clone(),z.clone(),i(40),i(80),i(300),z.clone()]),
            ("<=",vec![i(20),i(20),i(80),z.clone(),z.clone(),z.clone()]),
            ("<",vec![i(20),i(40),i(80),z.clone(),z.clone(),z.clone()]),
        ]{
            let sql=format!("SELECT b.v FROM a ASOF LEFT JOIN b ON a.k=b.k AND a.x{op}b.x ORDER BY a.id");
            assert_eq!(rows(&mut db,&sql),expected.into_iter().map(|x|vec![x]).collect::<Vec<_>>());
        }
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a ASOF JOIN b ON a.k=b.k AND b.x<=a.x"),vec![vec![Value::Count(4)]]);
    }
    #[test]
    fn asof_where_filters_chosen_observation_not_index_input(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (5),(1)").unwrap();
        db.execute("INSERT INTO b VALUES (2,1),(4,9)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a ASOF JOIN b ON a.x>=b.x WHERE b.v<5"),vec![vec![Value::Count(0)]]);
        assert_eq!(rows(&mut db,"SELECT a.x FROM a ASOF LEFT JOIN b ON a.x>=b.x WHERE b.v IS NULL"),vec![vec![Value::Integer(1)]]);
        assert!(db.execute("SELECT COUNT(*) FROM a ASOF JOIN b ON a.x=b.x").is_err());
    }
    #[test]
    fn asof_timestamp_null_safe_partition_and_tied_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,t TIMESTAMP)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,t TIMESTAMP,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (NULL,'2024-01-02 00:00:00'),(1,'2024-01-02 00:00:00')").unwrap();
        db.execute("INSERT INTO b VALUES (NULL,'2024-01-01 00:00:00',7),(NULL,'2024-01-01 00:00:00',8),(1,'2024-01-01 00:00:00',9)").unwrap();
        let result=rows(&mut db,"SELECT b.v FROM a ASOF JOIN b ON a.k IS NOT DISTINCT FROM b.k AND a.t>=b.t ORDER BY a.k NULLS FIRST");
        assert_eq!(result.len(),2);
        assert!(result[0][0]==Value::Integer(7)||result[0][0]==Value::Integer(8));
        assert_eq!(result[1][0],Value::Integer(9));
    }
}


#[cfg(test)]
mod using_natural_join_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->(Vec<String>,Vec<Vec<Value>>){
        let ResultSet::Rows{columns,rows}=db.execute(sql).unwrap()else{panic!("rows");};(columns,rows)
    }
    #[test]
    fn using_star_merged_binding_and_qualified_columns(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT,k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (10,1),(20,2),(30,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(3,9),(NULL,11)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        let (names,out)=rows(&mut db,"SELECT * FROM a LEFT JOIN b USING(k) ORDER BY k NULLS LAST");
        assert_eq!(names,vec!["x","k","y"]);
        assert_eq!(out,vec![vec![i(10),i(1),i(7)],vec![i(20),i(2),z.clone()],vec![i(30),z.clone(),z.clone()]]);
        assert_eq!(rows(&mut db,"SELECT k,a.k,b.k FROM a RIGHT JOIN b USING(k) ORDER BY 1 NULLS LAST").1,
            vec![vec![i(1),i(1),i(1)],vec![i(3),z.clone(),i(3)],vec![z.clone(),z.clone(),z]]);
        assert_eq!(rows(&mut db,"SELECT k,SUM(x) FROM a JOIN b USING(k) GROUP BY k").1,vec![vec![i(1),i(10)]]);
        db.execute("CREATE TABLE out AS SELECT * FROM a JOIN b USING(k)").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt;3][..]));
    }
    #[test]
    fn natural_keys_and_asof_using_last_column(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,t BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,t BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,5,10),(1,8,20),(2,5,30)").unwrap();
        db.execute("INSERT INTO b VALUES (1,4,7),(1,8,9),(2,6,11)").unwrap();
        let i=Value::Integer;
        let (names,out)=rows(&mut db,"SELECT * FROM a NATURAL JOIN b");
        assert_eq!(names,vec!["k","t","x","y"]);assert_eq!(out,vec![vec![i(1),i(8),i(20),i(9)]]);
        assert_eq!(rows(&mut db,"SELECT k,t,b.t,y FROM a ASOF LEFT JOIN b USING(k,t) ORDER BY 1,2").1,
            vec![vec![i(1),i(5),i(4),i(7)],vec![i(1),i(8),i(8),i(9)],vec![i(2),i(5),Value::Null,Value::Null]]);
        assert!(db.execute("SELECT * FROM a JOIN b USING(no_such_key)").is_err());
        assert!(db.execute("SELECT * FROM a FULL JOIN b USING(k)").is_ok());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod asof_outer_and_alias_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn asof_right_full_preserve_only_unselected_build_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (0),(5),(6),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(3),(4),(7),(NULL)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows(&mut db,"SELECT l.x,r.x FROM a l ASOF RIGHT JOIN b r ON l.x>=r.x ORDER BY l.x NULLS LAST,r.x NULLS LAST"),
            vec![vec![i(5),i(4)],vec![i(6),i(4)],vec![z.clone(),i(1)],vec![z.clone(),i(3)],vec![z.clone(),i(7)],vec![z.clone(),z.clone()]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a l ASOF FULL JOIN b r ON l.x>=r.x"),vec![vec![Value::Count(8)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a l ASOF FULL JOIN b r ON l.x>=r.x WHERE l.x IS NULL"),vec![vec![Value::Count(5)]]);
        assert_eq!(rows(&mut db,"SELECT l.x FROM a l ASOF SEMI JOIN b r ON l.x>=r.x ORDER BY l.x"),vec![vec![i(5)],vec![i(6)]]);
        assert_eq!(rows(&mut db,"SELECT l.x FROM a l ASOF ANTI JOIN b r ON l.x>=r.x ORDER BY l.x NULLS LAST"),vec![vec![i(0)],vec![z]]);
    }
    #[test]
    fn implicit_relation_alias_does_not_consume_join_or_query_clauses(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        assert_eq!(rows(&mut db,"SELECT t.x FROM a t WHERE t.x>1"),vec![vec![Value::Integer(2)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a l JOIN a r ON l.x=r.x"),vec![vec![Value::Count(2)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a WHERE x>1"),vec![vec![Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT * FROM a ORDER BY x LIMIT 1"),vec![vec![Value::Integer(1)]]);
    }
}


#[cfg(test)]
mod full_using_join_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->(Vec<String>,Vec<Vec<Value>>){
        let ResultSet::Rows{columns,rows}=db.execute(sql).unwrap()else{panic!("rows");};(columns,rows)
    }
    #[test]
    fn full_using_coalesces_unqualified_key_but_keeps_both_inputs(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,10),(2,20),(NULL,30)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(3,9),(NULL,11)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        let (names,out)=rows(&mut db,"SELECT * FROM a FULL JOIN b USING(k) ORDER BY k NULLS LAST,x NULLS LAST");
        assert_eq!(names,vec!["k","x","y"]);
        assert_eq!(out,vec![vec![i(1),i(10),i(7)],vec![i(2),i(20),z.clone()],vec![i(3),z.clone(),i(9)],
            vec![z.clone(),i(30),z.clone()],vec![z.clone(),z.clone(),i(11)]]);
        assert_eq!(rows(&mut db,"SELECT k,a.k,b.k FROM a FULL JOIN b USING(k) WHERE k=3").1,vec![vec![i(3),z.clone(),i(3)]]);
        assert_eq!(rows(&mut db,"SELECT k,COUNT(*),COUNT(a.k),COUNT(b.k) FROM a FULL JOIN b USING(k) GROUP BY k ORDER BY 1 NULLS LAST").1,
            vec![vec![i(1),Value::Count(1),Value::Count(1),Value::Count(1)],
                vec![i(2),Value::Count(1),Value::Count(1),Value::Count(0)],
                vec![i(3),Value::Count(1),Value::Count(0),Value::Count(1)],
                vec![z,Value::Count(2),Value::Count(0),Value::Count(0)]]);
        db.execute("CREATE TABLE out AS SELECT * FROM a FULL JOIN b USING(k)").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt;3][..]));
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn natural_full_uses_all_common_keys_and_rejects_no_common(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,t VARCHAR,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,t VARCHAR,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'a',5),(1,'b',6)").unwrap();
        db.execute("INSERT INTO b VALUES (1,'a',7),(1,'c',8)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a NATURAL FULL JOIN b").1,vec![vec![Value::Count(3)]]);
        assert_eq!(rows(&mut db,"SELECT k FROM a NATURAL FULL JOIN b WHERE t='c'").1,vec![vec![Value::Integer(1)]]);
        db.execute("CREATE TABLE c(z BIGINT)").unwrap();
        db.execute("INSERT INTO c VALUES (1),(2),(3)").unwrap();
        assert!(db.execute("SELECT COUNT(*) FROM a NATURAL JOIN c").is_err());
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a CROSS JOIN c").1,vec![vec![Value::Count(6)]]);
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod positional_join_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->(Vec<String>,Vec<Vec<Value>>){
        let ResultSet::Rows{columns,rows}=db.execute(sql).unwrap()else{panic!("rows");};(columns,rows)
    }
    #[test]
    fn positional_pairs_duplicate_null_and_unequal_lengths(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (9),(1),(1),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (5),(NULL),(7)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        let (names,out)=rows(&mut db,"SELECT * FROM a POSITIONAL JOIN b");
        assert_eq!(names,vec!["x","y"]);
        assert_eq!(out,vec![vec![i(9),i(5)],vec![i(1),z.clone()],vec![i(1),i(7)],vec![z.clone(),z.clone()]]);
        assert_eq!(rows(&mut db,"SELECT x,y FROM a POSITIONAL JOIN b WHERE x=1").1,
            vec![vec![i(1),z.clone()],vec![i(1),i(7)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*),COUNT(y),SUM(x+y) FROM a POSITIONAL JOIN b").1,
            vec![vec![Value::Count(4),Value::Count(2),i(22)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a POSITIONAL JOIN b").1,vec![vec![Value::Count(4)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn positional_empty_side_and_qualified_duplicate_names(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT)").unwrap();
        db.execute("INSERT INTO b VALUES (4),(8)").unwrap();
        assert_eq!(rows(&mut db,"SELECT l.x AS lx,r.x AS rx FROM a l POSITIONAL JOIN b r").1,
            vec![vec![Value::Null,Value::Integer(4)],vec![Value::Null,Value::Integer(8)]]);
        assert!(db.execute("SELECT x FROM a POSITIONAL JOIN b").is_err());
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a POSITIONAL JOIN b").1,vec![vec![Value::Count(2)]]);
        db.execute("DELETE FROM b").unwrap();
        assert_eq!(rows(&mut db,"SELECT * FROM a POSITIONAL JOIN b").1,Vec::<Vec<Value>>::new());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod mixed_using_numeric_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn using_preserves_primary_binding_and_exact_mixed_keys(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k DECIMAL(20,2))").unwrap();
        db.execute("INSERT INTO a VALUES (9007199254740992),(9007199254740993)").unwrap();
        db.execute("INSERT INTO b VALUES (9007199254740993.00),(9007199254740993.01)").unwrap();
        assert_eq!(rows(&mut db,"SELECT k FROM a JOIN b USING(k)"),vec![vec![Value::Integer(9007199254740993)]]);
        db.execute("CREATE TABLE l AS SELECT k FROM a LEFT JOIN b USING(k)").unwrap();
        db.execute("CREATE TABLE r AS SELECT k FROM a RIGHT JOIN b USING(k)").unwrap();
        assert_eq!(db.column_types("l"),Some(&[LogicalType::BigInt][..]));
        assert_eq!(db.column_types("r"),Some(&[LogicalType::Decimal(crate::numeric::DecimalType::new(20,2).unwrap())][..]));
        db.execute("CREATE TABLE f AS SELECT k FROM a FULL JOIN b USING(k)").unwrap();
        let ty=crate::numeric::DecimalType::new(21,2).unwrap();
        assert_eq!(db.column_types("f"),Some(&[LogicalType::Decimal(ty)][..]));
        let expected=[900719925474099200,900719925474099300,900719925474099301]
            .into_iter().map(|n|vec![Value::Decimal(crate::numeric::Decimal::from_scaled(ty,n).unwrap())]).collect::<Vec<_>>();
        assert_eq!(rows(&mut db,"SELECT k FROM f ORDER BY k"),expected);
    }
    #[test]
    fn mixed_integer_full_key_keeps_both_signed_ranges(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k UBIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (-1),(7)").unwrap();
        db.execute("INSERT INTO b VALUES (7),(18446744073709551615)").unwrap();
        db.execute("CREATE TABLE f AS SELECT k FROM a FULL JOIN b USING(k)").unwrap();
        assert_eq!(db.column_types("f"),Some(&[LogicalType::HugeInt][..]));
        assert_eq!(rows(&mut db,"SELECT k FROM f ORDER BY k"),vec![vec![Value::Integer(-1)],vec![Value::Integer(7)],vec![Value::Integer(18446744073709551615)]]);
    }
}


#[cfg(test)]
mod interval_distinct_group_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    fn interval(months:i32,days:i32,micros:i64)->Value{Value::Interval(crate::temporal::Interval{months,days,micros})}
    #[test]
    fn native_distinct_and_group_share_normalized_calendar_key(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,x INTERVAL)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'1 month'),(2,'30 days'),(3,'1 month -4 days'),(4,'26 days'),(5,NULL),(6,NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT DISTINCT x FROM a ORDER BY x NULLS LAST"),
            vec![vec![interval(1,-4,0)],vec![interval(1,0,0)],vec![Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT x,COUNT(*) FROM a GROUP BY x ORDER BY x NULLS LAST"),
            vec![vec![interval(1,-4,0),Value::Count(2)],vec![interval(1,0,0),Value::Count(2)],vec![Value::Null,Value::Count(2)]]);
        assert_eq!(rows(&mut db,"SELECT DISTINCT ON (x) id,x FROM a ORDER BY x NULLS LAST,id DESC"),
            vec![vec![Value::Integer(4),interval(0,26,0)],vec![Value::Integer(2),interval(0,30,0)],vec![Value::Integer(6),Value::Null]]);
    }
    #[test]
    fn computed_interval_distinct_and_native_composite_key(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x INTERVAL)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'1 month'),(1,'30 days'),(2,'30 days'),(2,NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT DISTINCT k,x FROM a").len(),3);
        assert_eq!(rows(&mut db,"SELECT DISTINCT CAST(x AS INTERVAL) FROM a").len(),2);
        assert_eq!(rows(&mut db,"SELECT k,COUNT(*) FROM a GROUP BY k,x ORDER BY k").len(),3);
    }
}


#[cfg(test)]
mod interval_join_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn interval_equality_null_safe_outer_and_range_counts(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x INTERVAL,id BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x INTERVAL,id BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('1 month',1),('30 days',2),('26 days',3),(NULL,4)").unwrap();
        db.execute("INSERT INTO b VALUES ('720 hours',1),('1 month -4 days',2),('40 days',3),(NULL,4)").unwrap();
        for (q,n) in [
            ("SELECT COUNT(*) FROM a JOIN b ON a.x=b.x",3),
            ("SELECT COUNT(*) FROM a FULL JOIN b ON a.x=b.x",6),
            ("SELECT COUNT(*) FROM a JOIN b ON a.x IS NOT DISTINCT FROM b.x",4),
            ("SELECT COUNT(*) FROM a JOIN b ON a.x<b.x",4),
            ("SELECT COUNT(*) FROM a SEMI JOIN b ON a.x=b.x",3),
            ("SELECT COUNT(*) FROM a ANTI JOIN b ON a.x=b.x",1),
        ]{assert_eq!(rows(&mut db,q),vec![vec![Value::Count(n)]]);}
    }
    #[test]
    fn interval_join_grouping_and_distinct_preserve_calendar_representative(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x INTERVAL,id BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x INTERVAL,id BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('1 month',1),('30 days',2)").unwrap();
        db.execute("INSERT INTO b VALUES ('30 days',7),('720 hours',8)").unwrap();
        let result=rows(&mut db,"SELECT a.x,COUNT(*),COUNT(DISTINCT b.x),SUM(b.id) FROM a JOIN b ON a.x=b.x GROUP BY a.x");
        assert_eq!(result.len(),1);
        assert_eq!(&result[0][1..],&[Value::Count(4),Value::Count(1),Value::Integer(30)]);
        let result=rows(&mut db,"SELECT a.id,b.id FROM a JOIN b ON a.x=b.x ORDER BY 1,2");
        assert_eq!(result,vec![vec![Value::Integer(1),Value::Integer(7)],vec![Value::Integer(1),Value::Integer(8)],
            vec![Value::Integer(2),Value::Integer(7)],vec![Value::Integer(2),Value::Integer(8)]]);
    }
}


#[cfg(test)]
mod mixed_temporal_join_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn mixed_precision_equality_range_and_asof(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(t TIMESTAMP_S,id BIGINT)").unwrap();
        db.execute("CREATE TABLE b(t TIMESTAMP_MS,id BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('1969-12-31 23:59:59',1),('1970-01-01 00:00:00',2),(NULL,3)").unwrap();
        db.execute("INSERT INTO b VALUES ('1969-12-31 23:59:59.000',4),('1969-12-31 23:59:59.500',5),('1970-01-01 00:00:00.001',6),(NULL,7)").unwrap();
        assert_eq!(rows(&mut db,"SELECT a.id,b.id FROM a JOIN b ON a.t=b.t"),vec![vec![Value::Integer(1),Value::Integer(4)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.t IS NOT DISTINCT FROM b.t"),vec![vec![Value::Count(2)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.t<b.t"),vec![vec![Value::Count(3)]]);
        assert_eq!(rows(&mut db,"SELECT b.id FROM a ASOF LEFT JOIN b ON a.t>=b.t ORDER BY a.id"),vec![vec![Value::Integer(4)],vec![Value::Integer(5)],vec![Value::Null]]);
    }
    #[test]
    fn mixed_date_using_preserves_primary_binding_and_full_common_type(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(t DATE)").unwrap();
        db.execute("CREATE TABLE b(t TIMESTAMP_MS)").unwrap();
        db.execute("INSERT INTO a VALUES ('1970-01-01'),('1970-01-02')").unwrap();
        db.execute("INSERT INTO b VALUES ('1970-01-01 00:00:00'),('1970-01-01 00:00:00.001')").unwrap();
        assert_eq!(rows(&mut db,"SELECT t FROM a JOIN b USING(t)"),vec![vec![Value::Date(0)]]);
        db.execute("CREATE TABLE c AS SELECT t FROM a FULL JOIN b USING(t)").unwrap();
        assert_eq!(db.column_types("c"),Some(&[LogicalType::TimestampMs][..]));
        assert_eq!(rows(&mut db,"TABLE c ORDER BY 1"),vec![vec![Value::TimestampMs(0)],vec![Value::TimestampMs(1)],vec![Value::TimestampMs(86_400_000)]]);
    }
}


#[cfg(test)]
mod timetz_relational_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn timetz_identity_preserves_offset_and_duplicate_multiplicity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(t TIMETZ,id BIGINT)").unwrap();
        db.execute("CREATE TABLE b(t TIMETZ,id BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('13:00:00+01',1),('13:00:00+01',2),('12:00:00+00',3),(NULL,4)").unwrap();
        db.execute("INSERT INTO b VALUES ('12:00:00+00',5),('11:00:00-01',6),('13:00:00+01',7),(NULL,8)").unwrap();
        for (q,n) in [
            ("SELECT COUNT(*) FROM a JOIN b ON a.t=b.t",3),
            ("SELECT COUNT(*) FROM a JOIN b ON a.t IS NOT DISTINCT FROM b.t",4),
            ("SELECT COUNT(*) FROM a JOIN b ON a.t<b.t",5),
            ("SELECT COUNT(DISTINCT t) FROM a",2),
        ]{assert_eq!(rows(&mut db,q),vec![vec![Value::Count(n)]]);}
        assert_eq!(rows(&mut db,"SELECT b.id FROM a ASOF LEFT JOIN b ON a.t>=b.t ORDER BY a.id"),
            vec![vec![Value::Integer(7)],vec![Value::Integer(7)],vec![Value::Integer(5)],vec![Value::Null]]);
    }
    #[test]
    fn timetz_correlation_and_grouping_share_offset_sensitive_identity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(t TIMETZ,id BIGINT)").unwrap();
        db.execute("CREATE TABLE b(t TIMETZ)").unwrap();
        db.execute("INSERT INTO a VALUES ('13:00:00+01',1),('12:00:00+00',2),(NULL,3)").unwrap();
        db.execute("INSERT INTO b VALUES ('12:00:00+00'),('12:00:00+00'),(NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT o.id,EXISTS(SELECT 1 FROM b AS i WHERE i.t=o.t) AS e FROM a AS o ORDER BY o.id"),
            vec![vec![Value::Integer(1),Value::Boolean(false)],vec![Value::Integer(2),Value::Boolean(true)],vec![Value::Integer(3),Value::Boolean(false)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(DISTINCT a.t),COUNT(*) FROM a JOIN b ON a.t=b.t"),
            vec![vec![Value::Count(1),Value::Count(2)]]);
    }
}


#[cfg(test)]
mod normalized_multiway_join_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn interval_and_mixed_timestamp_composite_inner_chain(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k INTERVAL,t DATE,id BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k INTERVAL,t TIMESTAMP_S,id BIGINT)").unwrap();
        db.execute("CREATE TABLE c(k INTERVAL,t TIMESTAMP_MS,id BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('1 month','1970-01-01',1),('30 days','1970-01-01',2),(NULL,'1970-01-01',3)").unwrap();
        db.execute("INSERT INTO b VALUES ('720 hours','1970-01-01 00:00:00',4),('30 days','1970-01-01 00:00:01',5)").unwrap();
        db.execute("INSERT INTO c VALUES ('30 days','1970-01-01 00:00:00.000',6),('1 month','1970-01-01 00:00:00.000',7),('30 days','1970-01-01 00:00:00.500',8)").unwrap();
        let join="FROM a JOIN b ON a.k=b.k AND a.t=b.t JOIN c ON b.k=c.k AND b.t=c.t";
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) {join}")),vec![vec![Value::Count(4)]]);
        assert_eq!(rows(&mut db,&format!("SELECT a.id,c.id {join} ORDER BY 1,2")),
            vec![vec![Value::Integer(1),Value::Integer(6)],vec![Value::Integer(1),Value::Integer(7)],
                 vec![Value::Integer(2),Value::Integer(6)],vec![Value::Integer(2),Value::Integer(7)]]);
        let result=rows(&mut db,&format!("SELECT a.k,COUNT(DISTINCT c.k),COUNT(*) {join} GROUP BY a.k"));
        assert_eq!(result.len(),1);assert_eq!(&result[0][1..],&[Value::Count(1),Value::Count(4)]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.k=b.k AND a.t=b.t JOIN c ON b.k=c.k AND b.t<c.t"),vec![vec![Value::Count(2)]]);
    }
    #[test]
    fn normalized_multiway_keeps_nulls_out_of_composite_matches(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(t DATE)").unwrap();
        db.execute("CREATE TABLE b(t TIMESTAMP_MS)").unwrap();
        db.execute("CREATE TABLE c(t TIMESTAMP_NS)").unwrap();
        db.execute("INSERT INTO a VALUES ('1970-01-01'),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES ('1970-01-01 00:00:00'),(NULL)").unwrap();
        db.execute("INSERT INTO c VALUES ('1970-01-01 00:00:00'),(NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON a.t=b.t JOIN c ON b.t=c.t"),vec![vec![Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a LEFT JOIN b ON a.t=b.t JOIN c ON b.t=c.t"),vec![vec![Value::Count(1)]]);
    }
}


#[cfg(test)]
mod outer_chain_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn left_association_and_final_where_preserve_null_extension(){
        let mut db=Database::default();
        for t in ["a","b","c"]{db.execute(&format!("CREATE TABLE {t}(k BIGINT)")).unwrap();}
        db.execute("INSERT INTO a VALUES (1),(2),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(1),(3)").unwrap();
        db.execute("INSERT INTO c VALUES (1),(4)").unwrap();
        let q="FROM a LEFT JOIN b ON a.k=b.k FULL JOIN c ON b.k=c.k";
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows(&mut db,&format!("SELECT a.k,b.k,c.k {q} ORDER BY 1 NULLS LAST,3 NULLS LAST")),
            vec![vec![i(1),i(1),i(1)],vec![i(1),i(1),i(1)],vec![i(2),z.clone(),z.clone()],
                vec![z.clone(),z.clone(),i(4)],vec![z.clone(),z.clone(),z.clone()]]);
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) {q} WHERE c.k IS NULL")),vec![vec![Value::Count(2)]]);
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*),COUNT(a.k),COUNT(b.k),COUNT(c.k) {q}")),
            vec![vec![Value::Count(5),Value::Count(3),Value::Count(2),Value::Count(3)]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn right_chain_can_reference_earlier_input_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(y BIGINT)").unwrap();
        db.execute("CREATE TABLE c(z BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(3)").unwrap();
        db.execute("INSERT INTO c VALUES (2),(4)").unwrap();
        db.execute("CREATE TABLE r AS SELECT a.x,b.y,c.z FROM a LEFT JOIN b ON a.x=b.y RIGHT JOIN c ON a.x=c.z").unwrap();
        assert_eq!(rows(&mut db,"TABLE r ORDER BY z"),vec![vec![Value::Integer(2),Value::Null,Value::Integer(2)],
            vec![Value::Null,Value::Null,Value::Integer(4)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a LEFT JOIN b ON FALSE LEFT JOIN c ON TRUE"),
            vec![vec![Value::Count(4)]]);
        assert_eq!(db.catalog.len(),4);
        assert!(db.execute("SELECT missing FROM a LEFT JOIN b ON a.x=b.y LEFT JOIN c ON a.x=c.z").is_err());
        assert_eq!(db.catalog.len(),4);
    }
}


#[cfg(test)]
mod existence_chain_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn semi_anti_chain_preserves_left_bag_and_hides_right_columns(){
        let mut db=Database::default();
        for t in ["a","b","c","d"]{db.execute(&format!("CREATE TABLE {t}(k BIGINT)")).unwrap();}
        db.execute("INSERT INTO a VALUES (1),(1),(2),(3),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(1),(2),(NULL)").unwrap();
        db.execute("INSERT INTO c VALUES (2),(NULL)").unwrap();
        db.execute("INSERT INTO d VALUES (1),(4)").unwrap();
        let q="FROM a SEMI JOIN b ON a.k=b.k ANTI JOIN c ON a.k=c.k FULL JOIN d ON a.k=d.k";
        assert_eq!(rows(&mut db,&format!("SELECT a.k,d.k {q} ORDER BY 1 NULLS LAST")),
            vec![vec![Value::Integer(1),Value::Integer(1)],vec![Value::Integer(1),Value::Integer(1)],vec![Value::Null,Value::Integer(4)]]);
        let ResultSet::Rows{columns,..}=db.execute(&format!("SELECT * {q}")).unwrap()else{panic!("rows");};
        assert_eq!(columns,vec!["k","k"]);
        assert!(db.execute(&format!("SELECT b.k {q}")).is_err());
        assert!(db.execute("SELECT COUNT(*) FROM a SEMI JOIN b ON a.k=b.k LEFT JOIN c ON b.k=c.k").is_err());
        assert_eq!(db.catalog.len(),4);
    }
    #[test]
    fn stage_local_arithmetic_uses_null_extended_prefix(){
        let mut db=Database::default();
        for t in ["a","b","c"]{db.execute(&format!("CREATE TABLE {t}(k BIGINT)")).unwrap();}
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (2)").unwrap();
        db.execute("INSERT INTO c VALUES (3),(4)").unwrap();
        assert_eq!(rows(&mut db,"SELECT a.k,b.k,c.k FROM a LEFT JOIN b ON a.k+1=b.k LEFT JOIN c ON b.k+1=c.k ORDER BY a.k"),
            vec![vec![Value::Integer(1),Value::Integer(2),Value::Integer(3)],vec![Value::Integer(2),Value::Null,Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a LEFT JOIN b ON a.k+1=b.k SEMI JOIN c ON b.k+1=c.k"),vec![vec![Value::Count(1)]]);
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod boolean_join_chain_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn residuals_are_bound_at_their_original_stage(){
        let mut db=Database::default();
        for t in ["a","b","c"]{db.execute(&format!("CREATE TABLE {t}(k BIGINT)")).unwrap();}
        db.execute("INSERT INTO a VALUES (1),(2),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(3)").unwrap();
        db.execute("INSERT INTO c VALUES (3),(NULL)").unwrap();
        let q="FROM a LEFT JOIN b ON a.k=b.k OR a.k IS NULL LEFT JOIN c ON b.k=c.k OR (b.k IS NULL AND c.k IS NULL)";
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) {q}")),vec![vec![Value::Count(4)]]);
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) {q} WHERE c.k=3")),vec![vec![Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a LEFT JOIN b ON a.k=b.k LEFT JOIN c ON b.k IS NOT DISTINCT FROM c.k"),vec![vec![Value::Count(3)]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn inner_boolean_chain_and_scope_errors(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(y BIGINT)").unwrap();
        db.execute("CREATE TABLE c(z BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(3)").unwrap();
        db.execute("INSERT INTO c VALUES (3)").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM a JOIN b ON x=y OR y=3 JOIN c ON NOT (y<>z)"),vec![vec![Value::Count(2)]]);
        assert!(db.execute("SELECT COUNT(*) FROM a LEFT JOIN b ON a.x=b.y OR c.z=b.y LEFT JOIN c ON TRUE").is_err());
        assert!(db.execute("SELECT COUNT(*) FROM a SEMI JOIN b ON a.x=b.y LEFT JOIN c ON b.y=c.z OR a.x=c.z").is_err());
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod join_chain_consumer_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    fn setup()->Database{
        let mut db=Database::default();
        for t in ["a","b","c"]{db.execute(&format!("CREATE TABLE {t}(k BIGINT)")).unwrap();}
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(1)").unwrap();
        db.execute("INSERT INTO c VALUES (3),(4)").unwrap();
        db
    }
    const Q:&str="FROM a LEFT JOIN b ON a.k=b.k LEFT JOIN c ON b.k<c.k";
    #[test]
    fn distinct_on_and_window_consume_completed_join(){
        let mut db=setup();let i=Value::Integer;let z=Value::Null;
        let expected=vec![vec![i(1),i(4)],vec![i(2),z.clone()]];
        assert_eq!(rows(&mut db,&format!("SELECT DISTINCT ON (a.k) a.k AS ak,c.k AS ck {Q} ORDER BY a.k,c.k DESC NULLS LAST")),expected);
        assert_eq!(rows(&mut db,&format!("SELECT a.k AS ak,c.k AS ck,ROW_NUMBER() OVER (PARTITION BY a.k ORDER BY c.k DESC NULLS LAST) AS rn {Q} QUALIFY rn=1 ORDER BY ak")),
            vec![vec![i(1),i(4),i(1)],vec![i(2),z,i(1)]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn grouping_sets_and_hidden_having_aggregates_remain_post_join(){
        let mut db=setup();
        assert_eq!(rows(&mut db,&format!("SELECT a.k AS ak,COUNT(b.k) AS n {Q} GROUP BY ROLLUP(a.k) HAVING COUNT(*)>0 ORDER BY 1 NULLS LAST")),
            vec![vec![Value::Integer(1),Value::Count(4)],vec![Value::Integer(2),Value::Count(0)],vec![Value::Null,Value::Count(4)]]);
        assert_eq!(rows(&mut db,&format!("SELECT a.k AS ak,COUNT(*) AS n {Q} GROUP BY a.k HAVING a.k=1 AND COUNT(c.k)>0")),
            vec![vec![Value::Integer(1),Value::Count(4)]]);
        assert!(db.execute(&format!("SELECT a.k AS ak,COUNT(*) {Q} GROUP BY a.k HAVING missing>0")).is_err());
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn full_using_and_positional_reuse_consumer_binding(){
        let mut db=setup();
        assert_eq!(rows(&mut db,"SELECT k,COUNT(*) FROM a FULL JOIN b USING(k) GROUP BY ROLLUP(k) ORDER BY 1 NULLS LAST"),
            vec![vec![Value::Integer(1),Value::Count(2)],vec![Value::Integer(2),Value::Count(1)],vec![Value::Null,Value::Count(3)]]);
        assert_eq!(rows(&mut db,"SELECT a.k AS ak,ROW_NUMBER() OVER (ORDER BY c.k DESC) AS rn FROM a POSITIONAL JOIN c QUALIFY rn=1"),
            vec![vec![Value::Integer(2),Value::Integer(1)]]);
        assert_eq!(db.catalog.len(),3);
    }
}

#[cfg(test)]
mod transaction_clock_tests{
    use super::*;
    #[test]
    fn nested_scope_retains_snapshot_and_restores_parent(){
        assert!(session_timestamp().is_err());
        {
            let _scope=ClockScope::enter(Some(123)).unwrap();
            assert_eq!(session_timestamp().unwrap(),123);
            {
                let _nested=ClockScope::enter(Some(456)).unwrap();
                assert_eq!(session_timestamp().unwrap(),123);
            }
            assert_eq!(session_timestamp().unwrap(),123);
        }
        assert!(session_timestamp().is_err());
    }
    #[test]
    fn transaction_clock_is_stable_and_not_catalog_state(){
        let mut db=Database::default();
        db.begin().unwrap();
        let t=db.transaction.as_ref().unwrap().2;
        let _scope=ClockScope::enter(Some(t)).unwrap();
        assert_eq!(session_timestamp().unwrap(),t);
        db.rollback().unwrap();
        assert!(db.transaction.is_none());
    }
}


#[cfg(test)]
mod extended_join_width_port_tests {
    use super::*;

    fn rows(db: &mut Database, sql: &str) -> Vec<Vec<Value>> {
        let ResultSet::Rows { rows, .. } = db.execute(sql).unwrap() else { panic!("expected rows") };
        rows
    }

    fn setup() -> Database {
        let mut db = Database::default();
        for i in 0..16 {
            db.execute(&format!("CREATE TABLE t{i}(k BIGINT)")).unwrap();
            db.execute(&format!("INSERT INTO t{i} VALUES (1)")).unwrap();
        }
        db.execute("INSERT INTO t0 VALUES (2)").unwrap();
        db
    }

    fn chain(n: usize, join: &str, condition: impl Fn(usize) -> String) -> String {
        let mut sql = String::from("FROM t0");
        for i in 1..n {
            sql.push_str(&format!(" {join} t{i} {}", condition(i)));
        }
        sql
    }

    #[test]
    fn sixteen_outer_and_using_inputs_keep_null_extension_and_clean_scope() {
        let mut db = setup();
        let outer = chain(16, "LEFT JOIN", |i| format!("ON t{}.k=t{i}.k", i-1));
        assert_eq!(rows(&mut db, &format!("SELECT COUNT(*),COUNT(t15.k) {outer}")),
            vec![vec![Value::Count(2), Value::Count(1)]]);
        let using = chain(16, "LEFT JOIN", |_| "USING(k)".into());
        assert_eq!(rows(&mut db, &format!("SELECT k {using} ORDER BY k")),
            vec![vec![Value::Integer(1)], vec![Value::Integer(2)]]);
        assert_eq!(db.catalog.len(),16);
    }

    #[test]
    fn nine_boolean_and_sixteen_comparison_inputs() {
        let mut db = setup();
        let boolean = chain(9, "JOIN", |i| format!("ON t{}.k=t{i}.k OR t{i}.k IS NULL", i-1));
        assert_eq!(rows(&mut db, &format!("SELECT COUNT(*) {boolean}")),
            vec![vec![Value::Count(1)]]);
        let comparison = chain(16, "JOIN", |i| format!("ON t{}.k<=t{i}.k", i-1));
        assert_eq!(rows(&mut db, &format!("SELECT t0.k,t15.k {comparison}")),
            vec![vec![Value::Integer(1), Value::Integer(1)]]);
        assert_eq!(db.catalog.len(),16);
    }

    #[test]
    fn nine_relation_lateral_chain_preserves_parameter_scope() {
        let mut db = setup();
        let mut query = String::from("SELECT d8.v FROM t0 CROSS JOIN LATERAL (SELECT t0.k+1 AS v) d1");
        for i in 2..=8 {
            query.push_str(&format!(" CROSS JOIN LATERAL (SELECT d{}.v+1 AS v) d{i}", i-1));
        }
        query.push_str(" ORDER BY 1");
        assert_eq!(rows(&mut db, &query),
            vec![vec![Value::Integer(9)], vec![Value::Integer(10)]]);
        assert_eq!(db.catalog.len(),16);
    }

    #[test]
    fn seventeenth_relation_still_hits_parser_budget() {
        let mut db = setup();
        let mut query = chain(16, "LEFT JOIN", |i| format!("ON t{}.k=t{i}.k", i-1));
        query.push_str(" LEFT JOIN t0 AS extra ON t15.k=extra.k");
        assert!(db.execute(&format!("SELECT COUNT(*) {query}")).is_err());
        assert_eq!(db.catalog.len(),16);
    }
}


#[cfg(test)]
mod computed_group_all_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows")};rows
    }
    fn setup()->Database{
        let mut db=Database::default();
        db.execute("CREATE TABLE t(k BIGINT,x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,2),(2,1),(3,1),(NULL,4),(1,2)").unwrap();
        db
    }
    #[test]
    fn computed_keys_preserve_bags_nulls_and_having_aliases(){
        let mut db=setup();
        assert_eq!(rows(&mut db,"SELECT k+x AS g,COUNT(*) AS n FROM t GROUP BY ALL ORDER BY g NULLS LAST"),
            vec![vec![Value::Integer(3),Value::Count(3)],vec![Value::Integer(4),Value::Count(1)],vec![Value::Null,Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT k+x AS g,SUM(x) AS total FROM t WHERE x<4 GROUP BY ALL HAVING total>2 ORDER BY g"),
            vec![vec![Value::Integer(3),Value::Integer(5)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn star_grouping_and_mixed_named_computed_keys(){
        let mut db=setup();
        assert_eq!(rows(&mut db,"SELECT *,COUNT(*) FROM t GROUP BY ALL ORDER BY 1 NULLS LAST,2"),
            vec![vec![Value::Integer(1),Value::Integer(2),Value::Count(2)],vec![Value::Integer(2),Value::Integer(1),Value::Count(1)],vec![Value::Integer(3),Value::Integer(1),Value::Count(1)],vec![Value::Null,Value::Integer(4),Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT k,k+x AS g,COUNT(*) FROM t GROUP BY ALL ORDER BY 1 NULLS LAST"),
            vec![vec![Value::Integer(1),Value::Integer(3),Value::Count(2)],vec![Value::Integer(2),Value::Integer(3),Value::Count(1)],vec![Value::Integer(3),Value::Integer(4),Value::Count(1)],vec![Value::Null,Value::Null,Value::Count(1)]]);
    }
    #[test]
    fn empty_group_ctas_retains_declared_types(){
        let mut db=setup();
        db.execute("CREATE TABLE out AS SELECT CAST(k+x AS BIGINT) AS g,COUNT(*) AS n FROM t WHERE x>99 GROUP BY ALL").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::BigInt][..]));
        assert!(rows(&mut db,"SELECT * FROM out").is_empty());
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn cte_scope_and_failed_binding_restore_catalog(){
        let mut db=setup();
        assert_eq!(rows(&mut db,"WITH c AS (SELECT k+x AS g,COUNT(*) AS n FROM t GROUP BY ALL) SELECT g,n FROM c WHERE g=3"),
            vec![vec![Value::Integer(3),Value::Integer(3)]]);
        assert!(db.execute("SELECT missing+x AS g,COUNT(*) FROM t GROUP BY ALL").is_err());
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod joined_group_all_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows")};rows
    }
    fn setup()->Database{
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,2),(1,3),(2,5),(3,7)").unwrap();
        db.execute("INSERT INTO b VALUES (1,4),(1,4),(2,NULL),(4,9)").unwrap();
        db
    }
    #[test]
    fn inner_left_and_full_group_keys_use_joined_rows(){
        let mut db=setup();
        for (kind,null_count) in [("INNER",1),("LEFT",2),("FULL",3)]{
            let q=format!("SELECT a.x+b.y AS g,COUNT(*) AS n FROM a {kind} JOIN b ON a.k=b.k GROUP BY ALL ORDER BY g NULLS LAST");
            assert_eq!(rows(&mut db,&q),vec![vec![Value::Integer(6),Value::Count(2)],vec![Value::Integer(7),Value::Count(2)],vec![Value::Null,Value::Count(null_count)]]);
        }
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn semi_anti_star_groups_exclude_hidden_input(){
        let mut db=setup();
        assert_eq!(rows(&mut db,"SELECT *,COUNT(*) FROM a SEMI JOIN b ON a.k=b.k GROUP BY ALL ORDER BY 1,2"),
            vec![vec![Value::Integer(1),Value::Integer(2),Value::Count(1)],vec![Value::Integer(1),Value::Integer(3),Value::Count(1)],vec![Value::Integer(2),Value::Integer(5),Value::Count(1)]]);
        assert_eq!(rows(&mut db,"SELECT a.x+1 AS g,COUNT(*) FROM a ANTI JOIN b ON a.k=b.k GROUP BY ALL"),
            vec![vec![Value::Integer(8),Value::Count(1)]]);
        assert!(db.execute("SELECT b.y+1 AS g,COUNT(*) FROM a SEMI JOIN b ON a.k=b.k GROUP BY ALL").is_err());
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn join_star_retains_duplicate_headings_and_bag_counts(){
        let mut db=setup();
        let ResultSet::Rows{columns,rows:r}=db.execute("SELECT *,COUNT(*) AS n FROM a JOIN b ON a.k=b.k GROUP BY ALL ORDER BY 1,2").unwrap()else{panic!("rows")};
        assert_eq!(columns,vec!["k","x","k","y","n"]);
        assert_eq!(r,vec![vec![Value::Integer(1),Value::Integer(2),Value::Integer(1),Value::Integer(4),Value::Count(2)],
            vec![Value::Integer(1),Value::Integer(3),Value::Integer(1),Value::Integer(4),Value::Count(2)],
            vec![Value::Integer(2),Value::Integer(5),Value::Integer(2),Value::Null,Value::Count(1)]]);
    }
    #[test]
    fn joined_group_ctas_having_and_scope_cleanup(){
        let mut db=setup();
        db.execute("CREATE TABLE out AS SELECT CAST(a.x+b.y AS BIGINT) AS g,COUNT(*) AS n FROM a LEFT JOIN b ON a.k=b.k WHERE a.k<3 GROUP BY ALL HAVING n>1").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::BigInt][..]));
        assert_eq!(rows(&mut db,"SELECT g,n FROM out ORDER BY g"),vec![vec![Value::Integer(6),Value::Integer(2)],vec![Value::Integer(7),Value::Integer(2)]]);
        assert!(db.execute("SELECT k+1 AS g,COUNT(*) FROM a JOIN b ON a.k=b.k GROUP BY ALL").is_err());
        assert_eq!(db.catalog.len(),3);
    }
}
