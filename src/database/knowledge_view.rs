//! Internal typed relation loader for snapshot projections. Reuse the
//! native catalog, dictionary, compressed blocks and SQL executor.
use super::*;
mod join;

impl Database{
    pub(crate) fn install_snapshot_relation(&mut self,name:&str,
        schema:&[(&str,LogicalType)],rows:Vec<Vec<Value>>)->Result<(),DatabaseError>{
        if self.in_transaction(){return Err(error("snapshot projection inside transaction"));}
        if rows.len()>self.limits.max_table_rows||rows.iter().any(|r|r.len()!=schema.len()){
            return Err(error("snapshot relation shape or row limit"));
        }
        let create=Statement::Create(name.to_owned(),schema.iter()
            .map(|(n,t)|(n.to_string(),*t,None,false)).collect(),Vec::new(),Vec::new(),Vec::new());
        let rows=rows.into_iter().map(|r|r.into_iter().map(insert_input_from_value)
            .collect::<Result<Vec<_>,_>>()).collect::<Result<Vec<_>,_>>()?;
        let insert=Statement::Insert(name.to_owned(),None,rows,sql::ConflictAction::Error);
        self.install_ctas(create,insert)?;
        Ok(())
    }
    /// Attach detached projection tables to a private SQL catalog.
    /// No implicit replacement of ordinary user tables is permitted.
    pub(crate) fn attach_knowledge_projection(&mut self,projection:Database)->Result<(),DatabaseError>{
        if self.in_transaction()||projection.in_transaction(){return Err(error("projection inside SQL transaction"));}
        if self.catalog.len().checked_add(projection.catalog.len()).map_or(true,|n|n>self.limits.max_tables){
            return Err(error("projection catalog limit"));
        }
        if projection.catalog.keys().any(|name|self.catalog.contains_key(name)){
            return Err(error("knowledge projection table name collision"));
        }
        self.catalog.extend(projection.catalog);
        Ok(())
    }

    /// Conservative syntactic certificate for simple base-table SELECTs.
    /// No inferred dependencies, subqueries, table functions, volatile
    /// expressions, CTEs or computed predicates. Require an explicit
    /// ORDER BY or a single aggregate row before narrowing the scope.
    pub(crate) fn paired_select_tables(&self,statement:&str)->Option<BTreeSet<String>>{
        self.paired_select_tables_impl(statement,false)
    }
    // Outer/existence joins require a different execution decomposition.
    // Keep the existing observation admission rules separate for now.
    fn paired_select_tables_impl(&self,statement:&str,allow_non_inner:bool)->Option<BTreeSet<String>>{
        let Statement::Select(s)=sql::parse_with_types(statement,&self.type_aliases).ok()? else{return None;};
        if s.relations.is_empty()||!s.ctes.is_empty()||!s.set_ops.is_empty()||
            !s.join_expressions.is_empty()||!s.join_predicates.is_empty()||
            s.asof||s.positional||s.using_join.is_some()||!s.using_columns.is_empty()||
            s.grouping_sets.is_some()||s.having.is_some()||s.qualify.is_some()||
            !s.items.iter().all(|i|matches!(i,Item::Star|Item::Column(_)|Item::Aggregate(..)))||
            (!allow_non_inner&&s.joins.iter().any(|j|*j!=sql::JoinType::Inner)){
            return None;
        }
        let aggregate_only=s.groups.is_empty()&&!s.items.is_empty()&&
            s.items.iter().all(|i|matches!(i,Item::Aggregate(..)));
        if s.order.is_empty()&&!aggregate_only{return None;}
        fn simple(c:&Condition,depth:usize)->bool{
            if depth>64{return false;}
            match c{
                Condition::Compare(..)|Condition::RealCompare(..)|Condition::TextCompare(..)|
                Condition::IsNull(_)|Condition::Truth(_)|Condition::ColumnCompare(..)|Condition::Constant(_)=>true,
                Condition::And(a,b)|Condition::Or(a,b)=>simple(a,depth+1)&&simple(b,depth+1),
                Condition::Not(a)=>simple(a,depth+1),
                _=>false,
            }
        }
        if s.filter.as_ref().is_some_and(|c|!simple(c,0)){return None;}
        let mut names=BTreeSet::new();
        for r in &s.relations{
            if r.json_source.is_some()||r.series_source.is_some()||r.unnest_source.is_some()||
                r.ppr_source.is_some()||r.derived.is_some()||r.table.is_empty(){
                return None;
            }
            let name=sql::base_relation_name(&r.table);
            // Legacy evidence codecs expose only default-schema names.
            // Use complete snapshot evidence for other schemas.
            if !sql::catalog_identifier(name){return None;}
            names.insert(name.to_owned());
        }
        Some(names)
    }

    /// A narrower certificate for one ordinary BIGINT table. All names
    /// influencing projection, predicates and ordering must resolve exactly.
    /// Unsupported forms continue through the existing table-level scope.
    pub(crate) fn paired_select_columns(&self,statement:&str)->Option<(String,BTreeSet<String>)>{
        let tables=self.paired_select_tables(statement)?;
        let Statement::Select(s)=sql::parse_with_types(statement,&self.type_aliases).ok()? else{return None;};
        if tables.len()!=1||s.relations.len()!=1||!s.equalities.is_empty()||
            !s.range_comparisons.is_empty()||!s.joins.is_empty()||
            s.distinct.is_some()||s.distinct_args.iter().any(|b|*b){
            return None;
        }
        let r=&s.relations[0];
        let table=sql::base_relation_name(&r.table);
        let entry=self.catalog.get(table)?;
        if entry.types.iter().any(|t|*t!=LogicalType::BigInt)||
            !entry.keys.is_empty()||!entry.checks.is_empty()||!entry.foreign.is_empty(){
            return None;
        }
        let mut columns=BTreeSet::new();
        let mut add=|n:&Name|{
            if n.qualifier.as_ref().is_some_and(|q|q!=&r.alias)||
                entry.names.iter().filter(|c|*c==&n.column).count()!=1{return false;}
            columns.insert(n.column.clone());true
        };
        for item in &s.items{
            match item{
                Item::Column(n)|Item::Aggregate(_,Some(n))=>if !add(n){return None;},
                Item::Aggregate(Agg::Count,None)=>{},
                _=>return None,
            }
        }
        for group in &s.groups{if !add(group){return None;}}
        fn predicate(c:&Condition,depth:usize,add:&mut impl FnMut(&Name)->bool)->bool{
            if depth>64{return false;}
            match c{
                Condition::Compare(n,..)|Condition::RealCompare(n,..)|Condition::TextCompare(n,..)|
                Condition::IsNull(n)|Condition::Truth(n)=>add(n),
                Condition::ColumnCompare(a,_,b)=>add(a)&&add(b),
                Condition::Constant(_)=>true,
                Condition::And(a,b)|Condition::Or(a,b)=>predicate(a,depth+1,add)&&predicate(b,depth+1,add),
                Condition::Not(a)=>predicate(a,depth+1,add),
                _=>false,
            }
        }
        if s.filter.as_ref().is_some_and(|c|!predicate(c,0,&mut add)){return None;}
        // Positional/ALL ordering only observes already projected
        // coordinates. Output aliases still use the conservative fallback.
        for order in &s.order{
            match &order.key{
                OrderKey::Column(n)=>{
                    if s.aliases.iter().flatten().any(|alias|alias==&n.column)||!add(n){return None;}
                }
                OrderKey::Position(i) if *i<s.items.len()=>{},
                OrderKey::All=>{},
                _=>return None,
            }
        }
        drop(add);
        // COUNT(*) without a predicate still depends on row shape. Pin
        // one existing lane conservatively rather than a zero-lane scope.
        if columns.is_empty()&&s.items.iter().all(|i|matches!(i,Item::Aggregate(Agg::Count,None))){
            columns.insert(entry.names.first()?.clone());
        }
        if columns.is_empty()||columns.len()>4096{return None;}
        Some((table.to_owned(),columns))
    }

    /// Conservative mutation footprint used only for cache eviction.
    /// No FOREIGN KEY catalog, query-derived mutation, type change,
    /// rename, or unfamiliar statement may retain another table's pins.
    pub(crate) fn paired_mutation_table(&self,statement:&str)->Option<String>{
        if self.catalog.values().any(|entry|!entry.foreign.is_empty()){return None;}
        let stmt=sql::parse_with_types(statement,&self.type_aliases).ok()?;
        match stmt{
            Statement::Insert(name,..)|Statement::Update(name,..)|Statement::Delete(name,..) if sql::catalog_identifier(&name)=>Some(name),
            Statement::Create(name,_,_,_,foreign) if foreign.is_empty()&&sql::catalog_identifier(&name)=>Some(name),
            _=>None,
        }
    }

    /// Clone only the immutable block wrappers into a private catalog.
    fn paired_partial_entry(&self,table:&str,id:Option<usize>)->Result<Entry,DatabaseError>{
        let entry=self.catalog.get(table).ok_or_else(||error("partial table missing"))?;
        let mut blocks=Vec::new();let mut rows=0;
        if let Some(id)=id{
            let block=entry.table.block_at(id)?;
            rows=block.row_count();
            let columns=(0..block.column_count()).map(|i|block.column(i).expect("bound column").clone()).collect();
            blocks.push(PredicateBlock::from_columns(rows,columns,cache_limit()).map_err(QueryError::from)?);
        }
        Ok(Entry{names:entry.names.clone(),types:entry.types.clone(),rows,
            dictionary:entry.dictionary.clone(),defaults:entry.defaults.clone(),
            not_null:entry.not_null.clone(),checks:entry.checks.clone(),keys:entry.keys.clone(),
            foreign:entry.foreign.clone(),table:Table::new(entry.table.column_count(),blocks)?})
    }
    fn paired_join_partial(&self,tables:&[&str],ids:&[Option<usize>],select:&Select)->Result<ResultSet,DatabaseError>{
        if tables.len()!=ids.len(){return Err(error("partial JOIN input shape"));}
        let mut db=Database::new(self.limits);
        db.type_aliases=self.type_aliases.clone();
        for (&table,&id) in tables.iter().zip(ids){
            db.catalog.insert(table.to_owned(),self.paired_partial_entry(table,id)?);
        }
        db.select(select.clone())
    }

    /// Evaluate a native SELECT on one detached, immutable input block.
    /// Only the incremental planner may call this, after binding and
    /// checking the restricted algebraic shape of the query.
    fn paired_partial_select(&self,table:&str,id:Option<usize>,select:&Select)->Result<ResultSet,DatabaseError>{
        let mut db=Database::new(self.limits);
        db.type_aliases=self.type_aliases.clone();
        db.catalog.insert(table.to_owned(),self.paired_partial_entry(table,id)?);
        db.select(select.clone())
    }

    pub(crate) fn execute_snapshot_select(&mut self,statement:&str)->Result<ResultSet,DatabaseError>{
        let stmt=sql::parse_with_types(statement,&self.type_aliases).map_err(DatabaseError::Sql)?;
        match stmt{
            Statement::Select(_)=>self.execute_statement(stmt),
            _=>Err(error("knowledge snapshot accepts SELECT only")),
        }
    }
}


// The result cache is bounded separately from the native lane memo.
// It holds only derived values, never table data or a live SQL catalog.
const MAX_PARTIAL_BYTES:usize=16*1024*1024;
const MAX_PARTIAL_QUERIES:usize=8;
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct PairedResultStats{
    pub incremental:bool,
    /// For an INNER JOIN, block counters describe ordered block pairs.
    pub join_pairs:bool,
    /// For an outer/existence JOIN, counters describe complete key partitions.
    pub join_partitions:bool,
    /// Number of inputs in a successful multiway contraction, else zero.
    pub join_arity:usize,
    pub executed_blocks:usize,
    pub reused_blocks:usize,
}
#[derive(Clone)]
struct PartialResult{
    rows:Vec<Vec<Value>>,
    bytes:usize,
}
struct QueryPartials{
    // All supported physical types are BIGINT. Exact ordered schema
    // names bind the same selected lanes without tying reuse to row count.
    schema:Vec<String>,
    headings:Vec<String>,
    blocks:Vec<([u8;32],std::sync::Arc<PartialResult>)>,
    bytes:usize,
}
#[derive(Clone,Default)]
pub(crate) struct PairedResultMemo{
    queries:BTreeMap<String,std::sync::Arc<QueryPartials>>,
}
impl PairedResultMemo{
    pub(crate) fn is_empty(&self)->bool{self.queries.is_empty()}
    pub(crate) fn same_entries(&self,other:&Self)->bool{
        self.queries.len()==other.queries.len()&&self.queries.iter().zip(&other.queries)
            .all(|((a,x),(b,y))|a==b&&std::sync::Arc::ptr_eq(x,y))
    }
    /// Canonical bounded codec: only BIGINT-derived integer/count/NULL
    /// partials are eligible. No executable plans or serialized pointers.
    pub(crate) fn encode_memo(&self)->std::io::Result<Vec<u8>>{
        let mut out=MemoEncoder(Vec::new());
        out.number(self.queries.len())?;
        for (sql,query) in &self.queries{
            out.string(sql)?;
            for names in [&query.schema,&query.headings]{
                out.number(names.len())?;
                for name in names{out.string(name)?;}
            }
            out.number(query.blocks.len())?;
            for (pin,block) in &query.blocks{
                out.put(pin)?;out.number(block.rows.len())?;
                for row in &block.rows{
                    out.number(row.len())?;
                    for value in row{
                        match value{
                            Value::Null=>out.put(&[0])?,
                            Value::Integer(n)=>{out.put(&[1])?;out.put(&n.to_le_bytes())?;}
                            Value::Count(n)=>{out.put(&[2])?;out.put(&n.to_le_bytes())?;}
                            _=>return Err(memo_invalid("partial value type")),
                        }
                    }
                }
            }
        }
        Ok(out.0)
    }
    pub(crate) fn decode_memo(input:&[u8])->std::io::Result<Self>{
        if input.len()>MAX_PARTIAL_BYTES{return Err(memo_invalid("partial file limit"));}
        let mut input=MemoDecoder(input);
        let count=input.number(MAX_PARTIAL_QUERIES)?;
        let mut memo=Self::default();let mut total=0usize;
        for _ in 0..count{
            let sql=input.string()?;
            if sql.is_empty()||memo.queries.last_key_value().is_some_and(|(key,_)|key>=&sql){
                return Err(memo_invalid("partial query identity"));
            }
            let schema=input.names(4096)?;let headings=input.names(256)?;
            if schema.is_empty()||headings.is_empty(){return Err(memo_invalid("partial schema"));}
            let n=input.number(storage::MAX_PAIRED_BLOCK_PINS)?;
            let mut retained=sql.len().saturating_add(256)
                .saturating_add(schema.iter().chain(&headings).map(|h|h.len().saturating_add(32)).sum::<usize>());
            memo_charge(&mut total,retained)?;
            let mut blocks=Vec::with_capacity(n);
            for _ in 0..n{
                let pin=input.take(32)?.try_into().unwrap();
                let count=input.number(BLOCK_ROWS)?;
                let mut bytes=64usize;
                memo_charge(&mut total,128)?;
                let mut rows=Vec::with_capacity(count);
                for _ in 0..count{
                    let width=input.number(256)?;
                    if width==0{return Err(memo_invalid("partial row width"));}
                    let charge=32+width*std::mem::size_of::<Value>();
                    memo_charge(&mut total,charge)?;
                    bytes+=charge;
                    let mut row=Vec::with_capacity(width);
                    for _ in 0..width{
                        row.push(match input.take(1)?[0]{
                            0=>Value::Null,
                            1=>Value::Integer(i128::from_le_bytes(input.take(16)?.try_into().unwrap())),
                            2=>Value::Count(u128::from_le_bytes(input.take(16)?.try_into().unwrap())),
                            _=>return Err(memo_invalid("partial value tag")),
                        });
                    }
                    rows.push(row);
                }
                retained+=bytes+64;
                blocks.push((pin,std::sync::Arc::new(PartialResult{rows,bytes})));
            }
            memo.queries.insert(sql,std::sync::Arc::new(QueryPartials{schema,headings,blocks,bytes:retained}));
        }
        if !input.0.is_empty(){return Err(memo_invalid("trailing partial bytes"));}
        Ok(memo)
    }
    fn install(&mut self,sql:&str,entry:QueryPartials){
        if entry.bytes>MAX_PARTIAL_BYTES{return;}
        self.queries.remove(sql);
        while self.queries.len()>=MAX_PARTIAL_QUERIES||
            self.queries.values().map(|e|e.bytes).sum::<usize>()>MAX_PARTIAL_BYTES-entry.bytes{
            let Some(key)=self.queries.keys().next().cloned()else{break;};
            self.queries.remove(&key);
        }
        self.queries.insert(sql.to_owned(),std::sync::Arc::new(entry));
    }
}

fn memo_invalid(s:&'static str)->std::io::Error{std::io::Error::new(std::io::ErrorKind::InvalidData,s)}
fn memo_charge(total:&mut usize,n:usize)->std::io::Result<()>{
    *total=total.checked_add(n).ok_or_else(||memo_invalid("partial size overflow"))?;
    if *total>MAX_PARTIAL_BYTES{return Err(memo_invalid("partial memory budget"));}
    Ok(())
}
struct MemoEncoder(Vec<u8>);
impl MemoEncoder{
    fn put(&mut self,bytes:&[u8])->std::io::Result<()>{
        if bytes.len()>MAX_PARTIAL_BYTES.saturating_sub(self.0.len()){return Err(memo_invalid("partial file limit"));}
        self.0.extend_from_slice(bytes);Ok(())
    }
    fn number(&mut self,n:usize)->std::io::Result<()>{self.put(&u32::try_from(n).map_err(|_|memo_invalid("partial count"))?.to_le_bytes())}
    fn string(&mut self,s:&str)->std::io::Result<()>{
        if s.len()>65536{return Err(memo_invalid("partial string limit"));}
        self.number(s.len())?;self.put(s.as_bytes())
    }
}
struct MemoDecoder<'a>(&'a [u8]);
impl<'a> MemoDecoder<'a>{
    fn take(&mut self,n:usize)->std::io::Result<&'a [u8]>{
        if n>self.0.len(){return Err(memo_invalid("truncated partial cache"));}
        let (head,rest)=self.0.split_at(n);self.0=rest;Ok(head)
    }
    fn number(&mut self,max:usize)->std::io::Result<usize>{
        let n=u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize;
        if n>max{return Err(memo_invalid("partial count limit"));}
        Ok(n)
    }
    fn string(&mut self)->std::io::Result<String>{
        let n=self.number(65536)?;
        Ok(std::str::from_utf8(self.take(n)?).map_err(|_|memo_invalid("partial UTF-8"))?.to_owned())
    }
    fn names(&mut self,max:usize)->std::io::Result<Vec<String>>{
        let n=self.number(max)?;
        (0..n).map(|_|self.string()).collect()
    }
}

#[derive(Clone,Copy)]
enum PartialOutput{
    Group(usize),
    Aggregate(Agg,usize,Option<usize>),
}
enum PartialPlan{
    Aggregate{outputs:Vec<PartialOutput>,groups:Vec<usize>,sort:Vec<SortKey>},
    Projection(Vec<SortKey>),
}
fn partial_bytes(rows:&[Vec<Value>])->Option<usize>{
    let mut total=64usize;
    for row in rows{
        if row.iter().any(|v|!matches!(v,Value::Null|Value::Integer(_)|Value::Count(_))){
            return None;
        }
        total=total.checked_add(32)?.checked_add(row.len().checked_mul(std::mem::size_of::<Value>())?)?;
    }
    Some(total)
}
fn fold_partial(dst:&mut Value,src:&Value,op:Agg)->Option<()>{
    match (op,dst,src){
        (Agg::Count,Value::Count(a),Value::Count(b))=>{*a=a.checked_add(*b)?;Some(())}
        (Agg::Sum|Agg::Min|Agg::Max,_,Value::Null)=>Some(()),
        (Agg::Sum|Agg::Min|Agg::Max,a @ Value::Null,Value::Integer(b))=>{*a=Value::Integer(*b);Some(())}
        (Agg::Sum,Value::Integer(a),Value::Integer(b))=>{*a=a.checked_add(*b)?;Some(())}
        (Agg::Min,Value::Integer(a),Value::Integer(b))=>{*a=(*a).min(*b);Some(())}
        (Agg::Max,Value::Integer(a),Value::Integer(b))=>{*a=(*a).max(*b);Some(())}
        _=>None,
    }
}

// The same exact reducer is shared by one-table scans and independent
// INNER JOIN block pairs. All grouping keys and sort positions are bound
// by the respective native plan before entering this function.
fn reduce_partials(plan:PartialPlan,partial:&Select,s:&Select,headings:&[String],
    blocks:&[([u8;32],std::sync::Arc<PartialResult>)],all_rows:usize,
    limits:Limits,join_average:bool)->Result<Option<ResultSet>,DatabaseError>{
        let result=match plan{
            PartialPlan::Aggregate{outputs,groups,sort}=>{
                let width=partial.items.len();let key_width=groups.len();
                let initial=||partial.items.iter().map(|item|{
                    if matches!(item,Item::Aggregate(Agg::Count,_)){Value::Count(0)}else{Value::Null}
                }).collect::<Vec<_>>();
                let mut merged=BTreeMap::<Vec<Option<i128>>,Vec<Value>>::new();
                if key_width==0{merged.insert(Vec::new(),initial());}
                let mut group_bytes=0usize;
                for (_,block) in blocks{
                    if key_width==0&&block.rows.len()!=1{return Ok(None);}
                    for row in &block.rows{
                        if row.len()!=width{return Ok(None);}
                        let mut key=Vec::with_capacity(key_width);
                        for v in &row[..key_width]{
                            match v{Value::Null=>key.push(None),Value::Integer(n)=>key.push(Some(*n)),_=>return Ok(None)}
                        }
                        if !merged.contains_key(&key){
                            if merged.len()>=limits.max_groups{return Ok(None);}
                            group_bytes=group_bytes.saturating_add(128)
                                .saturating_add(key_width.saturating_mul(std::mem::size_of::<Option<i128>>()))
                                .saturating_add(width.saturating_mul(std::mem::size_of::<Value>()));
                            if group_bytes>MAX_PARTIAL_BYTES{return Ok(None);}
                            merged.insert(key.clone(),initial());
                        }
                        let values=merged.get_mut(&key).expect("group state");
                        for i in key_width..width{
                            let Item::Aggregate(op,_)=&partial.items[i]else{return Ok(None);};
                            if fold_partial(&mut values[i],&row[i],*op).is_none(){return Ok(None);}
                        }
                    }
                }
                let mut rows=Vec::with_capacity(merged.len());
                for (key,values) in merged{
                    let mut row=Vec::with_capacity(outputs.len());
                    for output in &outputs{
                        match *output{
                            PartialOutput::Group(i)=>row.push(key[i].map_or(Value::Null,Value::Integer)),
                            PartialOutput::Aggregate(op,slot,count)=>{
                                if op!=Agg::Avg{row.push(values[slot].clone());continue;}
                                let Some(count)=count else{return Ok(None);};
                                let Value::Count(n)=values[count]else{return Ok(None);};
                                if n==0{row.push(Value::Null);continue;}
                                let Value::Integer(sum)=values[slot]else{return Ok(None);};
                                let mean=if join_average{crate::numeric::wide_count_mean(sum,n)}
                                    else{u64::try_from(n).ok().and_then(|n|crate::numeric::scaled_mean(sum,n,0))};
                                row.push(Value::float(mean.ok_or(QueryError::Overflow)?));
                            }
                        }
                    }
                    rows.push(row);
                }
                finish_rows(rows,headings.to_vec(),&sort,s.offset,s.limit,limits.max_result_rows)?
            }
            PartialPlan::Projection(keys)=>{
                let mut rows=Vec::with_capacity(all_rows);
                for (_,block) in blocks{
                    if block.rows.iter().any(|r|r.len()!=headings.len()){return Ok(None);}
                    rows.extend(block.rows.iter().cloned());
                }
                finish_rows(rows,headings.to_vec(),&keys,s.offset,s.limit,limits.max_result_rows)?
            }
        };
    Ok(Some(result))
}

impl Database{
    /// Native full SELECT remains the fallback for every unsupported
    /// form, unproven ordering, work limit, or partial execution error.
    /// The caller must pass freshly computed V4 pins for this exact DB.
    pub(crate) fn paired_incremental_select(&mut self,sql:&str,
        pins:Option<&storage::PairedBlockPins>,memo:&mut PairedResultMemo)
        ->Result<(ResultSet,PairedResultStats),DatabaseError>{
        if let Some(pins)=pins{
            if let Ok(Some((result,stats)))=self.try_incremental_select(sql,pins,memo){
                return Ok((result,stats));
            }
        }
        if let Ok(Some((result,stats)))=self.try_incremental_join(sql,memo){return Ok((result,stats));}
        Ok((self.execute_snapshot_select(sql)?,PairedResultStats::default()))
    }
    fn try_incremental_select(&self,sql_text:&str,pins:&storage::PairedBlockPins,memo:&mut PairedResultMemo)
        ->Result<Option<(ResultSet,PairedResultStats)>,DatabaseError>{
        if sql_text.len()>65536{return Ok(None);}
        let Some((table,_))=self.paired_select_columns(sql_text)else{return Ok(None);};
        let Statement::Select(s)=sql::parse_with_types(sql_text,&self.type_aliases).map_err(DatabaseError::Sql)? else{return Ok(None);};
        if !s.main_tables.is_empty()||s.relations[0].table!=table||s.items.is_empty()||
            s.items.len()!=s.aliases.len()||s.items.len()>256{
            return Ok(None);
        }
        let entry=&self.catalog[&table];
        if entry.table.block_count()!=pins.blocks.len(){return Ok(None);}
        let mut partial=s.clone();partial.limit=None;partial.offset=0;
        let old=memo.queries.get(sql_text).filter(|m|m.schema==entry.names).cloned();
        // Validate the full query on the empty input for native binding
        // and headings, including empty-table and aggregate semantics.
        let ResultSet::Rows{columns:headings,..}=self.paired_partial_select(&table,None,&s)?else{return Ok(None);};
        let old=old.filter(|m|m.headings==headings);
        let plan=if !s.groups.is_empty()||s.items.iter().all(|i|matches!(i,Item::Aggregate(..))){
            // SUM/COUNT is the same exact accumulator used by the native
            // AVG implementation. BIGINT rows cannot overflow i128 under
            // the database's native table-row bound.
            if self.limits.max_groups==0||self.limits.max_result_rows==0{return Ok(None);}
            partial.items.clear();partial.aliases.clear();partial.order.clear();partial.distinct_args.clear();
            let mut outputs=Vec::new();let mut groups=Vec::new();
            // The native binder has validated the original query. Each
            // grouping coordinate must be projected, so group identity
            // is observable and global ordering can be made unambiguous.
            for group in &s.groups{
                let Some(slot)=s.items.iter().position(|item|matches!(item,Item::Column(n) if n.column==group.column))
                    else{return Ok(None);};
                if groups.contains(&slot){return Ok(None);}
                groups.push(slot);
                partial.items.push(Item::Column(group.clone()));partial.aliases.push(None);partial.distinct_args.push(false);
            }
            for item in &s.items{
                match item{
                    Item::Column(name)=>{
                        let Some(i)=s.groups.iter().position(|g|g.column==name.column)else{return Ok(None);};
                        outputs.push(PartialOutput::Group(i));
                    }
                    Item::Aggregate(op,arg)=>{
                        if *op!=Agg::Count&&arg.is_none(){return Ok(None);}
                        let slot=partial.items.len();
                        partial.items.push(Item::Aggregate(if *op==Agg::Avg{Agg::Sum}else{*op},arg.clone()));
                        partial.aliases.push(None);partial.distinct_args.push(false);
                        let count=if *op==Agg::Avg{
                            let i=partial.items.len();partial.items.push(Item::Aggregate(Agg::Count,arg.clone()));
                            partial.aliases.push(None);partial.distinct_args.push(false);Some(i)
                        }else{None};
                        outputs.push(PartialOutput::Aggregate(*op,slot,count));
                    }
                    _=>return Ok(None),
                }
            }
            if partial.items.len()>256{return Ok(None);}
            let sort=if groups.is_empty(){Vec::new()}else{
                let keys=bind_order(&s.order,&headings,|n|{
                    let mut slots=s.items.iter().enumerate().filter_map(|(i,item)|{
                        if let Item::Column(c)=item{
                            if c.column==n.column&&n.qualifier.as_ref().map_or(true,|q|q==&s.relations[0].alias){return Some(i);}
                        }
                        None
                    });
                    let i=slots.next().ok_or_else(||error("incremental sort requires projected grouping column"))?;
                    if slots.next().is_some(){return Err(error("ambiguous incremental group sort column"));}
                    Ok(i)
                })?;
                if groups.iter().any(|i|!keys.iter().any(|k|k.0==*i)){return Ok(None);}
                keys
            };
            PartialPlan::Aggregate{outputs,groups,sort}
        }else if s.items.iter().all(|i|matches!(i,Item::Column(_)))&&!s.order.is_empty(){
            // Every output coordinate must be covered by the native sort
            // keys. Ties then have identical output rows, so local sorting
            // plus a global merge/sort cannot change the observed ordering.
            let keys=bind_order(&s.order,&headings,|n|{
                let mut slots=s.items.iter().enumerate().filter_map(|(i,item)|{
                    if let Item::Column(c)=item{
                        if c.column==n.column&&n.qualifier.as_ref().map_or(true,|q|q==&s.relations[0].alias){return Some(i);}
                    }
                    None
                });
                let i=slots.next().ok_or_else(||error("incremental sort requires projected column"))?;
                if slots.next().is_some(){return Err(error("ambiguous incremental sort column"));}
                Ok(i)
            })?;
            if (0..headings.len()).any(|i|!keys.iter().any(|k|k.0==i)){return Ok(None);}
            PartialPlan::Projection(keys)
        }else{return Ok(None);};
        let mut stats=PairedResultStats{incremental:true,..PairedResultStats::default()};
        let mut retained=sql_text.len().saturating_add(256)
            .saturating_add(entry.names.iter().map(|h|h.len().saturating_add(32)).sum::<usize>())
            .saturating_add(headings.iter().map(|h|h.len().saturating_add(32)).sum::<usize>());
        let mut blocks=Vec::with_capacity(pins.blocks.len());
        let mut all_rows=0usize;
        for (id,digest) in pins.blocks.iter().enumerate(){
            let cached=old.as_ref().and_then(|m|m.blocks.get(id)).filter(|(d,_)|d==digest);
            let block=if let Some((_,block))=cached{
                stats.reused_blocks+=1;block.clone()
            }else{
                let ResultSet::Rows{rows,..}=self.paired_partial_select(&table,Some(id),&partial)?else{return Ok(None);};
                let Some(bytes)=partial_bytes(&rows)else{return Ok(None);};
                stats.executed_blocks+=1;
                std::sync::Arc::new(PartialResult{rows,bytes})
            };
            retained=retained.saturating_add(block.bytes).saturating_add(64);
            all_rows=all_rows.saturating_add(block.rows.len());
            if retained>MAX_PARTIAL_BYTES||all_rows>self.limits.max_table_rows.max(pins.blocks.len()){return Ok(None);}
            blocks.push((*digest,block));
        }
        let Some(result)=reduce_partials(plan,&partial,&s,&headings,&blocks,all_rows,self.limits,false)?
            else{return Ok(None);};
        if stats.executed_blocks!=0||old.as_ref().map_or(true,|m|m.blocks.len()!=blocks.len()){
            memo.install(sql_text,QueryPartials{schema:entry.names.clone(),headings,blocks,bytes:retained});
        }
        Ok(Some((result,stats)))
    }
}


#[cfg(test)]
mod partial_memo_tests{
    use super::*;
    #[test]
    fn exact_partial_memo_roundtrip_and_bounds(){
        let mut memo=PairedResultMemo::default();
        let rows=vec![vec![Value::Integer(i128::MIN),Value::Count(u128::MAX),Value::Null]];
        let bytes=partial_bytes(&rows).unwrap();
        memo.install("SELECT SUM(x) FROM t",QueryPartials{
            schema:vec!["x".into()],headings:vec!["sum(x)".into()],
            blocks:vec![([7;32],std::sync::Arc::new(PartialResult{rows,bytes}))],
            bytes:1024,
        });
        let encoded=memo.encode_memo().unwrap();
        let recovered=PairedResultMemo::decode_memo(&encoded).unwrap();
        assert_eq!(encoded,recovered.encode_memo().unwrap());
        for n in 0..encoded.len(){assert!(PairedResultMemo::decode_memo(&encoded[..n]).is_err());}
        let mut trailing=encoded.clone();trailing.push(0);
        assert!(PairedResultMemo::decode_memo(&trailing).is_err());
        let mut oversized=encoded;oversized[..4].copy_from_slice(&9u32.to_le_bytes());
        assert!(PairedResultMemo::decode_memo(&oversized).is_err());
    }
}
